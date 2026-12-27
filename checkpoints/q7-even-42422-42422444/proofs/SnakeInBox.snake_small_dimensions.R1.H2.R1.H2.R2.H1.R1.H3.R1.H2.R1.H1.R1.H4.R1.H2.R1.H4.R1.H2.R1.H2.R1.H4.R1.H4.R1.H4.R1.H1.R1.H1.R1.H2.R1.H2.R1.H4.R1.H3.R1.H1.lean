import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s40261 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1007715) (lf 6493929528659879837704) (lf 90117)) (node (lf 2214846487) (lf 1116978478555529244) (lf 909835988728627270) (lf 2214846487)) (node (lf 12819325111) (lf 9150593952646429409308) (lf 12819325111) (lf 12819325111)) (node (lf 121510330671253) (lf 8043681238323460374586) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 900799099506311300) (lf 3482023) (lf 6272586616372495335436) (lf 900799099506311300)) (node (lf 15369281669) (lf 1008906381418037302) (lf 15369281669) (lf 15369281669)) (node (lf 125907840311429) (lf 128656283091016) (lf 125907840311429) (lf 125907840311429)) (node (lf 6241820749) (lf 8855419045659984740416) (lf 6241820749) (lf 6241820749))) (node (node (lf 10805715085) (lf 3178801) (lf 7453205264187376533526) (lf 10805715085)) (node (lf 1062946280693907596) (lf 1117004865827602439) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 120410282221763) (lf 8855274919476792344620) (lf 120410282221763) (lf 120410282221763)) (node (lf 15504007331) (lf 8265123241897275113548) (lf 15504007331) (lf 15504007331))) (node (node (lf 10805747849) (lf 3391851) (lf 7305766425083811184672) (lf 10805747849)) (node (lf 30239992635415) (lf 119857237147676) (lf 30239992635415) (lf 30239992635415)) (node (lf 8781650092566125297862) (lf 8043645207327418089526) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315742797) (lf 9150621011627589025888) (lf 7315742797) (lf 7315742797)))) (node (node (node (lf 1335431) (lf 2023543) (lf 7231844327605877866504) (lf 1335431)) (node (lf 14966579351) (lf 14362402902) (lf 7674737355146901635140) (lf 14966579351)) (node (lf 106115691323553) (lf 119858310889516) (lf 106115691323553) (lf 106115691323553)) (node (lf 122609976631495) (lf 8265123232001670463546) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 81000833945388945089052676) (lf 3211535) (lf 7453277316283856453644) (lf 81000833945388945089052676)) (node (lf 32438747504683) (lf 1008908580441292858) (lf 32438747504683) (lf 32438747504683)) (node (lf 56630151012419) (lf 126458065109076) (lf 56630151012419) (lf 56630151012419)) (node (lf 53332690034767) (lf 8265060189303468556360) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 14161191059) (lf 3244351) (lf 7674728322658879438870) (lf 14161191059)) (node (lf 11745452199) (lf 981902375571374166) (lf 11745452199) (lf 11745452199)) (node (lf 42336231399437) (lf 8486403088396713525292) (lf 42336231399437) (lf 42336231399437)) (node (lf 129757741613220) (lf 8855491109851092566092) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 50031738707987) (lf 3539315) (lf 7453376408669798318116) (lf 50031738707987)) (node (lf 12953526455) (lf 8855256896282189807644) (lf 12953526455) (lf 12953526455)) (node (lf 132505178595533) (lf 7896125297933001785398) (lf 132505178595533) (lf 132505178595533)) (node (lf 15906676909) (lf 909801899774525448) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 4630618117) (lf 16577650871) (lf 7305703361494888349704) (lf 4630618117)) (node (lf 12953329821) (lf 819749699241558060) (lf 12953329821) (lf 12953329821)) (node (lf 15235326147) (lf 126456051843126) (lf 15235326147) (lf 15235326147)) (node (lf 1843401) (lf 9150666026733141884986) (lf 1843401) (lf 1843401))) (node (node (lf 647185) (lf 3162395) (lf 6125012668180596998164) (lf 647185)) (node (lf 129205167022243) (lf 1035933476740448320) (lf 129205167022243) (lf 129205167022243)) (node (lf 8486466157489772093574) (lf 125359358771296) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 14967038159) (lf 9150548940839411433544) (lf 14967038159) (lf 14967038159))) (node (node (lf 10537312403) (lf 3162443) (lf 828755800259641370) (lf 10537312403)) (node (lf 106114751766673) (lf 1117012563415990362) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724033677) (lf 8634031084182186917932) (lf 114912724033677) (lf 114912724033677)) (node (lf 1108012517094375590) (lf 9150593983432754987092) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 8043492070650799079562) (lf 3506557) (lf 7010555475006696325162) (lf 8043492070650799079562)) (node (lf 105015911276715) (lf 7822320292945868685340) (lf 105015911276715) (lf 105015911276715)) (node (lf 8855378520966094717072) (lf 8043744286519220420662) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175194319) (lf 111063023394890) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 73735) (lf 16577716415) (lf 7453376393276635529224) (lf 73735)) (node (lf 15235063971) (lf 1080958476085461003) (lf 15235063971) (lf 15235063971)) (node (lf 55531042021381) (lf 116561118134336) (lf 55531042021381) (lf 55531042021381)) (node (lf 122610245066907) (lf 8855355995265201438784) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1433759) (lf 3162407) (lf 936849887495585812) (lf 1433759)) (node (lf 59926672416781) (lf 1035937874518523976) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027399367) (lf 7084369473998944649260) (lf 14027399367) (lf 14027399367)) (node (lf 123709890896033) (lf 8634112164368642523208) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 10671546515) (lf 3440987) (lf 8191264180520473935898) (lf 10671546515)) (node (lf 1499315) (lf 1053968765970890854) (lf 1499315) (lf 1499315)) (node (lf 5302214727) (lf 8855464070661142249516) (lf 5302214727) (lf 5302214727)) (node (lf 109412288176133265261609002) (lf 8855491115348650704982) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 85837127663781805736280076) (lf 900805696709787676) (lf 7453340386469849055280) (lf 85837127663781805736280076)) (node (lf 35738356244527) (lf 9150503880653881835548) (lf 35738356244527) (lf 35738356244527)) (node (lf 14698602707) (lf 8855464076158700388406) (lf 14698602707) (lf 14698602707)) (node (lf 132507192107217) (lf 7305541231908302716936) (lf 132507192107217) (lf 132507192107217))))) (node (node (node (node (lf 155659) (lf 679987) (lf 7453160220494521352200) (lf 155659)) (node (lf 4228112411) (lf 12214919222) (lf 999910180299456586) (lf 4228112411)) (node (lf 12819292319) (lf 9150611967044938924060) (lf 12819292319) (lf 12819292319)) (node (lf 52232641372183) (lf 8633977048683239768122) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 352267) (lf 3178761) (lf 7453178237092054122508) (lf 352267)) (node (lf 56628540137507) (lf 1080963975456096310) (lf 56628540137507) (lf 56628540137507)) (node (lf 8412634141899923931268) (lf 117661435084876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14832853205) (lf 9150593972437638709312) (lf 14832853205) (lf 14832853205))) (node (node (lf 11879456905) (lf 3359031) (lf 6494019608349008805910) (lf 11879456905)) (node (lf 3288719403) (lf 981901276328181844) (lf 3288719403) (lf 3288719403)) (node (lf 129206509461699) (lf 7896071249239915102252) (lf 129206509461699) (lf 129206509461699)) (node (lf 1876069) (lf 8412724216084984234060) (lf 1876069) (lf 1876069))) (node (node (lf 1220745) (lf 3211631) (lf 7453376406470775062560) (lf 1220745)) (node (lf 105015777091735) (lf 128653330300956) (lf 105015777091735) (lf 105015777091735)) (node (lf 62127843434569) (lf 9150449851752004452406) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584194605) (lf 8855473108646722584676) (lf 7584194605) (lf 7584194605)))) (node (node (node (lf 1597579) (lf 7986798679) (lf 8191075019440519381000) (lf 1597579)) (node (lf 53330676293663) (lf 15033491552) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115624272032) (lf 128654404042796) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101255893) (lf 8412724206189379584058) (lf 15101255893) (lf 15101255893))) (node (node (lf 112710479126669) (lf 3326223) (lf 909828289194442764) (lf 112710479126669)) (node (lf 58827831861283) (lf 1080966174479351866) (lf 58827831861283) (lf 58827831861283)) (node (lf 98531217785703672605851654) (lf 119861129461846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025195735) (lf 8855355999663247949896) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 12013756563) (lf 3408193) (lf 7674755344256643710998) (lf 12013756563)) (node (lf 16040452263) (lf 1035945571099918422) (lf 16040452263) (lf 16040452263)) (node (lf 100344827939109294114947084) (lf 7822338316140471222316) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 6912794663) (lf 8412679184486756958292) (lf 6912794663) (lf 6912794663))) (node (node (lf 85232590957989897410068490) (lf 3424633) (lf 882806693175001126) (lf 85232590957989897410068490)) (node (lf 1581241) (lf 8043618171436002656284) (lf 1581241) (lf 1581241)) (node (lf 123709085556937) (lf 8486421108292781178934) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856929895) (lf 909811794976522266) (lf 62129856929895) (lf 62129856929895)))) (node (node (node (lf 9463472261) (lf 1007723) (lf 891813890416492552) (lf 9463472261)) (node (lf 123708011454621) (lf 900814492534374444) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161633475) (lf 105565599039546) (lf 14161633475) (lf 14161633475)) (node (lf 1794139) (lf 8043681241621995257920) (lf 1794139) (lf 1794139))) (node (node (lf 81605370723245044590002182) (lf 3293467) (lf 7453178241490100633620) (lf 81605370723245044590002182)) (node (lf 8633913990596238000266) (lf 918844284206678088) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 4899528773) (lf 136354475212896) (lf 4899528773) (lf 4899528773)) (node (lf 53332689952801) (lf 8634058121173113978952) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1286293) (lf 3490125) (lf 855785094605422618) (lf 1286293)) (node (lf 864788446912544912) (lf 1035951068658057312) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130305886822541) (lf 8855401020266358947884) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121016421) (lf 9150639019429028773972) (lf 8121016421) (lf 8121016421))) (node (node (lf 1286173) (lf 109960223064075) (lf 909828291207708714) (lf 1286173)) (node (lf 104466155454634) (lf 8412616103305648078876) (lf 104466155454634) (lf 104466155454634)) (node (lf 1728595) (lf 8634040096878999814198) (lf 1728595) (lf 1728595)) (node (lf 131407411994799) (lf 909831586185822270) (lf 131407411994799) (lf 131407411994799)))) (node (node (node (lf 1122439) (lf 16510599358) (lf 7674755336560062316552) (lf 1122439)) (node (lf 12013887651) (lf 837769595577647158) (lf 12013887651) (lf 12013887651)) (node (lf 125907571876035) (lf 125357211287616) (lf 125907571876035) (lf 125907571876035)) (node (lf 999920078253867162) (lf 8265096213702441074752) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 1187857) (lf 3309863) (lf 7453376399873705295892) (lf 1187857)) (node (lf 90673421238057828838834188) (lf 1117002667811340360) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912455598217) (lf 8043600165833586163756) (lf 114912455598217) (lf 114912455598217)) (node (lf 6913040483) (lf 9150639012831959007304) (lf 6913040483) (lf 6913040483))) (node (node (lf 14429905047) (lf 3318163) (lf 7305658338692754096160) (lf 14429905047)) (node (lf 12550856883) (lf 1080992562758418538) (lf 12550856883) (lf 12550856883)) (node (lf 7449731143) (lf 9150620983040286703660) (lf 7449731143) (lf 7449731143)) (node (lf 131407411962059) (lf 8855446081551400173658) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 121506572230805) (lf 954848892238331932) (lf 7674755358550294872112) (lf 121506572230805)) (node (lf 96111964126363120197550110) (lf 8486457122796149047324) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14698569875) (lf 8855491097756464660534) (lf 14698569875) (lf 14698569875)) (node (lf 132507124990160) (lf 5534689829625983565832) (lf 132507124990160) (lf 132507124990160))))) (node (node (node (node (lf 548899) (lf 2023603) (lf 828747002958528520) (lf 548899)) (node (lf 10805829787) (lf 12886007872) (lf 7305793463174249873470) (lf 10805829787)) (node (lf 35738221944865) (lf 9150666010240467468316) (lf 35738221944865) (lf 35738221944865)) (node (lf 14430134471) (lf 8265060181606887161914) (lf 14430134471) (lf 14430134471))) (node (node (lf 1400971) (lf 3293449) (lf 7305631306099873546252) (lf 1400971)) (node (lf 88859811120685952352403462) (lf 900822189115768890) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 126457528238156) (lf 1630279) (lf 1630279)) (node (lf 15101305037) (lf 9150611986836148224064) (lf 15101305037) (lf 15101305037))) (node (node (lf 14027202705) (lf 3359035) (lf 855785094336987158) (lf 14027202705)) (node (lf 4228243499) (lf 1026937272601968724) (lf 4228243499) (lf 4228243499)) (node (lf 8634004080183119200394) (lf 8855301941074556616748) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 107598678076771388835266596) (lf 9150593979034708475980) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1515681) (lf 3342703) (lf 8781559994178788212768) (lf 1515681)) (node (lf 135802505322663) (lf 7084324429206577840156) (lf 135802505322663) (lf 135802505322663)) (node (lf 62128917192781) (lf 8043681236124437119030) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177963) (lf 9150666049822886068324) (lf 16175177963) (lf 16175177963)))) (node (node (node (lf 7158066364012550996100) (lf 16712130791) (lf 828753600028393480) (lf 7158066364012550996100)) (node (lf 10625756950164884652048) (lf 15436144742) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4765294659) (lf 105565330604086) (lf 4765294659) (lf 4765294659)) (node (lf 1843415) (lf 8486529196882861523002) (lf 1843415) (lf 1843415))) (node (node (lf 112711552966797) (lf 3277077) (lf 7453367388276404027404) (lf 112711552966797)) (node (lf 90068884532266470469812234) (lf 900825487919087680) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 127008023060679) (lf 131955757547606) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101321431) (lf 8265096218100487585864) (lf 15101321431) (lf 15101321431))) (node (node (lf 46731190509587) (lf 3547567) (lf 7010483408616565243930) (lf 46731190509587)) (node (lf 35737416605713) (lf 1008926172358901850) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510062301387) (lf 8412634126500250615852) (lf 121510062301387) (lf 121510062301387)) (node (lf 127008828350631) (lf 8412697198885266473044) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 102814874558611) (lf 3539321) (lf 7305793449980110340134) (lf 102814874558611)) (node (lf 33539064487963) (lf 9150422815860589019164) (lf 33539064487963) (lf 33539064487963)) (node (lf 123709085556881) (lf 7896161326730020814902) (lf 123709085556881) (lf 123709085556881)) (node (lf 13503521126143398363182) (lf 909815093914058784) (lf 13503521126143398363182) (lf 13503521126143398363182)))) (node (node (node (lf 10000375941) (lf 1007709) (lf 7231979435594699227144) (lf 10000375941)) (node (lf 123708011454609) (lf 981879285827190828) (lf 123708011454609) (lf 123708011454609)) (node (lf 42336097181763) (lf 119859250413626) (lf 42336097181763) (lf 42336097181763)) (node (lf 104576584825608357357961242) (lf 8633977051981774651456) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 1433745) (lf 3522845) (lf 7453205263087864905748) (lf 1433745)) (node (lf 33538393350187) (lf 963880280480464968) (lf 33538393350187) (lf 33538393350187)) (node (lf 4899528713) (lf 136354743648356) (lf 4899528713) (lf 4899528713)) (node (lf 1585320401457250336) (lf 8486511190180933402696) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 10537312389) (lf 3391829) (lf 936849887898239002) (lf 10537312389)) (node (lf 1080969475564880016) (lf 1080987065200279648) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8707854109071898132620) (lf 8634058105779951190060) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121016393) (lf 8855419057754612645974) (lf 8121016393) (lf 8121016393))) (node (node (lf 15944730714125) (lf 131950455947275) (lf 7453376411968333201450) (lf 15944730714125)) (node (lf 4362575931) (lf 9150485866255372320796) (lf 4362575931) (lf 4362575931)) (node (lf 6107619411) (lf 8412697182392592056374) (lf 6107619411) (lf 6107619411)) (node (lf 16040911023) (lf 936859781422514250) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1122313) (lf 3187075) (lf 828743704692031500) (lf 1122313)) (node (lf 10773348923200854310916) (lf 918834388602028086) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747322053) (lf 136352327729216) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810525) (lf 9150539929242110165056) (lf 1810525) (lf 1810525))) (node (node (lf 5435957261) (lf 3260715) (lf 8191264177221939052564) (lf 5435957261)) (node (lf 95119232770189) (lf 981896878013235276) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 8633895976193365557292) (lf 1663051) (lf 1663051)) (node (lf 6913024035) (lf 8412670172889455689804) (lf 6913024035) (lf 6913024035))) (node (node (lf 12416376981) (lf 3490145) (lf 7453250305681208459296) (lf 12416376981)) (node (lf 12416606373) (lf 94568469331996) (lf 12416606373) (lf 12416606373)) (node (lf 14966989007) (lf 7084387493895012302902) (lf 14966989007) (lf 14966989007)) (node (lf 1071986469458690250) (lf 8855464095949909688410) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 121506572181645) (lf 1008892087498440732) (lf 882809992917844030) (lf 121506572181645)) (node (lf 106115691405487) (lf 9150548916650155622428) (lf 106115691405487) (lf 106115691405487)) (node (lf 12544308438262509879364) (lf 7896071256936496496698) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132506990543024) (lf 828743704423596040) (lf 132506990543024) (lf 132506990543024))))) (node (node (node (node (lf 1204357) (lf 135255098540210) (lf 6272613635771236352008) (lf 1204357)) (node (lf 10671579287) (lf 13691314252) (lf 7674755366246876266558) (lf 10671579287)) (node (lf 1441187619047604256) (lf 109962706092076) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967038103) (lf 8265096210403906191418) (lf 14967038103) (lf 14967038103))) (node (node (lf 42334217707533) (lf 3244301) (lf 7453232280287582666764) (lf 42334217707533)) (node (lf 1035923583015338118) (lf 954865384912748602) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 47834058006599) (lf 117661971955796) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832738461) (lf 9150639008433912496192) (lf 14832738461) (lf 14832738461))) (node (node (lf 1812127763) (lf 3506491) (lf 936849887629803542) (lf 1812127763)) (node (lf 11879702699) (lf 1080980467862077524) (lf 11879702699) (lf 11879702699)) (node (lf 1679437) (lf 7896107278036934131756) (lf 1679437) (lf 1679437)) (node (lf 129757741859012) (lf 9150611993433217990732) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 32437673631771) (lf 3391859) (lf 7453277329477995986980) (lf 32437673631771)) (node (lf 9076653869361651925142) (lf 8855211860285916020764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 101553901283135817486237712) (lf 8633977046484216512566) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175177957) (lf 9150666053121420951658) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 2483101701) (lf 2023639) (lf 7674593206973476683784) (lf 2483101701)) (node (lf 106113677910173) (lf 16107233392) (lf 106113677910173) (lf 106113677910173)) (node (lf 97322144410151951708749891) (lf 117659958689846) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1843413) (lf 8634112156672061128762) (lf 1843413) (lf 1843413))) (node (node (lf 7527046286980775231620) (lf 3227927) (lf 8191264172823892541452) (lf 7527046286980775231620)) (node (lf 102815948431523) (lf 981890280943468608) (lf 102815948431523) (lf 102815948431523)) (node (lf 127008023109831) (lf 126458467762266) (lf 127008023109831) (lf 127008023109831)) (node (lf 14967070935) (lf 9150539933640156676168) (lf 14967070935) (lf 14967070935))) (node (node (lf 1243039678052057092) (lf 3211591) (lf 7453223280784909303834) (lf 1243039678052057092)) (node (lf 11216124835161333678096) (lf 1053962168632688730) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 130305886871749) (lf 9150503889449974857772) (lf 130305886871749) (lf 130305886871749)) (node (lf 135805189808295) (lf 8412724220483030745172) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 120407194820755) (lf 3391869) (lf 7674755353052736733222) (lf 120407194820755)) (node (lf 94905178124558541550665770) (lf 8412580074508629049372) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 132505178546321) (lf 8486457137089800208438) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192090799) (lf 909820591069544490) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 13221666949) (lf 1941725) (lf 7453367386077380771848) (lf 13221666949)) (node (lf 2886000675) (lf 1035922481624170540) (lf 2886000675) (lf 2886000675)) (node (lf 55530505183301) (lf 131953878499386) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610379350219) (lf 8043699256020504772672) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 1695883) (lf 3277089) (lf 7453277320681902964756) (lf 1695883)) (node (lf 24741897609229) (lf 1026930672914726919) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416009) (lf 131957099724906) (lf 5436416009) (lf 5436416009)) (node (lf 15101321425) (lf 8486529204579442917448) (lf 15101321425) (lf 15101321425))) (node (node (lf 1237015) (lf 3359063) (lf 7453367395972985421850) (lf 1237015)) (node (lf 3691405347) (lf 1080989262411497479) (lf 3691405347) (lf 3691405347)) (node (lf 5436465227) (lf 8855446056262632734764) (lf 5436465227) (lf 5436465227)) (node (lf 8121098313) (lf 8855464093750886432854) (lf 8121098313) (lf 8121098313))) (node (node (lf 18143888187405) (lf 819740903416971292) (lf 8781559999676346351658) (lf 18143888187405)) (node (lf 4362575901) (lf 8265060165114212745244) (lf 4362575901) (lf 4362575901)) (node (lf 14430150867) (lf 8412724203990356328502) (lf 14430150867) (lf 14430150867)) (node (lf 7584210993) (lf 5903588682303826657288) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 1188989884648439812) (lf 3252619) (lf 828744804203675660) (lf 1188989884648439812)) (node (lf 15369281699) (lf 963870384875814966) (lf 15369281699) (lf 15369281699)) (node (lf 117111478853765) (lf 119860189937736) (lf 117111478853765) (lf 117111478853765)) (node (lf 6241869853) (lf 9150548936441364922432) (lf 6241869853) (lf 6241869853))) (node (node (lf 3288604689) (lf 3391789) (lf 7453178242589612261398) (lf 3288604689)) (node (lf 130304007577741) (lf 1026932874287022156) (lf 130304007577741) (lf 130304007577741)) (node (lf 58829979607107) (lf 7379535393577343860780) (lf 58829979607107) (lf 58829979607107)) (node (lf 15369789635) (lf 9150539935839179931724) (lf 15369789635) (lf 15369789635))) (node (node (lf 1319063) (lf 3424613) (lf 855785095008075808) (lf 1319063)) (node (lf 12349489300) (lf 109961632350236) (lf 12349489300) (lf 12349489300)) (node (lf 16040714443) (lf 8855274924974350483510) (lf 16040714443) (lf 16040714443)) (node (lf 1071985919098699946) (lf 9150639022727563657306) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 990878240020267148) (lf 1035913685262712860) (lf 891820490707484740) (lf 990878240020267148)) (node (lf 106115691372703) (lf 9150566931048665137180) (lf 106115691372703) (lf 106115691372703)) (node (lf 14295916741) (lf 8855301948771138011194) (lf 14295916741) (lf 14295916741)) (node (lf 1007735) (lf 7674512142180183867400) (lf 1007735) (lf 1007735)))))) (node (node (node (node (node (lf 155653) (lf 1007699) (lf 828744803935240200) (lf 155653)) (node (lf 4228128799) (lf 1116978478823964700) (lf 936857586492899398) (lf 4228128799)) (node (lf 12819325103) (lf 8486529180390187106332) (lf 12819325103) (lf 12819325103)) (node (lf 990909030104334484) (lf 8265042167208377647162) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 1138699) (lf 3514795) (lf 828747003226963980) (lf 1138699)) (node (lf 1026915284114751620) (lf 1026920779927552054) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377182341) (lf 131954818023496) (lf 125908377182341) (lf 125908377182341)) (node (lf 6241820701) (lf 9150566950839874437184) (lf 6241820701) (lf 6241820701))) (node (node (lf 11879456909) (lf 3211569) (lf 7453223278585886048278) (lf 11879456909)) (node (lf 1062944631225090188) (lf 1117004866834595916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 129206375243971) (lf 9150422824656682041388) (lf 129206375243971) (lf 129206375243971)) (node (lf 15772442819) (lf 8634058123372137234508) (lf 15772442819) (lf 15772442819))) (node (node (lf 12416458901) (lf 3441003) (lf 7453340377673756033056) (lf 12416458901)) (node (lf 34638307581975) (lf 123155772080156) (lf 34638307581975) (lf 34638307581975)) (node (lf 1712209) (lf 8265006136212335362102) (lf 1712209) (lf 1712209)) (node (lf 7315742765) (lf 8855491120846208843872) (lf 7315742765) (lf 7315742765)))) (node (node (node (lf 1597575) (lf 8121147495) (lf 7305631303900850290696) (lf 1597575)) (node (lf 14966841503) (lf 14362435670) (lf 7674755370644922777670) (lf 14966841503)) (node (lf 106115288670369) (lf 123156845821996) (lf 106115288670369) (lf 106115288670369)) (node (lf 122609976631447) (lf 8412697184591615311930) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 81000834017446539126980612) (lf 3244303) (lf 855785093665898508) (lf 81000834017446539126980612)) (node (lf 32438613270563) (lf 1026922978950807610) (lf 32438613270563) (lf 32438613270563)) (node (lf 56630687883331) (lf 128657088397396) (lf 56630687883331) (lf 56630687883331)) (node (lf 53332690001999) (lf 8412634141893413404744) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 10403111059) (lf 3277119) (lf 7453376400973216923670) (lf 10403111059)) (node (lf 12819226795) (lf 1008923973335646294) (lf 12819226795) (lf 12819226795)) (node (lf 59928820162629) (lf 8633977040986658373676) (lf 59928820162629) (lf 59928820162629)) (node (lf 1892455) (lf 9150639015030982262860) (lf 1892455) (lf 1892455))) (node (node (lf 85231410240267290920763402) (lf 3252619) (lf 7674737337554715590692) (lf 85231410240267290920763402)) (node (lf 1515703) (lf 9150404801462079504412) (lf 1515703) (lf 1515703)) (node (lf 123709085573321) (lf 8043699250522946633782) (lf 123709085573321) (lf 123709085573321)) (node (lf 15906480301) (lf 909804098395127820) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 2483200005) (lf 2039929) (lf 7453277314084833198088) (lf 2483200005)) (node (lf 15100813469) (lf 819749699509993516) (lf 15100813469) (lf 15100813469)) (node (lf 13624729795) (lf 128655075131446) (lf 13624729795) (lf 13624729795)) (node (lf 2040033) (lf 7527172407557188288576) (lf 2040033) (lf 2040033))) (node (node (lf 385055) (lf 3195163) (lf 6272586620770541846548) (lf 385055)) (node (lf 6862972516324592599178) (lf 1053947875249963072) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8486466157489704943750) (lf 126458870415456) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 14967038111) (lf 8265123239698251857992) (lf 14967038111) (lf 14967038111))) (node (node (lf 117108525670547) (lf 3195211) (lf 7453250302382673575962) (lf 117108525670547)) (node (lf 132504104607917) (lf 1117012563684425818) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510062301325) (lf 8855392013067104190508) (lf 121510062301325) (lf 121510062301325)) (node (lf 1108016365720617126) (lf 8855464092651374805076) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 8043618172539944263818) (lf 3539325) (lf 7305703380186586021930) (lf 8043618172539944263818)) (node (lf 105015911276699) (lf 7896107269240841109532) (lf 105015911276699) (lf 105015911276699)) (node (lf 8855446076609906966672) (lf 8265105215404137693238) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175194287) (lf 111063023444042) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 188423) (lf 16040845503) (lf 7674737322161552801800) (lf 188423)) (node (lf 11476983971) (lf 1080958477897957420) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 117660629778496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122610245001371) (lf 9150503900445091135552) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1695903) (lf 3211559) (lf 7453340371076686266388) (lf 1695903)) (node (lf 33538124849165) (lf 1035937874786959432) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912455614601) (lf 7379517379178834346028) (lf 114912455614601) (lf 114912455614601)) (node (lf 15101206689) (lf 8855473093253559795784) (lf 15101206689) (lf 15101206689))) (node (node (lf 12282159251) (lf 3473755) (lf 8781559990880253329434) (lf 12282159251)) (node (lf 1532083) (lf 1080990363735162982) (lf 1532083) (lf 1532083)) (node (lf 6375989323) (lf 9150611975841031946284) (lf 6375989323) (lf 6375989323)) (node (lf 109412288176133265261412394) (lf 9150639020528540401750) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 85837127663780156267462668) (lf 918820094950866972) (lf 7453367408067613327408) (lf 85837127663780156267462668)) (node (lf 35738356211759) (lf 8043735265026314502172) (lf 35738356211759) (lf 35738356211759)) (node (lf 14430134467) (lf 9150611981338590085174) (lf 14430134467) (lf 14430134467)) (node (lf 132507192107185) (lf 7453115184498247565320) (lf 132507192107185) (lf 132507192107185))))) (node (node (node (node (lf 286731) (lf 111830139851395718072385586) (lf 7674521149379438624776) (lf 286731)) (node (lf 6375596059) (lf 12214951990) (lf 1071967774337515594) (lf 6375596059)) (node (lf 7084410014100092207262) (lf 9150620974244193681436) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 12618104422856248672326) (lf 8855337977568157040698) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 614411) (lf 3211529) (lf 6272613637970259607564) (lf 614411)) (node (lf 56628540203047) (lf 1116992772206690358) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670170696942895236) (lf 119860458373196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832853197) (lf 8486529200181396406336) (lf 14832853197) (lf 14832853197))) (node (node (lf 14026940553) (lf 3408183) (lf 7453250300183650320406) (lf 14026940553)) (node (lf 3288719399) (lf 1008922873824018516) (lf 3288719399) (lf 3288719399)) (node (lf 129207314800843) (lf 8412580083304722071596) (lf 129207314800843) (lf 129207314800843)) (node (lf 6778806341) (lf 8486511192379956658252) (lf 6778806341) (lf 6778806341))) (node (node (lf 1515669) (lf 3244399) (lf 7674737335355692335136) (lf 1515669)) (node (lf 105015642841255) (lf 131951865233436) (lf 105015642841255) (lf 105015642841255)) (node (lf 62128917192783) (lf 7527172402059630149686) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315693645) (lf 9150621013826612281444) (lf 7315693645) (lf 7315693645)))) (node (node (node (lf 1335443) (lf 7986798647) (lf 8781370829800298774536) (lf 1335443)) (node (lf 53330676293661) (lf 15033524320) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115624206496) (lf 131952938975276) (lf 106115624206496) (lf 106115624206496)) (node (lf 14430150857) (lf 8634085135074296856634) (lf 14430150857) (lf 14430150857))) (node (node (lf 112711552868493) (lf 3178773) (lf 936849886958714892) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 1116994971229945914) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 98531217821735768159698950) (lf 125358687682646) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15101321435) (lf 9150503904843137646664) (lf 15101321435) (lf 15101321435))) (node (node (lf 14161240211) (lf 3440961) (lf 6125039693076896153626) (lf 14161240211)) (node (lf 16040583343) (lf 1080981567373705302) (lf 16040583343) (lf 16040583343)) (node (lf 100344827939107644646129676) (lf 7896125292435443646508) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 61029808136231) (lf 8855401042256591503444) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 87421711769747) (lf 3449251) (lf 909828290939273254) (lf 87421711769747)) (node (lf 16711688377) (lf 8264979100320919928860) (lf 16711688377) (lf 16711688377)) (node (lf 132505178579145) (lf 8633995060882726027318) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856929839) (lf 909811795379175450) (lf 62129856929839) (lf 62129856929839)))) (node (node (node (lf 10000343173) (lf 1007707) (lf 909828288926007304) (lf 10000343173)) (node (lf 12953329809) (lf 900814492802809900) (lf 12953329809) (lf 12953329809)) (node (lf 15235375299) (lf 109963645616186) (lf 15235375299) (lf 15235375299)) (node (lf 52232909840411) (lf 8265042170506912530496) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1187979) (lf 3375389) (lf 6272613642368306118676) (lf 1187979)) (node (lf 8633913991695749628042) (lf 918844284475113544) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 40136939708425) (lf 126459138850916) (lf 40136939708425) (lf 40136939708425)) (node (lf 53332555735073) (lf 8855419050058031251528) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 14295474325) (lf 3178833) (lf 882806692369694746) (lf 14295474325)) (node (lf 1080969475564880044) (lf 1035951068926492768) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8707854109071898132676) (lf 9150548925446248644652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 6913040457) (lf 9150666041026793046100) (lf 6913040457) (lf 6913040457))) (node (node (lf 18143888236565) (lf 112159246352395) (lf 936849888971980842) (lf 18143888236565)) (node (lf 104466155454618) (lf 8486403079600620503068) (lf 104466155454618) (lf 104466155454618)) (node (lf 5839167571) (lf 8855401025763917086774) (lf 5839167571) (lf 5839167571)) (node (lf 16040943823) (lf 909831586588475454) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 1237127) (lf 15973728446) (lf 8191264170624869285896) (lf 1237127)) (node (lf 15235113123) (lf 864791193073483830) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289283) (lf 126456722931776) (lf 117111747289283) (lf 117111747289283)) (node (lf 999920078253801626) (lf 8486457142587358347328) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 1140957193) (lf 3162411) (lf 7674737328758622568468) (lf 1140957193)) (node (lf 90673421238059478307602444) (lf 954875280248963148) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13490495625) (lf 8264961094718503436332) (lf 13490495625) (lf 13490495625)) (node (lf 7181475939) (lf 9150666034429723279432) (lf 7181475939) (lf 7181475939))) (node (node (lf 7896026205551422750854) (lf 3375457) (lf 7453232291282698944544) (lf 7896026205551422750854)) (node (lf 12282388627) (lf 1117021359777448042) (lf 12282388627) (lf 12282388627)) (node (lf 7449862223) (lf 8855491092258906521644) (lf 7449862223) (lf 7449862223)) (node (lf 131407411962027) (lf 9150593986731289870426) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 121506572230797) (lf 963856091224653852) (lf 8191264192615101841456) (lf 121506572230797)) (node (lf 11732417495893935505438) (lf 8855392004271011168284) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 8043744303020015894674) (lf 9150666024534118629430) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507124990128) (lf 5682263782215928414216) (lf 132507124990128) (lf 132507124990128))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1859795) (lf 7305604282303086018568) (lf 77978150488493595035746308)) (node (lf 10805829783) (lf 12886040640) (lf 7453367415764194721854) (lf 10805829783)) (node (lf 1441187619047702576) (lf 100067101294636) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14430134423) (lf 8412634134196832010298) (lf 14430134423) (lf 14430134423))) (node (node (lf 1663115) (lf 3326217) (lf 7453205258689818394636) (lf 1663115)) (node (lf 127005875298467) (lf 900822189384204346) (lf 127005875298467) (lf 127005875298467)) (node (lf 43435608825923) (lf 128656551526476) (lf 43435608825923) (lf 43435608825923)) (node (lf 15101304989) (lf 8855473088855513284672) (lf 15101304989) (lf 15101304989))) (node (node (lf 7674638256168252833928) (lf 3391803) (lf 882806692101259286) (lf 7674638256168252833928)) (node (lf 7449468971) (lf 1035944471588290644) (lf 7449468971) (lf 7449468971)) (node (lf 8634058124478226456714) (lf 9150449846254446313516) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 130307497681061) (lf 8486529206778466173004) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1515657) (lf 3457393) (lf 7453232293481722200100) (lf 1515657)) (node (lf 135802505322647) (lf 7379472334386467536924) (lf 135802505322647) (lf 135802505322647)) (node (lf 62128917192777) (lf 8265042165009354391606) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906726117) (lf 8855491124144743727206) (lf 15906726117) (lf 15906726117)))) (node (node (node (lf 1089541) (lf 16712130775) (lf 7231871349203642138632) (lf 1089541)) (node (lf 87046201075363972919820304) (lf 15436177510) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033730115) (lf 109963377180726) (lf 5033730115) (lf 5033730115)) (node (lf 1761481) (lf 8634103149472806371386) (lf 1761481) (lf 1761481))) (node (node (lf 6346382602072256233604) (lf 3326229) (lf 7453376395475658784780) (lf 6346382602072256233604)) (node (lf 90068884532267569981440010) (lf 918839886428602432) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 118211393151171) (lf 136353804124246) (lf 118211393151171) (lf 118211393151171)) (node (lf 123710025162911) (lf 8412670170690432434248) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 46731190509573) (lf 3457347) (lf 7305631313796454940698) (lf 46731190509573)) (node (lf 62126769446957) (lf 1008926172627337306) (lf 62126769446957) (lf 62126769446957)) (node (lf 130306155323595) (lf 8486421102795223040044) (lf 130306155323595) (lf 130306155323595)) (node (lf 135805726941383) (lf 8634058127770183745620) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 120407060603027) (lf 3187075) (lf 7453367402570055188518) (lf 120407060603027)) (node (lf 33539064422427) (lf 7379562406379015110684) (lf 33539064422427) (lf 33539064422427)) (node (lf 132505178579089) (lf 8043735279319965663286) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192090855) (lf 1071944680097038368) (lf 132507192090855) (lf 132507192090855)))) (node (node (node (lf 11074117765) (lf 893021) (lf 7305766411889671651336) (lf 11074117765)) (node (lf 8265006124671624773776) (lf 981879286095626284) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 46734412128323) (lf 125356808634426) (lf 46734412128323) (lf 46734412128323)) (node (lf 104576584825608357357895706) (lf 9150485886046581620800) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 1695889) (lf 3178785) (lf 7453223277486374420500) (lf 1695889)) (node (lf 26941055131661) (lf 981894678989979720) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436416069) (lf 128658296356966) (lf 5436416069) (lf 5436416069)) (node (lf 1585320401323032608) (lf 8634085142770878251080) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 117108525670533) (lf 3424597) (lf 1071957876719599642) (lf 117108525670533)) (node (lf 1080969475564863632) (lf 1117015861950873696) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8707854107422429315212) (lf 8855419034664868462636) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121098341) (lf 9150566962934502342742) (lf 8121098341) (lf 8121098341))) (node (node (lf 33537051025429) (lf 10470088732) (lf 7674737340853250474026) (lf 33537051025429)) (node (lf 4094124077) (lf 7822338307344378200092) (lf 4094124077) (lf 4094124077)) (node (lf 5839151171) (lf 8634058111277509328950) (lf 5839151171) (lf 5839151171)) (node (lf 8855513644349823500462) (lf 5460866824533992112136) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 1188959098322862084) (lf 3195139) (lf 7010429357724455305228) (lf 1188959098322862084)) (node (lf 1315106069256880132) (lf 918834388870463542) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 125907840344261) (lf 112163608428616) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510321755) (lf 8043744292016778559552) (lf 6510321755) (lf 6510321755))) (node (node (lf 2214731785) (lf 3309867) (lf 5903651740395191353366) (lf 2214731785)) (node (lf 130303739125925) (lf 981896878281670732) (lf 130303739125925) (lf 130303739125925)) (node (lf 58829174317131) (lf 8855256905078282829868) (lf 58829174317131) (lf 58829174317131)) (node (lf 7181459523) (lf 8486457149184428113996) (lf 7181459523) (lf 7181459523))) (node (node (lf 1237141) (lf 3514795) (lf 7305703374689027883040) (lf 1237141)) (node (lf 12013838485) (lf 100066027552796) (lf 12013838485) (lf 12013838485)) (node (lf 16040730831) (lf 7379535399074901999670) (lf 16040730831) (lf 16040730831)) (node (lf 1071986469458690218) (lf 9150612001129799385178) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 720662262378037388) (lf 1008892087766876188) (lf 891817192172601406) (lf 720662262378037388)) (node (lf 106115691405471) (lf 8265123215508996046876) (lf 106115691405471) (lf 106115691405471)) (node (lf 12544308438262509879316) (lf 8412580091001303466042) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 974965) (lf 7231790284410349322248) (lf 974965) (lf 974965))))) (node (node (node (node (lf 1335429) (lf 991349) (lf 6493974564656153624584) (lf 1335429)) (node (lf 12819095707) (lf 13691347020) (lf 8191264200311683235902) (lf 12819095707)) (node (lf 1441187618913386528) (lf 112161729380396) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 16577650887) (lf 9150539925943575281722) (lf 16577650887) (lf 16577650887))) (node (node (lf 24740957888517) (lf 3260685) (lf 6494019602851450667020) (lf 24740957888517)) (node (lf 1035927981061849222) (lf 963872583899070522) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 56630151028807) (lf 119860995244116) (lf 56630151028807) (lf 56630151028807)) (node (lf 8265136760400524181660) (lf 9150666030031676768320) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 5570256915) (lf 3522875) (lf 7453340372176197894166) (lf 5570256915)) (node (lf 11879702695) (lf 1080980468130512980) (lf 11879702695) (lf 11879702695)) (node (lf 44535388921925) (lf 8043681230626878980140) (lf 44535388921925) (lf 44535388921925)) (node (lf 129757741858980) (lf 8634112166567665778764) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 50031738724379) (lf 3424627) (lf 909828290805055524) (lf 50031738724379)) (node (lf 9076626847213796245654) (lf 9150359765465805717532) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 101553901350691461298487312) (lf 8855337975369133785142) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175177933) (lf 891787500862357512) (lf 16175177933) (lf 16175177933)))) (node (node (node (lf 4630585349) (lf 2023607) (lf 7305676339897124077576) (lf 4630585349)) (node (lf 123705863954589) (lf 16107266160) (lf 123705863954589) (lf 123705863954589)) (node (lf 13356277955) (lf 119858981978166) (lf 13356277955) (lf 13356277955)) (node (lf 1745097) (lf 9150620990736868098106) (lf 1745097) (lf 1745097))) (node (node (lf 139275) (lf 3277079) (lf 8781559983183671934988) (lf 139275)) (node (lf 129204227498147) (lf 981890281211904064) (lf 129204227498147) (lf 129204227498147)) (node (lf 7896134315035445444742) (lf 128657491050586) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 122610245099679) (lf 8412679177889687191624) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1243039678521843716) (lf 3227975) (lf 828753601236353050) (lf 1243039678521843716)) (node (lf 106114751783085) (lf 1053962168901124186) (lf 106114751783085) (lf 106114751783085)) (node (lf 112713566560397) (lf 7896161321232462676012) (lf 112713566560397) (lf 112713566560397)) (node (lf 1108016365720846534) (lf 8486511196778003169364) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 120409073901723) (lf 3416479) (lf 8191264187117543702566) (lf 120409073901723)) (node (lf 94905178124558541550665754) (lf 8855301932278463594524) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 132506252353681) (lf 8634031089679745056822) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194343) (lf 909820591472197674) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 13221798021) (lf 1933532) (lf 7674728314962298044424) (lf 13221798021)) (node (lf 11208532131) (lf 1053936880133685292) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 136351925076026) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610379350171) (lf 8265060184905422045248) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1302663) (lf 3293473) (lf 855785094202769428) (lf 1302663)) (node (lf 33538124898317) (lf 1026930675263766600) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912455614661) (lf 136355146301546) (lf 114912455614661) (lf 114912455614661)) (node (lf 15101321377) (lf 8634103157169387765832) (lf 15101321377) (lf 15101321377))) (node (node (lf 10256632915856606773254) (lf 3490135) (lf 7453376403172240179226) (lf 10256632915856606773254)) (node (lf 3691405331) (lf 1080989262411497483) (lf 3691405331) (lf 3691405331)) (node (lf 5436465223) (lf 9150593961442522431532) (lf 5436465223) (lf 5436465223)) (node (lf 1925227) (lf 9150611998930776129622) (lf 1925227) (lf 1925227))) (node (node (lf 33537319477269) (lf 837755301926486044) (lf 909828291610361904) (lf 33537319477269)) (node (lf 4094009373) (lf 8412634117704157593628) (lf 4094009373) (lf 4094009373)) (node (lf 14698586323) (lf 8855446061760190873654) (lf 14698586323) (lf 14698586323)) (node (lf 62129856716849) (lf 6124949611188743929864) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1188989885118226438) (lf 3260675) (lf 7305586270103599759372) (lf 1188989885118226438)) (node (lf 11611185285) (lf 963870385144250422) (lf 11611185285) (lf 11611185285)) (node (lf 125907571875973) (lf 123158724870216) (lf 125907571875973) (lf 125907571875973)) (node (lf 6510321749) (lf 8265123235300205346880) (lf 6510321749) (lf 6510321749))) (node (node (lf 5436088337) (lf 3440941) (lf 6493974572352735019030) (lf 5436088337)) (node (lf 130303739076749) (lf 1026932874555457612) (lf 130303739076749) (lf 130303739076749)) (node (lf 99739700883462732043010058) (lf 8264979109117012951084) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15369789603) (lf 8265105227498765598796) (lf 15369789603) (lf 15369789603))) (node (node (lf 12416376969) (lf 3457381) (lf 891813892027105312) (lf 12416376969)) (node (lf 11946721428) (lf 112160655638556) (lf 11946721428) (lf 11946721428)) (node (lf 14966972615) (lf 7527136373262611120182) (lf 14966972615) (lf 14966972615)) (node (lf 1941613) (lf 9150666044325327929434) (lf 1941613) (lf 1941613))) (node (node (lf 990879889489035404) (lf 1053928084040663068) (lf 909834889216999492) (lf 990879889489035404)) (node (lf 12953575607) (lf 8412724189696705167388) (lf 12953575607) (lf 12953575607)) (node (lf 117112149942421) (lf 9150449853951027707962) (lf 117112149942421) (lf 117112149942421)) (node (lf 974947) (lf 8191020976244990836744) (lf 974947) (lf 974947)))))) (node (node (node (node (node (lf 286725) (lf 811091) (lf 7231799291609604079624) (lf 286725)) (node (lf 6375612447) (lf 11543830572) (lf 999907981276201030) (lf 6375612447)) (node (lf 12819325087) (lf 8634103132980131954716) (lf 12819325087) (lf 12819325087)) (node (lf 1761367) (lf 8412616119798322495546) (lf 1761367) (lf 1761367))) (node (node (lf 106507) (lf 3547567) (lf 7010456379322219577356) (lf 106507)) (node (lf 1368103) (lf 1053942377423388726) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 136352864600136) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6241755165) (lf 8634085138372831739968) (lf 6241755165) (lf 6241755165))) (node (node (lf 14026940557) (lf 3244337) (lf 7305658333195195957270) (lf 14026940557)) (node (lf 1062946280693858444) (lf 1117004867103031372) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 129207314784459) (lf 7379562415175108132908) (lf 129207314784459) (lf 129207314784459)) (node (lf 15772442787) (lf 8855419052257054507084) (lf 15772442787) (lf 15772442787))) (node (node (lf 1319061) (lf 3457387) (lf 7305793446681575456800) (lf 1319061)) (node (lf 11437512784544503578662) (lf 125354795368476) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53331750412365) (lf 8633941017687197483062) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194661) (lf 9150639026026098540640) (lf 7584194661) (lf 7584194661)))) (node (node (node (lf 1204363) (lf 8121147479) (lf 7453205256490795139080) (lf 1204363)) (node (lf 8191210140627843104918) (lf 14630838362) (lf 8781560015069509140550) (lf 8191210140627843104918)) (node (lf 869299194036617376) (lf 125355869110316) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 122609976533143) (lf 8634058113476532584506) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 81000834017453136398098442) (lf 3260687) (lf 882806691430170636) (lf 81000834017453136398098442)) (node (lf 58827831877675) (lf 1035930178205564986) (lf 58827831877675) (lf 58827831877675)) (node (lf 56630687948871) (lf 131955623329876) (lf 56630687948871) (lf 56630687948871)) (node (lf 52232909938767) (lf 8486421118188385828936) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 12013723795) (lf 3350935) (lf 7674737329858134196246) (lf 12013723795)) (node (lf 16040452267) (lf 1026938371845161046) (lf 16040452267) (lf 16040452267)) (node (lf 44535388872717) (lf 8855337969871575646252) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927751) (lf 9150666036628746534988) (lf 7449927751) (lf 7449927751))) (node (node (lf 85232590831888008332066826) (lf 3375481) (lf 7453250308979743342630) (lf 85232590831888008332066826)) (node (lf 16711622839) (lf 7084387479601361141788) (lf 16711622839) (lf 16711622839)) (node (lf 132505178595529) (lf 8265060179407863906358) (lf 132505178595529) (lf 132505178595529)) (node (lf 8855504637150434525356) (lf 909804098797781004) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 4630683653) (lf 206716307161204) (lf 8191147077034557440008) (lf 4630683653)) (node (lf 106113677893777) (lf 837764098019508268) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161600707) (lf 131953610063926) (lf 14161600707) (lf 14161600707)) (node (lf 2040009) (lf 7822320312737077985344) (lf 2040009) (lf 2040009))) (node (node (lf 647199) (lf 3244315) (lf 828747003763834900) (lf 647199)) (node (lf 8633859947400709554314) (lf 1080969473014235200) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 128657893703776) (lf 1646665) (lf 1646665)) (node (lf 8265145767599913156766) (lf 8412697192288196706376) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 14295408787) (lf 3260747) (lf 828759098794573850) (lf 14295408787)) (node (lf 132503030833297) (lf 1026943869403299936) (lf 132503030833297) (lf 132503030833297)) (node (lf 130306155323533) (lf 9150539918246993887276) (lf 130306155323533) (lf 130306155323533)) (node (lf 9076870067985174806694) (lf 9150611997831264501844) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 8043618171440365453450) (lf 3383707) (lf 7453277332776530870314) (lf 8043618171440365453450)) (node (lf 105015911211163) (lf 8043681221830785957916) (lf 105015911211163) (lf 105015911211163)) (node (lf 8855446076609906933904) (lf 8412679167994082541622) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16040943847) (lf 114361558278224) (lf 16040943847) (lf 16040943847)))) (node (node (node (lf 319495) (lf 16510730462) (lf 8191246156226359771144) (lf 319495)) (node (lf 12013854883) (lf 1116987274648551468) (lf 12013854883) (lf 12013854883)) (node (lf 112713432342723) (lf 119859653066816) (lf 112713432342723) (lf 112713432342723)) (node (lf 120410684874907) (lf 7896161332227578953792) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1695919) (lf 3227943) (lf 7305793440084505690132) (lf 1695919)) (node (lf 90673421238059478307651620) (lf 1053952273296474184) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13490512009) (lf 7527091331768779194412) (lf 13490512009) (lf 13490512009)) (node (lf 1013431976714698912) (lf 9150620998433449492552) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 14429642899) (lf 3490139) (lf 7453223284083444187168) (lf 14429642899)) (node (lf 1466531) (lf 1117019160485757030) (lf 1466531) (lf 1466531)) (node (lf 7449731147) (lf 8634112148975479734316) (lf 7449731147) (lf 7449731147)) (node (lf 109412288167125515646877738) (lf 9150666042126304673878) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 88521223397525) (lf 918820095219302428) (lf 7453376415266868084784) (lf 88521223397525)) (node (lf 35738356211743) (lf 8265096193911231774748) (lf 35738356211743) (lf 35738356211743)) (node (lf 14430134419) (lf 8634112154473037873206) (lf 14430134419) (lf 14430134419)) (node (lf 132507191877809) (lf 7674476113383164837896) (lf 132507191877809) (lf 132507191877809))))) (node (node (node (node (lf 548875) (lf 2023651) (lf 5903651732698609958920) (lf 548875)) (node (lf 4228112407) (lf 12483354682) (lf 999913478834339920) (lf 4228112407)) (node (lf 1581121) (lf 8855491083462813499420) (lf 1581121) (lf 1581121)) (node (lf 12618104422856248672278) (lf 9150485882748046737466) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 1155211) (lf 3227913) (lf 828750301761896460) (lf 1155211)) (node (lf 10846928735012479320070) (lf 1116992772475125814) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670172895966150788) (lf 123158993305676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14832853149) (lf 8634103152771341254720) (lf 14832853149) (lf 14832853149))) (node (node (lf 11879587985) (lf 3424567) (lf 7453277321781414592534) (lf 11879587985)) (node (lf 4228259887) (lf 1008922874092453972) (lf 4228259887) (lf 4228259887)) (node (lf 129207314768067) (lf 8486367059599694495788) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315693637) (lf 8634085144969901506636) (lf 7315693637) (lf 7315693637))) (node (node (lf 12416458889) (lf 3285391) (lf 7674755349754201849888) (lf 12416458889)) (node (lf 105015642841239) (lf 136349911810076) (lf 105015642841239) (lf 105015642841239)) (node (lf 53331750395977) (lf 7822320307239519846454) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315693613) (lf 8855491123045232099428) (lf 7315693613) (lf 7315693613)))) (node (node (node (lf 1597587) (lf 7986667575) (lf 7453223270889304653832) (lf 1597587)) (node (lf 53330676293649) (lf 15301927012) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115221553312) (lf 136350985551916) (lf 106115221553312) (lf 106115221553312)) (node (lf 1761493) (lf 8855446063959214129210) (lf 1761493) (lf 1761493))) (node (node (lf 95118293049477) (lf 3195157) (lf 7453340366678639755276) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 1116994971498381370) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127007083520195) (lf 126458199326806) (lf 127007083520195) (lf 127007083520195)) (node (lf 123710025195679) (lf 7896161336625625464904) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 7748434236364146507923) (lf 3506497) (lf 6272613645666841002010) (lf 7748434236364146507923)) (node (lf 1450033) (lf 1080981567642140758) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114897932) (lf 8043699245025388494892) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407143526599) (lf 9150548947436481200212) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 102815008792731) (lf 3473785) (lf 936849888703545382) (lf 102815008792731)) (node (lf 2039993) (lf 8412553052910864777244) (lf 2039993) (lf 2039993)) (node (lf 114912724066449) (lf 8855355989767643299894) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856897103) (lf 792721503199559712) (lf 62129856897103) (lf 62129856897103)))) (node (node (node (lf 11074084997) (lf 1007675) (lf 936849886690279432) (lf 11074084997)) (node (lf 15100813457) (lf 954857688331354156) (lf 15100813457) (lf 15100813457)) (node (lf 8338874188302428700867) (lf 116560715481146) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 50033349713947) (lf 8412616123096857378880) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 1187975) (lf 3391773) (lf 828750302298767380) (lf 1187975)) (node (lf 1417261) (lf 954873081225707592) (lf 1417261) (lf 1417261)) (node (lf 5436416071) (lf 128658162139236) (lf 5436416071) (lf 5436416071)) (node (lf 1585320401457348688) (lf 9150566955237920948296) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1220741) (lf 3342673) (lf 891813891624452122) (lf 1220741)) (node (lf 1080961229026328720) (lf 1053965467436007520) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8117504253868195217548) (lf 8265123224305089069100) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121098343) (lf 8265123247394833252438) (lf 8121098343) (lf 8121098343))) (node (node (lf 18143888236557) (lf 117656804573195) (lf 7453340383171314171946) (lf 18143888236557)) (node (lf 104466155389082) (lf 8633977032190565351452) (lf 104466155389082) (lf 104466155389082)) (node (lf 6107603027) (lf 9150548930943806783542) (lf 6107603027) (lf 6107603027)) (node (lf 16040943791) (lf 909835984232333382) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1368199) (lf 135255903944894) (lf 8781559980984648679432) (lf 1368199)) (node (lf 1351717) (lf 900819990092513334) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 128655746220096) (lf 125907840311491) (lf 125907840311491)) (node (lf 990912328639266970) (lf 8634031095177303195712) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 2214731789) (lf 3195179) (lf 8191246162823429537812) (lf 2214731789)) (node (lf 97318390292645) (lf 954875280517398604) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399305) (lf 8412535047308448284716) (lf 14027399305) (lf 14027399305)) (node (lf 7181492323) (lf 8043735291414593568844) (lf 7181492323) (lf 7181492323))) (node (node (lf 10805764245) (lf 3408225) (lf 828755800662294560) (lf 10805764245)) (node (lf 12550824099) (lf 1117024658043895920) (lf 12550824099) (lf 12550824099)) (node (lf 14027448523) (lf 9150638997438796218412) (lf 14027448523) (lf 14027448523)) (node (lf 131407411765419) (lf 8486529214475047567450) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 88521223348365) (lf 963856091493089308) (lf 8781560002974881234992) (lf 88521223348365)) (node (lf 11732417495893667069982) (lf 9150539909450900865052) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1744981) (lf 7379562422871689527354) (lf 1744981) (lf 1744981)) (node (lf 1085498367919390896) (lf 5903624711100845686792) (lf 1085498367919390896) (lf 1085498367919390896))))) (node (node (node (node (lf 1106053) (lf 1859763) (lf 7453178234893030866952) (lf 1106053)) (node (lf 12819112095) (lf 13422878792) (lf 7453376422963449479230) (lf 12819112095)) (node (lf 1441187619047702560) (lf 102266124582956) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 14967038151) (lf 8855355991966666555450) (lf 14967038151) (lf 14967038151))) (node (node (lf 1155085) (lf 3178765) (lf 7453223273088327909388) (lf 1155085)) (node (lf 127005875364007) (lf 918836587625283642) (lf 127005875364007) (lf 127005875364007)) (node (lf 47833655337027) (lf 131955086458956) (lf 47833655337027) (lf 47833655337027)) (node (lf 14832804045) (lf 9150620994035402981440) (lf 14832804045) (lf 14832804045))) (node (node (lf 1543675923) (lf 3440955) (lf 891813891356016662) (lf 1543675923)) (node (lf 4228243495) (lf 1035944471856726100) (lf 4228243495) (lf 4228243495)) (node (lf 8634058123378647646346) (lf 7527172396562072010796) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 125909316706469) (lf 8634103159368411021388) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 828750302433935496) (lf 3482023) (lf 828755800930730020) (lf 828750302433935496)) (node (lf 7010591510958326464662) (lf 8412490002516081475612) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53331750363153) (lf 8412616117599299239990) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906726093) (lf 9150639029324633423974) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 872488965) (lf 16712130743) (lf 7305658325498614562824) (lf 872488965)) (node (lf 10625756967207516225552) (lf 15704580202) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 6644342851) (lf 112162400469046) (lf 6644342851) (lf 6644342851)) (node (lf 2040023) (lf 8855464078357723643962) (lf 2040023) (lf 2040023))) (node (node (lf 7526974222789667537028) (lf 3162391) (lf 7674737324360576057356) (lf 7526974222789667537028)) (node (lf 102816082665643) (lf 954868683179196480) (lf 102816082665643) (lf 102816082665643)) (node (lf 127007486173379) (lf 123159932829786) (lf 127007486173379) (lf 127007486173379)) (node (lf 15101321423) (lf 8486457146985404858440) (lf 15101321423) (lf 15101321423))) (node (node (lf 1243008891726479364) (lf 3178821) (lf 7453205266386399789082) (lf 1243008891726479364)) (node (lf 11215908654132681342992) (lf 1026940570868416602) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912724082829) (lf 8633995055385167888428) (lf 114912724082829) (lf 114912724082829)) (node (lf 135805726941351) (lf 8855419056655101018196) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 120409073885339) (lf 3219847) (lf 7453376409769309945894) (lf 120409073885339)) (node (lf 34638576050203) (lf 7527136358968959959068) (lf 34638576050203) (lf 34638576050203)) (node (lf 132506252353737) (lf 8265096208204882935862) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194347) (lf 909818392046288934) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 13221601413) (lf 761917) (lf 7453340364479616499720) (lf 13221601413)) (node (lf 2617548835) (lf 1008900883859898412) (lf 2617548835) (lf 2617548835)) (node (lf 55531042021443) (lf 126456320278586) (lf 55531042021443) (lf 55531042021443)) (node (lf 104576584816600607743361050) (lf 7822338327135587500096) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 1302667) (lf 3211553) (lf 7453232284685629177876) (lf 1302667)) (node (lf 59926672416811) (lf 981894679258415176) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535120437257) (lf 131956831289446) (lf 44535120437257) (lf 44535120437257)) (node (lf 15101321437) (lf 8855446071655795523656) (lf 15101321437) (lf 15101321437))) (node (node (lf 14295474325) (lf 3473749) (lf 7453340374375221149722) (lf 14295474325)) (node (lf 1466419) (lf 1035953267681312868) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 9150566939844758159404) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584129097) (lf 8486529212276024311894) (lf 7584129097) (lf 7584129097))) (node (node (lf 51129237069845) (lf 10470121500) (lf 7674755355251759988778) (lf 51129237069845)) (node (lf 4094124061) (lf 7896125283639350624284) (lf 4094124061) (lf 4094124061)) (node (lf 5839151123) (lf 8855419040162426601526) (lf 5839151123) (lf 5839151123)) (node (lf 1974385) (lf 5534653800828964536328) (lf 1974385) (lf 1974385)))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 7453151215494289850380) (lf 9740205138888510980100)) (node (lf 11611185315) (lf 954863185621057590) (lf 11611185315) (lf 11611185315)) (node (lf 112713432342661) (lf 116561655005256) (lf 112713432342661) (lf 112713432342661)) (node (lf 6241869909) (lf 8634040102376557953088) (lf 6241869909) (lf 6241869909))) (node (node (lf 3288473609) (lf 3326251) (lf 6272586621870053474326) (lf 3288473609)) (node (lf 97318390243469) (lf 1008918475777507404) (lf 97318390243469) (lf 97318390243469)) (node (lf 50032947060803) (lf 9150404810258172526636) (lf 50032947060803) (lf 50032947060803)) (node (lf 15504023779) (lf 8634031101774372962380) (lf 15504023779) (lf 15504023779))) (node (node (lf 10805764233) (lf 3375461) (lf 7453277327278972731424) (lf 10805764233)) (node (lf 12416491669) (lf 102265050841116) (lf 12416491669) (lf 12416491669)) (node (lf 13893198023) (lf 8412553067204515938358) (lf 13893198023) (lf 13893198023)) (node (lf 1071986469458493610) (lf 9150621008329054142554) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 990879889489084564) (lf 1026906486007955484) (lf 909831590682116158) (lf 990879889489084564)) (node (lf 12953575611) (lf 8412697168098940895260) (lf 12953575611) (lf 12953575611)) (node (lf 12544308434414017740820) (lf 8486367067296275890234) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 958563) (lf 7305577260705321746440) (lf 958563) (lf 958563))))) (node (node (node (node (lf 1597573) (lf 958565) (lf 828750301493461000) (lf 1597573)) (node (lf 14966579355) (lf 14228185172) (lf 8781560010671462629438) (lf 14966579355)) (node (lf 106115691389105) (lf 116559775957036) (lf 106115691389105) (lf 106115691389105)) (node (lf 14430036119) (lf 8855401027962940342330) (lf 14430036119) (lf 14430036119))) (node (node (lf 42334217805837) (lf 3293453) (lf 828755799320117260) (lf 42334217805837)) (node (lf 8486322024707295297670) (lf 981886982408585274) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687899719) (lf 123159530176596) (lf 56630687899719) (lf 56630687899719)) (node (lf 1826911) (lf 7822338331533634011208) (lf 1826911) (lf 1826911))) (node (node (lf 10403094675) (lf 3162431) (lf 7305793441184017317910) (lf 10403094675)) (node (lf 12819243183) (lf 1117009264881107028) (lf 12819243183) (lf 12819243183)) (node (lf 44535388921869) (lf 8265042159511796252716) (lf 44535388921869) (lf 44535388921869)) (node (lf 125909249589412) (lf 8855473095452583051340) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 32437673615379) (lf 3473779) (lf 7453340379872779288612) (lf 32437673615379)) (node (lf 9076653869361651826838) (lf 7379517370382741323804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 114912858317001) (lf 9150485880549023481910) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175177901) (lf 891787501265010696) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 1409392645) (lf 16577781975) (lf 7453250292487068925960) (lf 1409392645)) (node (lf 12953329823) (lf 16644104312) (lf 12953329823) (lf 12953329823)) (node (lf 13624713411) (lf 123157516910646) (lf 13624713411) (lf 13624713411)) (node (lf 2040021) (lf 8855491099955487916090) (lf 2040021) (lf 2040021))) (node (node (lf 253969) (lf 3293463) (lf 5682272796012252938260) (lf 253969)) (node (lf 129205167038635) (lf 1008911878976176192) (lf 129205167038635) (lf 129205167038635)) (node (lf 8486430125394151096454) (lf 131956025983066) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 14967070927) (lf 8486466154184659615816) (lf 14967070927) (lf 14967070927))) (node (node (lf 10537312403) (lf 3293511) (lf 7453232287984164061210) (lf 10537312403)) (node (lf 132503030849709) (lf 1080983766396960858) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510062301381) (lf 8043735273822407524396) (lf 121510062301381) (lf 121510062301381)) (node (lf 1108016365720846502) (lf 8634085149367948017748) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 120409073868947) (lf 3441021) (lf 8781559997477323096102) (lf 120409073868947)) (node (lf 94905178124558541550600218) (lf 9150449837458353291292) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8855446076609906966728) (lf 8855392018564662329398) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192058063) (lf 855780694075883568) (lf 132507192058063) (lf 132507192058063)))) (node (node (node (lf 7231862348606289805445) (lf 16577847519) (lf 8191237149027105013768) (lf 7231862348606289805445)) (node (lf 11476967587) (lf 1080958476085460999) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 109964048269376) (lf 55531042086981) (lf 55531042086981)) (node (lf 121510733373595) (lf 8486421113790339317824) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 1433735) (lf 3195173) (lf 891813891221798932) (lf 1433735)) (node (lf 59926403964941) (lf 1026930672914726923) (lf 59926403964941) (lf 59926403964941)) (node (lf 13490512069) (lf 136355548954736) (lf 13490512069) (lf 13490512069)) (node (lf 123710025113761) (lf 8855464086054305038408) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 10256777031044682629126) (lf 3359067) (lf 7674737332057157451802) (lf 10256777031044682629126)) (node (lf 3959840803) (lf 1080989264223535204) (lf 3959840803) (lf 3959840803)) (node (lf 6376005711) (lf 8486529189186280128556) (lf 6376005711) (lf 6376005711)) (node (lf 61030076604459) (lf 8855473100950141190230) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 51129505521685) (lf 864776899690758172) (lf 936849889374634032) (lf 51129505521685)) (node (lf 1564735) (lf 8486421093999130017820) (lf 1564735) (lf 1564735)) (node (lf 14295916739) (lf 8486529194683838267446) (lf 14295916739) (lf 14295916739)) (node (lf 7583965233) (lf 6493884492663606050824) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 13490004101) (lf 3318163) (lf 7453160222693544607756) (lf 13490004101)) (node (lf 15369347237) (lf 981884783385329718) (lf 15369347237) (lf 15369347237)) (node (lf 125908377247941) (lf 125357748158536) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510321741) (lf 8486484164185122619456) (lf 6510321741) (lf 6510321741))) (node (node (lf 5436219409) (lf 3457325) (lf 828750302432985110) (lf 5436219409)) (node (lf 792728653582860428) (lf 1053954472319729740) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 99740291179273090748661770) (lf 8412553061706957799468) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772475619) (lf 8855401037858544992332) (lf 15772475619) (lf 15772475619))) (node (node (lf 1237129) (lf 3506533) (lf 909828290536620064) (lf 1237129)) (node (lf 12349374612) (lf 116558702215196) (lf 12349374612) (lf 12349374612)) (node (lf 16040714439) (lf 7822284278442500816950) (lf 16040714439) (lf 16040714439)) (node (lf 7584194667) (lf 8855464099248444571744) (lf 7584194667) (lf 7584194667))) (node (node (lf 1302559) (lf 1080949681536499740) (lf 936856486981271620) (lf 1302559)) (node (lf 12953575599) (lf 8486511165991677591580) (lf 12953575599) (lf 12953575599)) (node (lf 14832804037) (lf 7527172404258653405242) (lf 14832804037) (lf 14832804037)) (node (lf 974931) (lf 8781316786604770230280) (lf 974931) (lf 974931)))))) (node (node (node (node (node (lf 548869) (lf 811059) (lf 7305586267904576503816) (lf 548869)) (node (lf 2080595991) (lf 11543863340) (lf 936859785516154954) (lf 2080595991)) (node (lf 12819292335) (lf 8855464061865049227292) (lf 12819292335) (lf 12819292335)) (node (lf 47834326425623) (lf 8486403096093294919738) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 221195) (lf 3383707) (lf 7305604284502109274124) (lf 221195)) (node (lf 30239724199971) (lf 1053942377691824182) (lf 30239724199971) (lf 30239724199971)) (node (lf 7822338331541218279556) (lf 116561923440716) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101305051) (lf 8855446067257749012544) (lf 15101305051) (lf 15101305051))) (node (node (lf 10805715081) (lf 3309873) (lf 7453232285785140805654) (lf 10805715081)) (node (lf 1433647) (lf 963886877550231636) (lf 1433647) (lf 1433647)) (node (lf 120410416439491) (lf 7822284272944942678060) (lf 120410416439491) (lf 120410416439491)) (node (lf 8634112179769926238370) (lf 9150566957436944203852) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 12416360585) (lf 3506539) (lf 7453367399271520305184) (lf 12416360585)) (node (lf 11437512784544503578646) (lf 126454307012636) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53331750412361) (lf 8855301946572114755638) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584194637) (lf 9150666047623862812768) (lf 7584194637) (lf 7584194637)))) (node (node (node (lf 1335435) (lf 8121147447) (lf 7674566185375712411656) (lf 1335435)) (node (lf 1318945) (lf 14630871130) (lf 1318945) (lf 1318945)) (node (lf 106115624272048) (lf 126455380754476) (lf 106115624272048) (lf 106115624272048)) (node (lf 9076798001593970114710) (lf 9150566947541339553850) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 95118293082253) (lf 3293455) (lf 891813890684928012) (lf 95118293082253)) (node (lf 58827831894059) (lf 1053944576715079738) (lf 58827831894059) (lf 58827831894059)) (node (lf 98530627489893313900199942) (lf 136353669906516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 12913153249393756454942) (lf 8633995070778330677320) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 14161207443) (lf 3375425) (lf 8191246163922941165590) (lf 14161207443)) (node (lf 12819226791) (lf 1026938372113596502) (lf 12819226791) (lf 12819226791)) (node (lf 100344827939109294114947140) (lf 9150485875051465343020) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927719) (lf 8265105231896812109908) (lf 7449927719) (lf 7449927719))) (node (node (lf 85232590957989897477251082) (lf 3408249) (lf 7453277330577507614758) (lf 85232590957989897477251082)) (node (lf 12953526455) (lf 7379535384781250838556) (lf 12953526455) (lf 12953526455)) (node (lf 132506252353743) (lf 8412634131997808754742) (lf 132506252353743) (lf 132506252353743)) (node (lf 1957999) (lf 765696606900404250) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4630814725) (lf 16712122552) (lf 882806691161735176) (lf 4630814725)) (node (lf 123705863938193) (lf 864785695783780396) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235342531) (lf 136351656640566) (lf 15235342531) (lf 15235342531)) (node (lf 1117015867253227720) (lf 7896107289032050409536) (lf 1117015867253227720) (lf 1117015867253227720))) (node (node (lf 647215) (lf 3277083) (lf 7010456383720266088468) (lf 647215)) (node (lf 8633913991695816810634) (lf 1116998269764829248) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535120453701) (lf 131956428636256) (lf 44535120453701) (lf 44535120453701)) (node (lf 1843297) (lf 8486484168583169130568) (lf 1843297) (lf 1843297))) (node (node (lf 10537312389) (lf 3457357) (lf 7453277323980437848090) (lf 10537312389)) (node (lf 132504104607889) (lf 1026943869671735392) (lf 132504104607889) (lf 132504104607889)) (node (lf 121509793800333) (lf 8043744281021662281772) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584145509) (lf 9150621005030519259220) (lf 7584145509) (lf 7584145509))) (node (node (lf 8043618172539877081226) (lf 100064886702087) (lf 855785095679164458) (lf 8043618172539877081226)) (node (lf 102816351084699) (lf 8265042150715703230492) (lf 102816351084699) (lf 102816351084699)) (node (lf 8855446076609772716176) (lf 8486466144289054965814) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 131407411994831) (lf 114361558327376) (lf 131407411994831) (lf 131407411994831)))) (node (node (node (lf 581639) (lf 16510730430) (lf 8781541966586139164680) (lf 581639)) (node (lf 15235080355) (lf 1116987274916986924) (lf 15235080355) (lf 15235080355)) (node (lf 117111478853827) (lf 123158187999296) (lf 117111478853827) (lf 117111478853827)) (node (lf 999920078253867210) (lf 8043735284817523802176) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 7600842271574581133446) (lf 3260711) (lf 7453367392674450538516) (lf 7600842271574581133446)) (node (lf 90673421238059478307651596) (lf 1080973870792310856) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399365) (lf 7822239236948668891180) (lf 14027399365) (lf 14027399365)) (node (lf 1859683) (lf 8855491107652069310536) (lf 1859683) (lf 1859683))) (node (node (lf 12282224791) (lf 3162463) (lf 828753601639006240) (lf 12282224791)) (node (lf 1466515) (lf 1117019160754192486) (lf 1466515) (lf 1466515)) (node (lf 6375989319) (lf 8855473077860397006892) (lf 6375989319) (lf 6375989319)) (node (lf 131407546245291) (lf 8634085152666482901082) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 88521223397517) (lf 954848891969896476) (lf 7674737344151785357360) (lf 88521223397517)) (node (lf 34638576148511) (lf 8412670146501176623132) (lf 34638576148511) (lf 34638576148511)) (node (lf 14698569923) (lf 9150620988537844842550) (lf 14698569923) (lf 14698569923)) (node (lf 132507057660081) (lf 8190984947447971807240) (lf 132507057660081) (lf 132507057660081))))) (node (node (node (node (lf 286739) (lf 2023635) (lf 6493947543058389352456) (lf 286739)) (node (lf 6375596055) (lf 12483387450) (lf 1071971072872398928) (lf 6375596055)) (node (lf 35738356162593) (lf 9150638988642703196188) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967038163) (lf 8043699252721969889338) (lf 14967038163) (lf 14967038163))) (node (node (lf 1269899) (lf 3260681) (lf 7010483400919983849484) (lf 1269899)) (node (lf 10847144907794593103878) (lf 864793392365174842) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172896167501956) (lf 125358016593996) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15101305045) (lf 8855464081656258527296) (lf 15101305045) (lf 15101305045))) (node (node (lf 14027071633) (lf 3522871) (lf 7674638250666331865110) (lf 14027071633)) (node (lf 3154468903) (lf 1026937272333533268) (lf 3154468903) (lf 3154468903)) (node (lf 8043708269824413548682) (lf 8633941012189639344172) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 6778560549) (lf 8855446073854818779212) (lf 6778560549) (lf 6778560549))) (node (node (lf 1319049) (lf 3309935) (lf 8191264183819008819232) (lf 1319049)) (node (lf 105015642742935) (lf 6862963500321660567580) (lf 105015642742935) (lf 105015642742935)) (node (lf 62127843418185) (lf 7896107283534492270646) (lf 62127843418185) (lf 62127843418185)) (node (lf 7315497005) (lf 9150639028225121796196) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 1597603) (lf 2040055) (lf 6494001586253917896712) (lf 1597603)) (node (lf 10625612834976808796176) (lf 15301959780) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1597507) (lf 102266795671606) (lf 1597507) (lf 1597507)) (node (lf 15101255881) (lf 9150593969139103825978) (lf 15101255881) (lf 15101255881))) (node (node (lf 112710479093893) (lf 3227925) (lf 7305793435686459179020) (lf 112710479093893)) (node (lf 90068884532267570048622602) (lf 900825487650652224) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 127007486189767) (lf 128657222615126) (lf 127007486189767) (lf 127007486189767)) (node (lf 123710025162959) (lf 8043735289215570313288) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1220629) (lf 3522881) (lf 828750302701420570) (lf 1220629)) (node (lf 35737416622125) (lf 1117010364392734806) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082885) (lf 8265060173910305767468) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407143526567) (lf 8265123246295321624660) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 120407194837147) (lf 3506553) (lf 7453340380972290916390) (lf 120407194837147)) (node (lf 1531963) (lf 8855274910680699322396) (lf 1531963) (lf 1531963)) (node (lf 132506252353741) (lf 9150503894947532996662) (lf 132506252353741) (lf 132506252353741)) (node (lf 13503521126143666798638) (lf 909815093511405600) (lf 13503521126143666798638) (lf 13503521126143666798638)))) (node (node (node (lf 13221568645) (lf 1007725) (lf 999900281473581064) (lf 13221568645)) (node (lf 15101075617) (lf 963864887317676076) (lf 15101075617) (lf 15101075617)) (node (lf 1613893) (lf 117660227125306) (lf 1613893) (lf 1613893)) (node (lf 104576584825608357357961290) (lf 8486403099391829803072) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 1302673) (lf 3440925) (lf 7010483405318030360596) (lf 1302673)) (node (lf 26941055131685) (lf 954873081494143048) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453641) (lf 131956697071716) (lf 44535120453641) (lf 44535120453641)) (node (lf 1585320401457348640) (lf 8412724213885960978504) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 1745045) (lf 3375445) (lf 909828290133966874) (lf 1745045)) (node (lf 8855301943827497320592) (lf 1080987064931844192) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8707800064226900869260) (lf 8486484153190006341676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584145481) (lf 8412697199984778100822) (lf 7584145481) (lf 7584145481))) (node (node (lf 33537319477275) (lf 123154362793995) (lf 7453367404769078444074) (lf 33537319477275)) (node (lf 102816283967642) (lf 8855337961075482624028) (lf 102816283967642) (lf 102816283967642)) (node (lf 5704933443) (lf 8265123229802647207990) (lf 5704933443) (lf 5704933443)) (node (lf 16040911055) (lf 936859781019861066) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1630343) (lf 3162371) (lf 6272559594774731063308) (lf 1630343)) (node (lf 1315075282931302404) (lf 900819990360948790) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 125908377182403) (lf 131954281152576) (lf 125908377182403) (lf 125908377182403)) (node (lf 999919527894007962) (lf 8855392024062220468288) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 3288473613) (lf 3244331) (lf 7674755343157132083220) (lf 3288473613)) (node (lf 97318390292621) (lf 963882479503720524) (lf 97318390292621) (lf 97318390292621)) (node (lf 936859236700815496) (lf 8486322023603420708908) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 6913024067) (lf 8265096220299510841420) (lf 6913024067) (lf 6913024067))) (node (node (lf 10134659209) (lf 3440993) (lf 7305676353091263610912) (lf 10134659209)) (node (lf 12550824083) (lf 1117024658312331376) (lf 12550824083) (lf 12550824083)) (node (lf 14027448519) (lf 9150666019036560490540) (lf 14027448519) (lf 14027448519)) (node (lf 129207851638955) (lf 8634103167064992415834) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 121506840682637) (lf 981870490002604060) (lf 8191291214212866113584) (lf 121506840682637)) (node (lf 11732412989545260630046) (lf 8855401011470265925660) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 46734814781461) (lf 7822284280641524072506) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507124760752) (lf 6124985639985762959368) (lf 132507124760752) (lf 132507124760752))))) (node (node (node (node (lf 1138821) (lf 1728691) (lf 6125039683181291503624) (lf 1138821)) (node (lf 14966595743) (lf 13422911560) (lf 7674737351848366751806) (lf 14966595743)) (node (lf 11806208975238779502624) (lf 105564659515436) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16577716439) (lf 9150503897146556252218) (lf 16577716439) (lf 16577716439))) (node (node (lf 24740957921293) (lf 3195149) (lf 7305658327697637818380) (lf 24740957921293)) (node (lf 819750800901554310) (lf 954865384644313146) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 56629748359235) (lf 136353133035596) (lf 56629748359235) (lf 56629748359235)) (node (lf 14832803997) (lf 8855491103254022799424) (lf 14832803997) (lf 14832803997))) (node (node (lf 1812111379) (lf 3473723) (lf 909828289865531414) (lf 1812111379)) (node (lf 7449468967) (lf 1053958870366240852) (lf 7449468967) (lf 7449468967)) (node (lf 8634058124478159274122) (lf 7822320301741961707564) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130307497435301) (lf 8855464088253328293964) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1269787) (lf 3359091) (lf 7453250307880231714852) (lf 1269787)) (node (lf 9076653869361651925158) (lf 8633850931400998748188) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 101553310987325458780586000) (lf 8486403093894271664182) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906726061) (lf 9150666050922397696102) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 1409359877) (lf 2023655) (lf 7453232278088559411208) (lf 1409359877)) (node (lf 10805829789) (lf 15704612970) (lf 10805829789) (lf 10805829789)) (node (lf 5033746499) (lf 116560447045686) (lf 5033746499) (lf 5033746499)) (node (lf 15101239497) (lf 9150611983537613340730) (lf 15101239497) (lf 15101239497))) (node (node (lf 7527046280383705464964) (lf 3211543) (lf 7674755338759085572108) (lf 7527046280383705464964)) (node (lf 129204361732267) (lf 954868683447631936) (lf 129204361732267) (lf 129204361732267)) (node (lf 127008023044291) (lf 125358956118106) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101321375) (lf 8634031099575349706824) (lf 15101321375) (lf 15101321375))) (node (node (lf 10182981046450943836164) (lf 3162439) (lf 828752501724708890) (lf 10182981046450943836164)) (node (lf 11216124826914795126800) (lf 1026940571136852058) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121509793849541) (lf 8855355984270085161004) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407143297191) (lf 9150566961834990714964) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 102815008776339) (lf 3375485) (lf 7674737338654227218470) (lf 102815008776339)) (node (lf 32439015923739) (lf 8043645193033766928412) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709085524113) (lf 8412670160794827784246) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192090831) (lf 909818392448942118) (lf 132507192090831) (lf 132507192090831)))) (node (node (node (lf 11074183301) (lf 14020074998952721350716) (lf 7305793433487435923464) (lf 11074183301)) (node (lf 2885984291) (lf 1026915282369413164) (lf 2885984291) (lf 2885984291)) (node (lf 46734412161093) (lf 128655343566906) (lf 46734412161093) (lf 46734412161093)) (node (lf 104576584825607806998102042) (lf 7896125303430559924288) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 1433739) (lf 3244321) (lf 7453250299084138692628) (lf 1433739)) (node (lf 33538124898341) (lf 1008916277022687304) (lf 33538124898341) (lf 33538124898341)) (node (lf 4899512329) (lf 136354877866086) (lf 4899512329) (lf 4899512329)) (node (lf 123710025212113) (lf 9150593976835685220424) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 14295408773) (lf 3490133) (lf 7305793443383040573466) (lf 14295408773)) (node (lf 3959873587) (lf 1053967666459263076) (lf 3959873587) (lf 3959873587)) (node (lf 1695823) (lf 8634085127377715462188) (lf 1695823) (lf 1695823)) (node (lf 8121000009) (lf 8634103164865969160278) (lf 8121000009) (lf 8121000009))) (node (node (lf 33537051025421) (lf 774704907143184412) (lf 8191264189316566958122) (lf 33537051025421)) (node (lf 4362575917) (lf 8043699236229295472668) (lf 4362575917) (lf 4362575917)) (node (lf 6107586627) (lf 9150566945342316298294) (lf 6107586627) (lf 6107586627)) (node (lf 62129856946225) (lf 5682227753418909384712) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 9740205138888510980100) (lf 3227907) (lf 5682272791614206427148) (lf 9740205138888510980100)) (node (lf 125905692565667) (lf 954863185889493046) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377215173) (lf 117661166649416) (lf 125908377215173) (lf 125908377215173)) (node (lf 6241869901) (lf 8855401031261475225664) (lf 6241869901) (lf 6241869901))) (node (node (lf 5435957257) (lf 3375405) (lf 828747003898052630) (lf 5435957257)) (node (lf 130304007577765) (lf 1008918476045942860) (lf 130304007577765) (lf 130304007577765)) (node (lf 58829979623499) (lf 7084387488397454164012) (lf 58829979623499) (lf 58829979623499)) (node (lf 15772459235) (lf 8855392030659290234956) (lf 15772459235) (lf 15772459235))) (node (node (lf 12416458903) (lf 3391845) (lf 8191147090228696973344) (lf 12416458903)) (node (lf 12349489316) (lf 105563585773596) (lf 12349489316) (lf 12349489316)) (node (lf 14966972619) (lf 8633913996089433210934) (lf 14966972619) (lf 14966972619)) (node (lf 1062978719843958954) (lf 8855491117547673960538) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 990879889489084556) (lf 1026906486276390940) (lf 936853188446388286) (lf 990879889489084556)) (node (lf 106115691372719) (lf 8855419025868775440412) (lf 106115691372719) (lf 106115691372719)) (node (lf 12544308438262509764628) (lf 8633941019886220738618) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 958547) (lf 7453151213295266594824) (lf 958547) (lf 958547))))) (node (node (node (node (lf 1204359) (lf 958549) (lf 7010483398720960593928) (lf 1204359)) (node (lf 12819095703) (lf 14228217940) (lf 7453376426261984362564) (lf 12819095703)) (node (lf 106115691389089) (lf 117659287601196) (lf 106115691389089) (lf 106115691389089)) (node (lf 16577650839) (lf 9150548933142830039098) (lf 16577650839) (lf 16577650839))) (node (node (lf 80999653353768227677749252) (lf 3162383) (lf 7453250294686092181516) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 981886982677020730) (lf 1400875) (lf 1400875)) (node (lf 47834057990211) (lf 125358553464916) (lf 47834057990211) (lf 47834057990211)) (node (lf 53332690034775) (lf 8043699260418551283784) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 12013707411) (lf 3211583) (lf 7453367393773962166294) (lf 12013707411)) (node (lf 16040468655) (lf 1117009265149542484) (lf 16040468655) (lf 16040468655)) (node (lf 59928551710789) (lf 8412616112101741101100) (lf 59928551710789) (lf 59928551710789)) (node (lf 1062975421309026468) (lf 9150621000632472748108) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 50031738740763) (lf 3506547) (lf 7453367401470543560740) (lf 50031738740763)) (node (lf 9076653868811560468630) (lf 8412535038512355262492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709085573325) (lf 7822338321638029361206) (lf 123709085573325) (lf 123709085573325)) (node (lf 15906676941) (lf 909801899371872264) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 2483134469) (lf 16577781943) (lf 7231916385199915925512) (lf 2483134469)) (node (lf 10805813393) (lf 16644137080) (lf 10805813393) (lf 10805813393)) (node (lf 14161584323) (lf 125356540198966) (lf 14161584323) (lf 14161584323)) (node (lf 16711950537) (lf 9150639005135377612858) (lf 16711950537) (lf 16711950537))) (node (node (lf 385041) (lf 3326231) (lf 7453160227091591118868) (lf 385041)) (node (lf 129205167055019) (lf 1026926277485690944) (lf 129205167055019) (lf 129205167055019)) (node (lf 8486466154191170060422) (lf 136354072559706) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 14967070879) (lf 8634040106774604464200) (lf 14967070879) (lf 14967070879))) (node (node (lf 1220755) (lf 3342663) (lf 6494019610548032061466) (lf 1220755)) (node (lf 132504104607919) (lf 1080983766665396314) (lf 132504104607919) (lf 132504104607919)) (node (lf 130306155323589) (lf 8265096202707324796972) (lf 130306155323589) (lf 130306155323589)) (node (lf 1071983720075411622) (lf 8855446078252865290324) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 6862900449933387776138) (lf 3473789) (lf 828759099868315690) (lf 6862900449933387776138)) (node (lf 94905178115550791936065562) (lf 7527172387765978988572) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8265082710607389065360) (lf 9150539923744552026166) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507192058031) (lf 107764488560708) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 1105927) (lf 16577847487) (lf 8781532959386884407304) (lf 1105927)) (node (lf 12013838499) (lf 1080958477629521964) (lf 12013838499) (lf 12013838499)) (node (lf 46734412128261) (lf 112163071557696) (lf 46734412128261) (lf 46734412128261)) (node (lf 122610245066955) (lf 8633995066380284166208) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 1695879) (lf 3227941) (lf 909828289731313684) (lf 1695879)) (node (lf 26941055082509) (lf 1026930675532202056) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514274869385) (lf 6863008545114027376684) (lf 110514274869385) (lf 110514274869385)) (node (lf 15101305041) (lf 9150611991234194735176) (lf 15101305041) (lf 15101305041))) (node (node (lf 84023517546408279781031942) (lf 3391835) (lf 7674755346455666966554) (lf 84023517546408279781031942)) (node (lf 3959840787) (lf 1117018061242564708) (lf 3959840787) (lf 3959840787)) (node (lf 7449747535) (lf 8634103141776224976940) (lf 7449747535) (lf 7449747535)) (node (lf 109412288176133265261609034) (lf 9150621006130030886998) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 85837127663781805736280084) (lf 900805696441352220) (lf 7305766433879904206896) (lf 85837127663781805736280084)) (node (lf 35738356244535) (lf 8855355975473992138780) (lf 35738356244535) (lf 35738356244535)) (node (lf 14295916691) (lf 8634103147273783115830) (lf 14295916691) (lf 14295916691)) (node (lf 13577312605488510795824) (lf 7231754255613330292744) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 13490069641) (lf 3449251) (lf 6125012663782550487052) (lf 13490069641)) (node (lf 125905692565637) (lf 981884783653765174) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289221) (lf 126457259802696) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510321693) (lf 8634058116775067467840) (lf 6510321693) (lf 6510321693))) (node (node (lf 9731940489) (lf 3522861) (lf 7305631311597431685142) (lf 9731940489)) (node (lf 1062946280693907620) (lf 1080976070084001868) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 113813212455107) (lf 8486340038001930223660) (lf 113813212455107) (lf 113813212455107)) (node (lf 15504007363) (lf 9150548943038434689100) (lf 15504007363) (lf 15504007363))) (node (node (lf 1515671) (lf 3359083) (lf 936849888300892192) (lf 1515671)) (node (lf 1499191) (lf 117658213859356) (lf 1499191) (lf 1499191)) (node (lf 16040845519) (lf 7896071254737473241142) (lf 16040845519) (lf 16040845519)) (node (lf 7315742821) (lf 9150612004428334268512) (lf 7315742821) (lf 7315742821))) (node (node (lf 2214846491) (lf 1080949681804935196) (lf 999906881764573252) (lf 2214846491)) (node (lf 12953575583) (lf 8855446047466539712540) (lf 12953575583) (lf 12953575583)) (node (lf 14295802005) (lf 7822320309438543102010) (lf 14295802005) (lf 14295802005)) (node (lf 974899) (lf 5903633718300100444168) (lf 974899) (lf 974899)))))))
set_option maxRecDepth 524288 in
private def p40261 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x184994896911d20a34007800526054ca60308891117a4ca2491c98d12454e86206939f859a0d229cec119040e02241da838303464e2499188c4a60f004c064930710e54e6e4b488f2a6130244984493f924a24fa9ccc8a101914e5e18f87e8a72b00dc03080f3039601d49c9d35f02694e469ba841aa71f11a492d534da69a08ba9c6c06101d6027c03a938ba69622629c4c11902b50aae1da82aaa70f19cc2e8869f0ca149960369264a70b022415549139376244a9c1c06101e60804117815b27034c8c46b537f931a23c29bec09f26f723cc4b4889ca6f3040c17a8348a6ef023408182f5267d4dd64d4892aa6e709b41bd537186360a5a9b7c857134e26ec4dc536d82f2189a422c81b0b9a19d442248839106255a932c31b24c94dae2e386ce92bf26ec4af4927a64623ba488c911138a249a4d4c9ab1351229e45380c8a6d30e842144951937625429b3c14906f14a5e47592970669238e12c88e325e538ce3a48e32910f104c4438910a6cb09242155363885a4c6e080931aa6c300ac00c828306f54d7e45689b511154d762b980e6a6b703fc43e52ef819e0354977535986ea07d29abc2ad26ab032498388eca6a726cc4755351881a0ce29a7c9a311c94d3646b934b934622329a2c06526894d264e28910a68f23b49928336a68b00dc0394897936a225a927c80b10ae493c4cb5343913e23ac064819f05654d06082933f80a602ca99ec08900ca096499788e3855a238c99dc9b511d94ce6124842ca66f0194997531d83fe073406480a1113e26cc44a487d811a0124059487191c223a4438887d111224f498e53359146032298ed31d00ed4cce4d1893aa6632384997c259051d4cb621b860909554cae66c82a518b14ca6039800302b54c9e04f8335112e4c964da8902a63f4c7c0645323934622e2990c8b91346228a98fc8a52526056a483c87d120d4c7600384a8a63702340f692eea63326cc45a487580c621d298bc063007203cc98ac07325e303249788888a62726344635311881a08ba97fd2ff11c14c3e103815aa61b26cc470530b936a230a984c25d059524de4d98936a60f26d44505305881a155c11780c925e2234a0e1c08f038521e6067834890eb0464064889f1142228c438887510f2234c46188b90462069434f815c917722ec4c688e6a607056c0399301916a4bfe4d98888a5fb08bc09a88d525f726d445652f581224bd2942c09325094be643e88e8930326ec4c052f791d2032443e88a6a5eb0c8c16341c7811e071a979c2590519071e09181c6a5e326cc44f52ef80a202ca976c06d064e499612d8296874b0e94423499380da0c9c12d8298910322044c9404f809e4992975c08f038d243e3dd8866910b2214487426784ca099c40c48458be6255c4228883910626ba493c92708294ba60b4839aa5cf066c0ef52e5847e07ea95cd2b912214b8e19684128c1720a424e860aa5c30d841bc52dfa51200c2443c887124d4b76367881f0b9625bc4a985f2a5b709740298282a5af052496b52d9882a0e1c4938909938a242296bc363075a0de296ac6cd12a226ec4b652d384561052968c23f029607d2966c3a925994b3e1b192cd829e0de2965c81b10894b26345885a9337266c40552c78b661fb24aec8cf12a726ac4a948cb92ba271446552c5905e219a961c10f08594b064b2897312314afe4a792bd938a257295dc95d257327144d2487f90fe24341c352b78ca2202c4b089ab13354ad6305894f12b327144ac52b387960f341b682c4a5634ac440c433f868e0cfc07352b1805600b438352af8d3202a412381f6a55b09ac19282c4a5570c8c16152a986420b12953c6950f3e11f42a552a58d9a171e4d489ab12dd16f62de80d30b8d4a8e40f85cb0be14a8600c802d090d4a7e12f825d079d4a761e583cf2537024412e832305894a661fa83caa4d3110c9344f1f812615d422185169e273c4c94c87470ea63c7a94ccf250e923c72789cf191e2e1d3478952979366240294ac57b04421894362491d93662472949c98d11754a461b18376a51f20e493d528d81b2037c018528b90ae25e44d589bca513097c1308818a50f01bc2ba84baa50b15dc28b52838afe039a940c1210bd549fe3488550a4fb15c493dc2170d89259e4d98966a4f31a442aa5277819a036c12952758f46216a939c6dd24e315c42e2526f86a20384129526d80d20424040526b827e09d40185269812615d428746e18dc2216a36bc6d710b5499e2b7806f09b610ec25e52618ade4982932c069021613a404052638ade138c25d526189c6171292fc5e30bca205c92d8376a4bb215c20989b9137624a292dc28104f200c292cc7a324af1a6442d52558cee212c27b878124a7193c928c85712ba493e4e289b6a49b0c94163524b84c60b0a3b1c84b0f0213dc3b14977937625da924c84b0cee1e3c172924790ae23f44ca89bea48b1e8c921c69110b54906425867709ee195291fc6730ca1168e2d185b701cd48f640d8825108948ee09581c0a473204c40787410e760ca414b523790362eee4138844975f2eec1e883d9175d2eee5dd83d51bf1350e73783d71a8548d61ec83db1a212e665dd83d7173148ce2ee85df006148be91792318f063362917c27d185548b6426835707be0f441dc522b8ce6212c34f85d10c9d48a63c3867d0a4d489e199878905c9) (ReplayFast.packedGroup 6 0x451c8d391c5221a021c10483b5062a09641c193f882bf057c45a83ed2286442c84f80ef267e45c420781cd120308244719381045d0fb6186808904b20fb487c907d04120ed407782d3056623cc4b4889d1192445c0c69101039a027c00181a287db0964044830d041a0e0c4a58901211244d4169840f055a0fb4476494ba4fa24061c1820d04b2022418683b527f122d618691a5227a441c84c808904120ed408c82d3055e23cc4b488c9034607340e8916b030243520afc15f1296450c885820901fe0c3447188b51366234c480933f22e203e4207822f039221f41668334a67f06348e4494b929643e493e933f01f244d299fc383041a0964186927d226a103c9a189a3267e453a9a1c08901fe235c477822f055a0724166887ca67f019445c93e32663061c864527d831a453a4a5c2590112019418683b5056623bc47689a3136a22e447288d5129603e493e838325e549f688b818d2201252e10488e3222e0634880840f045e072c0c390be91c7082403283832711057e89e815f01f2063c8b548c78dba49f20afd10700c608248d283b501fe0c340af81c9267e23bc47689a3136a22e448f938927d606349d4916a82bf441c08c806304120ed404481a3118a230c4d189b5117223549c493eb031a4f3c8b540a38146057c8d791e122aa473482a911b23ea231c10380f504b2021c18580651296238a928c119040e03d40438889111a26cc4d188b5118223ac46b93b703460ab411883b305aa48ac33992509297046410380f504b2021c1858065006e4d1444489b310de22d44709343002605741478557085e1284302921500de130a463c20701ea0964043830b00ca231c8c1927b0396238e87188e3267a0ab439188ef11da268c4da888d1142240c039807b01920cdc01d849b27e9238e16788e2898701944a584c311121c8c4d99330929701cc03d803b098a4e94909459ba7ae1574364889f1366234c4a582350666166a93dc119040e021c03281a5118a230c4d189b5111a22e447288a111aa01cc03d93b7051e0324118803b09321c8c2c393f2918f046410380f504b2021c18588c7055a23bc4d1888d268a4eac87188e386ea4672463c10101ea021c04682cd059e4c6c8ce90e300a64d140598889039226cc46081a482bf028c0af91a7234a40dc89e9107061a02241da82090232238c9f588c70352068c93d916b081e072c86a93ef11da26d448f83eaa7df022418682b304ae4f261ba9192a4f7072432480f500c202241868101267e23bc47689a3136a22e445093c9019246ec2ab815d0c0a1b6c93d53c981ea01841868492a67f022404682b3055e095c166933f2325124e47788ed134626d445c88a109260572463c119041203d41da8089061a231446188c7134626d44c688af11aa23c415982af000a095c1669193279245ac207822f03960dd486a53c980a60234080931b01664354994c1c90269238e10480f500c20ed41869389116a26cc444806101124ca44b488f327920aca0afc31502be4fac1c190f9221a4024885808704120ed412c82b311de23b44d189b5111a247c47191012753103c1f548e381ea060c9a290be82bf0c540af9015228e43e407a820d11d1057e18a808704124fec0af43ef86ea43620afc209062a4fbc8e240a38146057c9f583ef234e469481b913d21320c3404483b501ea00d416982af11e625a444e809f039a07448b5818321a90fbe1c193a921f1057e05188e30146021c104815f234e469484c830d076a0b4c1f782ae82bf08240438065062a4fdc82191c5221a42841da8259023203ac01a82b311de23b44d189b510ee22e447288a10026057c14880c9280310bc25086050e46155c9ffd1e527fb01bc26153f7862a082404393f727f70ed412c93f985660fbe47689b5123e0fba9fbc31504124fbe88593ef2079124e35280c8814746bc8f09155239a415488d90ad00ca0c2c043825901ea081c08c803505a60ab499e88ef11da23cc39189a3136a25a443b888d1142240c44e801300ee032419b80a308a2124c9fac58927e7484c90a92672431238e89e91472112450c0328315010a0b4c47153f1a6fe0aca1f6c9b5123e0fb29f7c0f511d14fb63da886aa6ff4dfc46353a9810e019418a8383221a4024885907d01ea0ed412c8035056623bc4d1888d00e5248618a806504124ea497988e5134624829f5d1ab27d30e0c88b53e78b56152a9f2c9b311814f8e08a815aa7c300b424653df8426039a9eec25b05054d569aa82b2a49b024492653db830e07d29ecc069009a02029ebc0fd0aba0322452c8a501914e76032939ca7ab04442b780e6a7a7172c92753d1822215c407348b1931a22c29e7c40f045d4f3627b8c78a79724dc44453c9800a01ca9e3c30f25e5250e4da8942a643024418c80e68a27024c289493b868a039a451c0c926420572003c0c9113e228c4d989a3111224ec03a8007094d145e0498516a78b0e0c47453c38566003c0d153c18e120a0a9dfc03501454ef69a588eea777252c2cc53b9820a0c12454c8a901911a9e36486a6a76f01840ae53a7819e03549d353b587be08ba9d9c46d0e3d4ec644f80c8a5ef4bdc14753af82aa180a4ccc9bb1332202a9d6c5ff090d4eae030803900e54ea61da83e8a74f150405a53a5887612ea9d1c0f3061623a2981c3a307310ce6207833891d3)) (q (ReplayFast.packedGroup 6 0x4f524dac201276d26ce10093a2935702149df49a3861e4cf2039c06100e501e6030807880eb018403a407b80c201ea3b2c8490ec91d8642487608ebf21243af46579096195a329c84b0ca5193e425864e8e23207438841a3810e068a146c06505190ac604482b0855b022415641a5810e06920d4c087035112a603384a8813f021404f44fd811613f2253c067094d12ae03384aa834f021c0d3429180ca0a42147c065051d0576031815c82b7018c0ad44fb811613ea050c0850141029604280a49337164491445f5903e17d22fbc81f0bed17ce40f85f28567022415943b9909a0ee232ac84b0ca919464258650932b212c91f43bf909a0efa1dec84d07790eee42683ba8be3207c2f842af81120aba4c8d2351731263e1eb9226931b26ac4cd490d935624324bcc9ab12f125ce4dd89b691f326ec47c48cd9376233243bc9a310ed237e4d188de915f268c457494193664ec2437c9b310dd24c64d98940925f24c4497491b9262246a47fc93111fd234649888d092e325cc4b8496592e625924adc97312b5255e4b98956929325cc4a44439932a10e24c2c9951309251e4ca894692f726544bd487b938a21ea4bfc9c512fd24964928990929b24944a6496992d2263a46cc98d11b121ce4da887291bb26d446e48579386215a4dcc9c110ad26de4dc8856934326dc42b499f937e215a4cec9bd10ad202e4d0880a932f267c4054933933a202a43dc997101510e64998438802721ec009487790ee004a439c873002521be4378012a55303cc030934c87d30ed4104831107d14a5e03293c6a50f0464031930ea4e71a5c968526d83fe4d02931c055274d49860369370a497212c9c3523b81224ab28f0c0912551240e04892aa91fb01bc93148f382164982475c10f24e5143e049850e8173023405c40b7811a02da14bc06d052d144604985108a2b024c28a429d80da0a7214dc06d05350a6603682988597024416542c381220b0a162c09105890b1e04882c691c3024492542c981220b2225ec06f097905ae035816a816b023405a40b3811a02ca040c06901012306047923a8383023c0e041bf811e06fa0e2c08f038912fe03784be898301bc26044bb80de12ea252c443250d057e026926c81470cac9ae4077814601dc8d791e102be460c8aa91cd1f963f242529055111a438c0b891f4915b4a5c156488d81f207fc12c80870616019408b81cb11fa00dc9a284111112222c44689b3136a268c43788c111c223ac45688d700264d040d2932f25e60ab409b82310dde175c1db882b05aa19ec92744a582f647d20afc17723e903263cf885a80ef028c48180c900ee451c82191a7238a42840438209062a0ed412c80eb056623cc4b488c923b605dc8ba81cd26824e9486c82d906ea466203bc30d268601dc89e9089228644d404282d304b20ab4252932480ef0c34043820902be01dc81e909f22e203d401a840f039a23f499390d705be465c1ba91c8a69b4d34039509586ea42520afc087061a469481b916b21320ed407a81cd006a0b4c0af5343a68623b244fc0f5006e045c44f534382da0c340449343219244f480a908904b20b4c15693db91de268c44693d6a68702240b6830d04120ed49a18259056623bc4d1817727b54ea67fb81d11fc54d0e044909921aa0b4c08b81d1055e4dfc0d140c9814603248a391a7238a021c10483b5062a096415988f312d223248ed817722ea4d040b890d8a683021c08b81cb0345032648180a30192450c8d2903d041223b48b8840f11fa435c0b891c8923f1c0c018490586ea465a47ec0f503964d349a248ed82ee4722472c037114303d444fd39326890ce64ca88fc8193240c0519343067201dc80a9135019243240b8914e80ef0964044830d00d608241da8077056623b44da891f113e05c49d4917c913f0ed4104830d27e50ce61869037227a45ac07a8209076a103c9f890d502e246aa11ac37522710326207820301ea09640328089061a02349a28889111a26cc4d1889f11d6235c48280c9055a08d41178339059a0b3c2c581c922724d048af4077861a022412c83b5056623b44da88a111de268c472888d10ee082403281171296072c81280f5006e0324997801300ee155c391842f092e131425e9188a7e74ea486853f183964fbe45c822ea6870224186890301464d0c12c817702da4f6c4d188ef05660ed48a753db911a412c86f93d781ea4d129e7c5450dc14d0e05181772355240e051890302f6476a481c0a312064d0c0bd91c8a68705d49a153c3a78607340e59074a787424c0e890d0a74b02241da82b311e625a444e894b0006027a992c30d26494d0e9a1938982f6453a9a1c259061a4d0c4a58117270305ec0b790dea6fb1a84904534382f605bc99fd17d0396437a992c0f9081e0cd24a5c08904120ed49f881a2920705ec8d548c38d9246ea45cc08911b223544c689b511e2230c9e144a5a64a23b20afd37d055d028e051815f235e47848aa91cd22360c2c043825907da460c07c84a5215a0b4c0e682ad11e625a444e809f007a21f6871818723e912968fa915507da460c08c8207010e21f407c84a490fb012407f808d059a21f405b88b58d324f6a252c2590616019403482ad267a23bc4768723134626d445c88a11206057406483370c0a12942ab92150982138c3ee921887db06348fa415f82be) (q (ReplayFast.packedGroup 6 0x3f3c7d48fab202a457c11a80e9019e034412c830907ba4f5c444888f261a4d4ca0c88d9051a4cdc15682b3081a20ac16882d506ae0eec48a9349121a26841c386cb03ba08041194fcf91b6040491193d500ee1f6c0c58fb11f9d500e21d84869f6303a406780d1061213643ee807b11123ec4448522383ae44d246dd3d5032601dc1ee941528464f543ed88db00a2014c44f48db91b605c47e882cd029202ca7e8c1ff01f20964032830901120ab44d1940311de4cec391912926964c8c9cc811900f626d42ab849b098a1814260922291b707fc07c822704b201947e788db28053f3e7e78fd1111a43baa11c1d7032244d2a0dd2890505505680a9415046b4324a0b8234a82b0964184803727ae505c444888b22724c349a992fb00a60a3499b82ad056620ac16682d106ae02cc1dd81c9122a04d44868115070d50461ba9102a8070c2404482ad268e23bc99d934b2732162403d489fa82e227c0e590d2a7eb4c6445553d58fae44f29e3c55d278e088c8f553c78aae157c073832b23d94efe393872923da500c8f2537d8aba4df411191d6a77725049dd537d8aae157c073832b23b1482e48d880a8f5b01240eb82270fae01dc46d80f903fe096403283090112268c156934711e24cec98988d92732437c3d681cb022e482c11881a510c64df29a8c58b04611f6e0eb87d700ee1f6c9df80ff020a41a407c81ff04b20194184808927e24d429dfc0770fae075c3ed818701f207fc12c8065061202249a893bf20d205c48048119282a155c12c80650612022416789a3055a4d1c39188ef0f5a41b4431906b0ace418493384e120b212f4023842f10ed4efe046825900ca0c2404489ab26a3229c9cd82ad059e50524d5c5570aba156c2af906b20c241b4111806f278d1f6e0ff8259061226ac07f81051fee41a40e5811728361f6a4d5c0f9044e096403283090112064c7fb81cb022e4efc816805313564d160ff88ef11e24cec991931311b24e640d282310aae192435086c720d6088c43186c520da18142b4815d20c2189480449ab855a236e16689aa8fb7033c06880f903fe01941848089255a102c206822f11a6236c4a087db0aba4f52956c37f07120e7480448db819e034418488db11a63ec6483935128313ebea08840a93574fdc05948ad86c60f3a0ebc7d704b20c24044807707ba4fd407a92ad268a3ebc7d8909305a600d415688ad268e4e6c44e89ab013e1e1c34281d72659508603980352151506612c930d26a60a34159837f075e102a9a2d2ad27ea03d43eb8259061250640c190a905a600d49a2538d81ea096418489a3055a4d1c477874f2719506695693f50fae0644a0c541f8c4a4ff2a0cc259061242a486f82d327ae4ef415653298c9207240d252ada6524fd4a0c92ad22f95076216840aa55b505c956541b875e4dfe0d1937f0565506699493f5282e459402980f50fae09640328309011201dc868811727ae00dc444888b26a64bec15682b3059a04d40e4819901662504082918d0abe15748c88863231d4ca69fa93290fad4f6e21d84bca65306140c893db00a6040412c830921be045c9eb80371112222c9a992fb055a0b3499480b2a7b7505c8cd9417020203d412c8065061202240c18177113e4f6c869910303920b3408b93d7006e081c059888910de250400e805526324c342ab919f02ba4cdc21886050e464ff48d0541781ea0c24167934c913f4f6c167889f21a54f6e07a825906124d3415693db21a550561ba902ca827102c41c9411865621929fad3f5204a064c8be540f8f5e41b29e7c0b5279e094aa06c545016d502e41c8864a7f7424c9e193fb21a150264978856a80f16d43f85405807a074404f5403865615f407353fb807a027a9fcc5ab0fe14d1e184934705594efe12c8309059e4efc15653f7816e1a640fa53f5831e4fce0c8904aa7e315742af93d4a7c71e5442d53d5a0d6218c83653bf84b223bc46f93bea7931e7c92b53c78656039a9dfc04304dd43a63ee872921de138c874495b92b6265a9dbc8ab02694ec604f800505594e9e08c81ff1132225444d932327ca23640ad81a3045e0dfc1d7840d08154e9604f93a391324e564578134a7274af4350864e8faf4c5c8b58077267a40dc3eb91aaa71b4d2c03d537183fe072c01b92a88faf1f5c86a9371059e4f229c3c43b0915494608c81ff061222249f281a503460a8c9285371861203e49e4934d84ae00e49a2c2ad26874ef403947d780c203e40ff8fb71f6a0c2404481cb022e00dc03992a91112222c447889108224f944a092fb11b2241c0d281370462173433a86a10c9e46ec95e8863134246f43eb82d5066d00fe01f82572683027c9bd82aca67b064c8d5532f86fe0e249439106a65b215c993c92f08294c96220843f10314c7602982fb0a9202da980c07326024a1a98bc19123554c3e41c86b110c94bde9c98072a5e7237c47752f183a2239a968c9b912e21b32956c37522c94aae97893d6a4df149c935c949137148fe30284c091cf045c4a5439da52e239c9499286872b0e54408839c8b3703f42cd4493841e124a43ac20b10e922b618488aca46b0c449d2522980ca4bda913c0ed263921c603388709733080498b49c5829a49aa4a5c31112950aae04482aa9387158c99649c1822e4e524dfc085271926f6086926e937708049f149b780de) (ReplayFast.packedGroup 6 0x1a9c8dc51d988420c74081937700a60bd40f780b7069e469e3cd885aa3330ed410481a2918b4e544624d778eea35da8bac3f301cd451e17b8777102a0de288fc31d04464f42886c049063a0424874d37705ea0d3405b90d98f36495a84ac223083d09c612b82ad25e609c27e8c6fd0eed3f0e0ff93ee83bb1edc073407783ba01dc8ed40a3843e01ac0514fb1861e268c99b82cd25f202cc448803300f1223611880a1112e235203bc1dd00ee47223d6d32509151b2e01a81cd2551166e2bd941e89d310e4499441f86564a0a208c6f70eed08d6457889883af4bec09b410b8f221dda03bc1dd229e107c12c830b00ee0b4c156939b113a23c446c80ef011201940ee81d703fe07348f18231114e26cc05280410d8e155c28c858523f6412c903810b09d216fa03bc1dd229e077485481d7083e077403b841120961eb411a8173222d08d611a81051f62481a11acfc31f8205643d6805103fe03e42cd86cb059a02cc05b81c90a82494411a91fa8b373f0c7e0815903fe03e4044830b00ca481c7e882cd016602dc0e4851924a2166c039807b241200ec26284cf23f6480421d86150af612ea3d6cfc11f86223486f46a5a40e138c9004411831203fc0ee87ac87df05bc88b41dd80ee077420891a7228e4714850830f212a45d40e680ed007e466435290430fae0fba47ec0ed1116223c44b88d9014208bc33b925c8d4b42848d3830f228e45d40e680ed007e46641ba90a1228e45d40e680ed21b200f48d3830f03fe096408b808700ca4edc98c93e510de25040d286a502ba05ec88646a5885e181424f86a523ca47ac47e91e910c6157c8f6403f85b200fa84ad1472142063482187d7030643627d1d3f5026926ce01a80eb26811f5e0e88117006a03ac97b441183ba01dc20f830b0fae03e420891432112096416982ad11de4d2c88f830b2286422412c933101f2076401e91d8882343a47d1909f006a07347dc8fbb03fe03e4954807308222224445888f27ca225c97d88d9013e028411882e10cfa215c48d8fa521ae05c48858119136648b40d14fa5822e04d27d1c30b04b23e8c01a91e29f473e8c7d2888d20ea505c84a50e9a1d2064c81e521f82e241d2874c25901f2089c1858065243e499c91f90e9244548fe7f19009007a05c47fb5223830e488c01e923ea4cf487c12c830b23c63f8c91fc17b20f9487e12c830b00ca064c91f50e9830e042c12c830b2786487c93382d3007a268c9a390e927b2434a933d075008a013c858523f8232021c07c8fe305a607349a282aca447089c9e181ff010e03e483a90ef05a60ab49a388f1267623649a89398a43f0b3c01f804320e9478e07c81cd23b30b4c9a047d7883e0c2c0ee87d72286422489a825905a603bc15688ef2696063488fd0151f9b00d403947d783ba075c84f87d722e12286245879f24fd1f5e0c6903d01de1f5c0bb910a8faf00d4039888b25f604643eb818321ad1f5e0e88134883f44f43eb91a483bb01dc0c981dd234e451c8e29043083e45d44508fcd23d13f3e2b784ba9f9b041407981ff010e0c3c12c8065011a0f747e780731112222c9f2930d26a6250497d9297266e0acc2ab835710563f34886838700d6087c0b8890b01ce43644af832b022e072c09b91ed10de06942e7856b0cea193a7e6c08702323f327e7c105061e096403280330076478c2a080b7059a0ab44d188ef26761c8c9a5939924ce01ec24d91e49f9b0c3c12c806500e6222498c930d128221bc0ae9401266d228607981ff011a3f34886821f02e2436401b80f303fe021c187937100e6103444488a101a250627e6c119010e3f3401c803707de46627e6c30f04b20194039888926324c344a0886f02ba4cdc2ab855b085e18147e7441fa28e47140bb8183221a436401b841e920b4a4c009441f810e081c482841f1f993f3e39193fe9f9b040410a830f011a3f3403c8889261a506499b80dd277d3f3608084c509ae13448f191e50a821b8c5ccc56f0b7d241620f8101042a02348f488a181ee0c3c0328073111250644a080dd278d07760c9807703ba46948a1903d0616021c07a88a121ae05c488582070232060c8b8890500ca09549d580391732222444588730aae4c64986842f02ba0a3c30284a30e464ff48e848a1a286045c01b8fcd22e2072c4504fcd9f9a47540829143022e03d4043830b00ca023410a841f02ee442c10393d711124c649f2894102ba18147e791d90ad6475c36e88c72652094a7e7c5570656039c037886323a2159c8eb4fcd81ea450c043830b00ca3f348b881ff27ae22244a0855f0aba476443191d69f9b03d48a180870616019404681011f9a05dc885820725553f369be855b00de474246dc2fb10b5227e08281f10a8602d2119c045026907760ee810527aa064c03b83dd046650523edd349134108ce0ee942327aa1f6c119817100a207fc08294170d960b3405980b703921504a08941703fe03e412c80650612022408c937f109a227c01d80731112494498c930d128221bc4da93370aae10bc21886050e464ff47e6489f86ea467a365c0f9020a0964032830901120ab44d1934711de4cec39187d526964c8c9cc807300f6155c001803b098a126c2e08541223e487c91f89b4846b00ec0394233913e014c1138105271a0b3405980b70a8607d20eec8db02024f540c980772446)))) (q (q (ReplayFast.packedGroup 6 0xb7444a823111e24cec050867d26264e644d09393034d137e370825925e24e742af43ed812a0c3c12c81cd278640948c183b5056623bc99188e302de44021f5c25910fa0fac82a92f1273a137a1f5c3ed04b24bc49ce83ea90fb0254187825903a21b7482a93a9076a0acc477932311c605b480446dd87da0c3c12c83b5056623bc99188e307d705d40c090be84af030c18782590112019403b825707d6162c36e90551fc640941da939d011a22e41599009046223c499d806b0d8e4c4c9cc81a70aae1924350906b04424a540739061063e15a483646dd81861b74370c19323e91b7612c894b273a045c2afd381217e061c88b43eb84ae030c12c83eb20aa252c9ce811709bf40240b68ff687d7095c061825907d642b44a5939d022e41f40b7907487d7095c061818d0abe07b4189d1f504b2252c08b90de84af01dc061830f04b2095c36e8313061e096426f858b03920c3c12c808900ca4d6c16682ad26764e641f5887d00d202342ab80e704b20c3c0e4935b059a0ab4477934f2646012405a86e106a216ac04046e191c6230c11086e102de157487881cb231d23ce2ae9206918744040e590bf252e061c9f443eb84b20c3c0e4935b059a0ab447889230b1610341f5887da306072c43e43eb861e0ed41f546dd84ae0724061830f04b20224032855f20aa3f8c1da8209011a0acc477933b26464e644718557201201ac9ef455f81860c3c12c855f215a0ed415988ef2646238c0ba907c8abf0c3c12c935b059a0ab4477932302ea06348fa88e3222d0a8610482072235095e0e480c3061e096403b825705420c4e82a9025076a072c1598ff711de4c8c471900902e2412a150c30f04b2019418982a109bf1b7485642a18b160c7c0e4808926b60a8416682f9067a23cc15683cd0eea4cec9cc8c57076a48742b4921486270c7c187825900ca137c18990b689bf162c18f81c9061e0964044806526b60b3417c833d055a0f343ba88ef26764c8c9cc86e109be157a2c5c20903fe460a2afc55f243a0ed471e858b1c551b8690c918d11c6072c894816f21dd1b769e183b502de0acc83e859791de156e99188e287d307249ad80b3204a01440e58ff684af01dc187825900ca0fa412b8077063e038412986dd10d50a8602480810b5202d212bc0e104a601dc18f808904ae0c4c26f9055054241b226fc6c7063e4d6c02482cd05f2020405a82ad098a146434888f50a96253426f85970abe156c912425780ee486483490b704ae0ed40ba818d05f20e549f583cd1aed0fa619d842321524d6c8254313811242b485d82a1876a08242af935484af41a49ad90b6818701dc7da913d1f6e469499e903704ae426401a80eb07d20c7437080c322d607fc48e88c3062604448dc84d900ea26fc444888b111e0b6c16e82a127ca225c46c81a3034e0284118811b0cee1b249294313862646f40ff80eb006a3edc7da91931112222c44793e5112e236404f80a104620b3416d82dd054219f41a781a3034e26843f2811b257a46e4364864e918701dc89e933d206e095c84c80c322d607fc37080eb006a018404388c3022246e426c80751112222c4478941112e236405085850461230e8d28077227a4cf481b825721320fa437080eb018645ac48e831d006a230c48e81ff0dc20c74075803500c2021c8c991bd06920b344d9809f001e225444d93e5128223640d2856b0ad208c432491bb236a1b1c1119295274e441a48ec41d2355030e03b913d234a4cf481b825721320fa4370831d01d600d40868421123a3f0c0618313237a464c444888b27ca225c04f82a1034604640b691069f8701dc8d2933d04ae42647e183e8a1ab1f9c42d491d8842043489e90370dc20c74075803521aa045c7e180c3062646f448e919380ea0d443f284d923713f0e89e90370dc203ac10a8421021a0c7401a8349059a027c44c889526464d4c15783af08164cbc8d5491d9112222c9f2889703460a8404f48c39116225c9cf809e8dc307340e8916b21aa060c8d543e9a67a40dc12b909901d600d48d2913d00ee46bc18883b50412247415888b9112a222404f80a100ea0b3428c84c509b246e41f4811122d63f0c118840d0d8e0d2407285be87d34cf481b91a5235e0c4412b909901d6247401a913d0562222403a88950142027c16688c321aa13648dc84c50a320824030808700ee043437080e50aae0d24452892307d11b8608685bf0b821f9c370491da27a469499e903704ae4264075803500ee01cc0e6916b021a074486a91af04120ed418880eb00c2021c44493e526a624744a082b3055e003c16681a90c92464c1a483e9881a108c1f4816d27d5464e2ab831f237a157c2b591b923761b7494788669187045c15893b684af01dc081808d267a40dc89e91a5262e45ac07982570d4e46bc18e88c3007200ec01b9193236643549bb931d03e2216a461c0f303fe018404392a900e61034444888f26964c649f288d90462230c8838119136a4a1c0d181a50d3e0dfc1d791bb23b7088c20548c380d6087c0738557266a0c4c8de80a3083e230c8dc49678d2a216a353c2b1111201cc001800512950ac61da831127ca4d4c8cc800f0565095e07981ff020607240e5937721aa464c0288257007202cc05a8073059a0be4444934d26a6259c063831106260ac48d791bd0336216c43185432376) (q (ReplayFast.packedGroup 6 0xedc7e490ad006a01cc444888b111e4c344a0889725f6236494b93370aae20ac24f90e302da460c0e680a10462146436385852432170c3f287272439127e9f2849e89d30c3c044806511de4cec9a5934f273201cc03d93370aae00ec01a84c509361c8c85893db2165128603b80c30082029427491f509d20c3c08d84a12306130c0b890e28ad71e543bb44c3822e00dc0e592f689430234035830f04b2022403282132636438c08b803700e62224986894110de4cdc2ab842f0942039c90a831f09864874312856b243513a61878259011201941da86a705660724477933b26ee4d2c9a79399275601cc03d93370aae00ec262849b0e46467c9ed91a0893f045c0e8886f034a028409b86ef0942175c22984e885431e5492b40a5861e0964052911b076a1a9c15981c911de4d2c9d58073220600d446940a585420c3c12c832d11d20e0c7e48fcb014a460c24f90ad006a07343658073136649ec1eb82dd11f9127e052830f054223a41c191f50232127c8ce937705ea014c05b869926b1029618782a111d20e0c8fa8119093e4674052891d215a1f5e3eb837521c524769bb82f500a607bc1a988f5a34e02da24fc30f11d20e0c12c808900ca00e49d5888926324c344a0886f02ba4cdc2ab842f0c0a127c479c72327fa4852052c40d061e0964052911b076a1a9c49082b303924fa44778423269644049d586cb2206234e9bb907c814b103418788e9070647d4211918326e2438c36590ad014a046e16682f5269a4672052c051016602dc0e481f12552216c01d85492425010606180770236010480a80a509bd22d63e58864814b22d40848069063a0c3c12c808900ca02941a48351059a1e7415688ef26764c8c9cc855724fa23c48b08223034e44d486488d306fe26ea478c56b0aba458c3f2915e91a7432489a80e7081602341e7908903e620540ec877713f522d610086a5a4fa44d2052c41d229d010618782590082033c0848103021a04447f1902520d207340ff80a52012412c0b883891fee0ebc08b937e814b07fc18e830f04b20224032811926fe0ebc052840b06fe4a1c94993f11149029620e904a80830c3c12c8041014a0ac6804904b04af05c41c48ff7075e0acc478931324da05dc81240a5a096046418e830f04b20224032841d014a3f8c1489025039a095a148c6e103064ea2052c41d02320c7418782590112019405290250522095e9a28256852310740529025011a081c1878259011201941f481cb059a0be47fb82ad00a24cec9cc89ab20d2227c42d40a5840e0c7418782590112019437081c9014a0ac49cc425785220d22052c215011a0c742ab89ab01ce41a400a93ce80830c7412b8095116a010410f817b014a05bc0f986a503fe45f2352c30f007e01a412c808900ca466c026917d0d4a234c117840d06920b348a382ad13f64cec073855727311a96044935312820ab42ab82cd01ce0d3401389fb05061e4420840a582f60292020c8b5061e096403288b90082029401f88f30446445c8cd815f22fa0c3c04486a491e7025445a806504b20c3c45c8041014a00fc034831d11ea06240f988f291eb22e418e830f04b2022403280e70aae25049cc88d326760acc15683af059a23d41a49311220123ce013801713f60204275919b228e0d341418791113b1bdc38c40a5839a45f2020c095063a022420e818706924f0c16682ad11e24cec9cd88d9273222749fd809f014a08c401e80410b0a439c02790ee916b0634210831d061e09640c08349059a0ab49cd889d280a437a249c1d10302437a12bc30f04b222d42498257212607fc0b793c320ea045c9bf83af21520e2610f831d083a0e2420548c38f2221d63da877484af087c034831d061e09640448065011a05ec073855722fa07fc12b88a7114a07249cd88d9045e4e841564493861e096403288b910ea41f48548119063a022420e8349059a0ab44779323250e0dfc0c393c326fe124c1d791db217121d645c81931186445c8be804901020234034831d061e0964044806502324dfc1d788f50446482424982ad059a02dc1a685ab11e621d247ac30f011201940738557266a4c8c943837f11ea45f2461c19311851a9690488750aba159c35248f581ce4c1420548c3a2fa072c0c490de892723c498981190926069245cc1ff040e440245ac175116a0724370818d222d1b8610a8421063a0c3c12c820702324dfc1d7840b06fe1b8494348b5842a0c740c69117061e0964032820704ae42a2370c8b705630d2499d8291859a0ab212bc069011202349ad80e7059a155c9ab411b81860c3c12c808900ca01dc08d810902060434088901520aa40947f1858b20d20ed40e688b926fe0acc158823100064cec44a93990b0a028208dc0c300ee046c8aa901509be095c844927d226a080c7d58fa9061e096404480650706069c864803d03b226ec08a88b7117a4a4c009889725f64cec97c88a52762028409b829105b60b7434084530b9e1bbc2508439133d095e26f927d226a0fac12b9139229e012417a88b5016d095e1c183eb0392095c2afc0651376010c08a8fa287d70c3c12c935b059a0ab4477932307d6137e9c490f887d701941c189bb04af43240d3c187229d046e061830f04b20224032825707d6162c1f684df1f3e3e8482a9025076a252c91a82b111720acc001811b05b6) (ReplayFast.packedGroup 6 0x95c825805102e240240c1902501f641a408c831d083a4de48168259017a02fc07492ad008e4dfc1d7840b01c6088c83581fd26464d3c0ae93370c0a1824391906109c21302023c1c907d202d41668541055a4164477804711be031212bc0e9031e061c8be80fb240e07b6028889f10b6063617c940c8237096405f80e9023606349d48fe301da409437082b0831b06340f6820ba15203b48be41ed831a05d407490a909261b8488b418d863a03a420e818d06a20d249e181f30f3a21d45c4411b82363fdc9f981ed209602fc05e80bb27e6409407d9069022e09649bf83af063a019420e825726f24024816855f00860dfc20580e3044641ac0fe932310ee057421786050c12418427084ba83fb030405f80e911de262c15682cd069e1f543f2940e83e326344b0864e823703a4024818f032645f404080fb09da481a020c11b0082030c01980bf03e207f482541f1830e47d49ce83ee8237030c01980410416412c05f812f02360fb40e4816f03e1082e05f818703fb05c40fe411b8dba082c82540418186096401980bf0082046c0c98312845f01249bb82f527ed046e82a88e71fed010612c822f00820ed415988ef2646238c08d81ed02f64cfa117c1c910fa082c0f88175209507c612c81f103f9082e0bb818d03fb096482a9009076a238c49382b283e342a49ad82cd055a23bc8fa855b222d07b67fb81cb2049046e88081cb217d010687181cb230500e61c1839c8067030c03b80330082046c01c91c8833b1f044324039883a0c741ee91431f723eec196819d21ae05c48858207023200e484f803500e64c04444888b06fe4f9444b81ed013e02840d181a507a61e3c1d788fd081608548b841ed839a060c8b84039a1ae05c48858119040e107418e810326f201448cb825500724eac98088891116223c1bf931927ca237446c815d018a068c0d283af0816088c10a91d722e21a7c11840c5839203120cec03700e6222c97d9143022e04d40e5819122e1046e01991c90066030c0208077228647341048315278a442c08d909f006a07b40ce807311164bec7d241ed83a2067208dd1cd062a450c10493c52216046c0cec17121ad046e18a8209278a442c08d8117006e4bda08dc10303924ddc0bb919722e2095401c93ab0396222c86b88dd00a2031605982cd04dd01ee1b08376808300cc81e803f83264722019c0c300ee010401f803300f6422401a80731112453c12c830f26a60ab4166831d083a21e4a0c407b8066453c081831d061e10749bc9139275601ec44481fd283101ee18e830f011201949a693ab059a22241a78941283223c41119160806700cc10581ff061e09640448065018a01ec45c9093231e00d40398889261a4d4c99b82b30e4606744378863085e4644395859b231101ee062807b006607f418e830f0842046a062c07b006607c40f68103011a082c0ff80c503fa0c7418788b9231e01ac139841f223e15ec8c8918d23121cac2678871266d07c60ff81fd063a0c3c9d58889283210848be407b8066081c0ff81fd063a0c3c20e941911124eac0398035006e01ec90f907c80f7107418e9379220605dc8b24033806607c412c830f09d20ab403d82b307ba21341d99421111e23644458897065a42a48be80350d960b740e68231014219f47e0925c83e300cc03d831d061e108410a811ba8322224a10407b84b20c3c27482ad059a0acc1d7831d083a0e241a480cf2832102c444837f00e60e7401a907c8067046c1878033111209649a982ad059a0acc1d7888f11b24c3494b837f03e245f403d84c321bd01ee18e810300a202cc0e4822f081a0d3c03d840a84e701ac10f80e683e300cc444830f04b24d4c15682cd02060c7420e834880f7014497781f111e900ce9d58103063a01cc03d8033000600dc13990e9233509ce2628103063a0c3c12c808900ca10749bc834921a60b340b882ad1346440c477933b0e464c8c9cc815d0aae126c30284c12341046e18e830f0842085408d94191111046e9d5811b03db47648cd411ba756108418e8073006e4de40c190d2807f01040618077007e455408d81ed07ce09cc44443e79f9a42220f6c041007e01dc061811b22aa422401a830f04b213a49e2807305660ab487c888905b24c3489c929707be453c0bb91352552076421c411ba2aa046c101913504e622249d58073227200dc9bb81ed219109ce1878259261a4d4c94b83e70565046e8aa811b226a453c187825904e6114c444888f261a4d4c46c9297276a0aca229d3ab00e644e401b843986ea4322139c103061e09640e4937722724d349d582cd111602cc46e805522b200e438782728237453c8aa830f278a05dc87c40a590721ac4434403f8082030c03b80a50206043408d90ad007e460a0ccc03509aa149403a938b014100fe8fa830f039a00fc3eb919c8237162c1878259076a13a415940a58082030c18782590112019403b80a502b2127c104858b1f923f2c08d90ad006a01cc444888b261a4d4c44b92fb252e4cdc159882b076e06640ce816d014221bc87186ef026e173c22989330e5210e208dc2091f963f242c5830f04b20224032811b2636438c08b803700e62224445930d26a621bc97d9297266e0acc377882b076e066409b85cf101622141c3449f80ee030c02080a5061e09640448065094213a4159884d076a))) (q (ReplayFast.packedGroup 6 0x43263bc87950a1d42fe09a935f00e942ee2be88648e5b185422388650e5a12f285cc64b09f542ce16990b2a16f0964859c09f26f64e12858c2070232068a856c31d0815424e18e8348a1134e2c04f507d92e226e283ac0910646039a836cf1f24d21e543b9506b8d1a07e2451c063114541569de9384a0130b4c7e6c25927093f2e02d80309f931bfc7e1c83f103112a62b4872509513f0630e8fbb8432048c0b54fb98c2a3ede2bd84c0931715d44c54fb584360f14191840a9f630f144814fab8cf61b344b68951099217da7d4c6290c5e121a1a9c103016d0d2e1a980d106953e9634c80b103f53e8637286410b813e7e42a92dc9aef172c2f949bf8d1e216a4dbc5e10cd126ce08e81be93570f7421449a38f22216a4c5c4430979123e3cc87f0890b121400e848e9297041405b493d887a121a49dc8150e3d24ce4ab89b8924f19cc36749238bb6180a490c27d06f5247e13e891d86c60dea47ec3a906f923d634580b111e706d40fc48f182d2210431348ef90820e62476c99f130a1d92474c8130e361c6402d843f090d239e23e871e91bf21040b4839891bb0af41e748d38dee1dc245dc249085122e634585050ccd227e346887090fb25b43664871836a19a22e3c5c725951f5e37d80308e0f255c4d792ca8ddf254c2f946e188e6155236ec14906f51b2e4b6896f12a21a9e4d485f30ffa4b2a352c5910f0e14a2330c6fb0df200c2211c67f084518964bf89a08c2717cc2f8812f089e07ec2aa82270b061b4a2ebc5db0ccd173e40786668b371a1c42d458b867a24ea147c675051d16163e187c101ce08ec2dd86e48abf1f0c073455b904a4b2c123d375082908ee123823b01cd155e0aa837a89db0cac3e944e98ef6216a26fc2bd0ee513761a187f08987062c0fa44a390ae1fe496544a18dee1c6a24fc94712c5126e1b183c8892f0c94249c25d0589114e4d48982887321841e54423810e021420fc3d9082308ac0f043efa4960fb64b083eb93524b2a1f4c5710b76039a1f3c6eb0ec90ece1fe85790fa50a3e2e686548017019449e933325f24cd4005828e873b022c2b2894087271a2c336437f8876137425d431380aa02d217cc5130a2e10f493c42b383b2027a158c6fd0ee10a4634981fa851b00ec26584a904e74f2c03a42718d0e1a440e08019016909be02480b484af15cc3e9422f811e1ad435580e7003e0702105c219024606fa0fec7a30aa507be33088c083db04a41b181be834f05ac08d86130ccd063620782032551061e106838302b5060e2f086870d52199a08dc61902d5031608e821103ca06fa061c28306ca0de205fc793082102f60df81c30256199a05dc705123d01e63968733103101de3838818809f02340fc40478d2e216a020c699016d00fe41d88648073111c2228818806701dc061803301d202fc01c803f207a03cc07b80eb22e2475484f81ed2286010408d91968083435c01b808d04aa010418e8215136e4744268872900f24bfc147404184aa473402088ed221501061c188e311760a3201fc03f007300cc05e80bf01d2030c03b804101e603dc0758039226a457c844804703da4322023c08d006e011c18e8421042a26dca0c915b1112134403c4047a2aa011c87c8177229d011e1c18115252e22ec0ad40398066010407580f30072424c0c890a8807300cc02080f701e603a403b8039030a07b48c64039806601040618077007203dc07980bb017a02fc074804721a246348be8037022e0c7412c841d018a07249bf83af071244041ce837f0816038c0278889115601e409b84c509ae13442f69187231201542a09402809f09640329319261a21bc0ae9337085e18142518723009d031618e841d030601e406288892202087ca0c4183811a135c26891872312498c4db40c584b2019403c8fb111121c8c98c886f2832057421780e30c0a128c027d3fd2311011e07b819121be481c18e8215011a26dc05f84212832222401b8079098a045c4558259017a03a402781c90dc24dfc09b9117075e48042f6840b09960e4c1c6804723f5013e10a842101d21b8c129404780aa1504021d325090d00e6019804101ee03cc0618259017602fc0328039230643448c683b5022e00dc15988ef26964d3c43b842f00f24cdc26284970e46011c8c440398066010407b80bb017e030c03b80430072437c08b803723ea096403283b5056623bc9a5934f10ee01e499b842f098a125c3918047240100e60bb80e9017e03dc02180bb0072045c01b804f223603148ce811ba6ee014c0c6811a818b108c05d80bd017e03a4062801d00aa484c12c806509ae1c3c03c827111120b3498c930d10de0d240ae93370862039430288f2818b03a40c680c5023707bc42d40c5817e03a405980b5059a1504138870f2425013e12c8065076a0acc477934b26464d3c43b807911c64cdc21784c5092e1c8c89180478ade12f201cd0e3007242fa021c25924320ed415988ef2646238c8948177240d010601980c300ee010480a80c5034e49f489a80fb22be011c8aa910d22724324021914f221a44e418e80bf01d21074027834922b20b343878270808f069c02380c5a11203b43524047a19203a493e913507d60724117913909be0e0c2af4041806603a406180770082046c02380c51fc603b4812904b02e20a4480440c5830e060410540478236) (q (ReplayFast.packedGroup 6 0x206c4268a0b14de209c96589a712e61dec3c487830f1a2d7443a8b5694df19fc40d9179150625cc4d392cb104a1d5c53d863314dd2d8e049809116c61e443bb86fd14652d8e049809116c6433637e87c50ef1282e33f83d3103621348668973134e48dc50550cd8126024405f8783146d43161e9881b109a26bc4dc923722f142a634e866ea0e3433486281cd20e11476049808d0052005c0479083229e148428e914b22a216d424345258a4a146c85451d98d06209c8ebc84d23ab206c8cb50c38f36430a8e8c5530aa216a424551bb812602443c5878114ae02fc52d51b9903642f28b5d06f237141ce342867915e541be04680910f4245aa3f9d06f20e60ed43f9508fa372423c5ae51b98ea628ba8d9c08d01220d0c8ce51af90b20c028d5c08d011e1a5c0aa81f8a1e7023404790f292d31a1c84548a78aca1ec44b488a6a34b28bc3a48a328fe7023404787f320e5468633883d3109a206c54390a3104e1a2c57e919f8f1e465e1f5899ca25727940cd8af2a1970a943ed50c3812602342d78550a117024c04786ab0cd541be04890c320de07340e890caa0df430c046809120de072c84550a3a14627ea879c693049207da353c67b103626e44ce89570d4d42f69b78bba870f024c04887830f1a0e1a83fc4f70c9d3e9e2f985cd14fd26ae049808f0d1226aa5b7c5cd0be529a637582a509ee1d924d5c5db0cd921fe42c81f68fe741fc1c190bd21e6076483b42d581aa26ac53482d51f4e00940b588851072213431a8a03151a2d0c1ea83570cf2066c1dd89191236259443f87f30ffa20ac3288b670d3a21943e287bb16d62dbc3be885690ff26ac7d38a6905aa0354012816b0c6a280c1ea8a8d06ae221443f8b42a1831a74328507f811a023c89590c103b241fa7d3c3dd004a03548cb816a8fb72134048808f077e3e9c3ed519d8f3a0c02896c783054a0efc3b08917930a245a861c08d0122023c840912d03b2430a8cdc9850ec10b5606a802502d60b541ee919790721864434519387be29ca8c8c8150e81460e046830101960d428b5c27d060545963a989f6a2bf1bb43c1915b854a1896312876085ab29a416a89d4a2b327fc4ec8357109a035c0498091004e023c1e987890c3e215c4fd891b0eee1bf41dd86e7053a493c01988850c9a27ba8a4c67110b245244eb861f10ea27ea8a4c859011a02441a183008c3f21341e9912285ab05cc16a4389933e22043ef438795fa02fc57d42d59356187c16a8389070d428e0cd8b3a870f009406a90a302d62214338815907aa206c426897310ae242c48d83bb03360e1c53f50a387524592442c093011e456a1c4c61f13560b54851838902b20d5c44248758126024443a5147902a0dea898d13116d21e2452d51318efa1e0c531438990b2024c046809122f2290c180830306860e2454491470efa2a1a851d0a302e2433e0b68428a14741cc0bb808d011e428a1c3c827070d423e3a98a3aa10b2134891490d921a1e143bf8b68921b2d5c3be8b5c85ab282c30f867110b2206c53489ab109a0564046809106ae209c84289dd07a20e1c485890d122625cc495922d08260cb416a830113ad421606a80d7081629a44d5802502d6032c049808d211e433c0c1825320e605c48af808f229141ce046808f20e64212867d1592261423e1ea882706ae21fe0ac887e8c3f009406a816b0c3205fc30f817314d205648b290cf211e2762867c9ab02e605fc86781792321433e01280d502d6187c30c91831356056453f8357211f22141ee8868910b209c4425073a0e6433c0e8908ea26326ac53489ef07aa29fc413835702b2035c06a808d08162aec1ef916b070e41cc1dd8913121542168429130a323066c046808f225e420c0ec90c4910b0e1c96588851361463e0af842c90ff066c1dd887f1229463612c886ea31326bc91b5179812602443c1878d22f22a1a8c3c5c50aa145660b6802501aa05c4534816b14fe27bc8ac8abaa307024c047917d8bc219b286dc24121b545e605f8a82a2d70f448b55171811a023c349824303ed45ae413835707be4b6286dc14903e526ae4d589db14d30234047817302f207ca4d5ca69004a03540b5815902fe436c31a8aad104e05cc0bc92cb134a24248b289ab070d45961aa8378a2c7035c065834c8ddf1bbc4ce50c7926617c2842d0c703b24212839c1cb039a41ca8b0c78b249d436e5478a69004a03540b580d70816436c8ac515b8bc21ae433750db83920354012816b01ae102c06580a504a5428e8a490a303a2436a8acc08d22b2457c1ef915aa2bf428c0e69178a2b7456404680a5154208ac84681d102e643328acc08f225e452411583df014a2a828a1c32104c60a6289ec10d2272096c930883f06360d24210836106f205b41cc51398636445a89ac055016d44a664f8c8708b231d2891c783054a26849a483b884d309a41358818a237206413583cea22f096c14c510d8222170a885c68b136d441e07780f91fb1440e10d83c5037d440610a80e6a1f3043410bc21701cd43c62be84c0a1df0c6417690e984ba0b0a856c21521593b8e3ab87531dc5439e3a687510e923b72871c67524b9437e1eb841490e3178443850d78dd61c4283ad07501ce023c1e74af9a1ae2b2422d8af8a1af117422b8adaa1a7206c868d23707ae4dba253c3d706664972139c273094d) (ReplayFast.packedGroup 6 0x459473b8f5d165a2cac6e5881b10d2219c34e86b70d6a1e9c3e887c501ce474470e83691ec219245968b2b07920f2c14f819722f23bf4920876323af26144b1517981ce16c48eb82c501561e8c8bc51d781ce00ac14981c1073e0e5c11d80a902e20a428e8cf6107a2495477e91c90f4635248b5912ca39316c47b0864922d644b46a480ab22f30be493f516b832e066c9578beea2cb372c7ae83fb22561adc43387d10d6a2cb459580e704a24da2465c67910960d5c0cd92b683c3194446581e0a2b31eec8a4c83710c945164208818a2771a4c372513787464b82895c83b07f621a287ac5e10cce262c31345ef900a17bc38850a387b6428a86dc85903ee07d402880b6a1971bd438c50c3929225f249ec71b0e32016c49e50a38f1e0274296c99f128e14b2845c367028a0dea83bc23b02860a424cdc67d24d6266a7e8c7a90dda1d7a5b1c7a301620c0258bc46908f600c257dc01927c129de04980911fa129a601991b3075229a453b884714762a1c51f4a77806646cc51d8a6914ee2a1e3a68a3294ef20bc51f4a69906e00cc8d98a3b006645ac1d48847147d27ee046808f048207ca019c033141d27664248387154d271e40d867f232d243e12784289143024c0468029002e22842a6490590561bb492747db87ba1eae41b890e8a4b1c6c40a837685bf0b7c84e403380660d7451f44f9854a472a27ac3dd0c3d0d7e3c08a6886bb0ea416ec82f108d0a8e2c892d083c70274152909c8137205c1bc4097a0fa1b3a019c3a905aa281c29290db0066276454082dd012e25a453f409794ee1a0c8bc89c707a6206c426808d01060244047819b0b9a215c4d088d1257a25fc1478651012e29cc04e84f5210241dc0f181e1054604cc09889051375025e2b1819b14ee1a0c8bc89c707a602340418091011e21d43488a8914de2a1c15284f9210243d43ed80970136083c403835f06ba1d8443987ab273121d634890c285bb26ac3478a7f03360234048808f2282420c152809d150e4f8c539403385aa0ea4503852521b600cc4d5887513f60b744df8b3285bb206c06b808d0122009c047867903360d5c1e9884d2282420c87b82dd10ae246c1dd8383052e44ea4fdca070a4a0b541d490db006621d41ab83d310362134046808f0ef627ec33c819b10ae1f6c84190f712360b4c16c83bb228a44dc1ee8383085244f489d49fb8a4a00cc4d58639166521d64d589f313de1a3c4df83a90126024443a89e515f627dc05f91c913f52bee8a483d31036213433b89a112fe1d4c534874916c627ea43ad0c30f3e19368b289fe853b093c2164033940e149486d829d10ea00cc58b8b0d15f619e43264afb854a1e0c1ab83d315f61f6a58bc3d30f064762019ca070a4a0ea486d829d10ea00cc5a68b1727c62bda58bcb0d012602445a680bf168e023401480170a3202748f14033940e14941d490db053a21d4046808f00662c5c5378aed013a420c57dc19b0c9b422c5844033940e14941d490db053a21d41e9884d011a023c34180330c9a2bf404e90832116428a326c8271036430c89891968067281c29283a921b60a7443a868314de00cc3bd864c94f72bfc3a98afa8c9b1a0c32640338126024404787750eee204c33687b5006529be0498091017e0234014801714dd21d64f9887513d129be3ca91d090eb21d433a908b13dd21d68a4864d904e0f4c8eb451d8f4e21aa1c3c79110e90a761d48a070a4a436c049809121961a1c348829d054a0e1c4f7915913c90e1e1ab881b054a1e0c33883d3109a187c42b87db07ba23fc53d912a853b281c29283a921b6432c34886870ce221641ab882707a6206c426829d00660e1c57e90a30a390e1e1d48093002e024401380bf0eee20541418376853b024c048914913d227bc4fd85cd0eee1b9c927403386ae0f4c426808d011e00cc57e90a314dd00ce413881b01ae024c0468091004e023c05f87770dce1bf414e8033070e1e3c04e924f210619348d0cb3f0ea62cda1c3c38715da493c2e68af2a19719c442c8357104e0f4c40d884d012602444f98b0d23421a2c59985cd0336432c5a680bf0eee2d1c373878d249d432e1ab83d30f06432a8d0c3a913e62bdc04e8b0d0126023401480170122023c84e9083054a468405f8b4723c7123422e90a4a3930a948acc4f723913e9e4cb89570be12eee340919694171e6442d4525940e282c1d48fa7177614928a4c093012245225ddc9ab07a6206c4268093012246ac4f786731776269c4b991498f061e344fd80bf13ed149686d8524a18b1a642a84a8388ba17c2292c3a91f4e27a433d90c512ae25c48a48525044e0d5c1e9881b109a024c048842907ba187c4fd80bf150627da292c67b0126023404786d30d9e160c34e866b13de17342f8844f0a9a14944f2514993d219ec862897112ae0d5c41383d3103621348a4868b233e27928a4c85913d219ec3638093011a27bc34d85cd0be2113c2a785830da61b34113869f085227b41ee914922b1436e046808f21b5452e3c783869f4f0f4c40d884d22f227648d58a770cf626e44ab89710cf60234047914b044e07dc0f9868d1f4d452e33d8093011a1b4c367869d22961a643468a7314fe173429285f0a29719ec049808d011e07e43358fa7825e3e9a541c78d217929ee213809d065a0b9a537c09d2105282e33f8a0707a6))))) (q (q (q (ReplayFast.packedGroup 6 0x192c0c28b310d9245ea4e6c06910b2008c00a85fd090e1a2c93c85370a7a1a448268ff120964044325818516621b2480e40038ace017c1078609139a03d418589411146222400180728a7f037c066853f24fa17025a2ca3906662842587cb6d06662b1a57cc691090d229e00a894b0c2f1e7442d45d38ba6229c034861715f21b640c5904e95f3229c30b8b4916892bae57c8aeb08b22c3a5a4c069099a414a5a2c617168922a641d91ea8dab19d45b7461789ae174c45384c500de185c36c86d5031618e4064921d23f9185e03784d103164812064c023002a122c06484868ba722a430b88a709a2474403485d303162c4e26490468ba72d4c26285ff0ba6191a454c8a716262d248e884c500de01a432381850316412490e88a89693053c4534b45914e01bc03490668ba71d442e94b13914e2c4c037806903161ec2589d1d1114e131403780691626062c323818511524122589c617114e47445a98b1308fa1d5c5a24b238706485a589c4c5004600549d648a780de01a44538ff5162613648754b13914e185c03790ed098a037c06686d923a22d4c2e289258ea247ec5a448a789a24744453806900da3fbc30b863116a61ca42e9c7571692174c5a248a780d23fc445381911fd9229e0348ffb114e1b6449248a780d23fec30b84c501be036c8e889cf16461b14323849d0bb61a245a48603114e24969288ff8914f01ac0348fe9040201b47f780df019a017c2e285bf0faa1eec29785411ffa3fdc7e9831701da229a30bc4c501be036c06680690d8e0a2449291d11f563fe47fd85c50b7e185c32386c50d2a176c301847d210d185e034806d1fde3fec0378ff5098a008c00a862d0c2e13243948ff309164594589508780d201b47f7806f1fea47ec5aac72916aa2d927d5c6c7124a01bc0348fab20cf062c824505f8992417a7d5c18b098a01a4492828900da40c48e88023002a132439490470bfe191c24585d316273eac58950658dea1c6a5aac7510eae2d5282dca0104562b1a829c18b20993e76264905a9f37021c91349259f36062c4924f9b89a20a2426280df019a01bc87585bf2426135c87287438a7a216a39fc743101a1cfa492c06f124a134486e4925830a249426291d100de191c2ff89d189ae13448fc49cb899647f2492c289098a1344454c60501be0334037806b240644548bd85bf01e622a48a68119136a4a4c4478073006a00ec853854123f122a690980df019a16fc90a9278851301bc03484cd05121ec626c904885131364144423583b208d23d7c7af2266074484847af83b2072c84345d3907a45922cac5050ee10a262c9858d099a01a4037906513963e6c03690351f3a01ac80385870b2a13148e880df01b6017c011818b03223fd4811811504024a3c30286470d8a19242ed86890c06274498f9335273222a41c0838312862494829886320ce1ebc3d8875b0dda0a2430585d310ee13ec01e90611fc214ec28849d180da01bc03489d120694a3e034806f00d6401c100811500da40d445189d1862e0c54833886320a5272e034806f0116021c4e589d120c2404c3cd866324f14a0e3d180b10aa949f601180150f361e6424451fb906e47ea93dc697275d1cae39587b0a4f3036c00f9257038149b6344885aa4d70e0c98f4fd79fae3f640e8900c9faf07640e58fd6846b028411a8136a4cf4874824526380de01a42669048a4a301bc03484cd1fe948fe33d86cea46b01bc0358069099a401a914c06f00d2133481152238f321c6290fc3430859487626784d523f1486e3c28096a4331e8442d428d88620a3290ac0df019a16fc964921381be03342e2879b0b7d482634681b503e947ee037806d0f761d0a8fac2ed069147b6346885aa3d701b4035840106d20e7a8f2d2d50be1478e3d0827d12760dda8ecc06d00d60d841cd51d1905e45e61d68846a2cb01bc036895b8dea1d02305c82912b6182a891c30b245142ce34681faa0ef4a3425e4f618dfa1de2464c7c70dfa1cea44dc43d0a1d068e41d8866801f099c14b4005876a0b4c00281a30006003c7b0400591924c4c9cd889b0556001404f4f61861242ca7aec5e31ea3112c40c4efd81fe020270ec95312552fbe0fb8291023a4baa32bc6310cad2cb62bc87690896144232bc823104a209c4108dcb16562cb47ae86571ea21a1c355886910ca44ac1ee8407081210043d387cf0f8a39dc70e80e71ec20f445f788531dfa176c79586830d02474277ec7ff0ff619a4333819709e20eec48b875e97df1a1c412881b17de1e0477e85b1049a1b925f7c7ff0ff21fec42b89a1123625fc1dd875f032e13c43354657904620947ae88271b961ffc41087fd0ff2206c8b28e7722f20f742038409080238741e891230d3a1ad443186570dfa2fbc83b877b10ae268448d92bd0772193c14f84f10ef141de37e87ff0ffa0ac43b984f1053e193c96083b897df19c433b93e31df9195e5968b2b01ce38743248f610cae495477e87a31a92187c33a86791e562fbc05492af20ee4baa891cb2d1656208443287a70f9e1f1407391230cee19e48e8cefd17de16c48e4c23b2275448e7b087ff0ff21fec8918d4923a23bf43d191c8a3a31fe43fd84f70f0245ae4cf89850ebd195e7b092551dfa16c48b583bb1232259432886570cf213c45f780a924fd45e641287fb0ffa20843ff88271046) (q (ReplayFast.packedGroup 6 0x3ec06d801f27ae0c2c44493532632061c8c0820503920bbc84887af220606fc8b783af20110bbe00880fb03ae01bc10281c9019a005405a823589b2135c8c5854123090816037806b21fe045403688e522d1075e102823503ae03ec00884c500de01b403589cf236e44948f382ef27ad075e4e781d685131b1c14441d78b0e08d410280fb002201bc036806b240646dc892811503ae103420e8b232705075e097806b00de449408a80f3006e131406e80cd004600541a48fa509ae48840398487111617b40eb4587846a081407d801101e604bc262806f00da01ac03481950b0e273c8db912522ba231485883af136a103420e8901242d26d6035806f224a00dc177806b00de449403691b701e6037406d80cd2756468c1a482f521de0b3485a91d3013e4e749d39216918b045401b88c48b0f03ec00884c509b2007c06d81bf075e01bc03691b70b0e0c5418792172206474a2c3c06b00de449403691b701e600dc06e80cd05de4eac8d1858711b30ea41a44587859a0bd417690b5216e474a177c201022a03cc01b88891116223c98c92fb11b226d409b82310c0a17b43638586846b081407d801101e6036c066806f00da01ac00f8015039207640e589cf236e449485a915d040202cc0df82cd075e08d49bb82ef2346474c9d58255061e415211ac01f01b606fc1d7806b00de449403691b723ce08d49eb93c51112485c9a991031f9a474a4e7c4d901f522f62fe8486914b1a2c2a8423580de007c1858315061e477c88191c284670a244f8420584660804035806f040a449c07d80110db201ac03780f3006e131406f80cd0b7e146426b911d00e61504445907b112e229a119c0fb002203cc01b84c501be036c066806f003e08cc2df92130a3208d4452885b0d321a2c29e81c10f5e135c06e80db00de01ac857911d22ae229c08a93a7113248449918186914b037c06684c50b13484c2df854310b508d606f80cd098a16fc07d806f002201b411a90970a82135c8d8423580d601bc0369105022a037c06685bf0a3203cc01b88a7046a22642f69323136a18142c3d1d10c8d10ce0ec93a3114d08ce21982328a431b7c7f8443381f60044079803711ae09c69a5807284671b1c07d80f30462036c0e4801f00de004407d82330f5e070434381d9098a216c29f84d7215d08ce0e480cd002a02d434884c51fe103ee0378069002213140359049200e04542908191204608040ae932311ae08cc07d90630dbe10cc076827088671b7c363806900de01ac803820104620764138cff11fc103ee363806900de01ac8038201022a057499188d701b6033400a80fb046207240ec81cb1fc2404c05a80b304e249d2119c06900de01ac8038011209214840c89023040204540ae932311ae22f448388b7098a08cc83180fb051208c40e481d908663f82144c6c9051110ce07d806900de01ac8038201022a057445e8907252601b481a80cd00be005405982cd086640ec5a982ef0b26162482089cf06162292219c0fb00d201bc0359007040204540ae932311ae22dc99d806d206a036c00f8089061e096445193850b0e0ebc11881bf0396404a119c06900de408c06f80cd0b7e17143ea8233086600f40228fe10a82415a219c519112e01a4037806b200e0454036903500be229c7f0854120ae14d45a99061207610cc57c4b53819a005405982cd00da01bc034903505de410418580f9066d229e0ec88a68467146497d889700d201bc0359007204604540e48aeb1fc21504119905695f3022412c887295d700f4453c0ed0141174e01180150d1e2be2290c5d30c72190c2e9852116a6229c46ac691234d22360ec888c914f13140118015090e3fca290c5d30d8e01a4037806b200e004426280df00460054371902304021b7c31c864316a616bc24388a720ae3f840228feb15d60764076871904621bdc46a8511112e418429080a096a728f43ac8a38938703b411a45d3898a174c90980df019a16fc034806f209218141d689c30c8d2d3e38c8b139026180a4e1ca3d0eae1d445168a3108fa432a2e9c06900de41240c8902320c6174c3648a28924b1f143a245d3a3a20a245a98759124a2d3a008c06f00d2174c4e18b131fde062c7fa400b8e520c2c07c800b0956003400891229627270c2e9806f00d22c4a7f9c06f00d23e767ce905709a6418a589cb1320913fc642d80df019a151445385c09fdf01a40c584c91fe53fae26280df019a17043cc8aea9fd301ac0349005098e402a7cec4cd1f392bae2628aea9fa701ac0348fa9899240124e1c4d713852d2636f885a939b136491049c380de174c26891f903164392325c7992195174e2e98b490c96134403484c50046005424385ff01be03340358fe924a218247fc85bf1f522882325c9cd03163f4c2e98b49139a134403485190ace036c036806b00be007c7fc8fe91fde14f429785411fee10dc39489c31272250c27d86490c963fac0e08fed832207ea7e9c4cd169301bc0348b491fa643ac26c8ff49fa7062c4e64fab854a48b25b7c06f00d6204c4068626969313145a486df16dd2d2626280df019a16fc29e8b6e939b13144e68b4916df14fc42d4b4980d22d245b784d120992dbe2668b4980d201bc82484d92405273626285d300de008c00a88590bfa121c348853d0d1614dc93c89cd09a243749019201229a) (ReplayFast.packedGroup 6 0x4de349861681f700dc07a807281930af417f401180aa02ca005c06b00d2002c2a080fb002213440c88ffe802303ec2688227026e002c07d8011025e131406f80cd00d601a4011801502b63f540ec82550b7e03248058487046617f40fd42558022002c035806902b63f540ec8227026e03ec09784c5041a08cc805921310b614f47d4420d8d3207ea0adc069001601ac07d815b099a402a0adc06900d6131418a8fa8826f03ec2688137001603ec5a484c50a7e3f4a09bc06b00d2002c1879235201503260358fe90996133c89040c78d2a180a060c79f2485022e33a85cd0be1002e07d80110a820c3c00580c1099a13140c8806900460054064848b091217f431c863d018e022c7f2854910b5022e26281910192008c00a848b0c7218f431680c7026e122428c811501be036c034805f062a3f8c7ec808b0ac210dc12a82011fba03e41858521093218244a18fe704e213ea09bc06d00d240e418a8fda818f005426280230912146424585ed022a01b4034803d018e270c80b40c7807a025400a84c50046122428c811501be0334034805f018e409c81285c50ac210dc3ea813702b6406c8838289041e081c1069029201a407c177886313121cac815415b80de01b43f2873f16a904de185831720361f9481540c983220454262806d00d2017c01180150192021401e815b20d240e48138561086e08040ec80ed018e146424385ed0c7218f409b86e311564c6443782871375056e06484c503221d0c28c853d08fa22f40ad4433a0fa1b4a0adc03d022a01b4034815b0866405a0adc03d012a0454262806900be031c80d9025220e0c2c2b084370512083c103820d2052403480f86d923a2191c30282ef1272056a177c06900be007c44b8af9014240640e491028513017c063803d012a021408a8069003e4c7c24c8383112e2be480f80a1203207248818fd6818f00f40428115040203b406388a68193064408a84c501be036c036806900be032418a87431fc63f647ed85190116158421b820104aa3f7407c830b0a421264302860912863f9c27d86d904e319243624255898a1d0c29e88bc819313140c8811500da01a48349039204e3f942b08437040203240ae88bf127e056e39484aa819318140ad82710c7203220adc271019a00548e8864708fa486405b40c181820054262800b0046122406f8511090e1e4c2fe885a8183131400580c1061e15040c88011022a03ec036806900be146429d82ef04aa0a2481c9027040207640768aeb018f226444b932309320574063849502b50a26008803d061e15040c880f124520804144888c84ab0c3c07d806904a90bbe034808504ab13347f240c18a5e1d0a005c30f0a820644008811501f6131406f80cd00da01a402f87af118a0bbc0058255040203042df85190a6a1324819903f1fbe0c2c07c81d915d6225c24c45898c4e191a060c19105de095408a86c70db218e44398431008a03047f58b488183080403485190a6a16240608567111a3f9a2c4c06d00d2017c2c4902f02b63f722c4c201022a01b403480f9111a3f6c2c48fe690e708040368069206640fc82e830b01f218242b388a284ab01a42649020801703ec18788c505de1ebc2a0819100220454036806900be002c12a8561099240cc810903f20a20c2c10080f924d5095603488e4801703ec18788c505de1ebc2a081910022045406e806d00d2017c010800b204a40dc82c9043040210c402280f906161264985889710e62be412a903d205a23647d882c3202a0ebc0e590b091b30b3417882b31fc5148610080f91145002e07d84370ac2150418788c50f5e064400884c501be0334290800b11b216fa005c19100d21b7c36c86390016080410790288017216c21b85610016236628c84c900da01a402f90332042056c7ef400b80da01a47f59033204240fc82e860900151626107860901f20c2c4514521898a148406f80cd0b110bbe46c808b00d20bbc29a88e589924162177c4c501be033417748d9810a01a42648fde893322dc24c9398918b0c3c7f946e3822a228c4a0860511561b8a24cc49902b91ebe187854101f600447f98191098a037c066806f00da01a43d787e70fca1cfc82f88bd0dbe48542df92790d32150c7eb872513f122f686a87af898a037c06685c10b8a1ebc36f92748f5f0374066834c8e87037c0668023002a16fc31c84868dc704dc2f686468ba7106c369858792e224b22a0c069061e1504931904c8a8301a4187806d206203ec26280df019a15042e291fb0e5228c20adc03d010a045410088a701da226444a932310ee2504143815a8a831b8c034806b002204bc0ca43158a7e037c06685410b7e174c42d430f89a203ea138c023002a151c45e41d7841e18240ae40fb80de03ec13889d101f601bc13881d7098a037c06684d9240614fc37187430b7d09c60c881d6846b0ccc1eb841a840b135c4e641d781f6004403781d722f608148b98271046a01bc26280df019a13648c582ef8a4216fa11ac06f046909c60378037212203ac17782711132027c16680dd019a2362138c06f212203ac01b827085df01bc84880eb00d643fc0369169006e07243d782ef2302083418a93c485df007c06d81bf075e0374066806f083a440c8b7939f00da01bc8b48259061e03ac9a19384840b0044037806b03ae43fc08a806d22d2))) (q (ReplayFast.packedGroup 6 0x24ac4c782eb053e02541e481fb07ba089c20b51eb86d210041e551e1853e477e1b48401079143b642590eca3a725cc494841a9bcb208c4138de4a3873e643c48d6ca37720dc1444f8d9f1a3c843c78d6aa01310f428a4f8d8f0e1e2469a4efd9dfa1d4c3ac8eda9dfb3e343ab8ee68a573bf42954d5fa0121e243c28d5ea0133e343c68d6a980b3e346b590090f1a4dba0efc67f03bd2e5e602878d172d46de18d87eaa36346c433b86731e2146c67b5867d1e0d468e41f918b8e0220628c2d1851ed619e460051858ce619fc5fc518184e20f228b7c3cf07960c8c162516b8eae31728b4d36b2595104604e8410a2cb20f440c4f09a2b23b425cac77f0f062e525edcf090cfa19fc5ed4b838d0a2e0a784cf090d0a2fea8aec6890bb6016c02b86029de31e043bf8ef0a2af36cc3398db49fab174469d490b92160e14142873e97cb1e747ea4be397c619cc33c8be497c73cbc33f8be2a29b497419687ee82b71fa40ad87eea2671e344b951258cea4492896c5cd224f172c7a94bf38d062fca892c45d1fc1448e14b8744a0c34184289512187ba437a88ec6750cf63d9a88ac78b220f117485b4bf38cea19ec5f9510580b6122a87fc197053e0f3a876c5cd216d43ae1eb9196a1cf0f5c4dc4f018cea1a0433d8f0086ab0d541e750e58b6a1fba4c3c29f07cd14ae1fa890085c711743408983130e25e44a4854105c614aa4e3c783138d1f5e390871b09021f5a86ec3dd25c5435e115841aa1934e5c3f850c7902a4a72861c83f073519963328818a16f207c86350b5812a0baa853c1030fdd428e2d787e8a12f16ac3f45091905e2192844c52b21861c42843c05301710b6622e8781103e26e44ce8bef129225e429582d90a81250e34689429ea311247a84d318efe34c2830c0e501a6418283ec5b50fd141ee04e82e8a0d325e42a05067865a160c3f850638ed61d0278acf150f1a1e2c69a4f159abe1e3c78a4d318f061e046985061869240f282fd24705d1417604e89b9129214aa5eccbd920ba2f4c33e8be4a0bb19fc3428eee97b31a0433d868317b1416602980b4a0af2fb43428ef8a0ab08ac9965053865a0bfa828c8d1125e08ac1ec83cf0792065c1ee8411082e02541968300a09f1e043bf8f18a0970f74209487390e60e1281fc22b200940f62b685790fd940ee2f481bd0cd140e696589a712ee25442f785f0a06b204494c5033880220ec4344fe78f023f9a499c9330bed40c641e873aa05f110c2ba851092032404434502d832e194a815c8490dd61dfc8b55029889204ac946851692bb25744e8502790722062812c8310e89408e3a88ccaa043145c2b68554a03f4aec32a501b8ea61d5477450198456405e1ef8246a02b002c574501380162aba808d2c1077d4036412919690fb257c43e500b930a0f9a804d2371bd116b62d680e6a00f178c0185005a7224b2a1f3c77f07cd3ffe0cb828e9ffb08dc0734ffb8896145a7fcc4011ff1184e34c89a7135e25444b886129ff320ec436498992ae25f23fac9890fea1fdc3b291d70ca926264d088ed257a26227fbc8370e89114e411845313b13fd623990ca9fe7113c38c4ff18732048e10c812303813fbe08785c49fd720dc39d4efd87ea3bf27f4cf5d0a2d3f9e37688ec9fcb08ac6074fe38bca20627f0c5cd051e4afc2f840fd81fa4eea4b5d2bd12d53f7e38385f69fbb502420b4fdb931a260c3b24e1d9c3a2742123c247246d3f66240827f0e3d3f5e2d5847309dd3f561a187ec91db21244764fd3845610ca7e8c77d1f213f3618c83509f530c943f749df8016277a566c00b1599077e11581de9f1720941f54f1784c60c841654efd90d621a441b86e29dc720bc4344e3190921dfc8cb4bef90921dfc37588ec97af3e643c28f8e83c319e40f04b558d262fba002c30d00092d4e34290a28e5b186c396411b8442046a591c3d3225908be10e822e8a831dfc2a042ef87aa0bba064c79701912be60328af891431a4445043118e923b8a159c03d056506663cd93f881e303c40cc42ab86220aaa462c6891189229e01e88a695d71a649414a6f8d2229ba4f8c77f21ad27663be8fd093a319ec6bb48718d1a21c2250c7990941234e3c988d2939f1e3c8dd49cd829244da4e1c84d13b126ee0248efc83df08740f7476b8ed648ea470c32111c126d628985110bb610f43014989900a19524a1c1b50cd2205c1e7437f8af618541bf49398b221b32480c81107912396441923c91b3092489d48c5836a0c3a45fc25b052d0b9e92382e6917b0da41cb427387da48aa006c7fb0ec9001e1fd81a28003001c000800d04e5228e41c8866912f096c14d445388a64b2a446c6f70f261c6a439c8090be11ebe86487728e87205c1cd472b86c60f2a371c579064a1db43e946d98d7226da29dc6750a7515863a9874d1c61150622e90d68a7f14fc2a087870f0a3c522a0c53f1f1a1e2c790453f8efa1e043bf8f168a771a0c3408bd689331d5424c45358eaa1d3c3ac8f8a8a4320fc37a873a89f732143a68c7e899f31f424cc75919a1125622e845b18e510de3a387550ea63b9218bcedf21ce3b6212ac03504a909be07f826e862b0974141430f8bb619a2185c21d13650bbe33c92e68513206499282878e0200c2138c26323c10956075908900e500fe01f840a84671e5438185030ee1056e1a4879d06a1) (q (ReplayFast.packedGroup 6 0x36b27c0c7f71f020d8c0a489cd06f6412c6794f818fee0d8c7c08149139a0dec6c3904ba53a209c0cb83eb12c24d7a7c0d0291dda3e349c087f70b9a212440d83d721a249549418d9b0d3e18cc6e547f7a0521fdc825929507ea0d740cb849b1f0e3e147b58f1126e20a7c27b8963130a1d8c4ec87a715d23e02825c7f720524b5c82552ab8afe1b12825d3571f1a3bb47c38d5b1e823a2440f833307ae25cc4d08929257a4dc40cb904b0e551fde3fb92ab25ae3de2955c7f725560d7465f53e1a7b61f4c41b927910324ca49efc6210e814f6e45193d58d8a21aa955c8490fee0d8c9d7931b1f1a40a477692d71e0e355479b8b411ef63a0c2c8881f269a0e243d387a902923dd41bd88370e7609e440c844525e51fde8148eed0fee4aac1ae8cdaa557212c1b18f8d20524b5c7a48d6d1e463a6440f92ab07ae05241bd826d24ba4c0492447f786c64f143fb538f8e821f4a574c83710cd1fde8148ae90fee4b5c6a247f795d24e3c42583631f1a40a477692d71ce23be419983d7029213dc1bd929d032e1fd414f849b07ba104c92e89290fee257c92051e986663182574cae925ae30b2574c81f271e212c1b18f8d20523bb496b8ae923d2398c19983d70292215c1bd88ff04da49744c7930187ba0a7c24d51e998e23fae27b881f10960d8c9d7931b1f1a0f5c4cd89a1089e4af497f935f269a4c02574d38f25ae40a477685bd192e207c4258363275e4c6c7c693810b22394c574838906664d343d387a9069647a477292691fd547a627b859123d14e3e814938f25ae3d2a9c7c363275e4c6c0a492d706f62db49c78279269a1a7c9798f65279f178c81353cb80162b9a9e3c83d103217242f285e30be6496c097837a87130ccc1eb8388a77f0f5c4d0925d257a0f749df935e90fb19cc43e864ea78b0ea49b3538f8b9a207c74d8d6f27623c92863c36326364ebc9a68799218e488c9c7871aa78715dc289538f83624e3a9dfc1970e553ffe2788ffea77b3cdc7338d3d103643444e68db2a76b4af432853b187ae49529d7c15105020dea9d6ca0b0f3207a4474837b10321be492d4d479ce60f5c6a353ab92c2254c04553a98b221f7a9d3c4f713b14e8e23d871c8987064426153a18d023c3a9cfc33318cd4e7612d8740a52b0fd494a539b8aee14429cbc45725454e3637a938ca18f1e6499b90c706da0dbc58b53958f8216943f45031a0624e4e1948296926b05a48c0446390de24d4231400d89ee49044b0896307d6261400653918dea1c72941c84b20523bb48f5918123be065c0d686231f1a26e44b293750d3a498e9319282a71b12c481843558dda3f9c43d829f06a94e2e34e8868a7131a74432502d8f321c82780c69d20593bb67808eeca70720e493c53818b9a13dc22b858d270217c29a0c5cd19c633c422b858d09ee4d049c0c527128e25529bfc82726f54df634e9158a6f71c1c04552a5a54a4b2a9bcd3790f1e1e046a053799dea1e0c69453758b9a26529b8cf1126663dac9208f84a6df07d40fc8101016d4da627b8fe0a6bf17349205359803600bc243534b92a225cc425880310924d2c2f85357909621247b34623907610041b4903303461f043b586c50c4620629a8ceed267e3bbc7978f3d26a213dc3fa4eeda6ae19f43398eeca6af3bbc33b8f2ea66f4cdc94e871a9f871bd47e153559d3a19f47585215a42a1e043c18d2c9e1b3c343c087831a5d3c36786878f1aad4d3e9a78ca0a6a33bbc3c08f3ca69f1d4463a534d8df61be4979534b9e06115c76448718d7221c29a2c3d713394d0e0058ad2a683022c2f8867b1b9d4cfe42588491e654cf641388231b714cde40a86fb22dd4cd633d86751ed54cce7b585cd1e81461e0468093019603648c353318b9642da997cf3524963caa7f0c6751fc14ca601585eb24a14c8e3398f36a63b12ec39f531b811e009c8b752e38ce64c4a814d029090611bc23e869706c605541bc837b04f2064497153178d2e052c939913503f14c4e925869f10f94c46289930d8aee15e484850298d2e282c1b1815506f2180c027837b0bba177c2ed827905024a74018928d205203340c8863b0b8a07ec95380b6a60b1bb43d48760a5ff01a403780cd01be4bfa980c71d032e4a7297fc5c309dd4be610a81f4a5ef040c1a643cd811e02441e645d98bb2409a979d2d900624bc60d8916ea5df1a7c7b252e79aaa492c6a552e3809e07ec0fa91350362033401852dd9ef21a7c7b152d986da0dbc018404f811e013a96ad2cb25a3209c4128d7ea52b0f341e5809110224a5295bc0e501a60d3281ad03524f14abe1fa8428a55b49049258efea5573e641998d6ca553212c4248f78a52f212c4248dd2894726c42515021a042154a94ac3f525660f34949c32510cd370e41288271b8546061b48401107646041cf528f81ca1b12941c3691ff2100441d927d87921dac40c52638802498a93cc3f510d149ae4d092bd2481498e4078868854719f4151525186da1bec40c523b8d3e21f49154f8d9f1a1e043c1877d1a6d48d62c8858d1d9548a62c8858d1dcd489e9138f770f06354a913c77d0f1235428e1d1c30f061df46b75221a4421e043c18d38a44335b43c78f22a42f091421552159aa21e3c7815213832e4902863c719218e1c82908c7410e7a48162be84ba9feb1e7c7fa5201832e195220bc33311f6) (ReplayFast.packedGroup 6 0x4b2c4d3895113a217cc40185cd1a8e1a9a8abc1e91abe29041b192d7139a05241bd929d032e06b48ab83dd0936097416280e5064a4f528abd33f103a4cdc99793409cdf1d4c7374db1a2ae36cc6d88dbb1fc2339a997d237134e257c3a9932ea683455c6de8d7d094e339a99bcf371a8a39c47a58673094d4cc60da872b06c6439c430889e92eb25d44f853298f860cfc90b80e6931326242a0531388ba116c7504527931227c224fc49f0a4d422627b8efa85b3212416c42db85b6422287fc9a109ee4af487f52f180564bc287fc65521fe2fba95dcc8d0cee32d273dc4a7198d396e73d89871cb54a0e057820ca4c734fc1eb8e689e2b1dec92b8f14a45720b44c6483588ba022a16cc4f705b10e9641a83a4a3c304bc9b9519b8b2210ca43ec69f10f940a61e483dd094d0e26278833307ae207442b88ff05d602544c7899f12f627c43ae844f20520e226afcd5f0efa1e0c3bf8d60a2af19ec8ab511b8dd61d82873d11b22dd051e0a380af03f13cd633d86731e69431e33d86731e6141a633d86731d5d412e42588491eed3dbe42588491edd40a62c1854c9fe71d1c7274feb933e1bac8cd4fe1a49625944544f81a58a15fc7714f4d835a023c34c859d1e9a41d20b8c17102ee07d27a6c0a90a9916b62bb86c48b3b16742d64efb851e37968eb875e9b07100c96283250935350e9d593749a6313dc2934ceba0d226724c3c4f708ba022c7f08955032e26144c383ce98774c942444b6f88ba4cc2598c45d21d92bd66988f14956b45bc1e7802b156925d695e8974956b00bc2f5826892fb212440f845d0a8225f44bd8957133e17c42e58d46955f00bc9944a858652003a53ec5b920e925260da894883d307a4520c1b506c6252694e86dc915321243c190e6908b4aec9254453904a0fba0f4d3c903d10b4607185be83d3114c5058363108a06b40f4837b04f21fd41688cc52052114c1b18845035a282c0f4837b04f21fd41688c9d2052114c1b18845035a282c0f4837b04f21fd41688f0d26ae06c49d7931b1dda207c4548d4d166239ec9a6925b14820f5c7b5900d279e3d32454cf0d06c6282c42281e906f606c40cb91d1115234bc6ad800da6be25844d4800d246e0a7c8ef8cea9153207c7868363275e4c6c4548f1115ea396c9a6925b07ae40349e78efa9153207c9af896112ca26a44dc83d71d12003491b829f23be360a3fac3f509362c6416242d1a0520b4465182d108a640a4776881f0fea485459c8d511cfe290445483d71ef21fe496589a7218e4d2a3fac2d118521fd43c78c928feb0b4496b8c6d150a336a168c45320523bb442482d126f24b5c9de87f5205230723fad029190e4b5c814937906c621140cb852906c64c6c9d78ab5269a21140cb8799218e3914474858d204e4c4c732452989ee21241eb87f5053e126c1ee85291036329a294c3d712e626844dc925d12524af44a482d321be194c364852885a30b443c08a6b8f06306a520c82f14d50b4642482d125ae290422990291dda22a46104a4185a23192454c3d7103e29045a088a921a229f2520c81f12e6269c1b18a0b108a07a41bd81b1275e4c6c3cc934d24b6431c38c88e9089e4c9481390b71042172c9658f5285a321241b18453205221140cb8eed05a2317c60d83d706c64ebc98d8799148129ae1b1884503624c6c86393ac9483207c4d090ed257a113c9ba924b0e321a749a68b6f15dd0b461b18453205221140cb8eed05a2114c1b19029108a065c8e8935f12c226a47768a6b218e29944549237148129ae9af896113524e046939237001a47849a042d19092207c9af8965137225844d4938109ee0d8c9d7931b0f320b441eb8aaf218e22a45359237158d2abe557934d1fe63f82422c799266d0b4627b881f10920d8c9d7931b0f32282c9889337032e07ac7f0935f089e258c4b28719130a26e4373934d0eca033406e82d105b60d2485047f78f4e1a748484453a0520d8c61d8453198a114c8148c9d08a632d42298c8d20523bb43fb845326ae21147c68c2326ae206c9cf93bf18cd32ee2f1925a908b206c1b18f8d1e1e356474383d713424af49af819723d64a746ed837b104e04bc422445386c640a42298c3ba52a0fd40d6849b04e22c64162802f04d609741bd81e508560d3406993e09633039419293da801b173400644538fee3e348148453194632ec6148c6d150b212c40d8363275e4c6c8148eed07ae43444dc899d25062a144ab83eb269a20946f293c71b91114e3fb8f8d20523bb442484531842319440d90d1139a30ea229cb190fee3e348148eed08a6321c8148c1d18c2164427b884910360f5c1c489a10f4e1ea495e8759194248ac63a938d1931114e58c87f708a6306c27b85cd0b2221f434e926306c605241bd929d032e4d7c4b089a9246e304a229c7f71f1a114c4248c5f103640a477683d721a24a0c61a445389ee1fdc58c859120523bb491d84531a860d8c98d814906f64a740d88c6b18c6284492d86f5279d350e8148eed1f1a4e043fb884910360f5c7f590d1250630ca58cc8490fee206c7c690291dda2c647408d5321a227346ea4b1990921fdc40d8363275e4c6c7c690291dda3e0477b8b191a8613dc9a689731342269c95e922b1e56409c2e49241032e47ac91b8dbc9f0321243fb881b1f1a40a47768f811a6e39841eb90d12506)))) (q (q (ReplayFast.packedGroup 6 0x33cc3d58cee85af354c3d587491a9d0a3e0f482cf050a126c14f872b035a065c33d8871103a07243c6875305ae0f5c3b283ed109643b44dc899f08ba1154230870f12ca0ce417482e5051e4dd419886a1014213f4498889487db3ddc1f68a828ecb0f5c3c6867b107220744248d4885af0b3c0f482850ea61cac0d6849b10e20b5c6bd8e9707db188c8c042d78ea60d8c43882d7130e1d243b287ab18dd0b5e74087ab0e9239f2142c87108020fb43a982851aa233c46b5923721b2269c69a895110690a16200875307ba0d8c33d88390e921d5c142898705ae34dc6728d33104e1eec8ac83eb1a861a744b0819726e90b5e2008403080a0d8c98d883921b2297c6798d671a4a209c91b84b10b3a0fac4d38d2b12c225440cb828f26ea022c278869d089e0b5a142c7570e9221c46748d531a9e346c413923721b21eec25889a7134a34b439f895112121174142887287db100433d8871103a1e343a983ed1af60f5c541884b21da4344602845d21b236aa541c78d103a374c7bb923721a243644d388031e0625445414d7b9cfe3a5c6c290d9104e397c22e937a87db1d4c3c6840106c619ec438881d10920fb41eb88a921a2255c4b287490b02355c2e685f3025e0dec94e81970ca21a7462290d922b236a26abcdd521b2368a2c0c45d071247842fb43ed8ea610041b1887110721d2463289870b021d946a1819718de43648ac8d7b0d3a209c1f693749a870d8c87383cf102609c439e47659d26436472e458186c621c463289870b0239843dd8e5c8b03436463742d79e9a1f3c2c042cf90e220e496b82cf0e56126c0cb82d71ada35543bf86eb0eca35bc86c88671a8634e23b2c83904e21d1c3aa8d691a4e12c4831873e85af0b3c24d829f0e56065c96b8871255219ec41c881d0f1a1d9416b8e991ef20f5c6a6c5cd137221a44b290c085af1e3433d88711072207416b83d71a9326844bf911b1a8f1e9c4334d438f4e42223b2c871255231c43c6849b053e0d8c33d881d07ae267c19c8765131d2c064c38d38859f4b5c1678c2c85c71b0443242cfa5ae336c3c683dd10e24aa41b1867b107220743758d4305ae0f5c4548973133a26844cf8965125225e44bf833924ba437c167832f11da446c3d3856519ba4364432869d05c61d9613686dc85c71e3433d838913e20ba416d8b0108c23e6c9ba42cf903a1e3433d83d724ba0b3c1c48cdd21b2325a16dcf7b21b23c1a16bc6eb0f1a3a0c74d90d91cc613dc22e82d905c61d9416b82da9a871e341ee8871255219ec40e84a718e134ae1b190e7079e204c138874092170034438883906c64c6c4858befa52a0fd493c81ad10ce126c36087f5126b49f4192876b04e200843109329271d242e695800d10e2242c77690d90ea63cd2485cd2b001a24d4139890b183a126c14f8871103a350c6be8dbb1b660f5c5f784f71b3e43643a98dbc9a8721c499f881d21a2318269ec95f1302194488d8d2f8d3a1e9c436490b983a30dc651881d10e209cc99f8827232e209c438836307ba326c41c83d71a5e172440490e7032e1d5c7378e4521b21d2472a8e6b09ee45643dd84b10d3a242c4af86529a5f0f5c4138d2f032e39bc86c8e5507da4902697c3d70dd60d8c13983cf053e48dc4d389810eca13dc72a90d91cdd34ae96b8ca699d70d8c94a83f524f2065c433849b0d3a1e9c93e829f0b92446c8eb865094830d8c36e497d8e92330a422c29f0f4e1d82006c00d0a530d8c9e24389903a212467542738f1a1dfc6a0400d948209cc9ab8363103a4b5c1c4852921b23c3477685ef12fa27340a48dc3108a0dec94e81971e1a465c1eb8d57001a34ba4bece5b1d0917be7c28f6b1ab63a244be8f108a530e24520827326ae07a46af85290bde27346e18d2b0cea34ee3a98f689a5720748cb83d70ea63562422cd4d21a2373a2f7c7531d0d14a61398417a5ae33221c4ca4104e64d5c1b1881d1e7a498c7938f2f0efe17441c48f3f21b23bb487f8eee87134b5c13987531e8109ce5208363103a4b5c0f4838921b22bd47768273139a05241bd826d253a065c20b8845255214a42f7497d87ae0b62294c529103a1a7c9258d4312ca11744dc83d71a7117be7bc897d1e0d105e7768363082e4b546bf89a7104e25dc4a88d470bde17c422e8e5908a6395a422cd2b252e36042298dc9130e3682294ceff130e3d8a139ca410712436477681e915ea0d8c40e92d7267e27340a4837b253a065c1398db10a5234f48689237108a34ea69ed0d11a7914a679b8d451e9214a477c42739ce239947338e6d1caa209427b8272871329041b192d703d2357c1c48eed139a05241bd929d032e455c6e08d49255232fc9a085cd255a4b749ba4dc19cee31c26a4cd491a5720744138d47025e0dec136903908ba3704425845321a234aa6e0cd2d1e06212486844179d063a644c38e62871307a46af8a4106c64b5c34c9157139a05241bd826d253a065c1c48e77082e352694b8dc0882f0d8c1bd929d032e09b433d881d082e308422987531a91105e91b89a907ae434420b904a871319ec9548c71197e4d049739375051e492c96e83891ec94d0640e896513720f5c6164dc18cf620746c084530ea6372a6c0cdc119d20f5c8064d7f9b02114c6bf4e77a682114c3a98e76a6831d4c740533787ae502486f532f9aaa129c7bd4d478cf6) (q (ReplayFast.packedGroup 6 0x216c55a89650f4a065c0d68ab8850b2c3c7388ef907ae0a1455a4ab98ca21a742c24a6584ae2bd44a48a650c464aa479b8f5316de3c1a532c6430019294622d8e9e8b0b1a4c2c288648b3f17347ea4273905a4f4a12bc25704e5147600681ad082e1c0497980af0a3a1ad411d8ffb041a01642cf451d90ca44ec3e7823a84af4f1412b44fd8e8e3d1a12bd0d909fa20bc41b8b0f04ae2db43a38b6484af20dc41790d914ca2b1c0d68197001a4c6c41b882f24ae1dec86c884b103a29441e4829f04ae3e6474d88a907ae25944cf8651130a1a7428e911a84af212c40e8ab907ae0ccc4b989a112524af420d8651044e1a74435913b064a095a587c5cd0ba23cb2528c837105e495c3bd90d907ba100c4308a51082e089c89d4ac7906e20bc00692570ef64364425931b079645bc1ee8403080a218401084172276089c5288a659ade1d1c6b44a51903a4cdc55c8e9a89fb003492b877b21b2212c4a492f12636207455a85b114a21fd41ee8b39158e299458783d709f92ce6006931b25e2252455a85b10fea100c53e8819035a2c2c97982610db92c2e992844b0b3d2ae63a38e9494fb054405782430419294600692570ef643646c18a5f00420b141e483dd0c7e002c9e58a49094e404a139c51912920034978931b05b62ad413985b107ea1fd693e886684e7252428c82db21b21fd440e82730042037459c8a5115722cf4162884920510b6e41782cf906e0b6c3a38f7484e7003498d92f1129220743fa90d904e616c428c8a5f1d06188c9548f7905b63cdc6aa8f5311520ccc4cf85cb12ae474c19c8227059d297e40c81ad12924c6c0068d8314be0dec9448283003a016c2cf930d0a2d297e20b815103ca44ec35a863f1ff61eb42cf45b1835a203c2f58023264a11242cf840325260f222cfc693082e15340f380a922761ad407344178b62167c073427387962ad41ee882f1d064aa4997400d882e00341394935a3ae4902006c36300190a160cb88c483d3206c806400d926a0034142841703d205541bd929d032e18b465b8453195524d600685db26610a16142841786c6105a485c33f0859194e3af91d70ca52316424867724d51d9641e8819050f1bfc143470f8f3611c49f345efa34600c220bc5ef198a1d94324800d082e05541bd929d035a1c3a20bc7651096192420b877f0bde20743a989cd1846331c6338c3d21b24aec868489588d6180a3b2c5ef001a1d9465a487380b6122441ac02f0505105e2f784168feb489c86c92148ecb06d41e585db118a218487345ef801a05541bd929d035a06d438785ef02aa0dec94e81970eca212c3398453139a18b460f8c390f1a20748688c628ecb17bc0aa837b253a06d43ab863b18f117be0aa837b253a06d40d685ef0e1f1fd41fa825d079117be96b815506f64a740da92a904e2065c40e85ef1ef23a646b6867307ae268495e924b0c5a3d8a2f7d2d702aa0dec94e81b50bde19cc65f46239d060f5c6aa45efa5ae05541bd929d032e17bc616862d103a31c47f08cb28bdf4b5c0aa837b253a06d465f43ef91f224a21f6c5e30dfe459216cc5e31f9109c63c6877f1ad90036006827104e707a4660427185b200340f48273252a06d40d690c707da0fd41b1849b0fea09c412e826b25220dec1d0812f07de255c4d792cb10422094411882724f2219c93e8ddd27be37121f7c5f313a217242e690271e9d0fb60f4800d04e64a540da8f31218e06b40cb83f505b20d8c24d87f504ba09ac94883a11b6e209c91b83ef134e3ca44af8839204e49e42e490c084e7003413981e9184909ce16c81e9001a327c33d881b03d20fb47468f1504e63dbc86889cd1bbd09ce0da827323d6255c8c48dde84e70d8c0da8871253a09cc7ab43ed8cf607a41f689cd103621243c183d7133e0ce4454896512ae267486883630bde37442e685f3025e0dec136929d032e4d7c6d390d91bc2263c98084a68bdf21c47c58dc487db07a463442d9801a0a160f492d719a109ce1bd812f13a100360068273107249e43609295035a023c1fa88a310e20d8c3fa8935093509ce1428c2304e60fb40068871050a4d5c41c881d0f1a0b64395819718ce0f5c2f78f67223a35322f7c5ef0cea3bb486c8d3a8bdf1bac1eb849b053e1e3440e89a112fe351c3b042d990e24d5c6338cc507ae0f743c6881d0ea617bc86c8eed196a0b6464645ef9ed219d473d44fd903a4972139c3ed001a0a1441c8b0b161a09cc94a83f524f2228c0d686c1265217ba139c28524c609cc69f83ed001a21c49ab84fd0e56126c0cb829f0c464d4227ec3631cd221c427e8eed0c4743642f7c7531e7d13f6201840507ba2c2c40e8749094e3cec79f91590f761d5c360914d14fa3ac21f6c00d10e20a149ab883925ae3e147a08f6b26664cd43bf83ed19d64b5c7c286eb0efe356c40e8e890e56126c0cb829f07ae22a44d0896512fe1944697876087db0a1496b8f41001a21c496b83f51d120f747c2877f266a356c9ab881d0bde129c86c8f86850b0034142890a85af1eec8ac87eb223e1fa2167c78d0be617c4097870f216a0832142c87110720d8c98d8bef05090a3e95e9374850b07a41678285051e1d4c16b8d6b0f561d246b242d790e20b3c0f4828509361cac0d6828f0ea60a7c0cb867b10721dfc16b85cd1a7a1d244d3923707da46043118c2a87db) (ReplayFast.packedGroup 6 0xcee1a0833b01cd3bbe3438eee9e9b1bfc25d4f3d906e1f444334f358f323cce16b87aa9e631a049cb4f2f80b2121a793c10f26b93c561288ef48abf1f042af4f03884e3c0618f90f89deb0ffc1fe80e69ddf1aac3724e93845619fc3674e8d9d1a3e643c38f229d1b1df43c08f249d0b0c14181833b05953a063b988e10e8939fe6b5834c9cfb023404985529cf7023c049866c9cef058c1cd4dcfa5b200c409e81b10bca373a739c0ff016d39be37c846f0e3136f66de8e590d02399a735c6750d022bca002c0ef000939a633a90ec9cbf07cc7dd81948e6b1cd440c4e5d84920a4272dd3550cf61a047504e57907e1d02674d2d919d12d062418b409c1f19f40f44ce98d2e48cc67480309bc31bec13b871a9bab1bec6bf4dd38bc611326e7c1650259339e1408ce69b93096c55c4da3854a1d8a0fbc1fb03ee05046d14dc586c23f226e1d1bf238e103c8b64dc18f7235ac3f642e5854a0b92354c6a9136d36f633a86771ca936ee339923a9b7311bc2ee86029b6736cc71086771c2136ce339867d1c1d36c63d987729b571e3c3c18e5e9a9309746a44da9907a3f8a6d1c08f006136866d08f410cfa3be26d0c67b0d023c4216fd1bf05be46526c2c78f0b1a19f42194d4d812635326c1c14925c9360611183ca9aff1e6438d4d7d8cf61b4a6bdc0cd01ba0d2252ec1b314b935b64a4931c9aaf03946ab4d6b86320c7c3b94d69927a234a6adc31905850b4606782d090f3038443c4d5781a60d226a9c36306f1354640d919e9a9f086c9754d4d887a00c26a4c0e50585351e1a183049a8711242874cbb9a7632d665a8cba9a8316bc4a548ef82d22ae44778d3f864e0a6269ec2a51ad134ee1b091449a6b14042a54d33854a0ba2697c81b0f1e4342696c68d0bd206cc695939b0cd934ae3468a650cd214440d9928c9a532c3c8938f3699df06bc3344ceba07a144a674c143036204b40bc81f4980b1fc460287ea99cf496c633814106f133964bf87608f6310ec63344cd899a1ec265ac8411fc532a63bb87b90585326e38d88150df21bec1bd8c8b828200c2633c36506ce00c25a0c46f168130862f08a64980b15cc2df4befa08218248004bbb801628525b7c32905312db63fe85f09683055459c4b3d8cfa16343694b39a1160dec1b2803096631e049c04b0b87be0f441234b0382aa0df211bc1af046e07d20d5c1ab027a08dc0f94b01908217941b58818958f07ec0fc823725d52ae642092e8956b02c4862406782920df2000c0670001047e08f812110312a0e34b8fec8dc31a64370423f847e3ff20fec69903f929c627d8c8294cb1a343334a618476039c0538b5494bb17a4334499990362eea4c3c593246a3a7a1f8c3f122e926062f3851085f349fc17c84ff250925d62e686750c7d252641e873c9153124c24d45b1836a19b22cfc975248116062d385bb20e913f6375875e88c30fd41e444558e963e5a1adc7570ea6320a12bc2570c7200321acc5f10b9632a212bc52906c60d641ad825687cf10043d5435b94a2252400687d526361a4c4e6885b21b21dec22a835b07ce13f42308d3519e211749bf44618cea212c40e83d71662118227ecd511e061a0454143e78d26216c3bd90d914a2207442483e70cea261c60d846187ae43444ce8a7107d611844128da087cf1a4c42d877b21b21f5461084fd109220741eb90d1115216046ab435b801a1a4c42d877b21b227344a4881d267e0f9c6a0835b21a236ea1f3c69310b61dec86c8c9b07ce16c44cc43e79a52339c27b9237134e257c4c0875707ce345c14f862f079e167c9094999903a0f5c86888a9133e367c4b2898509ee1d241f38db9053e456478083ce88ab318422a8c6c88c31ac441c858488ab252463290d9130e317a1accd5f04ae25241ac435b9dea19dc799435994ca0d641ad86750ea63dda1adc359139a20741ad8753209637a48688d6a86b70d643a98e9686b329941ac86750ea632f21acc6eb10922734532881d001a072455a87530cae354c52e8a6119e6173491b89a712a2266404585f306b20d6c230845510df21bc9db4ab59092207400687530cae43ac6374a7d8b9a172c7394a658ea6329212bc36304ad188e22e862294bf1ac48ac47f58d56227a12bc2570c620032293c527011516064ab85808c7f4ed44d0451d801a0b3e349885a84af095c16789490a3a19d42d8c677190d147664d84fd8d02322a167c2570c7e0b3c33a84fd106e43647a387471e9513f658e8a5112920034978931b156a16c486c87f510323d2c2018b0b0a3a13f2167c51912920b3c4a48b4114a20034978931b14fa2ad42d887f51032100c58592f325121b7231fc949001a4bc498d882f156a16c452f863f268619d45664a5f905e297a528c405035a0f2a3d2c2432275188e22d8eaa86ab1174528428588061f0c4334257801a4c6c3498257050a092494a83f5085606b41e48319058a008442d87a50fc60cfc16dc6b510d50a1612b8af512920a1441782db161e2b1c4a4882f255220dc410881d15720d544c38c9686ab39c477c8f4707ae13dc46289a1032e0d5216dc82f25520b6c3118f3716de3d4a142c25714ca4b5c1428ac79a8a2c046b6428594ca095c96b8b0f10962bd41428ab99e923a6479183d7220d0a16532825725ae2c3c57a8949001a4c6c40e8693050a261c7318b031152))) (q (ReplayFast.packedGroup 6 0x4f9e2c886d2a7c30f4c73452b9a0de281a840ca6326ae420457f4e7d8f3e39f2588d39b16361d4c5884a87950e4e6a561d237257248b255fd0ff27012a3e4568a8f157e4d0c8378ac3054a291a55fc8ad151e02449ef8abf140e36c41528ac293bb27745618abb15664f2c54753dfa366284a9eac2a511d94f2e1529080957f4e6c55f87491581427e3cc89bea103024c0468091011e027484f908109ee066c5534b998b562e62522c8ad07b20f6c1ea8a8f277a2912599cb33012627bc57686770e1e2792576d3cb0d061a1433f8aed27a721d458653cb93d21a0433d89e510ea27ca839c6770ce62b2c43a8ad6966719fc33c907310ea2cca517ca37268628ba5a6d39b01222d349a18db1168e1d245a54a778ef629dc4864e7d8d2a11f473e51a1a3424e6a53dca7b273546968d28af70ce62bca8d2c6770cfa2cca8a5d1a52735273e8a589cf18354f1e9cd8abf0ea62b129dfd39b15461d4c5544fdd87a23f72735ce6b161219dc57653bda73646cc837908e9bcb13dc3c08de50c9d2e66049808d08e6153226dc0cb0c961e643f487eb09b62e6429e90d4a12f1e6c84b51e58cf6024c04685511cfa160c22791e4a76f035c06a93b588161eaa7b3c45d1ecd4eb606c80290f764c3c3f485b5097540ae40e902aa7570a947f34f61812602447b04ce59022205439d48f785ca0a9467288f6894f1e24253539fa69248b28cec08d01224672102c4d104094e6e8e88a3ea72f22b450751d38cfe0f54426822b23a54e3e3cf918708e639f29c5ca9f054a2cea9c0c8ad14d13f4e33f8fd2a6f7035c06a8033081546464089190a6e70a0c87c53718f4e3faa2ffc5ff091522b6048808f1159431e51b90c7054a283a9abca6316d20a9455452e5906e1bf497253558b5249fa3ebc79f0fad4d464088376a69b1e7c38c4b138d2a11f458988e6a69721243c0868512e5462e41b918aa32b00b42f38393232a199a710cbed0cf630025f3c67f0cf62f9a5d4d34b1c4219fc5d4534b8cf219cc5d553438122024c05f40c9857a032418180b5820602d213bc6fb04ee239a9a0c8490efa475299fc6b928154cde9488d5300ae3e02999c3db0cfe25ca998d1b300654cbe1278646a6532f9400644d581ee135298fc6c103394c7608287f0a63716e43f8439f907e0e7a329c78109ee19dc3294f81857a0b041414f0387560fd47c08ee31e064b120f7c3c703de49f2781cf03255d4c063e28772a5e71bfc40c505387a20f7c9168413053e414a978c2230d894ba642683d124b9099619392ed052e09941bb52e7864e003a897c4490cbe145a185c3930616199a172c3d305c91246248912ea5bb20643a2826784ce4b72972c7c50e754b76193838b052d4b5e930926506ca0dda96ac7a104fa4192960c7a10e353c062bf8f00a57720e43618868a56b15fc2bb82b09b0308746c05225906e1f1439e48a783b200f4076809f0f1e229a739c6870d260702024c0491ce5252e029894aa25f4a8c2e592b4a0ff174483f46658cca0f3a6d8c6fd1b61420e912912f21054ab63cf8720a52f1a5c30152938f660ac2912c1d9210546f6280844ca36b0c941654887a45a0f7c443508d9dea21a2394c81f0d0625ca392c729236a1c948de47298e521c9c9125083a11a072c841512f83a244ba935d26319a233743a38cd6a4c7498c667874d1995498e3a4875319a92a1e5438a3aa4830dd4216523b8e822a1439d522784d20b0a90dc8af027548562bb889a88831104244521384d2240a01ac03500e947868ea91d7904e20946c751c7819e038c2e051a3837e0c8600c8320a33f0d5c1dd5195843a06fa190c02d0911098e1318321052d46262ba844327f946069ee917786c20e8402b8378a2eb10f49cd50c18f2643027abc80d10721dcc7ab51738a0a0e4a8b6c6870d5619a28b4c3f109364c8421351658d064752493c69f124d16663dd873a8ab315642cc51578cfe025a867cc67006204fc1bc4dc9874620ec86748ef87460d846e488eea19f0d8487f83fb219e0e628a6c8130cd219b4225939aa28b20e443286b9226715dc28751278dfa1cf281ed03d0f6e1dc288ec23d07f2109288dc50d0ccd441e1d38241084943fe1d092e0a1f70f544b950f9874201ea876c343085543ae02d8d4c91df0e8c4774c218d723082328d2c10ca13fae40e8fea99271e1c64950e78efa1e0464a50df9f1e1e2c79150dd857e0ad400650cb842206fa14dc2670535431e048808d05fa281a135c2c7058609ac3b850c5a2ee45cc30490faa1831bdc3b950b5a1ba1fb2844c7b50fd5418e3da8772861f1a24187504187ba4e2a81cc6fd09bd266e3c3899a8873204440781b50872227a2eac1150baa1832814c67b0cfe279a49cc67d1271404e0cd924aa00311dc9114ffd8cf645a27fdc83900de01ac2f086b90c4d3fb6036806b102a20341cd438586ae0f7c1c24fe38f3a0d0c3f54fe1907e476226fc79709bd3f662c184ee9fab11dc8654fc98e6e2dba7cdc3a306f1077e1ec81de9b631e446d841fd816207f227ec77f09f916c634685b097e71dfc88d470f8d2a1c3a5f1cbf317c53e5e3d18fd891cf1e7c47342b381da0aca354c6870d5129763468a5c9bc31e846f04905909224127bbc81d2435153e031931e8a9b153c42c854c89ab135401d80749ed320748994f67909a19ec40f83d11265) (q (ReplayFast.packedGroup 6 0x42649fe87e90fd620e498784e30692219c5159037059a0f74969825485df08ac17743898f321bd43dd8837275a1cea172c6f50f7620dc26d873a85bf0b7c1728a1285bf0264041939b07121d5c2798749072610cc425881b01ae032c00b8091004e10348a58a17140e0a0c1a48db107ae28dc4d0934912fe22b450790c705be0f841de89cd03362752279c6490126023404786750ce641cc59984f30e1e052c8d2824303e513ce9e98e6a886702443bf878d14b636c452c43e186be0a945f9922d0f4e425c5394393a7360e243ab8a170726020c3ce80990c9202340488301065a0f8421991ab16650f861c4939b0122020c8a58db1146e1dfc4568a0f07a20b7c04c884b103649721c9d3df01050e26041809901ae0354456914b05ca4ed40488db116ae22b45518093011e0e8c4e689f70336453c8a087bb0eba454a172c017004e21d2041d39b211e02649cd9343010641bc1728519071222b484089ff103605244e689fb143d0e26456809910964e6c9a1906f22620b9433b881b071226844bf890d01ae032c507834d07260a945034393813213dc04980910ec61f648e24389a0de0d3e452814913f6284c1e8939685cb4d0c9cd82e516d22bf41c487591fea2b92172ca3b268641bc898808301324e6c3ac874d072613cc1a78a1b05ca22b45498ff515490b969cd87590e9a153c13680991096206c1d783d3054a00cc4d0899f269225fc19c82e5065a1f643b086e7100e4d3484283bf08e60f740cd910713c10d3e04c808327361d64279906f07261d349a191311096206c06b80cb069e0f8419983d71342267c9cb934906720a94172922d04da153c4f28a728a9f1e7c956906508e62b8a279c649012602343388e6b0cea4e3c3cf9355159d0e4e9cd874d0eb20e4c52c43e195662b047fa8ab08727306c7fa8a4a87134e6c5b4874d16c1046604e90a0810739f49a180990c92035c06a80cb0126023c456906f029e2afc4f6834f08160b54486939702320e240418c1b1486275c27b83df033645521c4c9dd148d046634b804e8107024c04882a501062bfc54484f707be473204cc0991356289a04cc8ad011a02441c98099023241bc3ce93df233a0c0c50d914b065a09b46d8843323360e2452283d1153e276c34683e0886719c457683e18292013a1c4c091229636c49cd89c3103626744bc838905be4ba21c4ca99154e150455142df8fb6452a08cc0cb01ae2cfc9cd8393115a02644e189cf05be22941a4811885bf206c0a489cd22e22d2c53f91a514a6434455d4119967e04641c483e105be25a44f743e192d2294a1c4c96915750b7e08c8393139e25a41c98af3013a22b454f809913862bb49cd881b133e0ce44d09349011a02441c3938b245a0ba453f826d05bd04664ea811904da02645768393139e22b44e1939b10362cfc4d09349011a02445038389157a2d3455082a5245a2a0416fc3a305bd0e261c98099167e2bb445689cf2736281c1c383890456284a1c4c9c30866160c24787f10fde21643d384f316764e2c7f58b3682330e4c04c8aed167e0e1c45689c3139e4e6c40d897312da046452d8a4d1836291c4eb8a55071208ac3698a570b06123a08cc39301322bb459f8387115a270c4e7939b1036267c19c83e113aa04642198583091e1fc442c84f316122bcc59b8389167513ce40d8093011e19ac34e80968867206c21943e195ee2d3455089f3013a34ca08cc22b15662a3c83d40998726289c456939b1036035c06a80cb0c9a4d0c83788a1069e27b420582d5143e24349cb8a13140e020e1528093011a020c048808f066602648c991c081330a948e2913f2212426c8e084f3040e046404c83e107be153a50fcb1b15fe2b145548a8916d2298c34083d106ae0f7c84249ed8196035c837834f268622b40468091074627344f28aff13fe4d5c531809d213927961d180911426243495c8333272e0a948df490da68628da450c64d20de4d0c7c688ad16a24e6c9c08abf21f2273409788a11446229450f881b0b961bbc341868113c922964568a4513b60f4c4eb48a186c217847e188ee8c9b005c0138b1114f6193443ad381277a4dca326c681115a4efc4268a8714ee4e6c40d8093011e4f1c8f2899d12e625b44b488a50c9a1a3443a869d0cde17242f090b707d611744128b2690eb3a4c366859113fd19363408093011e19ac336869d0b921b3485b859108ba2d721c9c8ad2736024c048808f167e19340978875144e0e4c345917d1142204c335856b0d3a2d448d08b11278e24344f68969114927b640d867b012e267411583eb009e20944f651a18d1625a49c74b3f9b924e02326c64d10eb21d4513464d8c9a1a2c513464da7360234014864d23422cfc9a1879f0eb240842398ad48c9b024c048808f0726204c2b588a10c9a243483791309143023c0498393102619ac45691e5269a4e3c239879f0dae22828f2d3c707a24efa326c8ad012602440478393102615ac5a885c92736206c42d879f16221bbc341867b114a45c432648a5914a4e6a4ccc8251331466e3c5878116ad41ae33e919a96a321344248aa696970234047906a968f1b4c58acf8b12dd22965a88753168d21d604780930d1619ac34e83930bc217244d5939b011a00a443a879b114a16ac7e78599162a1d4456791e515ad1666409880f0b312c5658a91e51695) (ReplayFast.packedGroup 6 0x370641c931e9adb1e4494941c78432071a65ac361196934d640f900c9a5b207c7d34ca98f2232a2251c81b094510461eb8410906320c439e4a83803234b20a5c14b15050b5e8fd82d696330ff458c4b318d1634d249fc7911b8108de34682368d4b19f435241478d32051a449c6751661198e3ab90228b5b198c2d644ab80ae4b7a145c065112612ac1459314912724fc449807289930b0c5768ff901ca35b425e44a9899212a23a1c80f0e85054e93392028287054c0a18286a1b745645b087aaa1a321347ee50c78e923b821ddc809077513ce11584f2a17319f49f340478f3a011a378d2590019118e37486f108c542869a4919ea1371e6498d5099a6d648f2847c6bd0339421619488bea10301fc0538112a0f7207c3774ff1907647ac1b484011fe141c633c819b0c7d417e37a88e6a0bb15cc50f503791ca35da803c5db22ba506a7ffc4850916015493f49d78ae6275a7fcc2c905861bf407284bc9fd70e8c867814d25c13f2e35f8fcb0cd6199c10d880f10d93f4e07386bd0f9602f605e8fcb90b227b205ec66b0cce02f4407881324f23fe44368fb50ef11aee35d87629f930f6c04e8685248e0baa7d8c7c505621de43cb88e09f5f207440f8eb29e0311cc91145ff80b217fa739c3771022211a49ac4f7126a1d7a735c19b233d0126024819483b725944af89b912da076c3674a8987f62a22712cb9110d132ee1b08cba9c4323bc03d49f38f2627ca6f2c6b90bc222e26b5c33f08550c2e2ed85050616180a699cef52576157a677c8370d6a1f3c4324bf388e64ab25c8c429084e3c044334b8f97322e441e88b8e97330f5c1e98ba496db0f6c1ea8d028f6301bc3d84933903e24ca5aec1bf038a08743334495892a2d746474b69807212ea5b0c32723b52d76894849508ae31f20a0c15102820a1a24ac49522512d5e42690fa96a32db49654b4d8aaa1a2c28b854c967f1ed40034b3b87520dda255c5670c1212aa59bc83710d12cce7d78868964f087c193840a962315b428745638ac642e22cbc05700a607e2155c2590b2e0aaa584c21504a603442054aff819603541294a5b854a296a090c121200d245e3b08917077117be1b08dc50bdd2bf6330827d14b12bde08e81c0927700e425f460184fa2164300893b06f52bce2f485e724b5261e3da88a28a6b261c91a8f0488ab11543a3874f18f9115663f875519950c46188853508aa1d5c3a88f8888ab14d422a8f908d5b1ab43b145958f2a165222ac7090a6a1152576c02f05860b24192823295c7141446148a58f3a2292562c02b00320a0a560c84d07aa475255fc797057a0c0a55ece7310b52aee140891c95731dfc7f54a8782a22a1a55ac15112391ee63da886689bb1e7426e41dd8f720772559cc6706f52aa68a3871c88ff11fc0634aa78dea4e8a552d17721f1237e1b083a311bd2a8e1d1807a95431bfc25b873a953f00c409f913695330d841d18ab8951f12c44ad4a8986c243e41d08427085244f41cb4a8784f6247210bc0930aee085a2d6c21d0b592a065b7877294ff0d0c213449f8cee1e0427b849f20fd11063c888d308821dc2509c06d142529ee08892708c0311bc2418601167129de1b38141124129ce1ed878f20b9298e1ed878f013a1a1482f4a5b8efa4c1252cc7a10e3d295e0d883cf05e207ca52ac79305822c5c44e4a43901a204415e8a431ffe0f3a529c4e7252d29362e5845d0d0217c2523c3d71ed1291600c814126dd290e3cb82bd0eed28de0188705058228da51dc15722ba247251bc5050ad528ce13d815706f528be71086830cfe3d02515d33526463d022a9c54b0aa604140594a27909625d640f897494471e8c55a48f78f121ea437688f6943f0cac8804a1b8206014c05b925726ed10de18d926521fe0d2218bc54d0f463c7c345855486230c5c18884371dd523161e291031f624bac34688c4942f034414b4a1384b61b8a503c61d02d527fe2e089ef24e927ee18c91f493ef098c932830293e71bdc38f49ef8b821a442e249db8222276a39cc6fd24491cd628b85110d1619a2398c7310e722062397c72f0e6927b6432880d0ee1279628c926893bb20fc149873c93b70c7c9ae49d78fca1712443c3d1110d275613482ca939f1bf43b6873c9387197c3d7912e92f3087c0b546e3a64a3f2a289c3250af21db437185110a2600bc32e86170589059e0b38398921b198c78f48c5814e07ea452c79b21b522862b887ec8e4f2124393487587a60d5c84247dba10641c230dc61b0c2220623ecc55d27751d8e3468cee8e6f17446f247279096213471244a9886212a22bec57d1f921cdc01793fc8e4b1ad40ce464d80b612322acc51b0ab1174e0b0812c8a9f087409644f387b219fc2e944e383761caa26dc3d91fa510ce3d9912687c30f3c10d83c8877b19ec33f8b7c872704a40df43898f2235ac3dc87ea869f0f641e88ba685cb1e2c68a42df87ae0f645c94255927a121204cc6830d0a3bca041c08305be0264519838905c9035e3c088c4813322b416f939b0106035c8d9834f140e1c2451780990ea2285c5cc8a1b09ee1e0437684f310364f5450740d785be284c06b83d72571035e9cd8a1305be1c24517809901061d4450b8b99143613dc3c086ed09e6009c06b872305321e64425881b01b2032c049808d005225cc4d0892912fe1d7c3d387270e4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27dc8e591ad01fe0aac8fb40eda1c242ac01e8035223204540008d5301da47740868437235a03fc8fb8187116e4bec09a81d122a2084407940ff842a108418e840b06c220ec1cd40eda1c242ac01e91191aa603b412e88e121d2240c8d680e123ee0e0c07f915103a204547d1928681ff0004079c1ed06f103b685590e1006a00046a991cb01da07448a890cb02520de2076c2d301de438401e9119022a4e92047c00100a603a40594035a1c244648bf80011aa64b841be8379102e204401a90ab00e2065201ac201022a3f147e3803d03b203b409a92fd031a22bc206889911ae027c05088a704620b345cc867d02724972000cd5321c20724970803506fa0de48bf8367011e446400090ab031e00f4076818d23ed0006047911900020df403890e0811f05f40004041888607ca000c37906ce0df412f803522fe4b840e48d5321c2413401b80f301fe47dc101808f031a446402082d5038e1a340fd805301d2319c04681eb038e046c9068fbb0c3a480c2b3860522fe413407981af034e43ac28391fd01ce132c1838000831b080c08a813525fa22ac207931923ba061c93291ac811f4384826803700d6002c04740ff806a0de41b3837d1aa6063c0c680fe831f07cc0fd868d1a9d03fe6a992e106fa4bb48d690e1209a00dc1bc8367039203a407f91dd27ae222c97d8135022a045c88c915104323eec08d9412806b063c01a418d81d203fc0bcc241085903fe02982f5018602dc3cf8a1a81d3354c87080d1019e040c08080ff23ba45fc826803701d20724970818d283a47da074c10122fe438407f904d006e040c8ee80e91aa605e488c820b22a2045c0e581ff026a4bf4458840d081e223c8fb93d7071e46b20bcc10122fe438407f904d006e040c8ee80e9019e034410090e1022a354c970837903da45440e592fd081a103c20591f6811f41340e480350ac603cc8bf40858726071406d868b207a319a038c12f25c226ec07f808d031e45fc03881c900c209d49ad407180d2045427584e523fa480c0228135115624dc98c84a903ae483c906909523ee061c84291ac80c301a40978d5300a602340e481cb26b609bc8a882fb06f2433c4dd81c508ca2cc201ac17921c2413401b837d25c207246a99119022a00d4120813522a222ac458931927ca223c03091ad11c64f5c8fb90ad23b90186976826323ee46648e54035a1c200dc0e48115026a22c444788af113222ac03083791022205c1be92e11aa6023c0f390ab010a03ac01a809f01420b3409c893123ba47f4877926508a2472c8c691ac80834b846a982d500d643848a88117010e00dc030837906ce0df412f81c9026a22ac02080e901d603d485591dd00a60bd421b90ef006246b48e5842f2319010687080370392454408b81351162223c9708d5305aa01c41bc836706fa01d407d893123fa132c901861d02d605e472f80cf03ea014c020493180b61ec4268c4d12405158e82690e12232045485f4443a166071a09cc11501de00f409a88ab115e4c6444c809f05a6472c4709213235a061c8fb40fb81f605f482640fb80160de41be827b25c2354c16a8c67085e0d9c262827500e617b413e90e1006e03ec90184cb23fa353424292070a32288c1059151027204ee0bc917e8273438408b81cb023604d490688ab1262158a07dc0370016319c21783670c3a1ec47e0844302d605e48fe9151240e08848bf8457022e48340e58563026a22c44a24073a1c20b342628b91209a00dc039813b0272072408a81172232082c8a84073859a13145c8904d006e22bc4588899111e01cc8bf80fb215603ac04f81c903a2432c8a840fb859a13145c8904d05ea03ec8ee40739162223c16684c51722413401b80f300e52e464dd8107215645fc15981d9007a486c44c45c5822217122a8d12b07f60e845c840118d2216bc3f885510206004213fc7a104fe378458b51959022205439e40118aa200442a55193a3263c643c78d62a3271e343c58d3884e309c46b187831f1d24d62e8819b126945f63c389a08c17174434f860a88b7116c69651778456066c488517183361ca28b5c5cd22bb2134377491187be24443945155903a41528a9c4731139453e34e8e92a2971f14158496ba6ea25ac7494107820e4f628a3c095083d45062c984daa27b0854599512f87be194213fc27f0e3144a68b58c6884ff198413f87208ca31a0c0cd85cd0ca2467a893c6b12825415633f9054a23b04b414351098cfa1a145ff472987be467a296c72912da207c22b858d12661b4c0ec852c837f0e4c95881bea20f08ac7bb5103902a1d12880c5af0fe126de10d8b3286430c845ae4619a1ea186410589b6a1f71ed499f49d59022205c4ea50bb8d8242ea78bc12512f109a640a8811102e09a478b91b50e790e2e40a88110e7a0e2c4334b5d96ba19b20e2c129038941fe34a91a6893f1a7c2c8849ea0c718b431d84bb0af612fc9029148a0bb0f349594fb18dfa3ec2378c10f20b90a8615086f0a07b14048ca50238cee41fa781c8ad1e052a0e3c8903c805700ac54146e18f3e1b8212bc70904ad0b5e16b87aa9633038458c441f8cfe107a002c2090009275e08889d6964f1e8c964438f871e2c9a550c83d1541403617892da912b1a5444a403581d600d27fcc79120c53e9e1d3911c9a8f1e746a345d78d12175a44ec7931139) (ReplayFast.packedGroup 6 0x2b4c7fd864715a21aac30491fe865349ec129431380d601b43a1806f0d6223c2186c83b23b10c262ed8471018d0c1e412882714f10b561e983d517350ab677a8e24802701cc16a92cd06ce205c156814f11fa0ea4009860300b600c46dc80c2802701cc16a862d0c76053c96686390c7a20541d492e1055a23f496788590d2a17f438c8283003a418c17b801282bf3214668874b19ad004e1d492e111fa225c40a8719002620447128f1701fe06541258c05042103fe0af80ff032901ce0a788fd04fa18ec31e80731fc60842039c3a900e60d0417dc24b085901ce0a783a925c223f4966863d0c760b5413e862d27b20bec78b81950de201ca17dc8111c490bde40a8811102e1d045428ce485ab053c1d492e1259e29a2169c05b01850aee1e983d517250ace3b88777064a489a157c32313a901ce26e8210809318e49668817029e01243018859102a1c6431d863d07524b3c62d8c4b0eae314a024c3a9259e18f462d83a9259e053c47e82ad259a0d9c507805b0576119c62582af07524b3c0a788fd055a4b84966881706ce283c02d804905762254233827d0bda0acc41392cb135e25c43ab8e130b1a2cf40398227243e16f2159c7571ae901260a788fd00b60abc1d492cf141e4b341b382ad0566012415dc03100160aea024c14f11fa016c22792cd0c7a0d9c40b83a9259e119c44a843d08de384c0248cfd1c0a38dc2c68bad10362d4c4258e230bfa2d7215dc0310c762a42159c14f11fa0ab402d93c08093053c1d492e10d2e18b49b7824103f63eec02442af855a0abc0a788fd07524b3c96683671452283c02d803108de38a431d8e030c7a1d5c71742af87524b3c31e8e2f0c76380c15791e30eae38a2157c3a9259e28a40a788fd259a205c507863b1c060abc0b7836710b200c49e08e6f1c510abe23f828104f6016c0298e111c5233ec94b84591756027485242ad86ca4b32155c79f08fa1a545a7429782564dba118c83b04610a3637d825b0e3509be41c828511461fa43f58865080a4f4212fcd331dea228a118c00d08021ee210bd095042e1dc2112c2232291086677e8f8f20363e62109c7711d090846108835b099e333a108ccdd09323212105c1f3001a4baa101c48b090e1e7c832407184b60134092820300e1081e44e8f808407062489b42018cbe15dc6a141ff89ee44920ecc81d103e3d120ebc79d280d05ee3a98c6e82df48cc301412584b6013403481d702de05ec0ec83791aa604941b0829705aa433c0708329154205aa0ecc16f03b1075e12d81d7112e34fc41d81d083b344dc44b41d784b613940c4819306f20d849c98ce483ab20fc0e8c3612605071e2e88e66838b0f548b541a98126061c7f541a7903206962f485e7006106366f58e9b07be39020c3c4491b8905f6409911c82eb2f4c5f08bd50a7634d20aec3a90849056666e8c2d066631c209dc7870b221f7c3d390910d3a24e209cc5fb250104a63bd840123be2114433411b8a8e0c4a07dc0e30a1d03e633e8b8281eb033c06886ab007e21aa079d1ef0c12479a076c7970e0a0aec3b940eba2122f7c33f8f0e81d306f4050c5e90259027e10d83c30725023e06880e51f410226213842d0496287a043c69f0ba2492c493860d032e089c0ac8224810b2e343a48b8680e3285c04040658d0a1a045e040639d461a145e44061827a07ca01ec80f101a19a442c8772806f415c341868117c100d6381850d0ef1004e02680c2800b142c7e94001a1c200046a980350416454408b808700d64b841be837905aa097c1b3800523ba4ddc87792652156472c8d6803d03a209640328013006e10bc018805b23fa10c49018a07043e084c2148878806f045c043886e802700f403582cd04f6319c21788771132027c15980eb00c100161bc837d04be00d46a992e105aa0004105915100d6438400291f700c609ec9768c67235a10bc01b801301ea03e4030c085209900de00090e1007a00dc02290ab209a47f4074905908ca0202009c065059a045c043807121560bc48e5825915f2004c44588b127ae04d48268061010b05d48bf4071822e07449d2406386f200d400291f71022205c1be90e10002354c1059151022e023c90990ab239600f40e880ef05a64e92002c37d21c200046a980350416454408b8087061a0824031808f215600f40e880ef000a472c47090e9235a0c94032920f026a22ac45793e512820e7444c81a50ad2481c050864913ca480a031c37d0002354c01a90e101f6082c8a8820907ba0cb408b8063209a05d48bf8425039603e42078ba525fa0ed401e91cb05e242aa031c9c1027500d60008d5321c244640318115006a089c076808d020203cc8ee92e106fa0de4029808f20b2205412f8367059a0bc417d8085239645440448309040e01c4826803701ea046c15583b5235a01b444b82970e460ca490787730252222c45b939900ea05742b48565098a181490184a5240d04a699d930b055e06a43ae8649240e3c7c875920323fa15a4146411b81ea00dc1848fc51f8e47dc97691ad04b24f5c444888b11224d4c97d8907270a0ab409a8337066a0f543be81d5265903ce076800126ee0df2076c37d21c242ac01e8035223204540008d5301da0b341bc8367219645440e880f323ba03bc9d240f3806a00046a980ed06f20d9c865915125c20b3488c82f705da)) (q (ReplayFast.packedGroup 6 0xc0c88827142205243208633259626c4497805f08260f7c0228a2080bf209c50892cb134e25441eb83d1008a293c54d8fa524120d8c5778b211242022c22e8b24808b209c96589a712a228a433d87d50b964a8c4e880451af63e9402f869f00ea293406f80f38d1a185a06fca9d123e2cd203aca9524122bc202fc44f259626bc4b88a2900de01a47ec86cc808b011450892cb135e25c44d2895914520724005806900be426436685d50c1a08b409a88ab116622c49f2894d111e42c42ac8075201e410c2d6904480bf1a7c50692091449002607e8a090006284406f80dd019a079c2e583ad029228f41a88a39247a269c4d78641032225444b88a2913a219ec2f8804500120f5c5028fa51432170c079893880132844514923d136224bc11489a512b220b430281c90016037c06d806f00d601a402f9005082608b41ef83e3141a00249048bef0d8a4112004c00900e908a61f2822908310026444888b25f604d400485d50d4625020f3c1e70c8a18cc59741e794121904319923714522cac4d6888103ce1d3459441e780de01b43a98b251fea1cfc57787a70f0e4ea207eca09065208bc07e81e70c6627aa0f3ca1107b2209c0f3900481fb08bc508832901fa282491b89b1125e1904514828b07b2435a145d237134e2544514867b2546113c14540f380de01ac34e90c50d9203cc887428b93fa4bfc3a9874d13ea3fd44fc422f865203f450489d314221904514867b045648dc4d789710da61f7451c41e78456190451440fd80f60c1c1178a0903ce0c1c41387d514220a2c1ec80fc860f079c504830706521f54415830d01fb2844341800b00be190491b8a29134e26bc4d8822b1ffa23344b8892f082a106c21186d307ca0f8c2ae80fc865301ec51e430780f62804037806903ce278c7eb8306862709b448e430d80062844037806907b2278c1d68fd714020c1e3a489f483cf28440f383d913a50a2e8fd89f8845f47ec5b2420f9ffa410412341e7903e28240018a11075a19045148a3d246e269c4d7897113a608ac9a58e93048e28d40efc69d022f0f749f6411591ca03de34192a280f70eb4001403b87a21ca2001c07b1422045407b8a2903be00ec5838825247a26bc4b8811713ce08ac0018e92822f01ac03480f1160e48f44d8892f044e06144e68d5314ea045c54b403b8c6600ea0efc63b0075045603d803b05ba18ec58e407b8076190450882dd00f6045401d80dd01b601bc03580691452077c4e68149032a354c11386331556102c59783d1222247cc20a86090705077e16e8a29142201ec08a803b00d601a4500927720b60f643198195082a2cbc0978e1c822b036c036806b07ba0e5454583df1556354c948872b093604bc0a4819715ee28047fd8b2f022a28a44ae81de822b037406d80cd003e2af411782f310d61d9c249407b80f628a407bc641007501ee186807a800701bc93b917b00d643f4304800280f71b1c508803b00f60454319830714f203dc96589b1125e000c0a48d531536045e1e883df0829000e508806f00da01ac034927713d643f48bd9167203a0f640019004822b01ec508803b044e08ac319806b00d227ac078c149032901ee33d806b00d248f42e589a712a217cc09783810b9619ec91e89a712a217cc9518045025e26bc4b886050d8e036c066806b00d203dc369807b09aa222c97d819504a607240788135022a045c83c81e721ed03de1838ffc80f701bc035806920061824824403b85ba284419a831306b6053c1ad812f202a002c4e4806f00da01ac0348acd065228a433d86cb0292277c1158e9321fa45ec8b3901d00f61b4c2b3820f086200ec53680f705150ca6566901506b604bc00581490c62277c5688683206d026e0aa809b252d01ee005806d00d60e547f683dd06520f5c5248fe100f609f4570874915b50ca6005806f00da105449589a91cae4b2c4118ae08627036c0668329066e01ac0368329072a0f741138a1105ba405400582430626277c56883d90ab50ca61948acd044e0b7480a800b142229b41c7824313be0f64341800b246e091c4d383dd07be254454880a51aa62b440978d76871f0b7480a882706522b3411380db019a01bc0358a2904a63ff434e9367102e20442c44329844e0cd422782dd202a002c1c78a6d0c7218b491b8a2915a20ca44d785db12e2249c569438f866a113c036806b0e8618e4194c0db019a0ca21c1c587247d0cd61868334866f2734129433580160cd456d82dd202a29b441380db019a008c00a8021259626bc4b88383044e06141c786390c5a28a41298ad1124e1a5c19b8ad30bb6180c23e8ac90cfa42e484c8ae70d3a4fb4695438f87060b7480a800b14da209c96589a712a22b340458ad31ff6191c568824325461a0c4ef438386b60e0c0a78acc87070d6c09782dd202a002c53688272596269c4a8808b0bea2b4c2e58ffb15a10d6e035806903290cd60058a6d05ba4054508806b00d2008c38483350bfe0d6c1c0c22703290d6e0058d5316162a4219bc0dd01b6354c20543358e120cd4566800b066e18b4568433785ba40540058a6d104e01b48d4806b22260e0c8f892cb134a0e0403791f91f7e206c304860723fe21ec3a4886310c21b9c3a28ae0866b0b7480a800b14da209c01180150bda122c035911300de47e42f6901500164b2c4d389510116) (q (ReplayFast.packedGroup 6 0xb7437e914b24d2099a0b2c45d02ca39a21cec00b10b20c4441b86fd0f8a452c43381bba4d24b72005c00b24d206ec986850f08960b74133c82f10321f14812826725890e3e702839d1c1506ee005926925ca0c42005cfaf03764334005838f1d3e3aa474e8d151d461e2433a8495078d0e3e866800b071e43347d783b518ea19dc0b2845d078e382c9f08d24878f00d404589530e8e381c69083d313390f0e1e983d11a090ed686683ad88aa3b721cec7471c0d06ee0dd839d258a1d9c42d439d83760c441c9c8370f8a219a1c7cec51d960afe3a38ec683770c8c42d8797244e20dc417831082cb1e1c3c58edc817b0dbc0b280e880eb04bc6a94035a3a2212464081bb0dee1e4c01a82bf00ea1ed44698595127901d603a8035057e191c41c86b9017a21a203ac1bb0dee1e4c01a82bf0d561a1c03a80bd10d2203c45c893d0ccd0ca675c86231dbd06ee0dd8035057e0ca435c8646865300d415f81bb065243ec3234329862220dc3e280bd10d90c4e00181a5223600c2114c6870d56204c40686670ed20cd20ddc2bf0d0e1aac11489a310b602f424d876710d500d615f85db0d12053c30189ab045206ec1898329006a000c2449173037a28da01ac229057e176c4d58689029e180c0dd8329006a0c4c31e846b087a0c443da844086b71d246904035800620dc37e87c510320db41b792d91a9a00d41e3866c86530afc51d8228862708a415f814f000626ac2ed86890c06120c6dc92d9259e24740bf80e924b506ee0a782bf0bb618e4316863d0d12180c0dd822910a221247288ee91d7e3b4c91e89af062625c4194847d08723a9c5e6822b0da6282c9144329865208a2189c8491db60afc2ed8689029e180c2278229109e20044d3897706261c42194c0030bb61a2430189ab055636e4241925125b200c440c81bd229902ee00180ba817b0ca41148363057e0d6c42180bd071e1f1437e8335103217842ed8646871f000c05e835b065208a44568363057e498c37b888d04f20a040d340bd86b60ca41148405057e203c40688370872217c43088b9017a498c3c98383a4da24f21c0c24d1ddd0d6e1ad882f19090d6e8bc8c84866f1f1481c43358d562192194c84919010c363dc898727da204440683cb0b5a1dc215fc84b18f1079e3819132837708a4424884b07ea06ec0f386ab1d920c347668329000606ec0f386ab061a212c4248ec90d6a1adc11483f5079a204441b8461057e039c128842b067e13ec76541e79096079c1868ecd10923b2476181bb0d3a08a442887f9066a2044406883910ba4a642d68771254a1e543c88534866b212c0f3830d1d9a2124764822907ea0ca643387b90f8a3b2c3a68ec6861b000c781822883cf08a41fa81e7109220dc43387c51901079e11481e705d7000c78142dd88aa320a0f3c00303761afc35e822907ea0f3442482dd1dd2079c19f830683cf079c18842dd800606ec35f86bd0d721a7411483f5079a0b7419f842b044e0bac183c79121110bae42888491da6426475f42dd90920c440f38ee10e9a3b9a0f3c2290f26079c42d41bb84520fd459b82eb05ba06ea175cee31092212c7648ecd1d8e4fb43a68eca837708a41fa93831dc640d432381bb0bae14ac001822907ea21ac1e6855f068e092c21542dda4f2203c1fa8b3710d6240481a81bd03761a1c3338abd0a561e6c289428ba2b2381a117c795259108a64268c4a8417496467c40618362018207bc0031286227c15c81a481bb20dc59b886507ba1e9c1dc88070ec103363e2914880df0f6433c863e80d7212c9294023800605446454015821a3f32001c003002a0eac16e80148043172c83d4015947a008c00180dd019a0ea40358bbb0c8218ec3198a292052287451089d30b96209400a8021069a01a613e87a10a4900860018023065a01bc03483431fae1e645028a190a4a0f6c3c7809d04da0bac1f588fa802b000c1d4806b13a6206c0118015004228b43a98a390686281414183db0f1a23f4948812f22ba2832036c3a9121d008e5dd8003075201b45148a3d0046000c2c1806b0c760ef43198a21104a171c3698227085901b63208bba8047000c0378069177628f401184ef0c6e18bc2278a1d1442172c91e89a712a217c407b85f50ce21a044e9812f10b6286412485490419008e00183a9177618cc5108a3d177608a42278a29000601bc036806b0c760ef450e92a312a225b401184731432123c51c874d217228c4113873f12b6217c0ae402380460054516820b091908a65dd806f00d213ba105c753033228e20f3c65b0e5504d61d48d53030a4aba00fc01f06f503f60aa8557102e4a5a078c69f01bf0f5483840db87aa194203dc9a3001901ae001806b00d2090407840758d0e268a02fc6891245007e40b860280171e5c42d40098efa493a001c0030746002c50a863b143a282407e80090652007c03a8149123a0dec41392cb00f61c2402f407b936224bc4d3891314222d145068a2d140a1e848294075803e0ca407e814906f620546bf805f80de01b48c88a2d0e9228c200fc64101fa0524001805f00120cb406d80cd00de01a400f8015004201d41418fd70f32064405b81fb0fe21a34273889d041501d6194805f04fa28b43a491fb1461017e1948009147228441998a0504fa1d4c516404581621e8c1824009801201ec07e8a09147a) (ReplayFast.packedGroup 6 0x1e6c53f921f07fe092c77a855f0b421fb2035c00b078e1e6c7d7803500d63abc6ff8eb31d7239141c782c71a2e1e3492b8bc1057e19e44d09349033645643d5869d07ba0eec03742c780160f1c0358dff1c8a49645e08eaf0cf23ae41c78eb31f5e0f8c758822b02ca1dfc2068eb682cb00d404b869d012b1d248ac8eb480d70f1c005806b04160b1c1958be307863ebc01a80951d8a3b347248d1b1d862f143c6822b083102561e18faf006a173420780951ca634145d9878d02ca41c204ac0950f1a077c5c98d1d0f6a066c4b5869d0d3e219441c8d18881f0f0c01a8e4d1a3e3b3c5e4819b12d61a7434f91591d763b6441c88650f4e1ed48af8eda8657002c86c83c6858f082c03583c7058e002a0fec0b103fa07e42789200858f0b1c1668faf006a185c1d88671081a103c7668e491d860cac764822b0efe106604b869d0e924564763440f9f5e1e6c92b80950efe3b4c5e68ee91ca2066c4b5869d22b2431a04ac5cd07621e6c92b8035081e394c5e88ed70336136c73489a110ae160c22792bd11a2195404a841e881f0ec43cd9257006a103c5d9819b12ea059634e915902c9103e2e6879b24ae00d473489b9089e25c43a4840f0b06106483884db0d3a3c2220ccbc717964df4366440f806a215c468892f13424af43cd9257081e066c83886550d3a13c48ac854d228e3b42207cbcb0f7642d43d5440d8c2e0f963da879b01de14c43f442c79d8a3b7c7268ecf058e1e6c92b8bc9033608ac4b5869d0d3e456475d883910d20f741238d9505170e8c710420b878e235400541df8f1a1dfc69140ed8dfa3a02035c00b078e1e6c7d78e051c1a37b40768cf907ae1e340358e0324ae2e9c115828a80d738147d7800b078e03b467c8e010cea17342d7869100d6380433a803507ae1e342e6879b21a642dc3a48d73089e381c2a59159030e4a12035ce050f1a0f5c70083c700163ebc01a87b500d6434c6b940ed87c6380c0018a930f36495c1058ba704560a2c3bf8e090f6a03b41198feb1ae6209c12381df1ff90a2e01a91570d3a1d2414543e38d22185a147c35d0421076e3ca930083a71a7c6c741cf8d3e074c36a8f9f129e073c14741d383a6076c9ba43c7a3a208421dbc3df094d0ed67268bc91d9e066c31a896b0d3e3aea1d8c3d107860f5492c8bb284170d3c1eb820a875b066c850438f87a60f5468b925917810d7e41d8a888657346c92c8bc4858f0f4c1ea8d1f24b22f2204ac09509e21532133c7a301620c0a0f8c26d054a263a035c003046620ec3ca869114de068c432840708121a7420b806b09e23ffc2a541e786ae24120d0c32304d6099c909400ba3a2002a09dc8c303ce3fe2005c00b18e5035e75587491d49002e00584851f5e035c09d8c7d065620dc3dd91590f56001c1ee83fd033e4f0c0d08ec91d5e364434083571fc6187c68d41a180061eac1fe83ff07ba456434e87bb000e00d433b81a11d6e2b3c75c8d8d09ee1bac1ab882703e217447568dc104be0cfc30f8d170f3a2f940828d4726120c020d0c67722b21a743dd85cd058e3ba427b864f12c63f8c4c281a0858f173422e86770f560ff48ac869d0f76001c01a8fe3058e320427b86eb0c9e473c4b082a519c60d561ab88271319067e3c886fd1ada4ad4934819f0a1d0cae1548c7c857f1d2475a42a982be0a9e3a48c7e833f00bc891413b81ae3ebc01a813b1d8a3abc76683551c921e2c34083d1133a26a44a98b508277035c0058faf0cee31f43c5813b033e3adc5678eb91c8a13dc37583d111da0a9468b87490f3a0b5c75a419f8cee17340cf91590d3a0a9c7288ab109ee193c4b182d7130a1e741af8d04854f11743c583d11cd106861af8d26833f06840cf423b8dd613dc2e6845d0cee07fc5268d2d12aa0edc80541a18f1600d411d413b98fa1e2c33b80d700163ebc01a813b1d7239141e8885712361d2475a91591ada1eac6d8869d09e20f7414f806b10120ee209dc00b0f6a04ec41b86fd1ada1eac934826725b904ee63e813b033f394c0b2c7491c9d04ee22e800b0f221ed43c5867701ae3ebc01a83d10fd2160c07784f124dd03be00187910f6a1fa4183838713da1dc488f880d0f71035e0058e051bfe3804706868108ba173406b80ef1c1213dc3a48e0722b21a7404592bf0c9d03be6ff8b3f26fe35ca06bce011bfe11743c58e691bda2a4c1eb8cf90f3a1d2416b8e06801731cc63c80d70422002c63a84f70cee11742e6808b12aa253c4c292bd09fa1fdc327400b8016320206bc00b0a7e084462593111f5e3acc76d82bf1d8a13dc2e686771dba2b7456c803522fa267c4dc80d724aa4d244bf8947110225c40cd819f03421a744ec8bc921223b643d380dd02ca1d7c15482a71d9e1bcc4cd86a10d4a04ec22f80ef260d0afe0018ec509ee3b7456f882f006a0f4c1e883d51a3e39345e483ab05ba38946ca83ff07fa0afc76c832b19de2982195cedd0b7a3b3c2c89206857f1bb441582be85bb000c41d8550857f1ea42e689d91df6260c1d8898c8477173422e868107a242da0b2c00315be20dc8a48cef10d20cac8e4823b238e17040828b548017002c40982dd04ce05943e28fb1106105966398c7505ba0eb4641835d057e0e3c0b2439d87be365a1c7c38f07a23fca16ec31125ca1ce49348fb084cf203c6a182011169002e0058859073a)))) (q (q (ReplayFast.packedGroup 6 0x4b1c7e9406b8f361ed42828ae30b2a09ac406806386461ee201ec3c71896002c7d7803d1d663a7475c878b00c62f0403283d5037e1ae404a406381e63a743c5868d00c601ac72d8eb702ca0aa40dfceb9006a07a4756416587a6216c3ce8d1681e73a743c58eb91c8a0f440df8bc100ca03cc758822b02c906fe75c8e4507a23a743c5803500d63adc0798e5b133a26a40df82a9a67e0e3c61041bf9d7248f475640f38d56025201ec003078e002c01e80f305520aec2f088390d7222146e0933f10d242348ac83ff068e06fc337902f0c4e05fc04442bb874a0aa4079842f007a0f1c6258faf05a20aec1c08af5057610bc7d780351d462f2475d8edb1a3e172c15286ef14c604bc13688fc85a310bc3ce83432366109421882d11d563ba4220895512f6150426e8c0504da4ee2168c43723661e741684431806a0f545e88bbf17862f3416e85cb149a20943758b9d129e0d5c43d4425806a3b7c7518bc91d763b6c1ea878113310e96001803d078e002c35589690d0e0e942dd85a71dea21ac3f0885a855303cc01e83c700160e1c87d80050552191a168c035133a1d244a982d705a1108e25287448553000c1c386ab27da0e942dd8ef481e7000c01e83c700161a3407985e110721ae44428dc122b21d8c84690f5048a05fc48540f380160f1c01e806b00c6396c6258faf01e61094154838186be00d41c08ec11dd211046ce85cb0dd6255c1ab882d132d0e0621b8035133a254c2118749086210d4168835709ea1eaa154c03507a6349c68a8d231a320d7c22e86eb0b96209467183571a5903ce03580351dbe3a8c75d8edb104a1e040798d1f01af0f4c8ea406b8d1a268a031c0030d1a1aac4b488d910b61f9c2dd85a71dea4d9201ec3c71896002c7d780d700c60e0401e806b0d7245641544451a05e19ba035c437085e00d4221897312da26744a984410e920b448ac869d076a01ac224c45d26263a4c5df444387a20f545d9403d9f5e002c62583c701ae018c1c0842f070e001401e406b806a267485b89530ffa4754220403da1f61e443da8035007a0f0c172806b1339001600180e501a6038c00242e58f1a0b92035c95300d611067558a4d1d8101ae4a989a9246e1d2421a883b00d603b4168cea5149a3af201fc7b527da2194407880d107619a47da8ff8807b1e443da861708824fb44f688650cba00f415b803f05a21fa2220c4410c2d0e0621780351dbe3a8c7268ecf179208ac2218ebb10721ae487d886922b23b6c1ee83810f023f7442c906709b5110e41284431a3e1e3c5604443904a08ac1e8861708863b6c3c08ac088870d6c220c65901dd0d6e3da93ed10ca0f7441d82471b29018e06b842f078e312c0058faf0d561a1c11491590702185c57a835b00c510de3c5877f1d4d0e0641c861886b7000c3559159045225a41ad883b211e0cd443487c30812039c2dd8380885f1a0c3408bbe80c72bd41e186870d5600d40318edb1db2347c37682a50c4a23b43d384f10b9e0cd206bc00b01ae178441c86b9267e30843b18b2d1a762cca06bc0d70c8d109600580f3078d035e21783c700161aac8ac84250d1a312c7d789cd0c2e2bd4220835b0d02035a1adc3c306b600d44ce89a112a64d2421b83b48883178405286ad224d10de21882a5245a10d66c58a4d1b1d10c67538a4d1d7d0d6e1ad8d26885f10946258faf006a3a8c7268edb0d020f443c089a12692002c34683c71896273430b8d951f56347a212c00b0d1a268c1e342298f6a1aac19a822927da203c41d8ff91f6a45b2211c0351a46346467186eb0b960d5c9154421832e1b6220cc6830cf62f1a207c33323a50efe15280dc8777000c07191c723910ed67218a4d1c8d0e3e3d3838e87630f7c9168413053e0cb41998b631a390e961278eee871f13c4815432ba16e1ff48ea42bfa46e3652105c003106e33bc84641d382923e92098c79b259101ae1b08b68801701ac1ae800b18e9037e34f896a80170cac105806b00160f1c3cd8faf18960ec41d2813318f20ed462e80df026104ce00193b71e6504c67688d9722ee2f2a06fc5cd006a1ba45bc819b01be364c31a81d312d5037e1ab882b24161ca2035c00300160f1c3cd8faf006a01ac15f80df1d5e37fc5678eb31a2e0e3c3c688d51d6241a44dc896524ae2f048098ead1b82097c2d983470fda1e9c3da8eb7054a2ae206fc2bf00d6002c1e38faf006a0eec19582bb04162f8c06f8ec51d9a346c3c6899d13521d2476387bb000e48dc6c840df8656082c5f18faf00160f1c03582bf0776173415d803506be037c76f8d2717a23b5c6ce819b06ae04c477486eb054a2c8c1df87a7122a24644c6896510424e244ca413180060ea41af80330f6a08cc1aa8b3b06f2053409f90cf017609747fc40df86be0aec09881330f36037c42d4355902220541b287b912063fe206fc5cd01be0f940ef40df87ca037a099c5cd057600d45c989e10f1a0b744ce8e69173a1c2c1aa41318f36216c15d8d1f179204c43c183e51db504c656f82dd1b2a209c1ab8add15b217343cd8519006a0714734924f026604c421a846305ae3b621f1c2d71da10eee01a8a931c0a38047068cf90cea1e3486c8ba707b60b748dc8d72857f002c1e382bf00d5037e01a899d01be1a743a491591b2e3b843758354858f1d2416b8bca857f0ea400191b30686) (q (ReplayFast.packedGroup 6 0x18663a8c5d23a20182001c003042d05be001816e855b000c15641a78006069a0d2c003034909be001826e82fb000c0be41a9800606a2044c003011101ce00180728027000c00944ab800612aa13fc00304fd050e00181428ab7000c378455980063faa2a8c0031c49152e0018a548a93000c300453580062aca295c00315e514960018afc8a37000c54f412180060482289c00323910a1e00182868a17000c3b241418006050227ac0030bdd13ae0018d6a83bb000c0ee425f8006097a274c0030dc5139600190ea89bf000c4ed44d58006287a267c0030cc1132e0018f348677000c19d44a980063bd224cc0031e2911ae0018f2688c7000c8b4445f8006433a22cc0030abd11560018dce847f000c11f44498006326a220c00319d110d60018cb483ef000c0fb44318006339a212c00319750fc600183f0882f000c633440d80062d021f4c003082d0f9e001858087c7000c59c43c7800616721dac00312150e9600191ba871f000c3eb428980060a221c3c003162d0e060019320867f000c2c5432980060fa2182c003067d0afe00189c484d7000c92d42318006497a073c00301cd08a600185a28063000c018419d800648ca094c0032471029e3da82bd074902563a483e280c301841e3800b0f36216c345819d0542106404a88391f5e00d405381291dae2f441ec822b0452349c3c6933322ae24a434e912110d108a611583d90f36002c1b18faf006a1034774877f10ae455c828869d053e4dc4432412980160f1c0ce809510720184150879b10b61a2c05384191f5e04a4079820f0f1a077c5c98d1d0f7208ac1ee8401048e338a107c035133a25cc4d4896d246e1d24135869d041e3a4c5ce83e71795083e6c983e71da104a6005883905421e6c42d868b014e10644568faf006a0b34206812907b208a44a889730efe0e04764822b0daa04bc6a983a31b32209c107422980061e6c41c82851b8225b44d392370e9209ac34e86c31d26039c2c58ed10b661eec3f641298f360a8445682c6814f3b7c7678bc91d8a0f6411580a70d3a3a4c4b5896f032e26a48f582be80c3067472d8095078e002c7d7803500c208a411882e501e6267442b8973134226a44a988d112da25fc0948d271dae3aac1948bd114e6104488a8e691d2613c40cb85c921523b32094ce5b10721d2491b826b0d3a1ae4224869b1cd217c442d89a31d923644402812884d745648198d968463000c456836310720a146e0879d0c2e1a6c35c85e1267e21a4813840520ea2cb42c5866f078a4c7418042299cb6002c41c8faf006a3b7c7678bc907b208ac053869d0d72025c34d84e8814f45648198ed91b2a208c107406180160f1c04a88710452018475583291d9a1e2c73483d71a4e1e742124061800608a40ce800b115a02541e38061001a1ed43c8826e80c3000c1e38dc1001622b441c828506c629440738871090a1e7430b8a870b16029c1358ceb060a0c0413a823f0292373c0f980610072374c2f18197078a1d943a486e710d2219c7528ec71dc21a743d386528453067472d83c7001600d476f8ea3045208c468f8d2f1b2908a60018095001621c476285cd1d463b7c1e38dc1115a20e4142836314a2039c0ce8e5b0c2e029c1358edb09ee08fc4e6814903e636540cb901f246d05963da84df057a205440688c3079e16b4432409582ca0f1c04a879b033a002c7d79257083208a47608bc307b20e3c3c6877f1a32103475f4229812a0f1c005879b10b61a2c0ce925708320d8c0b28faf006a08a476b8bd11d9a08ac1ec869f012e25ac3c6877f032e349c46e8ee88453067400583c7012a1e6c92b885b0d1610640b28faf1f1625bc114838f0f1a1dfc1ad83810456249c68d840d1d910e0668e840d1da50d6e3cd9257172610345e642298f36495c1c34165878e02543cd819d24ae216c3458164812b02540ce83c718ee002c4568e5b18e6172c01a878b08ba293485b895707ae26bc91e8d2702be067e3ce82d6812b067472d83c71dbe3b3c75d8ea31f5e00d47c5896f012a2f241ec822b1d26267434e878106b63b6a04acf8b12c220942e58095139a1a346ca8ec526fe1a7c327851b2549067632183c7001606747268e5311aa390c3188e47076a1d244a78e4f257a20dc3dd91590f560a1419a869d08023924811819f1ca106761c0819d078e002c7d782291909109645682d702bd0e9609d886484532354114842f0c6200d41c3899d1f1631da114c43705ca1ed411482bd09be04ec4068864871f00d44b9899d134e3e2c3a492371d7a0f9c6c7438787b22de21c0c19d078e002c34981371346095a0cec3c707022f241ec868300063b7c56f800b1f5e00d41b188d51d4618c475d8f8b12c226743bd878f0f02216c68f8edb0d0e1ed415e8ec50fd604ec1f08a43033a162a1c0cedf078e0e0400540959f5e00d44d186171f16436457a80948703000c3498adf006a0d8c4d1861721b2294457a8d1f1d460f5c340899923aa3aec41086b10b090b7e115823485a31c0c9e742bba79a3202154c68b0db109ae0018a8706c623740f581b1157e02ec13a93cf1b9d06fe34f909882cb3b7c7268ebb1d9e2f24762822b162a249a079c2df17660f6c6824095a68a347a01ec6ab22da2604335400ba3a2002c1e3813100790016001879b0f6a0e1c2828ae3000a01ac7e582b70b16) (ReplayFast.packedGroup 6 0x1bfc1f5812f034e233c1778cbc88473164426867f103615d46af9196883f0f64412867f10361ce47188cd880eb209433f875310364b2c08a89a70e1a25445ab89d100ea316220dc0070ea627345c54369909a0da220cc78f1f91103e0a2803086d70dac73b4007800e210c1c5c64104210cc60d980a0865f065c0da84531ee10c2e3e887cf01cd001e4e6800685c309ec13a8208800f001c041926307464a446a98057027e13d47f891df04ba0692104c1a509e9001e6608007199e2e14041843718a6213416e8418800f210c1088843000e330410482e10616210c40d83610aea1604789832f0e9a15843c38e8b1806103c6ae432f9c6a301c6b08f890f1e208c560430b8abe0822170c67117b619fc339847106162fd2104c8430412001e00387c524d50826660883b098a108c104873925ca1f1437e8fb111c241b4066865f07162062104cbe705c238d45d78f891ac2082442688231aa10b863a685611d16300c6ae884d0f12106a104cbe716b638d45d78b591d1e301c7a18f891ac2213411588231ffa40148ea92cb065e0cc417089a7135e26c44668971125e107c369841504121f622bac73925ca1f1437e8fb111c212b42ba8731138603322c0c6950c5611c418585810e9a3a2c6018f6d1eaa161611581be8b03301c71a8f5906b63dc22afc08306c228cc931873925ca0a4c0ce87308847327c217855f0f2e108a2afc42f0846020c931914b030e1592217cbe70d062fea211c42f0846020c5c2843718de16047be855f1ee11606345903d0acb0d8489b83a3057f0afc1bb455f845606fc3198f58886f1df4666442f8a7e108e6608b85084638d45d7884d0d4e10ae0979136884710644248ccc8833106c63444118bc6142a1bfc41906fe2f02032c42f00ca3a721ddcbcb07b634821cec79b22010dfe20c867f1d610da61e98f68869f14343b841fd8d3207f2186c7c70f92039a158c7c7119215d415842eb88460ac204ac2a501290b9634f88ca85b70da410e83ca82771ed43c8813b0f71025e8ac855f0f5501ee33f877f012d002e005863d00f50b1e3da87910619083e1a392c683d31a7c2e888ca83bf43b43da898727da231c5f2410f87b64752079c6771d4103be08783b4814f0a947ed407b885601ea04ac4f70ba2066c808865480f7321462e80ef00f61dec1dd800b137e259c93680a705ca025421b40a78776002c3bd926d12ce26fc751878f0f02347c76d809582ca20e4053407b81de31f42b2881b0776002c01a81df00f603cc3a48b7903d22164338869510ae0254468905507ba1eac3958d211d4a065c20841e990360eec42d879b0aba083a0efc8ad10360eec005879d0c2e011c33882c707b2083a03dc69700f506863cd82d681df002c0ef8e4d0b0e002c1dd81a101de15940ef8e4b0cfe00d431681e91c8d077e00580ef0aca0eec0d082db00160eec175834f0f1a0b940ef8d1d19f201ac3168d1b1a320d6e0cd8452869f0d3c33f8c7a869f002c0a79137001600d42ca42eb829e1e7430b91370d121a54175878b1d3e3a846fe91771b150bae40d80350e92025482a83dd0f560e74703409595ae025216dc00b01de15941dd81a11d9e381411582eb1a3e381476783bb00160d3c3c787831d463b6c035862d1d8a066c16d434f8cfe206c01a81e920aa3aec1ee83df11be3652175c00b029e0eec3ce926d1d8a066c89b89111b2903be0778c5c8343085c023834e81df0bac00585650776162c10b81a10b3a0d6c2c2800b0ce218b410b814f077627348eb885b0f364b2c4d389130b02176c94b93170e92065c2d188370f76456486d80ef06fe440a2d1ce070e52365a2c0c79b1b6616043949017032e089c93988a483431dec0d0925705c9167600580350b3a07a43168bc28b3b002c01a89cd0b2b18b48f0458b85d60eec005879d008e278416345898746158a175c5650776002c01a8bc91d9e0bac34b862d10b63aec3bd879b1c1e3a8a2c3c77b0f16259c72145858aba1e6c16345819b2619cc6c8435b935641cc56a41a197920eec3c6877f0f160d6c5df413b834204ea2b4c69524e9159e41b82871031106e33f822b10360f6425184db125e1f7420d45658c72002a2b1c14f25c115762ae86850cfe3a822afc223251e102a2aecbc70cfa2efa221c603003e177c2ee827b04ea00c21a7c34f088637b22abc6e5238e2cca2a2c6c101cd130e1fd937b095112266a792eb08c31adc434442b8026002a1e6c19725c50ede40e83b68787101c79e43bb842218f400543b1936224bc4d389131c063b5472583b11b250bae70283d11c99085e1e18ded07ae33e210ac37105a503be0aa86970c06155c1bc93252512016c0a582830162122206ac0d501c2038c10d82150776144c2a2887e80c3086c97c400b80160184175800b00c20fd41e6821101de085c41c8dc1130e4e0c45192bb04be0c1435c842b021e0fd426e929503de07041b78460842f191c005806107ea01b20d6c1c115ee2b1448e40ef87ea0f340d68217068e0d0c12f800d0f7203bc9f688110b5a4a6210bc3f5079a485c10b825f9b82097a10bc3f5079a10ac90b8217047210e422c8866842f0fd41e6842b242e08e422c821727b621ac406857115064ca216dcecf1d76114c76241ad87ea0f341248693117610ac1a384c3035a0c1422c82da842f0fd493c92ab10cd))) (q (ReplayFast.packedGroup 6 0x3f0c551828104f2171c09381d48cdb210c14586468bff001c14588431fea191a2fec5fd0e9a17fa29dc53b0c31198e029805703f5198611f81fa8cbf31bc3ac8c5c853320ec00380830f32132c1b08aa304f20a0414c84e9005a17d2212cb771892066c632428b884a0a2a31ac3d707a230522fec6350bf9196e99384a28ca736ac60d87811a1d193e42688491bed109600380830dea2c042128aa28c5f18bc3a690e719b118be3178f930f023c72203c67d0ce63a7c3ac8f048347101c3e181a28c9311f49a646458d621b9231fc84919b104f609e83308c7b1e0c8ea46358efa1e246b2462f8efa1e1c78d40e581ca3c2c3408f3a8c4b189479f867d1ded189633d93a08c47188c3ac8c1919020a946254623a65630aa310cca10e9a329230ccc870d0a2df2306c68116f511866368c5f18c21184631411d823a4a72303c60718dd1826041871d1552156e37c855a8c0f1d34635416382c61c62302c6010e9a330c33d8ca08c03331c33d8ca48bff48c461545fd9f261e0c6b345fb8bf6210c53845fb8eb21d4466a45f987a6305a2fac3a306d609aa092c1250e3917be88692c30b8517b637689348bc731341e98c1c8baf3b843c18d2085c339bc04187191026203417045d59092175204cc0650ea202622eac973269629aa2e7d14315010c6616283191f51171e0418387099e1c622c5c58b0cf619f4643458b8b16327214cc29916de46da146c79901061c846ea838682c7020c1468163099d169e2fc88188b034164180428d902a0a32274c083099e13a4911428d901a0a32212c26b0df210922adc6fb081d0e667f184dd0ab629fa146c39b051a0e622bfc5b30b42039a2afc75119850a361468d3e84a7034c071825288d73ca433a8f4e88c321244cc43959076102423042f98d022f720b6c6bf10d1044e68583d31be5039633d867d1de502e668683d31be9021605c811280f71a7c042400782da0394003881b010603bc1ca807b0b6a100441d903303461ee405282850e4a1a7435b86ab0f4e0b6c07382f908d631a46558c8f199a32dc61285d1276111ae3a482a71922334c65c86770dd61cda16dc08308d502161ec915680f70e5407280ef02da001c0418401107640cc0d187b9050a1a742bf82db0b0e160403d8cc118d218ec6658b85193e208c1158ffc80f7020c003839510760a1481984010f720b6c0d1857f01ca03bc2c385810d3a05b4421881b0e9225f404283a718d6334c1ec884900f50e561ca80e50c8203ba1cbc78109ee066c77d4395872e33041ca80070f6a05b40728c5318d2332c666884d07a2208c2af8c8f0cfa1e048ea455f872a001c62987b5199a0394665882302da31a41e880ef03320cb42af8783184a496481f8b848abf206c8e989cd17090e5e1ca800701ca1ed40b680ef0e9231546358cd3109a0f443bf855f0c660e5a2afc39502da039400387490f6a334c3bf80ef03320cb44e684c488d71e7419f87f0872b0394077816d000e0e542da83eb20fa1fbc3bd8791065a4c3c41d886503461aac1ee87270c6e11ac40d8c5318d232dc64f83d121c511ae3938749054e324462a8cd31972157c650439581ca03bc0b68007103611ac3f7832d212e068c3f483dd0ef60e546608c8f0cfa169a1cac81b0e920e5462a92e918d5169e62992e918d11316421881b0e9225f40428c5523a631aa235c0e501de001c04184c503450fee5c7841f07aa0f6c67b43f7805e007414143a790861d24042822b18d50e863a4878b192105b61fd816c872f1d244be82a71c1e32420b6c007074229fc0b643958e9225f433e8c9082db0e8487c90ff085246040b68394854f1d24656415b8bc21aea077c663054e198c63e40e582b6001c07283a7010603bc2b987e50f7e3e9c23583b481df03940038fe3074e056c1cb83f707f203bc39f918121f103be041856f01de039a1cbc00701ca3f8c41f839682b7001c07283a70b4e0fdc1fc82fb0f7a137455290f927ba056a17dc083060a0bec07345ad80be468c18745a7907e039400384dd072f0d841d090f923020e5a2d1c5db0d1216765ae811d0cd916560ce8818886736c43d984331fc623822c5c67b0d023232262c409080e161a1cec5db1031050e409814314a5039607280070f76056c1ce84c4824b049427744c5852620fc262873a873b0a4c256839c8b0f16942dc80e68b0300342bac23f01ce0cfc8404561895a17ac398455f904a08ea072c36101ca053c7cd439d810615620adc361107e020c39f873d00721c042ac40e5908603941ce864681cb001c3dd800706c20e7441f80e5052a056c2af8b690e75103e0ab840e8abf0a4c262c0830dfe156221bc14d0505056e06985a702b5108e39f873d0af63d32072c73f232a1cf437f8b691f9e0394069815a883f0f645c7439d800e1eec1b0839d107e020c550841f2316156220fc8130c421cea1ced159000d0be63cd839d02060be220dc8590dbe1fa21f5c79b21450bbe7788ca285c312ac30141c98f7a12bc39f4007800e210c0bdc633042101d642491d4800f210c1088641108649ac42182110836001c3a98cc7196201d431d8ca480eb001c0e4817b074e01d20e4c3a3104a072441f80070ea6020c20f829505260bbc200872b2522126c0e88123037a4cdc170849285df0e8c1b083d9107e001c3a9808318b2108c2b292e1003a) (q (ReplayFast.packedGroup 6 0xf0a1d7c3290092107c02a86f50c921d640038489001a03ac7c683af0ff221249658c0d1d2e3c844d7822b12e22cf21d7c991103625cc4d3923719e6361c6d68ba104563612024c489075e012402a448986521d64101841f00aa1bd43248f8d000e31146638c951856316433e83d32371107e19487590eae333a1d8c14f123908161028f9c874b1334268904c8657307c5bf8b53191106de0db85d286530ac402a800722b21eac3dd8837029e18b421190db064e22fc48e42dd810620dc39287bb0f5645641ff83fd060a0ca43f742b18026015615892d500a90a2e0458cbc80ab015463a8055083e1d646524055883e0ac437a83a500aa0a2c16e826d065631742be8035000e030460c8c3318e61a04869432b98ba001c0068623001a085c2be803510360cac72d897310ae47544d388ff104e12244c78ce28657003410b857d006a14649a683b1089e19ec19542dd8516107c1d280550afa0ac4003939120ca113c3cf8521042e14ec3408e431a2a3a9c6c582dd1bf914861b18ab5106e010a244d2371b3501561d2841f000e0154145848907521a4c45d9339063a0d340818d82891330cc4138c811832003463d8c4b0cf60f4c9a0428b800e0e9420f857d021f00d460c8c3316f2209c1454055800e107c1d28d9b0562015413c88271a4a15f437a810f1a4a3b9c2be80352596269c4a8895f09123aa434091d507a6382c1b1916f036a065c9af8eca89131e7c9a692c9089e022c765410f800e366c4138035179e17d40874055883e0e9415890650f3e3aa434093912542113c692857d000e020c2448bcf00aa34942be8035001a0cac1e98e0a89131a0401a83db06550e9620f82b1000e1d642f883a5091209e4637863f1856311466c82dd21a63164341867506c645bc5c581b5197912262ff83a50562107c3ac85f1000e4e44832844f0f3e4d6429041af891206bc3558b328a4314842fb86810cea3c8469b8dad1cc23c1416e85c31c2917de300832b0b9e247409785f70cae1c1a300d04b0406170e0da836322dd14864c8852106561fe42e145cf8b9e0f441eb8d008b9f34441e98df88b874b2c4418494874b173c3ac841f056217fc1d282791856180462c83d30b861a0433a8c95197a187e3cf92c88c0333641b193c922de32540cb81b508ae4da465e45c3883e001c3ac82b1188a209c2f885c2874b001c041939120ca1e7c950805580aa007421f843b05ee0e922ffc759083e18042e7800d0562107c3ac85f1000e30ac6228c59104e0f4c2e145cf8562107c3ac85f50b9d17962f2826a8beb1a0c33d852101822ffa2e7c2b1083e1d642e785f18ef648bc83245cf8eb2107c2e78b8b07b630aa2e7c759083e001c62288270b8718fc8ea43b1801a364c75083b1246d169e0068f831d0e376c6ac82dd1c59080e42688491c7901561018f2f00aa397224ac49506551666424852c8afb15f477387831a4916260038c328afb1df43c48d228a7700d419545218d061a045ef44918922125640185f089230cac9518c1f0f0632ba215c3db07b2305a20fc2b10813020c265409586ae02521f9c0e107e622a21f8c68716b90e7e1ea83d316e10ac6421821105620e7a1e1c84921a50e7e04182d70f36002c3ab80070532327c41387ab22b220dc3dd8423064e1a746558495191e003c34084910b310e561e883d719f90b761528ac28563210c1588211033f020c0cf42b1908608440058757000e020c6e082d70f76456452f877b0f364cfc34e86c31dda3dbc158882705ba1d5c04183050fde160c9528cc085bb1d5c61290d322510ac66db8ddf1bb2369c4498dd0847308e48764299800e30fa145c3db22c909361d483f307e208a612583b482cf059c213422185ee12dc20b4167885208f418240078b12001a0b1c7150b4d049e40d932d024d0496236934c810b10240b340078532001c09286410bf5001e092828b1076001c67780850f26452c97287c5113a129419a8473113502160038125072a4b541e1808319de039c14c82dd06962a8c14081631fea08a40424127903626744d48126810b273403f824d0109058e14c808305ba197c00392d5024a0f0c1458aa309260d847e1852b19de058c8ef86350e4e188c3cf877b0b920d2c1ca80e70746273489b824d0a7604bc6e183dd20f608820b1c3611f86490c4744125853220ec0038083024a17ec0b186f70f26223444e827908d2173c2fa41d5a18202fc3e5850e82c7001c551883b06c20a2c092829902c620642e4828104f2020c0d3827d0bfa181416e86070746273489b8ff1083e04bc393907b23aa209464c416385021c4c38a83a302c504961b0828b1076001c0418fc3024a1e4c8a592e5111a22741588187094a14ac239850e824b001c1b08fc3010617fc0928eed0a562a8a092c00725aa0a642ff8f8d06c23f0c2e4808305ba0a2c3368aa30a5604941ee84010e4e075431a8221085641ea110c81b133a26a492e923d183a47a479541d5800e19b4551812508020d847e180830a564b5414c85ff1f1a172416e881b0e4e09e496a8083139a156489b83fb095a04bc4cf852120f626143d38d071cce39546f78da31cd9049e40d92cb247a1ffc73a8df10c3e3422092c00706c23f0c041828b154614ac2ff8299024e1bd441d871710d2219c3e786c5019e08842e1839f0afa0492093c00706c2) (ReplayFast.packedGroup 6 0x11cc780819926ee1be45a640b9806a19040938247001a0b8486c8af5085e049c12380b921b22bd400682e10e9203943a483af054e309c65083d31a6902e60938247001a0b840038839072a118457a83a7000e02e4079882701f1118686c8246872b37040938247001a0b8401a808304be033c122834709d606641ee8af5072a10be00383af0b1603cc1e98c24872b049c123800d0e920394003881b075e3104613887519a502e696589a723aa02e4089c395022502e63a480b907a2291c67f43a79dda056e0ad86b916650ca62c582ba85c321344248e3305c10c9e20292ba848f00d432082468633154439283ff09320ed2123c12702860ef41238af5064e0ebc09a82f90652128c15d892f0ff2200c42492cb1712328c4d389af04563ff44a88971082a1b4c34e85f307ba160c480812f0632097448e4327909a0e7c15dc00701e747543fe882710464cf407991151bb9091e0938143077a00d4003879b0b560664864832d057610bc43c82f910b60ca434581ad20ba0f74209892f074e128c1238326874f0be41d3822b17090aee01a8199065a049c0a183bd000e0ebc21783fb05f2118415d9019064d118617c83af109a050c003881b23aa13148e98827173d10be3cd82fba72a0ea417d42ab90460aaa17dc08302ce0ff404182fb07fe059a203c81506ca0d9c1ddc38724450ebe629874918a90ca6215832885f331a43a48c6a828b051430142dd86c60a0413c929d037a171a074c36f01d1095e5bd87811711027e04f821b039326cc1bc414392fa3302093c035000e01d409381430c6e00320a1c1c922b21eac11187bb106e020c86d840b0e7a0c740a187ee82af11e42338416824f01d401a80070106049c42a84cb106e0b5c3dd87ab22b21e6c1ee822302ae16d416e8a5f066a1fbc6de832d063a104c205892b04ae26a491e846a82af001c093808305ae1e6c17c882722b23bb43d58075001a1a7411183dd0f7620dc265867110aa00d40e4840b21b60c748ca873f0e7a1fbc2568701229a160c0158023032e00c41bd92cb04da198c4d389af044e25dc48989710da2467c0ab42f985f236943408db485f319f433d8d9e824f00d43208126844b117469641a186ee0df40a884168283008c20b8378824f0be40d08075001a00d40038083099620dc16b87bb0f56456486d8af510b20f74112840b0d3a465439e873f063a1bfc38084b10fde025c2c1802b006205041bd8663044e049c31a8c4925a20f4c9528c22824f049c32d864e82af384470c8e290a8238aa07cc0f907ae0f4466f40f99ae20f4c670407580ea19c401a83af02ae18dc07c415781061e6c2d584710e1e15549ad84ef095a3c7c2ed805f02ae105c0598079214d0ebe03a80d70343020c0d040f981f2323433f8b7a80eb020c265807486ff25444b992a326f10c9e1938ced0efe33c2193c7830f1a377a03ac2f9006a020c16b877b0c820c9c10b8b77104e0ca403a8b88864f45643d5822307ba020c16b8859006a1eec84b883705f2001c1bf87ef0b0e100c19391950e7e1cf4258902f1026025c5ae859d26c10dfe215877b006a0cb4319863b094624bc209846086530f5c5b842f9800e072401a42bb972a2e5a10bc00716e5072604181838f761eac1ff83fd0b0e1fbc20e830504ca0722087d39d025103ce0038c3481af1864341860c813320f4547404997ce10bc79c4035809217ec02480f3075e03cc04c804905f200340058a0b0d1a19c408784cd103616246398c81006a306462582bb054a0f4c7f34035904e00d469080d71c0d043e34c8a0b0015029e1ab80a681e702640c18049042e0be426680f30f32001c08789bf269d085e04c81830aba012417c8b790b1232044138c1907b614820c1c0f30f32490c003804905f202640798183042e208c1bf803518322de464083db0c79085e1bf80351b2e175c1dd91b88133012417c8099065203cc50586970d261a340248217269d0ca602482f901321a6419442f9810603bc13e8de1258240b440a86f91242016409f803081330264203868f141603ca170c84d109238e2155c825104e371a0c1c6950f3611f4155902d028b051417040998ea201242be818301320be45f441838afa157c3a8804910364d3c6138b871922334c244845710921e3c5398e69216e13c465c85cb030632b22afc57d0ea201249a7855f184e2e1c6488cd309121e3c2cc457d91aa101e3a88049080e122661383db170d101e203882700921222203c7510092101a29dc7a722b5148640d92cb0baa269a244c7510abe334c6138b871092271a203c00718810ebe3498329941603ba158c58105fd085e3a8855f19a632444498cb881e7012407740558cf64752024c04900aa4b540054055809200d402a80830652002c2be83af0562122434b8155080e36e4140843106e209ac9b7858902fe0cc40d888270c7203cc10b91d48a3309e40ce4407810610349c840f3880e03cc76144d18bbe09aa244c0550092002c1d7848900920ca428c84d1104e15f401a91d48a3330641ed8b7889a301242c444cd899a34543c08d22899b1e0c3c78ea689132de43428c72883f107c5ef867717ed107e34286791e090f0e35583c28093012431c80548787027c43443af8dea1922024c41f25aa0ca4024841f00aa1bd43248f8d0eb2001c1d78d590b4e3a1c6ed8f8301d6))))) (q (q (q (ReplayFast.packedGroup 6 0x674620427f8406012410bc7530531080e16e8203042e01243a9803505de055413f8cc10ce619f465b8309191d0bbe16e827f0092085c3a98cc10cfe2e1216ec0350c6e080e101821700921d4c13f8c9f0ea619ec66042398dfe12b423285e72379080e11c8217009209fc3a980350106327c34186750d022e1465b8c8f0b52080a13fc217104e01243a99341199908e611c8217806a001c10b827f033b11dc9c886f501060bec13c82df033a0bba13fc27f042e0dfc96a828d001a03e215fc837034d09fe01a82171fea0dfc2c5803500921d340fd91b8842f01243a68cd3109200d404381fb06fe330c413808306b2475423b867f06a60a9a0fdc77d19a63fd413f40b9906e085a02acde114ee0e1c2924049810e095c05c804906fe021c01a8cc705c2212402a877b10a614fc6af82bf0c7602c47a192370c26172c3198cb080ab209c31d8cc700aa3292026c14907524f1412088fd05ee0b7c258804d00a6397a05cc049104e0dfc0438035065218ec0fd8ff5017107ee1bf808705c221241ac40eb82920ea49e2824111fa01a41b283670502171c42c8429085a07ec18e92f680930dfc01a80490c760b72024c37f01d6012440d832905c2212404382a706fe331c33f90bc86ff190401a435382aa03f494b82810a31080e3558cef22921f4428940b98c4a021c19492d5001a080c8ea8087040600d4003881b0ff6209c05c8de919e635e429d938c85eb0bd41a943598c0a4752195c12b04d605160178445025103ae043803508ee182413c82810106067431b80eb000e18ac05c832923aa212417040eb8ce203ac3cf81448653021c01a83290c5e17f413e8bf286533fd496a8f8c851b00d43208049806a18cc0038035051a0bec16f86f5010601241d48379167604fc13c826b095a04a4177c83710310b7e04182da8093021c01a828d05de3fd496a8f8d0092206c194892b133a21246628b8918da0b7c6144329800e26a491e923718710bbe01a863305dd0bee1408aa685df001c04380b9006a0a347fa92d50092021c7c691d505de212460642ef810e148466c428d8092001c16e8753199a0a3461f42dd8092021c12b882705c2212416e91d485c3021c66c42dd810e0afc66742db85ee12b420b42bf810e1dfc66c42bb8ae215cc8a442a797161d345c342178fa21cf2024c087006a2f6415382171fea1d4c02442a7842e1d34153867b0d062ff2153cf3b0cfe2fa2146c827268109fe3be8c9284af001c62242478ae215cc4324239810e498a10bc21717d619fc79f42178cf61a0c5ff41f7814a13b498740b9904a209c6e540998962378437a90310131021e01a863b010d028e1b1827e810f028c01a8087017216ac575847508ca02c434c8083082e1b7413a8141032207da051c087017200d4123821709ba028c17c8239075e0b841e8828d026e0ca211cc79d06c64e5411c4217810e02e401a85b90b4a085c01a85b5048e162c05c80a305f2095c1d782e107a20aec146c3a1191e1e046664257806a02e42d285b9010e0d8c5288256848f067c05c42459046310211cca5105b5085e0418257095208e2079c3d101e506e641388231bb9021e05c8035010e033c06985b905b5035e0c28d528147020c122408781721e7401a9395017200d412b80870c8200d40dc80b8810f091c05c8257006a035c32080b90f3a020c16b82f90146001c155803502864b2c42d89a7134a26bc4af895912e2085c202836309c6360434d808703322e04196822b07b2401210bd2cb135e25c41de80b90f3a00d41d782e107a2475410b832d03321fc41d082ef0b06323c6be878104562e2210bc3d1259626c44978413200a0f7c10b40d78f3a020c16b80a30686137425481d70332160c876814301ae089c5a3427f867e0bb41f042178456085a0dcc08304fe282c072802d0a2206e434d42578f3a020c19f84590fd5091e3198034848b09fc13e8407027e0dea0d5c27b029a24720b0c363057e354a093cdc104be033c12283b48173022c31d803481470a9c655408b806a19040938035014616e405c81612136040c370858b0f32147400380cf021204349ca863305564b2c4d389510292360c0f9868d25d61c9c01693fd09de113c0d585e301160d620d5c00705564b2c4d3895123aa12449bc40a3806a02e40b08257048e028c3cc9395010605242038a0b06f64ebc3468279016e171c0d580e708b21b143f5831d10d5095e3cc925681471e64041883905f6424c24787eb0146139c27088632446204c3134161806a02e43cc939501ca05843cc828d1416247416e869a837317a435f81b90cdd058612383fb006a02e43cc939501ca2f64093800702c2426c196863305564b2c4d8892f01f247543298f0d21ae095a0b0c247024e0fec01a80b90f324e540728bd9000e18cc15592cb136224bc0b083dd01f247543298f0d25a6095a0b0c083006a02e400382470c66101c09382ab2596269c1fd8799272a03945ec881b072a123c3f5858308b2058422780f906fe0caa1cac2472596269c4a8803501721e649ca80e517b2020c43c834908b24324433886b0b06203434e9223254a113c64e8f0d09290a363cc814d027e0a3413c85c682c3488c8168813101a1bec14084e910d2058409f854e85f74aec22c88a2848f00d405c879905f503e6426884918ad03963cc85ab17e6) (q (ReplayFast.packedGroup 6 0x4d442483350b96046c5d18bb118162f8441683570dda115c696411b8b96372409a83dd075209dc097813f029a17cc4a793490e9e2d9c71d8de7099e0f541ab83b9023634f219ac74f1e8d0c4618883350eaa3d6a19ac83719de0ffc3be83dd066a1e9c43181fb090e172c1df875518110efe3be868321061d542f98b5f1c6e25544a7833b07aa26149a483bf1ac5121e5f68f45163e386c6df86eb06760f541ab8917081b0a946a24335906e452419a869d081a1d5406d445b8d0619d45fc40db981238dc6f180db1ee510360ec8bed1e8a386c6df8f370dd620b458788ca8427190c03683dd07520a741278c111eca3d2c13b85cb0d0604bc2f9894f2692116a08dc3a923c61e8413e840d06824864243843d02364d64948821288b730447a586830b963bac09a8dc91c8237ac1ea8357077220b422d82a51f2235bc23ac34108e912261ae864685770aec23e445b90921bac22d447d8b8a3fbc216447ba43a131c8234479869a11d609a83a923c648643d0827d081a4d6408d8e84839b45440e690aa83f7023408181fa88e3218c96e446f825e004c7a4846f026a38fa237c683109a0f5483d446ba386103474642779aa60df404f93770fb508661ae821882df413426b91fc820b2c4c73e847d0d2a1e7c6dc902100a605bc13b80b301a6041428b92a688cf119c72c86791769056e438815a881b07b4837827d23c60ddc0a6840c87eb36e41fa40c79cfa053c06341ed84fa1e8c1bd81ed102a4eca0f6c27d20de0dec29a88151f2d07260f681c882b720e40ad44678d0a19dc5db44658b0e15d2231c26b099e4f3a0e9c24303a50a660a7829888c3066c01d444b84fa41bc48e8449827e0e3a15fc6f5057d0abe40891b5055e219a222c17d106e12bc3e78744805700ac0d285b10872069c2258030886b11f413c828102dd10c61158b0a885f46ac0a7832f01ee4d9c0c88fa480bb11d402e437f84fa41bc8f1837708d211ec20b405594fa015216ec47d00bd031e23e837f065e1344063429985ba41bc13e8299124236e4241841686db0db415c8421879e0f8457b440d88da105a1c7c12504d60e3a1fac26b05190fce34386168787015c18a426781360b4a022c2790db90056022801504cd026e04d91ab08de0a5a1e0c46f082d0ef6976826309350b4e581815505a6026a1dac6950c2d0e9e3458420873f1b0c2a24395a0de1e8438d8815275e11221bfc8e71cfa156c5894299a1160a6452c881514650dbe1bf872c81ef205c07b41b786de06da107c79b041d057e1fa84c281df03bc0af438f824a0e3a146c28d06a5095e408825686a746ac1a9438d8e02277209cc43f02710dfe41c90ba86b31a2c81e402b805a00aa092c6f90249076640d81d8855f0f041574339871a3c5a197c5dd11290cae47084c886532134838430984362312177c81308690b86048854a85bf0dbc52b40c98f2e032216ed06f0a910a668378524852f10c40d0428da356103213fc44d101e1d0212bc817078645b210bc0590919080e07185ac83df20dc0f741fd946630ea0fdc7cf055907be1438594838f205c44a80f6837f218c93e40f786ca103c23f841681d720dc24d872b166e021e0f7886680ab071c732404d8d563bbc024d13d10d100d601a80870092013402a80eb0f4209f438d8721102a113c23b8921025e06fc12b80f70c4106fe003874d1882328407bc82701ed03ae02692d500ab01540268049010e00d40df81f107b603ac15341bf800e00d402682fb05be3fd437a80550092021c041864101d60ea459d81bf06f209e494e83f3027e0e1c018832b15ee12b422685070bde118c03f84ee837f0e7c5ba83db182901560268049010e00d40df87a101064b5413e86070e420f6423d8055054d06fe01a8641037d07c6615874d184d06fe02481bf001a18d42fc8c48837f10ac5b883d716ed04a645186c10951044e42c8819023e0a5a07bc8551fbd01361bf8087009a095c10b804d810e210c9358035000e044c0fd804d022606fc0fd8827009221540438035000e020c0f88cc705c231bc1e88c5906c62a1c0a48a4104da09d431d8129194a32c496585cb1f16269c4b0896f12ee03dc2a089f1197a325422781fc81ef1a3490488f3044e02b4367869d01ed07ee024808703f62e2c1ea813518b107ee63783d9171506fe08980871efa012442a8035000e020c0fd8e3506c6080c6038149001a2a1c48e8275025232c419783cf201a07e40f9868d044e06fc7b8420386c62154003808307b60f646b08e8f0356004c1d48ca51aa6058491b812f027e05144d3850b12a235dc65841fb87a20f54747804d180d044e3a9804910aa00d40038083198207ec0a4804d18d2044c1e88c5306c62a1c48e8275025232ac91e89a7135e25444af8971106e18ec64f85cb2546113c1018cb70d1a06d40d388f52299080e34f81fd1272323a094c4b1107a115409492f283f71d4c5c283d507b2314c09a8c68833b06745d683d91be507c600685ce82270034089419d87a20f545dc4049800e01243a682031882001c10181f1053200d40ce80490e9a09fc0fd8ff50c6230dc61a8999187107c60ce8035010e01243a6827f03f6080c003881b186e30f46208c430cf64b5417d828d1092267c0068c1305be03ac19c8c2f186207c436e42999092310a0cec27f006a01243a68203000e) (ReplayFast.packedGroup 6 0x92c0018418816b0ea41bc8811016a29ec4eb8864816b0ea405a433580260884000844904210c9695b85c48623004c110800107520ddc1b3838f0421088600b8029019603644568033266241bc4ff848b04ed077645680330f46461a000cdc9075200441fc8000830b186c223845e82df05cc3134059890a09da000c3f1075205bc0008d5306f229a402c841103ba29c202cc43314e10006000816f07e2004c008805900ae0dcc0c2813f0442458c231808a84430884008418586e6015c09f818504fa458c2314185890a0c9202cc5bd07524a441bb8a69102a084438e8a7100b21ec41d2416f80020ea40b7837d06f2499417b80ff8752354c1be80110c3a185407f8b3682df00041f8801102de1bd40c2805706e609e413e91630669061600883a906ee4a440b78013029a061425b8f2f082e478c019418580220ea40b7818506ee205c37a8311085105be009800b090a0fc42de83a902dd088613a9077107200e2045d2b707ee12f2000c3f10b7a0ea420d808b000229c2045c0110752106c1bc837d07e2004c045828104fa0574110408b8b7a121404544338b7a0e9220dc3a9030a10b2188c17306210006013800087f320cc42343f187e20d0c1af83f8883306141bc881710224db2208c0590f610fe61f88347868e00441a1815d04bd0fc61d4842d07e2061487f43f1875210b4125801107e24cc412f43f181ae10b21cac27d07290eae34990d5075623621dfc92104fa2054960431b8636003a1dcc34704bd0eae35986af06090e6606e8cda8723409c9e785e486bb1bf419a433984f21bd419a4109840a042219acda9082200c2192c5bd04ed0c4641e84710c4d0a763cd885b0a7a1fc20fdc2110f5603ba013c0270b1a164c64a4027998e163c6464011804e004206ac22301a900460fd8010849b481425d857b229107ee120814900d90046009801083bb16f40b7415d915a00ca084c0350211054e9bb93628217054c00540b5874a002a021c043243d022e0b7800a80230044013c3a9031100460ae80110752009c59d9291016a2234408843301dd009e0ae808b027e05341d480110f22042c125823d00860a740ee802726860a0a085c15d011604fc0a683a900221e4490f842d08520a743db87e50f661304126810b03f6227413b424d81220934877410b821602fc3828282853b059c048831501760e3c6b4415d8022057414e815d01690a764468210849f207c20c415d826a0572086c10d1cfd05761ae932f02b9078e19282c282bb0d74008821104f209f40f18d5b120605720f1c89d0f261bdc05f82550a6e216a0b3c7730eea024c05d415f8f8a430205ac3ab1ce501d637683570c15012e90290f10876192a008c3a903120ea4025808b027e004487c8377252220441b2917900ea092c1d4837706ca022c0a690f925224cc422f88151afe20448bc881701de0bdc25a816725ce13548ca4075902a35fc0058817243e10b49308647049e23542428205094a0fc40778af5232a1e9c03a8cd119662e3466d8c5b192e32fc375893480230044045c3a906f220448bc932f00db0ea40f184288023061400840658a0e19ba021d1b3073100460259241068e0ea4214921f06e604fc2448643008601943d387e300da4a7405a80110af2057a008c04b0c860ea490f801110b61334343808b1c1a3b947748ec117a23aac2f68ecc816b012c92083a90912019402190f106210196025924109120ea490f824f0086015c20d87e90dca1e647dc821904ed010e025813f0752487c92084290912010c321837300ae093c14e87bd0fc601b494e8339066a235442d80650d0e02d418283f900ea36747068ee91d822f446938eab1d9a0f5404a4339a40a1ccc01c4335809649041d484890623093c1d2429d8e7e106c3f486e50f3215ec141802f0975093e3f38b4880870dcc02b926522724f741c887990c9607ec0088042820f015c944881909561be414140b595ca2b2c5498a4b13c24f2c56a406d875210a4323821b1579012e1d4806d0096041c036c0b5075201b459d8811108e00d466d4219906a122a036c035075202d410c835d181e3d8c7a486472386172c036824f08de078a10cc0b504fa0862083c3a9020d02d601a80b484ef08140054181903e41aa084c4fb1dd502062b785c480970df4025818101020424216421380724a345b441fb89ca10f413c848a83130624083c107231d078e1bc83390329073624292750a8e46ba02cc05900b60df20c4c18906f9043e409880f021d05be0b784d909a6411a0a9c15308f6272c82641c9902a113208dc8150dfe1c04207837881bb325c27b8cbe816b1224321806d07520a74127813501ba002c5e88e0d018211d413b8eab1a4e4bd40a682a5013a02d484e40dd80da0ffc1d48135039237241098643053a093c18880c1006e046c6778837039a11d497a815f01ba352c0818e1f17e2078c77f40dda5ea00cc41b80c107fe07241ee85cb066a218c0fd84df01ba2ec45f08b9b0b1e13e206ed0830be625544a78947130a4d243be803316da137c77780dd1c2e389c2c784571a61037606e82a519ea39ac6aa4335906e45241328422839b2fb458f8ef9055a163c0888103039a45fa08dc6430426046c3a78f5e8237190c1d4824f053a01b410981351b920ffc0e4831101820c7408d87d301a611e208dc0371b92))) (q (ReplayFast.packedGroup 6 0x2ef219ccc091ee63d6c8098f7e838b254c4b28339038a2fb45f889d1180107161ae81c51ea627447b5435d9e5a3cdc8098f408673386c70f89d11c5d0206748833901010d3e16a8789103e26844bf80211ebe387c52d8f62869b1e7c40a841709021c7a031c1f700c60b163da82c50f710d1e7ad8f4513a23dfa062c6ab0d0e0314334880f06410d0671d8c0b1eea45c46f3433b80ce3c647488e371f2230246f18f7306720eb48be43399c6e0f7c6f141dd8c76176c34481dd00bd0cd63bb87710f9a43a2190c6870d560c82195cb6b14062ab45338b0527962d0a192c2af273e2682190c0490aad01060e4932d00820632080c8390d72178459988690c4e086c0804317903e4152189c36f0c4d08d63558a5d102e204411a43118e2227c43748f94844b1ba42e58224861b11742cf42e781b6344c5de8d891cc639e46fd84671d06025474c40498db60122171cf991e4a37ac7b28d6f1822107c7bd80951c810b6683784ce85ab21344248e3e83ef493497a886681c707dc05286b101c6504a169ce83038a39c2157c3d907a22ec211ac1af22d9010642b932d125e08d468183df19e900760c680408037007440682af003627b43b980fb10d5006e00e801b0f9a1f2c161850f0eed08760e1821b043a21a207dc9030646102c01780fa85931e3c3c48f24819314243e5877080a303240288abe858b476c43242bb84061762159c81710220acc21e82570a1e48540718b32855f21748998770813f143c90a809e8123059c04880bb069e00c2065c7910f6a032c0a087ed101a356c7fc429d8f6a16bc2d0828f1ff220343dc92f110c90a3e874890301c209fe36293ec8197050458880ca811b023420742778176092440c802f2501092605d80311ea21dc43bb87cd0585091e3e28837019a2d84433423d8b22136a062c9b3018a471c777413b8f6a20e487d813a81e7213407941418f6a04ee09d886481ff1aac34380ff0625036e06d81411a2508c68b7822115ed050606d81408443038416283e0841f02741734157841e2eba00fc157003d08661998886841f1d4c0ce41e39d320f646074003800635bc3c28d6283bb078c19041c983ba0722101c4830781078e8049175040626d20d0c1a11c2d07761e983d71bf5072668183d11a2506867318daf1a723eac79141899e92103470d4185902e0722008c70315da00420bcc6ff04fd05763b682c882830f645cd412988b63cdc33c8bec8197203406541278f2a15ac0f18770821719c49f18bd88203185422840ff8d0e40ea06dc3db07ae2ef206ac7870f0a3c6202cc363082e2bb402c40cb8f2232a43b840b5a25a41ea04fc7cb10d5024e156824709fe1532032c551055a027c35e8064811b14342d1408b90721f2c171408181b63d12033c84b109a389a02cc8150022105a020cf4b1bd630447bd86511c810046281856a80071e243c68f9080030ea40c48003139a0002001c0010022010431483a911764ce434990f3059e0eac06a8067248a010c1a09219067612cc001805880cf43cc99c83ab11760c743498249069a0444322404180020ea4008804101020a3c13e8066810346cc0934043834209d413d814080830004294800104820ea4216815d00020ea40218297003a00b41c7814900ce065417a80408087010c00083a902f1010e021801102ba00041d481268087010c040800107520044045837902a20a0c10c832504c2186c085408b80860c941b9821524ca09dc07f808a810300041d482d280870ea40338000800717042b9930e80030004318801080030ea400883f907520204021800321f2020413e827500021e8c008884106c22a9405a87ad011a032c477408d811a024c8c340cb86c20b6428d40b5810215a400040938126032c06c89ef0a9902061af80038002020405a81850022000c14e83a9085a04a44c5825f0b6604042a641cd85aa2db45d841298022000404083a9016a109c0948185915a467401941298252456205ac3470103000c00083a9002202040c280b51316073420d837d06f2204440a84110a9a014c20b84b3269a030c05582ac839b15bc23e40b5800202040c280030752004425b80b506fa354c1bc8817102a0d9c1b28411082e09ec02982bb096e12e42a6861d0c2a065411e90cb04961cd4885830d06561eba0c2c091011a22b401991af03b902d60088003075202d402b837306720dcc02b81cd04ea06120e6c28304c2186a05ac011096e0732040c003002600041d48081046202d41be837924ca4ddc208854d01fe262a05ac0010026000c0408231016a262c107937700ae08842a64231802e023404988ad006615348379386844310ec9c384bd04fa4ada107c98b075200441bb881106ca10440a6845f096617142a68103055902d6001801300020ea4008883d097212dc2e281cd26ee015c1b980b504ea09f41ae87ad062d02d61b98057107a02d456282870c3507361d48377029a105a001c01300020ea40088221000607342168427083204a6431820f02510736009822100060ee400840b586e608c409f810680070ea400883110006016c140827b0016081419281cc8007004c11080010752004419a837906ce0e3c05a8003039b10b447584188007004c110831107520cd40008d5306f20d9c1c7836505061e8c05a800b0022204440a82050aa2073421683fd055e) (q (ReplayFast.packedGroup 6 0x7340ae40118c3e0ddc02b86f70022020408f40f9a4d60eec1a08bd900d6045c00e837700ae04bc08681cd025203e40aeccdd185a0d3c65341298d36216c3c98074821b007408b806b06ee015c1f5803501f30ddc13c80330dee1e4c0d3885b066a020432c815d120621aa040c7932182217c213810d085101ae1a080810776071418783bb025200740978341010207140358c712326332464b8c5b19a23d9c653406b806a01ac07c41c5a4d604a61dd80810682007409482c305cd062613c83208043316c0108ca6825304bc09480350dee1e4c0c482ab07f62f6407d81c48043213401041c5a59647544d3884d100625442f98c4c81f70a3c615878f192902061a081c5077609dc04080fa84ef0eec0e2834105ce1e640a041c5a4d60eec1a08117003a04bc0a6813f07e2004401a846b038900463cf9343002209dc135935087e30eec1a0801d025e0fac16481c5838a207c65343eb803a04fc0a683bb022e00d437b93430f2609dc9a88279066a0f6e2e3893c8777053c00e434186820e2632080ee86830d041c1c64100010d06060801d06820da43438641141603121b4c03500e9093e6538c9702b230b41278b8c8683007408b837704f21bdc3c98335027e139444e408184320202192c45d1dfd01d60e6807485a718dc00041178316007600e83788103076401a8080822b18ec439805e816b039432340a199ba335c3a78c8480ab329465881151715010605a8cdc807f0154638401d803a028409882d30142007402083a9007e03e65ec8117006a09c407c8c71013e30b208bcbd907f6045c0a1ccd11966316c64b8ca70b96213488a411797b20fec15581432596269c4d789b112e224bc19282f91d2608ac34e811708290c965c28b7106d22dd201fc6890c76077401f87910f6a1af418387e9022216fa169c01d05a60282190c4cf07750b4e02083a905a6031c187c06b05cf00d407c8cdb18e230b45178783013d0b4e02083a907f60b4c6648c71171a311c6168c5b192e08ac42683df0f1e244482a8415032e207c4968ca712e2453c18742d3806a0b0e3da86f721820e248748dd50585028693583a9003a0104050803505a6031c09442d3875200d4169863b02510b4e1d48035004f33246388b8d02b2321401384f28143007437b8793014206262828335111904a6638818919b9028600e81290f264d0c37b8719111a11a419a826b10b619740bf80a082531e4c37b801d111a0e0c19a4041808203d409485b501dd04a63438a0a81eb06447774041a4d60ea402080c1011f190434386ab064206444078eef011e199c2b685c10fa603d2020c7930b3500761d4801d008204a407d827f843209fa040c08105a644b41738e83177a362474a8e791bf63a2441586e905c90b9e01a83fb05c509fe01a8c7104e21c9c03dccbf199233445c68cb3103a08ac03d42198f3605063da83070fd2355c43c8111212609fa07dc3fb01c200d403a40e18f221ed40a0880d1ff21dc407d93ed0aee44cc362802f01c20b0a094c01d11aa0ea400e80410036025601a83fb00eb30b465f8b8d0cf2025200dc7b507d61e440a0880d00363fe418a837a808300741d483fb008204a401a87270432031c07282e31d0639c46c48e951cf237ec7448e531d32207c03a40e58f324e5407242e3997e3324659869f00a90866020801d02520ea41fd8035230a30b404accbf19b62e346598c4718b6025464b41298f32032444640418182010202accbf194e2e34623912f18b5010600e80550752010484f8c2d02520b9c9108067013f336c6538c4718b60a9440f832480ab0ea401a80c100831ed446990c10dee1e6407d93ed242a1c7c87486d7127d007693583a907f60dec04f8041018e05d402a8f7b003a4bbc7c340558312344c3c48054831333246538b8d185a316c0ac881f0f12474a0bac03501e3454c2fd4041875209b41fd818900820b8c05accdb19ae30b462d815911ed01060c482c9230a0ea41fd86f70f26068419a84f100aa02d40208c1080ab019c7418e71177a39e46fd8e8900aa207c07840b58592461403383fb00822fe40ba8c0117e22c3c2c8887c8083019c653881f225a02d44d0804103964af411586551ed506261408279006a1bdc3c98335034224f42e3889d005a06220d0c7930dee0cd444e8e6f0313226c6a481d4813f0dec13683a907f6030404f80350e4e470c17382e3043218e40c48129103e267c42b8985123606841a093a706770cec71f409f86f603041d486f70f260cd44df893d113a11a404f81d487a73f947c2409f81f6027a19cc94f1c6e4af419c42c9859234e43c38d6e8783212c4268c50851f1e243c38c1a81972c6487440c98f6a09e437b90c101960324147429d9b720fda065c0cb053a3fe449f90e887733d0422e8f10875b101427140a5814a1aa410d912687571f14048433b9886303c2308f78855f0abc5de83d51bf506760ce833a807b33bc41b803c847720b411d43a5906e2ba45b0873c86fb091c39c403d8d561a1c01e89b7166d012602481af03e90d7e5eb877f1fa108667ba8e271aaa3de419988f68313386c6df8e711a8a3d2c0c4821886bb019c51580b4810b20ec04242d384e2076416a8a2f1c3636fc7388189064907160e282af05a637ea0e2c067145e26740e289b881033dcc7ad80810d3e3dfa169ca2f05a6) (ReplayFast.packedGroup 6 0x4400288370026018c6d882e70f564564111840b063a20dc5b087bb21ca108a009c01100260224173404d8d3e0ca2009c005106e0df400989690d561a1c026803d166e2ccc320821b22da19ac299852f0422204c295871e809700d48e182d5185a329c5c68c710d06027a009c37d006a20dc0fb821d00390046002801122b21eac3dd937b0446004c00083fd0b0e1fbc20e830525ae046c2578ff68027004400287ab22b21eec41b8b610c76108a008c0130022001441b804b0bb626ac0a7805f00ea401c0ee835908fe0f8a03ac9ab0dea080c1ce404b8c72004402591c305aa01d463880c700f5007e31b8210803b0d2c6168cdb18b62e340ac8cbf054a066c89f4011800a00741be88370f8a00447b086fd003d012e01a8005009620dc37e87c51ec20044044801f8002219443383ff003e1b1425785771f623fda00fc01f073902261be8004809700d400ec6fd0f8a033416983a480231e4c46980ed1faa1292002c011000a29a400e834300421f04025402180420ea453f404b8752022200ed26b000a000400883a906fd00160088005003a012c30b8671011e00d41578cdb19ae311c62d8cb3194e31c41ab85cb103e0b8c59389050f02325a047c03501260fcc6538d29103e01ce01a82d519b6335c6238c5b171a31c465f86ed06ae066c405891b0075012e002801d009600d41578a2f001101967468e991e923c8c7c28f9907a6060202cd06f089207b2004c09305aa336c66b8c4718b632cc6538cdd0dda0d5c2e5881f0011012e00e8005002249140258257011e0de432080c4809700d47468037055e329c694881f006a336c66b8c4703ce316a00ec01100e6004402586170d121e744df801d05320164668404b80220a64935401d806a00160088797003a012c2cd8095000a042c064806518b6311c668884d01260d5c66b8cb3194e089464b4065802202543da87970096007400280c90b36042c05980cb00ca30fa010c0210001032e15580cb0e920e845608b8681972e146608fe3086231a2064c27d09410256046801080970044025808d80da49aa037c06703b22f8c5d88e271c3e38dc7178e1b1c821a7c3c281cf06ba3ddc0e58a268097012c00e80110c2e0f9434d404b80de0044025806f0022023404a926a811b01bc008926b011a03ba059c06f075d025640a8811058a0adc7fc408d8f6a1e5c2da87ed067a0b144068ff905da0dec0c5837680df0044036c27d111900760088299003a1a2430b926a803b004414c8797137e0074668804b00b32074033801118b6332402c8dcd1bae36245d185d10d3e066c037878b0f0a36bc1da8dea80b333240498059197d01ae115891080b3207466b8cb3171a1ba40f4401d80220a6400e804b0f2e26fc166805900cb1d24620405985561d6c4be805918a22ea46248c4f0b0a2dd202cc059259626944d88909125e01941e883df15862c2c1c284130ea60964116934680cb10942298c6280b331942188b80803b004414c8797137e0072025c00114d249ac0ef87b500430ff41ff858717c9007665b8b8518a632ac1ad8cc08023004440b836506ce00740258001006601ac0108059002601b40ec80650119024e0498dcd1052379a049c82b105a3d7a046ccd7188e20ac064406d80021a2c1ac92c916ba00c429c91890a6601b202cc365102a049c9f18059231214c429b806d80fa13ba010c04b00660074008881100420ea4036926a80430194010807480db15441ff908f04520ab200fc3651022401c344808d003d01ae02580330022204400e806b063249aa035c3a90095019601080348097004440b804b00420194035868b06b239ec07b82e680d70074025806504fe49aa032c04b11aa01aa025c01110220194010806b0096423c1738367102e1a245ae814f136901ae00e926a80cb004412b804b812a0086008801d06aa49aa00ec01106ce0d94408801d000200cc203838700420dc4140826b0aa20ff41ff804b0182187c02c806501a602cc04940658fa61b14432404b80d6012c010801106e20dcc00e881100660d9c1358001102e01d4032807f049601b2035c0350097004400e803306ce00041b28387113900860088367003a00041b28033070e205438e401d80220074010826d06e60a04060804b006a01ac05a804080d70b74082404ba6860162010c79f102a1c6a00ec011102e204414d8367003a0084136806b006a0204505804b0d36032c0b5897902d9032e1b98647080e4dec5468a03155a2bfc3f9404b8f320d9c40a881124da4004195906104d6080c0c2804b1f6e2192040c035008101ae010801106ce0d9440a8793066a139438c4021803a004444682e7102e0da43448e7b0406053c02f401d8022095c1b4801d050200441b38365102a1e4c19a89bf07b50076008801d04ae0da200ec8150f260acc4f94011803a04bc08b834100d600041bb826d00ae054c008802120fe469c0988671019602040ec83f7050609847fc8727006a073413880f9251616ac3cd8311089e4e545a640f986720d1a064ccc919ae311c62d8cb3194e2e3466d8cbf0dda172c17240818f3603240724021802201ac08b801d06ee015c0198341025e0eec5ec8081062a0a0c1308ff915ea00d40e680211965020602b8001027e0622008d26b01f20eec00e811700d60ddc1a0812f0c3e032c008803517c6)))) (q (q (ReplayFast.packedGroup 6 0xc86c804100320be4002800321b20064009879d026e011c30b867100821ed43ad83af003e006c079401f99221d24647401b8f1606e46608c3f196e327c9bf851f0a464a945618dbb0d3a0a7c7ab886480270064002800321b2004c01a801b106e012404b862d236207640e492210e4e012a00dc005000643640098035003600640e491b119ae316c64b8cd1185a0e6466d881d2755006e00c838880270064002800321b20524009835500350066002839500061e6400290d9059e004c204803514161a5c910801e802704ec0704003800a052401b80130d32000c0588fa503f2089c0cb805918e1000e0098005007620dc00c8049006e019c00181c9007a07640318a2b009726849a48c4718b631c46168fab19b500f60a48699009e18b431d832f038e0dec5628ac7015e4f7414392108027001401d88370032012401b80130079010637e8797008100f60ec91b100ce337462d8c71192e329c6648cd107a211740a1899b00960e62009c03d006e001401d8837003201240a4862d23561a5c0098443089e337464b8cc9197e32cc24f8cda807b00dc6388005006e00ec41b8019009246c4033803d19b901260a4869304860a440fa81af06ce0dec46d8ac4803300dc6388005006e00ec41b8049003203040a481ed00c1018e1be803a80c328ac0314019806e31c401d92d50031010641b87c5048e452c9348744803300dc66e8037000a00ec41b86f5003246c4024806700810126146809b06a60dc40b1401982921a4c1679219009200641b38112807700ec9354059988e316c1e88910807700ec01b80670182031c5158c71018e0164030403b807649aa01ecc4718b633441db8c2c807700dc638803d000a05241df8037007646c4031c06700c33374020cc4718b6329c61683df007f207c253403b806e00141468299007609b4020403d806e001434982cf0c7248643bd8793003d00de01a837d24d605d401a8005029200dc41b86fd0f8a091c3a29269219a0e4c8a58323081621640304037a4d6181c002803500da00dc01d8eed01f618d41e0881b12e6269c9659237048900ee1468299034100de01a8005059e1e4c019c37d24d5004682790de800b001441c8011007600cc35c90fb10d22ccc10d803680773704998825f0752033c1144033802200140198035055e00ec8ac869d0c5a00fa01dc005006600d43168ca7103e00d466b8c47197e20ac2e68072806f087c8858100806700440028839058a261c18e83068023001400886330001008610b864d06f5007e16a8cd7188e316c66d8ca7197e0e64616882b0dda207c2e680a68023007c0088baf000a018c6f58e4118223a6c3188f8700d6065c0cd82a91ef5007e008801f000a008474d804b006900860088baf003e0014010804b006a0b541af8f99031a39046088f251f22207437590551f0e4c3c31480a50f4e3d2c1cb8f7a80430044002801f004200d466e40218dea20e43e2824711a600cc3a2401180c631c401b80630042001400f804b06be0b54157801118b602540ec8a2f10ae246c623803d074e00ea04ac62b042100de0318c71000a007c0318021006e012c15782d518b603546238b8d19a233241ef915480971bf43e28247129100de06a82af261e18a405287a70f8a00dc0ec8727033a215c4d0891b12fe0cec06e84fc8043018c04a82d5003e1bd41578b8d19b61df404c804b0042332413e8a5903da19fc82f844f025e24cc6534099812a018c66d877d171a28fc16a801f0dea0abc0028c970d0a012c0108cc9013209f452c8c85057614b4653404b803e001431492d5009502561be801e80c7007c1be8034806712dc3e29144803f00cc66e801f00c6023602c926a80c700cc6388033055e007c0028cd7188e316c5c68c9707be0d5c342878724d61e8413e806301c6336c66486ed0f52245c115829f06060bfc081832d137a0d44868831f1f65018e036801e8067007c0468034803f007c66e801f002200861a58c2d1992311c62d8b8d02b231c43c483df0cfe08ac8688fad16123ef200fc0050c6617ea008c631000b0014008801f22b21eac3dd8617044600cc2059331004100ce3ce80d1067a0c8c15883010a861fb200fc033003e018c62d404d864a3cb200fc033003e02545178011000a027c009804c813f004496a8004812b0044049c299011318ec108407b82fe05f2031c3d5171901361af806e807b311c0318b8c803f00440029245009a007c4b486ab007a082c00085b700f5007e0028011248a013400f803305aa316c0448cdb188e32cc6538cbf0476325a044c0050022491400f92d503b200cc01b83830339007e0088299003d01d603a8bf90cee2f8203ac6850cf23c1a031cc7108c232fa026d245106e1bf43cb87c5019a452c2cd8ae9040206ea019c011000a00d4009c6fd0f2e1f143b982630e7100460028013000200cc0c1801300660044002883700c6022403a81cd238628bc026809300df076416a8cdb188e316c6598ca719a21bac1ab8272809b022403a81cd00c6470c0088d29012a07640378cc919662e340268cbe812b004c00288370066000400886f5011e20640a2928107520de2049c0010dea023c40c852b1675023e17d82da81130e0c009407b8d563bbc128820a80eb00d4031c013000a20dc3e288670752099439c405fa182234c13189ce8027) (q (ReplayFast.packedGroup 6 0x2d2002c003011a0012008ccbf19661a7c6644005a4d60044000891d00060d8c0608279002a00d48b780db032e00146538b8d197e32cc06f8cc8800b0014689401580061bdc00a934c800b3a6c73c8e831ce23a243c48004802b000c23980f10141004600180c724d5000e0008003007a0d8c41b801106da108413188ad027e0534018828700721d02008c003007a067c0008003007a0cdc01a83631242004448e827b04ea0ef41368d5300ea4aa441b88ad00920764694802107161a6c3238045008e012c25684af0062013c39e8813036e1b1443683dd194e32fc02983cf032e005429381ff0772013473181cf20a9014e48e827b06c6354c45683c500f5013e03c812b079e0bcc42d404b806a4aa40088047008a191c1368837021e1d0439f82870fa21f3c0db80e7194e32fc03f84ef02fe160c293812d07720f340264049923a09ec13a83631242354c45681ef0c7200b4024863b0326002c2de824d040901261b18921106e18ec0fe404783b23a4478c8f91181208f47bf404583c60192010c363115a2bec010843f051100f6001800106c600f42108045005f0f0c00083630842098c41b88ad076204fc0a6828710324a040178039124a08c2022c83700020d8c37a800910320ec409c8aaf13e608c201ec0030002247400083bd0012004c12e873900670d8c019916e801300041de883706c61bd413c88190e7245bc11088c0800700040018009029e011430b869b07121e7409f81ab007901160048003000206ac09f926b0f4200f613e82d90e350026000800306c624840048617007a1a6c31d80ee807b0004001800906c6248448e80ef0f3a22b40eb9395014500566048bf917c22fb41868c0e801300041b18003124249aa001c001000600240a780150d3600f40204015801200041b18421002a08c4021c25d0083062c948401580020d8c004842100061e443da830710f2355c00a8380807b0d8c50589a300264a7412e8033844206b200cc79102810026000891d210e09b41b1800901b630b45c68cbf192e31c46598cd7013a1e3c00c8cc90c72329c01983cf07c20704320802d254212fc6428457093a42ba019cca7185a325c3c78cb304da0a7c17488fb12a63cc43208c8480331744115869f03c2065c1e783cb053e0f7417483ef08290026000891d000600d44d187910f6a002434d830700324304009401993f600562dd87e880131e4431c8140800700041b180030842053c14f800901b60b2403a8c2d194e2e3465f8c9702b2207c425820e80130d8c210814d029e00d414f801504da081c2278008802b2234935400380020d8c48e908724d609e40018221253a00d40e0802d0a2a0d2c1cc8c2d171a325c0ac811880270d8c1e783e10359000e00180130f261a6c42d401380061e4c37b871908ee17ec01340038f2626fc001864111d1000e0008793137e1bdc38c844f123a09b41b18819002a004c00140158f261bdc38c885f11a6190412a4013923a09b424d829f0013206c3038055054e07c43a6842b066632449248cb8800b1a7c5134003997e212c1274001800a000c00490d900261ae46f28015278a000400c4015800a000c0ad8013800a002486c8003006605245a580010026074c01e8fa5085e005413a827b006208e4323400182922d2c00093c5048208e494184168027004c002800302922d2c11b803300124364346804100860844022814903224d9c061821505ee051c05784af09c21534330890d0fa24522022cac525060834022828727ba02a425780b901cd011656288372506083414393dd01520c2c3a24043800a000c0a48b4b006600243468ff5018210d43234041800a002486c800302922d2c01986dd008208440a48b4b0472105c057807d00b901061a6846d255900ce002800921b249ac002800302922d2c004868d071e04941b381b3066205c414b401fa51201da00cc811102e219453283b310d1004e004822f000500260018005001200640ad4009800a0064001814916961a340048617003e00cc01e80410c8e49ac41b801304ea09ec0d28031050e12b491d4013800a0064001868d0012185c00f80330026010493588370c8e05245a586dd102e205417b8269095a12bc29a80ad0cc20bf418d80b88083001400c814900061a3412182350522236c36e4013800a000c00c8013001100f60a48b4b0d1a00b41b381b3008605c409e4033800a00641ca8008803f0014001868d0032002430b809280271e5c8f640098082007c0098009006a36840e4922100dd0026002803b0026010400181491696191c004808f05f60afa004c00500061a340208a0b003e00d40098da103920022009c003000a052411b803d16961a3431d82670296004c068840b07ea07ea00fc01f000a000c34689a30065010600281490006090c11a8eef0522252c36e401f800a007c001403d8d1a06cc522403b86ca011201bc8370f8a017a00fc79323d9000e0028003278a052412088fd00320d949418fa527920a0a00dc39106f5004e05b9135002500669e2814904820ea447e8367085a10a40c7805305e9004e02980fc8007001400190d90032004c30b879d008e19c400d80350266007a00dc0030026185c3388005008e006486c80410036007e638806703b2335c6238c5b192e329c65f8cd10dd220ac1ab83d10b9a458200dc0050026) (ReplayFast.packedGroup 6 0x20e41b188ad123a248413d82f1001e0c9c6e086171fd2004499286330c5a122a008c62d0d3615fc2a6400f801200041b1892102f6000a004c003107200041b188ad00220f3c00485e1037a003c0c581072521003e0008363000620e400485e1103200441e781bd026a003c01a83c907ba0014316802f115a2aec2674009800204d4007803506c600441e483dd07c20f3c0028003107222b42108013024623048c292a9123a006c389862d0012282c137869b037e039418940098c5a00d4004400f80020d8c00883c90806000c41c80150bc2003c40c87390dee43ec935401586c622b42108019002500460008003002a20e41428021092624740c58010804300040018015115a1ed43c8826e80331bdc00d4015802a0f740008135000a006401a929b01b6470c1d880328033098c00180190dfa1f144a44019800222b41b18003107200440c580191026006c93540198002000c41c836310321bdc935401580021cac0018839010e000c41c886880230d8c45692911aa6015c12e8121062a206408386f7023900163188003800204d40008363115a000c00286dd036a1a3421c83cf253e165c0d381a50fea16c43b782a1005500160018015164e001400c8011006a09b4010801500061a2430b80190111005600880350032000c000801500460014013802d07ba00be13880db006500b6000801500061a2c8d3801901d649aa013c3ad115a1aac013840307d203d406b8eee804f126c24b886a8047005400c800100060ec4803883720fe49aa00ac019002200d4002826d002a008666d8c9719a2329c65989891499005600080030032001401192ce80230064001800106c6004446e8797037a08bc010827b00290086028891c802300843c8801080470dd408a40218002000c2cd80110f6a0b1c2018307069204443f44011800200640108010802b00041b188ad1f0202ec01340118032000c0008363115a247409f814d017600443c8801524d620dc33290cc802b098c00a4011800222b448e814d027e02ec0018363004e0b040088022804f0f243bb816710be1992011c001123a053409f82c1075649aa00cc00300020d8c456800504fa0a0400c929d037a09ac011868b0f3e14042368552804700041b188ad0006001413e8019253a06f4135803504da009c3cc802f0045009e016800106c622b40018005050209f400c929d037a009c0c4926d0c8d00ce66d8ca7171a31c46648849062d009e002827d003200d4001800106c64a740de802d050209e42e38026805f1a240a78db8805b006401a800504fa000c136859b0f3218e4011ccdb1092093a00cc001000a0a0413c8003115a03fc3c983630a561bdc40c926d0046006409f82e10c8d006600c864680470f2442f90c08033354c0bf80e905c100463da8090800b0004020891c800700041b188ad0006294436e800500220064011802d00060064011879d0c2e00041b186dd000a09d454383bd14a222b41e781b103d600c41808345014611640178287096a3fda017d39501dd00b63ce90dd05da00b407791590f762284362402d8f3a161c23287c10fd9008e0018149000600041b186dd000a00640088275150e0ef44568d530046191c9358837005a0f3c0d88031050e12b43a0402d94a24374806802d05be06c411f8177088900b641b8031050e12b43a287cf047e1b1407381f306122cda011cd530d2e236c0a5401980220004001802300320032011c01100020d8c00180050dba0034010c3bd002b1ce49354011800a00041b180030dba29444568693002204dc4d183f7253a00540aa815100464a040f2831525120f24430840307ce1b9200ac00106c6000c36e8005002204dc1fb8ac50d26090c31c82910cc617ac6a0900d05064a243d28861079100461c5800580020d8c00186dd04fa001450587990d26050428e400580064f240018149000900266168ca719ba00fc638400580020d8c00186dd04fa00240068037000a0f2486081d5017e217c7a84005800222b400183630dba00ec9d7827d000a002400a82c9192e30b46538cdd197e31c4664801107ae207c42582a2802b0a7c000836300061b7413e8009001a1bdc3c988ad00764ebc002826d05564b2c4d388f912a2181c0f88719131e113c14586208013000400183630dba4ebc13e8d53077a0b3c12187930e261c5c14881930c82252c05b913b01a2124c1e4886310c21cf449d8108800b1a5c14e8440800700044568003002a1e6c16b80050002000c00a800906c61084010803d008100860018001002a00141b184210012008402180328043000445687b5058208cc00fc13f029a00c200ac001002a007c002836d06c620dc456813f029a0a1c01881451031007e00a800900020d8c002802f0841005693580098006000400288ad089100160018005001223543dd907f212e191a004c0050002000c0048337006a1e8c92183372552112c638918519ba2e346688cc900220f648834009906e000448e83bd06c600240098ac507ee097401987950dfa1f1440c82eb0c7617aa002c001123a000c1b188ad000a23543cd80150042059402283cf07920f8420181c1118215fc016801f10be1fa2022c021002a0014000891d000600f6176819901dd00860018001000a005446a879b123a004c12e8141006500560008003000a41fc46a844b0432))) (q (ReplayFast.packedGroup 5 0xe6c0b99136800700041b0800f00060fb400280830ac90016007800300022a640b4863105260e8c6e48361000a004c0388283029a016c0ca863304a63fbc00582050c221cc2002c00106c220ec0078003153223840028dc907f605a431883a30ac63f0c55185c90bc201c4177872717c644c457f81950c6604bc83d8b1f13d22adc58d8b0d159e206c8a04003801e00040098003000e44dc13a827b027e020c10440078026003c0008007052600241fb93dd002e1562002c6fd03b60012004c013000e0004007829300060d841408083057d001e000800f07460d8486181730021000e0008361107637240098007226e053c09f800f002a0a5413a81a91f620b2c00e801904f6006c03883a3010a191c27780030f46460c1e34003800237240078013000e00541b0883b04ea09ec89b814f027e00640d48fb117c61c9c097827d0746021429f800d000613d42e48008803b09f4992864d14261e8c8c1401b8ac2084a00cc013000e09f41c54015800244dc1d1836102e6430a003c00106c20e8c04281c30026003c6e4801511c200440a693dd02be001c00e40158026003c000883b06c200440a7814d002a4a0409c8187007205e200ac3611f86506a004d07b000e329a001c0d900121b140018864801f00041d1883b06c2003c009899303a205cc1bc400fa4d6000441d8361074600440a6836b1b9201a4009826d04f202043c9800e80272a8c0004011a26e0002007d3430491001637e8005103100360ab82ae8013009401485ea800b033410090cc80071cbc5b74001800222b41b18003000a052436e8009150e248413a800e801300044568363000600140a493670c62003400c82d100121b743168633032205fc0c9800b220a004440986111ff2081415085bc80230b441e781b110e220e440c80bb2506198c42c808b06de143c31381bf0ee90026001800500020d8c36e8149115a09740048a871242003e22a83ed0c6603ba004c0050002000c1b193670c621b740a488ad0012003400c900d1072183c0c881f3078a21a2004c36326ce052441c88190ed64c3c00686f7201a06440f983c510cd0016001883900020d8c4568009000a178435c800f031605bc01c8160801f06ac48e82750d72178441c8363115a354c05e8031007205fc313400580120014001800106c622b400783c907c2100c0088dc10c2e1e7419f80e7060202ac316869a802300041b180030012003c210892102f5003e0048005000620e40008363115a0ae415a800f0356053c09f801f0242159c9e78f5d00724c9437c816f073e062c94882f105e6216c34d854d0b6649aa007c00100120ad415e80050006) (q (ReplayFast.packedGroup 1 0x3fc48ef88bd037a096c0a682092285000e0018005033e000c002800100261eec20483a306c20e3421b8378800b000c009800110760d841d181a3222e) (ReplayFast.packedGroup 0 0x474400089cd000220ec1d18003115a10048f592911aa6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40261 : (runProg 6 (evenMask 217) (s40261,get4 s40261 0) p40261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6629 := (m.poolC false [34, 36] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h20 h28 h52 h64 h76 h84 h90 h94 h108 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40261 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 Z2942 57),Z6753,(R u1 Z4 1)⟩,⟨(R u7 Z710 7),Z4114,(R Z7748 u28 28),(R u7 Z710 7)⟩,⟨(R u127 Z1592 127),Z5040,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2180,Z5524,Z2180,Z2180⟩⟩,⟨⟨(R Z190 u84 84),Z3335,Z6920,(R Z190 u84 84)⟩,⟨(R u90 Z910 90),Z4344,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1757,(R (R Z5134 u20 20) u84 84),Z1757,Z1757⟩,⟨(R u62 Z2365 62),Z5629,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨(R u71 Z362 71),Z3545,Z7196,(R u71 Z362 71)⟩,⟨(R Z1126 u94 94),Z4545,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1902,Z5232,Z1902,Z1902⟩,⟨(R u121 Z2548 121),Z5725,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u76 Z583 76),Z3803,Z7454,(R u76 Z583 76)⟩,⟨Z1355,(R (R Z4913 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2024,Z5435,Z2024,Z2024⟩,⟨(R u62 Z2780 62),Z5845,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3018,Z6785,(R u65 Z26 65)⟩,⟨(R u71 Z749 71),(R (R Z4154 u20 20) u84 84),Z7798,(R u71 Z749 71)⟩,⟨Z1640,(R (R Z5065 u20 20) u84 84),Z1640,Z1640⟩,⟨Z2226,Z5559,Z2226,Z2226⟩⟩,⟨⟨Z269,Z3384,Z6986,Z269⟩,⟨Z1025,Z4396,Z1025,Z1025⟩,⟨Z1777,(R (R Z5152 u20 20) u84 84),Z1777,Z1777⟩,⟨Z2403,Z5656,Z2403,Z2403⟩⟩,⟨⟨(R u65 Z422 65),Z3609,Z7267,(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),Z4590,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1931,Z5253,Z1931,Z1931⟩,⟨(R (R Z2612 u116 116) u122 122),Z5747,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨Z618,Z3841,Z7546,Z618⟩,⟨(R u90 Z1421 90),Z4963,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2059,Z5455,Z2059,Z2059⟩,⟨(R u126 Z2816 126),Z6007,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 Z3060 121),Z6832,(R u1 Z42 1)⟩,⟨(R u76 Z796 76),Z4194,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1695 65),(R (R Z5097 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5584,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩⟩,⟨⟨(R u7 Z306 7),Z3441,Z7055,(R u7 Z306 7)⟩,⟨Z1067,Z4452,Z1067,Z1067⟩,⟨Z1816,(R (R Z5172 u20 20) u84 84),Z1816,Z1816⟩,⟨(R u127 Z2444 127),Z5678,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u90 Z472 90),Z3661,(R Z7333 u28 28),(R u90 Z472 90)⟩,⟨Z1222,Z4642,Z1222,Z1222⟩,⟨Z1963,Z5273,Z1963,Z1963⟩,⟨(R Z2663 u116 116),Z5772,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z647,Z3878,Z7634,Z647⟩,⟨Z1484,Z4992,Z1484,Z1484⟩,⟨Z2079,Z5473,Z2079,Z2079⟩,⟨(R u127 Z2859 127),(R Z6545 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u127 Z3256 127),Z6863,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z847 65),Z4243,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1732,(R (R Z5117 u20 20) u84 84),Z1732,Z1732⟩,⟨Z2334,Z5605,Z2334,Z2334⟩⟩,⟨⟨(R u71 Z330 71),Z3498,(R Z7132 u28 28),(R u71 Z330 71)⟩,⟨Z1092,Z4494,Z1092,Z1092⟩,⟨(R u108 Z1849 108),Z5209,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2495,Z5698,Z2495,Z2495⟩⟩,⟨⟨(R u76 Z520 76),Z3737,Z7385,(R u76 Z520 76)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4696,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u7 Z1990 7),Z5300,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2741,Z5811,Z2741,Z2741⟩⟩,⟨⟨Z676,Z4076,Z7699,Z676⟩,⟨Z1555,Z5010,Z1555,Z1555⟩,⟨(R u121 Z2121 121),Z5496,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2907,Z6724,Z2907,Z2907⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u57 Z2947 57),Z6758,(R u1 Z12 1)⟩,⟨(R u7 Z719 7),(R (R Z4130 u20 20) u84 84),(R Z7756 u28 28),(R u7 Z719 7)⟩,⟨(R u127 Z1598 127),Z5045,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2207,Z5528,Z2207,Z2207⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3351,Z6926,(R u7 (R u1 Z206 1) 7)⟩,⟨Z932,Z4360,Z932,Z932⟩,⟨Z1761,(R (R Z5139 u20 20) u84 84),Z1761,Z1761⟩,⟨(R u126 Z2380 126),Z5636,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u71 Z366 71),Z3572,Z7227,(R u71 Z366 71)⟩,⟨(R u7 Z1132 7),Z4560,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1909,Z5238,Z1909,Z1909⟩,⟨Z2560,Z5732,Z2560,Z2560⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z3820,Z7468,(R u108 (R u76 Z587 76) 108)⟩,⟨Z1373,(R (R Z4917 u20 20) u84 84),Z1373,Z1373⟩,⟨Z2036,Z5441,Z2036,Z2036⟩,⟨(R u62 Z2787 62),Z5854,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u57 Z3032 57),Z6790,(R u65 Z30 65)⟩,⟨Z768,(R (R Z4162 u20 20) u84 84),Z768,Z768⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5069 u20 20) u84 84),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u108 Z2269 108),Z5566,(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩,⟨⟨Z288,Z3390,(R Z6995 u28 28),Z288⟩,⟨Z1041,Z4412,Z1041,Z1041⟩,⟨Z1788,(R (R Z5157 u20 20) u84 84),Z1788,Z1788⟩,⟨Z2428,Z5660,Z2428,Z2428⟩⟩,⟨⟨(R u65 Z430 65),Z3615,Z7278,(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),Z4602,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1948,Z5258,Z1948,Z1948⟩,⟨(R u52 Z2623 52),Z5755,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z625,Z3860,(R Z7589 u28 28),Z625⟩,⟨(R u90 (R u76 Z1432 76) 90),Z4971,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2067,Z5459,Z2067,Z2067⟩,⟨Z2826,Z6269,Z2826,Z2826⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u62 (R u57 Z3129 57) 62),(R Z6841 u28 28),(R u65 Z62 65)⟩,⟨Z800,Z4206,Z800,Z800⟩,⟨(R u65 Z1703 65),(R (R Z5102 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2295,Z5590,Z2295,Z2295⟩⟩,⟨⟨(R u7 Z317 7),Z3447,Z7062,(R u7 Z317 7)⟩,⟨Z1074,Z4470,Z1074,Z1074⟩,⟨(R u52 Z1821 52),(R (R Z5176 u20 20) u84 84),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2463,Z5683,Z2463,Z2463⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z3677,(R Z7353 u28 28),(R u90 (R u76 Z478 76) 90)⟩,⟨(R Z1229 u84 84),Z4654,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z1969,Z5282,Z1969,Z1969⟩,⟨(R u52 Z2668 52),Z5784,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z652,Z3927,(R Z7646 u28 28),Z652⟩,⟨(R (R Z1495 u94 94) u125 125),Z4996,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2083,Z5477,Z2083,Z2083⟩,⟨Z2864,Z6577,Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6869,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z854 65),Z4316,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1741,(R (R Z5121 u20 20) u84 84),Z1741,Z1741⟩,⟨(R Z2344 u125 125),Z5610,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z334,Z3505,Z7152,Z334⟩,⟨Z1101,Z4506,Z1101,Z1101⟩,⟨Z1857,Z5214,Z1857,Z1857⟩,⟨(R u57 Z2509 57),Z5703,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u76 Z529 76),Z3756,Z7416,(R u76 Z529 76)⟩,⟨(R u121 Z1274 121),Z4712,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1996 7),Z5305,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2757,Z5820,Z2757,Z2757⟩⟩,⟨⟨Z685,Z4084,Z7718,Z685⟩,⟨Z1574,Z5016,Z1574,Z1574⟩,⟨(R u121 Z2128 121),Z5503,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6731,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z2957 121),(R Z6769 u28 28),(R u1 Z17 1)⟩,⟨(R u71 Z733 71),(R (R Z4138 u20 20) u84 84),Z7769,(R u71 Z733 71)⟩,⟨Z1620,Z5054,Z1620,Z1620⟩,⟨(R u108 Z2217 108),Z5535,(R u108 Z2217 108),(R u108 Z2217 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3357,Z6939,(R u71 (R u65 Z232 65) 71)⟩,⟨Z943,Z4374,Z943,Z943⟩,⟨Z1765,(R (R Z5143 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u126 Z2388 126),Z5641,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 Z370 71),Z3589,(R Z7248 u28 28),(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),Z4568,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1920,Z5244,Z1920,Z1920⟩,⟨Z2585,Z5736,Z2585,Z2585⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z3825,Z7478,(R u108 (R u76 Z591 76) 108)⟩,⟨Z1385,Z4924,Z1385,Z1385⟩,⟨Z2044,Z5446,Z2044,Z2044⟩,⟨(R u126 Z2800 126),Z5860,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u121 Z3046 121),(R Z6808 u28 28),(R u65 Z34 65)⟩,⟨(R Z780 u12 12),(R (R Z4170 u20 20) u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1663 1),(R (R Z5089 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5572,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩⟩,⟨⟨Z293,Z3417,Z7010,Z293⟩,⟨Z1048,Z4424,Z1048,Z1048⟩,⟨Z1799,(R (R Z5162 u20 20) u84 84),Z1799,Z1799⟩,⟨(R u127 Z2433 127),Z5665,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨Z447,Z3620,Z7298,Z447⟩,⟨Z1196,Z4622,Z1196,Z1196⟩,⟨Z1952,Z5262,Z1952,Z1952⟩,⟨Z2655,Z5762,Z2655,Z2655⟩⟩,⟨⟨Z631,Z3864,Z7605,Z631⟩,⟨Z1453,Z4977,Z1453,Z1453⟩,⟨Z2071,Z5464,Z2071,Z2071⟩,⟨(R Z2850 u63 63),Z6327,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u62 Z3182 62),Z6848,(R u65 Z66 65)⟩,⟨Z804,Z4222,Z804,Z804⟩,⟨Z1713,(R (R Z5107 u20 20) u84 84),Z1713,Z1713⟩,⟨Z2318,Z5594,Z2318,Z2318⟩⟩,⟨⟨(R u71 Z321 71),Z3458,Z7076,(R u71 Z321 71)⟩,⟨Z1078,Z4478,Z1078,Z1078⟩,⟨(R u52 Z1828 52),(R (R Z5181 u20 20) u84 84),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5688,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u90 Z483 90),Z3708,(R Z7357 u28 28),(R u90 Z483 90)⟩,⟨(R Z1233 u84 84),Z4664,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z1974,Z5288,Z1974,Z1974⟩,⟨(R u52 Z2674 52),Z5793,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z657,Z3963,Z7667,Z657⟩,⟨(R u62 Z1504 62),Z5000,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u57 Z2095 57),Z5482,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 Z2869 127),Z6655,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩⟩,⟨⟨⟨Z141,Z3318,(R Z6891 u28 28),Z141⟩,⟨(R Z887 u20 20),Z4326,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1749,(R (R Z5125 u20 20) u84 84),Z1749,Z1749⟩,⟨Z2348,Z5615,Z2348,Z2348⟩⟩,⟨⟨(R u7 Z338 7),Z3522,Z7160,(R u7 Z338 7)⟩,⟨Z1108,Z4522,Z1108,Z1108⟩,⟨Z1871,Z5218,Z1871,Z1871⟩,⟨(R u57 Z2522 57),Z5711,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u76 Z575 76),Z3762,Z7428,(R u76 Z575 76)⟩,⟨(R u90 Z1316 90),(R (R Z4904 u20 20) u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u71 Z2012 71),Z5418,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2766 u125 125),Z5825,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z696,Z4094,(R Z7733 u28 28),Z696⟩,⟨Z1581,Z5027,Z1581,Z1581⟩,⟨(R Z2157 u44 44),Z5512,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z6738 u28 28),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R u121 Z2964 121) u122 122) u125 125),Z6781,(R u65 Z21 65)⟩,⟨(R u71 Z742 71),(R (R Z4146 u20 20) u84 84),Z7782,(R u71 Z742 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5061 u20 20) u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u108 Z2222 108),Z5544,(R u108 Z2222 108),(R u108 Z2222 108)⟩⟩,⟨⟨Z263,Z3375,Z6965,Z263⟩,⟨(R Z966 u84 84),Z4384,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1770,(R (R Z5148 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u126 Z2394 126),Z5648,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u1 Z398 1),Z3595,(R Z7252 u28 28),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),Z4578,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1924,Z5249,Z1924,Z1924⟩,⟨(R (R Z2607 u116 116) u122 122),Z5741,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨Z602,Z3835,Z7516,Z602⟩,⟨Z1390,Z4934,Z1390,Z1390⟩,⟨Z2053,Z5450,Z2053,Z2053⟩,⟨(R u126 Z2809 126),Z5869,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 (R u121 Z3056 121) 127),Z6813,(R u1 Z38 1)⟩,⟨Z787,(R (R Z4178 u20 20) u84 84),Z787,Z787⟩,⟨Z1680,(R (R Z5093 u20 20) u84 84),Z1680,Z1680⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5577,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩⟩,⟨⟨Z298,Z3425,Z7024,Z298⟩,⟨Z1054,Z4438,Z1054,Z1054⟩,⟨Z1808,(R (R Z5167 u20 20) u84 84),Z1808,Z1808⟩,⟨(R u127 Z2439 127),Z5670,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z3644,Z7314,(R (R Z464 u12 12) u26 26)⟩,⟨(R Z1207 u20 20),Z4634,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1956,Z5266,Z1956,Z1956⟩,⟨Z2659,Z5768,Z2659,Z2659⟩⟩,⟨⟨Z638,Z3874,Z7618,Z638⟩,⟨Z1469,Z4985,Z1469,Z1469⟩,⟨Z2075,Z5468,Z2075,Z2075⟩,⟨Z2855,Z6469,Z2855,Z2855⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 Z3207 126),Z6857,(R u65 Z70 65)⟩,⟨(R u1 Z823 1),Z4236,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1724,(R (R Z5112 u20 20) u84 84),Z1724,Z1724⟩,⟨Z2323,Z5600,Z2323,Z2323⟩⟩,⟨⟨(R u71 Z326 71),Z3472,Z7122,(R u71 Z326 71)⟩,⟨Z1082,Z4489,Z1082,Z1082⟩,⟨(R u52 Z1837 52),(R (R Z5187 u20 20) u84 84),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u108 Z2485 108),Z5693,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨Z493,Z3716,Z7371,Z493⟩,⟨(R u57 Z1250 57),Z4681,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u7 Z1981 7),Z5295,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u52 Z2683 52),Z5804,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z663,Z4064,Z7677,Z663⟩,⟨(R u62 Z1516 62),Z5005,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u121 Z2112 121),Z5488,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u52 Z2885 52),Z6716,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3322,(R Z6907 u28 28),(R (R Z165 u12 12) u20 20)⟩,⟨(R u90 Z899 90),Z4334,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1753,(R (R Z5130 u20 20) u84 84),Z1753,Z1753⟩,⟨(R u62 Z2358 62),Z5623,(R u62 Z2358 62),(R u62 Z2358 62)⟩⟩,⟨⟨(R u7 Z342 7),Z3528,Z7182,(R u7 Z342 7)⟩,⟨Z1118,Z4530,Z1118,Z1118⟩,⟨Z1888,Z5223,Z1888,Z1888⟩,⟨(R u121 Z2541 121),Z5715,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z3778,(R Z7444 u28 28),(R u108 (R u76 Z579 76) 108)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z4909 u20 20) u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u71 Z2019 71),Z5428,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2771 u125 125),Z5833,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z703 u94 94),Z4102,(R Z7741 u28 28),(R Z703 u94 94)⟩,⟨Z1585,Z5034,Z1585,Z1585⟩,⟨(R u108 Z2164 108),Z5518,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z2938 57),Z6743,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2943 57),(R Z6754 u28 28),(R u1 Z5 1)⟩,⟨(R u7 Z713 7),Z4116,(R Z7749 u28 28),(R u7 Z713 7)⟩,⟨(R u127 Z1594 127),Z5042,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2187 u122 122),Z5525,(R Z2187 u122 122),(R Z2187 u122 122)⟩⟩,⟨⟨Z194,Z3337,(R Z6922 u28 28),Z194⟩,⟨(R Z913 u84 84),Z4348,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1758,(R (R Z5135 u20 20) u84 84),Z1758,Z1758⟩,⟨(R u62 Z2367 62),Z5630,(R u62 Z2367 62),(R u62 Z2367 62)⟩⟩,⟨⟨(R u71 Z363 71),Z3546,Z7209,(R u71 Z363 71)⟩,⟨(R Z1127 u94 94),Z4546,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1903,Z5233,Z1903,Z1903⟩,⟨(R u121 Z2550 121),Z5728,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u76 Z584 76),Z3805,Z7455,(R u76 Z584 76)⟩,⟨Z1358,(R (R Z4914 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2030,Z5436,Z2030,Z2030⟩,⟨(R u62 Z2781 62),Z5847,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z3020 57),Z6786,(R u65 Z27 65)⟩,⟨(R u71 Z751 71),(R (R Z4156 u20 20) u84 84),Z7818,(R u71 Z751 71)⟩,⟨Z1649,(R (R Z5066 u20 20) u84 84),Z1649,Z1649⟩,⟨Z2228,Z5560,Z2228,Z2228⟩⟩,⟨⟨Z270,Z3385,(R Z6992 u28 28),Z270⟩,⟨Z1028,Z4400,Z1028,Z1028⟩,⟨Z1779,(R (R Z5153 u20 20) u84 84),Z1779,Z1779⟩,⟨Z2406,Z5657,Z2406,Z2406⟩⟩,⟨⟨(R u65 Z424 65),Z3610,Z7272,(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),Z4594,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1936,Z5254,Z1936,Z1936⟩,⟨Z2613,Z5748,Z2613,Z2613⟩⟩,⟨⟨Z620,Z3854,Z7547,Z620⟩,⟨(R u90 (R u76 Z1423 76) 90),Z4964,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2061,Z5456,Z2061,Z2061⟩,⟨(R u126 Z2818 126),Z6077,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3071,Z6833,(R u1 Z43 1)⟩,⟨(R u76 Z797 76),Z4196,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1698 65),(R (R Z5098 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5587,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩⟩,⟨⟨(R u7 Z314 7),Z3443,Z7056,(R u7 Z314 7)⟩,⟨Z1070,Z4456,Z1070,Z1070⟩,⟨Z1817,(R (R Z5173 u20 20) u84 84),Z1817,Z1817⟩,⟨(R u127 Z2446 127),Z5680,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨Z473,Z3663,Z7337,Z473⟩,⟨Z1223,Z4644,Z1223,Z1223⟩,⟨Z1965,Z5274,Z1965,Z1965⟩,⟨(R Z2664 u116 116),Z5776,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z649,Z3879,Z7636,Z649⟩,⟨Z1485,Z4993,Z1485,Z1485⟩,⟨Z2080,Z5474,Z2080,Z2080⟩,⟨(R u127 Z2860 127),(R Z6547 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u127 Z3257 127),Z6864,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z849 65),Z4244,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,(R (R Z5118 u20 20) u84 84),Z1735,Z1735⟩,⟨Z2336,Z5606,Z2336,Z2336⟩⟩,⟨⟨(R u71 Z331 71),Z3500,Z7139,(R u71 Z331 71)⟩,⟨Z1093,Z4496,Z1093,Z1093⟩,⟨Z1851,Z5210,Z1851,Z1851⟩,⟨(R u108 Z2498 108),Z5699,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u76 Z522 76),Z3738,Z7387,(R u76 Z522 76)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z4700,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u7 Z1992 7),Z5301,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2743,Z5812,Z2743,Z2743⟩⟩,⟨⟨Z677,Z4078,Z7706,Z677⟩,⟨Z1558,Z5013,Z1558,Z1558⟩,⟨(R u121 Z2123 121),Z5497,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2908,Z6725,Z2908,Z2908⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u57 Z2948 57),Z6759,(R u1 Z13 1)⟩,⟨(R u7 Z720 7),(R (R Z4132 u20 20) u84 84),(R Z7758 u28 28),(R u7 Z720 7)⟩,⟨Z1600,Z5049,Z1600,Z1600⟩,⟨(R Z2210 u44 44),Z5529,(R Z2210 u44 44),(R Z2210 u44 44)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3352,Z6934,(R u7 (R u1 Z207 1) 7)⟩,⟨Z935,Z4362,Z935,Z935⟩,⟨Z1762,(R (R Z5140 u20 20) u84 84),Z1762,Z1762⟩,⟨(R u126 Z2382 126),Z5638,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u71 Z367 71),Z3574,Z7232,(R u71 Z367 71)⟩,⟨(R u7 Z1135 7),Z4562,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1911,Z5241,Z1911,Z1911⟩,⟨(R u52 Z2563 52),Z5733,(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z3821,Z7469,(R u108 (R u76 Z588 76) 108)⟩,⟨Z1378,(R (R Z4918 u20 20) u84 84),Z1378,Z1378⟩,⟨Z2038,Z5443,Z2038,Z2038⟩,⟨(R u62 Z2789 62),Z5855,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z3033 57),Z6792,(R u65 Z31 65)⟩,⟨Z774,(R (R Z4164 u20 20) u84 84),Z774,Z774⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5070 u20 20) u84 84),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u108 Z2270 108),Z5568,(R u108 Z2270 108),(R u108 Z2270 108)⟩⟩,⟨⟨Z289,Z3412,(R Z6996 u28 28),Z289⟩,⟨Z1044,Z4414,Z1044,Z1044⟩,⟨Z1791,(R (R Z5159 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u127 Z2430 127),Z5661,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u65 Z431 65),Z3616,Z7294,(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),Z4610,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1949,Z5259,Z1949,Z1949⟩,⟨Z2632,Z5758,Z2632,Z2632⟩⟩,⟨⟨Z626,Z3861,(R Z7591 u28 28),Z626⟩,⟨(R u90 Z1433 90),Z4972,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2068,Z5460,Z2068,Z2068⟩,⟨Z2829,Z6271,Z2829,Z2829⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u62 (R u57 Z3130 57) 62),(R Z6842 u28 28),(R u65 Z63 65)⟩,⟨(R u76 Z801 76),Z4208,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1704 65),(R (R Z5103 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2310,Z5591,Z2310,Z2310⟩⟩,⟨⟨(R u71 Z318 71),Z3451,Z7070,(R u71 Z318 71)⟩,⟨Z1075,Z4472,Z1075,Z1075⟩,⟨Z1822,(R (R Z5178 u20 20) u84 84),Z1822,Z1822⟩,⟨Z2469,Z5684,Z2469,Z2469⟩⟩,⟨⟨(R u76 Z479 76),Z3689,(R Z7354 u28 28),(R u76 Z479 76)⟩,⟨(R Z1230 u84 84),Z4656,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z1971,Z5283,Z1971,Z1971⟩,⟨(R u52 Z2669 52),Z5786,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z653,Z3931,(R Z7647 u28 28),Z653⟩,⟨(R (R Z1496 u94 94) u125 125),Z4997,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2086 57),Z5478,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 Z2865 127),Z6579,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6871,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z856 65),Z4318,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1743,(R (R Z5122 u20 20) u84 84),Z1743,Z1743⟩,⟨(R Z2345 u125 125),Z5612,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z3517,Z7153,(R u7 Z335 7)⟩,⟨Z1102,Z4514,Z1102,Z1102⟩,⟨(R u108 Z1859 108),Z5215,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2512 57),Z5705,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z545,Z3758,Z7417,Z545⟩,⟨(R u121 Z1277 121),Z4716,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1997 7),Z5307,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2758,Z5821,Z2758,Z2758⟩⟩,⟨⟨Z687,Z4086,Z7720,Z687⟩,⟨(R Z1577 u63 63),Z5018,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2131,Z5506,Z2131,Z2131⟩,⟨(R (R Z2926 u116 116) u128 128),Z6732,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 Z2961 121),Z6772,(R u1 Z18 1)⟩,⟨(R u71 Z736 71),(R (R Z4140 u20 20) u84 84),Z7770,(R u71 Z736 71)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5058 u20 20) u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u108 Z2219 108),Z5536,(R u108 Z2219 108),(R u108 Z2219 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3359,Z6940,(R u71 (R u65 Z233 65) 71)⟩,⟨Z958,Z4376,Z958,Z958⟩,⟨Z1766,(R (R Z5144 u20 20) u84 84),Z1766,Z1766⟩,⟨(R u126 Z2390 126),Z5644,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z386,Z3591,(R Z7249 u28 28),Z386⟩,⟨(R u7 Z1145 7),Z4570,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1921,Z5245,Z1921,Z1921⟩,⟨Z2593,Z5738,Z2593,Z2593⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z3829,Z7495,(R u108 (R u76 Z592 76) 108)⟩,⟨Z1386,Z4925,Z1386,Z1386⟩,⟨Z2047,Z5447,Z2047,Z2047⟩,⟨(R u126 Z2803 126),Z5863,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z3047 121),Z6810,Z35⟩,⟨Z782,(R (R Z4172 u20 20) u84 84),Z782,Z782⟩,⟨(R u1 Z1666 1),(R (R Z5090 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5573,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩⟩,⟨⟨Z294,Z3420,Z7016,Z294⟩,⟨Z1049,Z4428,Z1049,Z1049⟩,⟨Z1802,(R (R Z5163 u20 20) u84 84),Z1802,Z1802⟩,⟨Z2434,Z5666,Z2434,Z2434⟩⟩,⟨⟨Z458,Z3627,Z7300,Z458⟩,⟨Z1197,Z4624,Z1197,Z1197⟩,⟨Z1953,Z5263,Z1953,Z1953⟩,⟨Z2656,Z5764,Z2656,Z2656⟩⟩,⟨⟨Z632,Z3866,Z7606,Z632⟩,⟨Z1455,Z4979,Z1455,Z1455⟩,⟨Z2072,Z5465,Z2072,Z2072⟩,⟨Z2852,Z6345,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u62 Z3191 62),Z6849,(R u65 Z67 65)⟩,⟨Z808,Z4224,Z808,Z808⟩,⟨Z1717,(R (R Z5109 u20 20) u84 84),Z1717,Z1717⟩,⟨Z2319,Z5596,Z2319,Z2319⟩⟩,⟨⟨(R u71 Z322 71),Z3469,Z7089,(R u71 Z322 71)⟩,⟨Z1079,Z4482,Z1079,Z1079⟩,⟨(R u52 Z1830 52),(R (R Z5183 u20 20) u84 84),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R Z2480 u44 44) u64 64),Z5689,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩⟩,⟨⟨Z484,Z3710,(R Z7361 u28 28),Z484⟩,⟨(R Z1234 u84 84),Z4666,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z1975,Z5289,Z1975,Z1975⟩,⟨(R u52 Z2677 52),Z5794,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z658,(R (R Z4050 u20 20) u84 84),Z7668,Z658⟩,⟨(R u62 Z1509 62),Z5002,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2097 57),Z5484,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2874,Z6713,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3319,Z6892,(R (R Z162 u12 12) u20 20)⟩,⟨(R (R Z888 u20 20) u26 26),Z4328,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1750,(R (R Z5127 u20 20) u84 84),Z1750,Z1750⟩,⟨(R u62 Z2351 62),Z5617,(R u62 Z2351 62),(R u62 Z2351 62)⟩⟩,⟨⟨(R u7 Z339 7),Z3524,Z7173,(R u7 Z339 7)⟩,⟨Z1109,Z4524,Z1109,Z1109⟩,⟨Z1874,Z5219,Z1874,Z1874⟩,⟨(R u57 Z2524 57),Z5712,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z3763,Z7437,(R u108 (R u76 Z576 76) 108)⟩,⟨(R u90 Z1322 90),(R (R Z4906 u20 20) u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u71 Z2013 71),Z5419,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2767 u125 125),Z5826,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z699 u94 94),Z4096,(R Z7734 u28 28),(R Z699 u94 94)⟩,⟨Z1582,Z5029,Z1582,Z1582⟩,⟨(R Z2159 u44 44),Z5515,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u57 Z2933 57),Z6740,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u62 (R u57 Z2966 57) 62),Z6782,(R u65 Z22 65)⟩,⟨(R u71 Z745 71),(R (R Z4148 u20 20) u84 84),Z7784,(R u71 Z745 71)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5062 u20 20) u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u108 Z2223 108),Z5549,(R u108 Z2223 108),(R u108 Z2223 108)⟩⟩,⟨⟨Z264,Z3376,Z6971,Z264⟩,⟨(R Z967 u84 84),Z4386,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1771,(R (R Z5149 u20 20) u84 84),Z1771,Z1771⟩,⟨Z2396,Z5650,Z2396,Z2396⟩⟩,⟨⟨(R u1 Z405 1),Z3596,Z7259,(R u1 Z405 1)⟩,⟨(R u71 Z1161 71),Z4580,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1925,Z5250,Z1925,Z1925⟩,⟨(R (R Z2608 u116 116) u122 122),Z5743,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨Z609,Z3837,(R Z7525 u28 28),Z609⟩,⟨Z1391,Z4935,Z1391,Z1391⟩,⟨Z2054,Z5451,Z2054,Z2054⟩,⟨(R u126 Z2812 126),Z6001,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 (R u121 Z3057 121) 127),Z6822,(R u1 Z39 1)⟩,⟨Z788,(R (R Z4180 u20 20) u84 84),Z788,Z788⟩,⟨(R u65 Z1689 65),(R (R Z5094 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5579,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩⟩,⟨⟨(R u7 Z302 7),Z3427,Z7026,(R u7 Z302 7)⟩,⟨Z1056,Z4440,Z1056,Z1056⟩,⟨Z1813,(R (R Z5168 u20 20) u84 84),Z1813,Z1813⟩,⟨Z2440,Z5674,Z2440,Z2440⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z3645,(R Z7322 u28 28),(R (R Z466 u12 12) u26 26)⟩,⟨Z1210,Z4636,Z1210,Z1210⟩,⟨Z1957,Z5268,Z1957,Z1957⟩,⟨(R Z2660 u116 116),Z5769,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z641,Z3875,Z7620,Z641⟩,⟨Z1470,Z4988,Z1470,Z1470⟩,⟨Z2076,Z5469,Z2076,Z2076⟩,⟨(R u127 Z2856 127),Z6471,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6858,(R u65 Z71 65)⟩,⟨(R u65 Z840 65),Z4240,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1726,(R (R Z5113 u20 20) u84 84),Z1726,Z1726⟩,⟨Z2325,Z5601,Z2325,Z2325⟩⟩,⟨⟨(R u71 Z327 71),Z3473,(R Z7128 u28 28),(R u71 Z327 71)⟩,⟨Z1084,Z4490,Z1084,Z1084⟩,⟨Z1845,(R (R Z5188 u20 20) u84 84),Z1845,Z1845⟩,⟨(R u108 Z2487 108),Z5694,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R Z514 u12 12),Z3722,Z7377,(R Z514 u12 12)⟩,⟨(R u57 Z1251 57),Z4683,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u7 Z1984 7),Z5296,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2719,Z5805,Z2719,Z2719⟩⟩,⟨⟨Z664,Z4068,(R Z7691 u28 28),Z664⟩,⟨(R u62 Z1520 62),Z5006,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2115 121),Z5491,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2888,Z6718,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3323,Z6910,(R (R Z166 u12 12) u20 20)⟩,⟨(R u90 Z907 90),Z4336,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1754,(R (R Z5131 u20 20) u84 84),Z1754,Z1754⟩,⟨(R u62 Z2360 62),Z5625,(R u62 Z2360 62),(R u62 Z2360 62)⟩⟩,⟨⟨(R u7 Z343 7),Z3530,Z7191,(R u7 Z343 7)⟩,⟨Z1121,Z4532,Z1121,Z1121⟩,⟨Z1893,Z5228,Z1893,Z1893⟩,⟨(R u121 Z2542 121),Z5718,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u76 Z580 76),Z3780,(R Z7446 u28 28),(R u76 Z580 76)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z4910 u20 20) u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u71 Z2021 71),Z5432,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2772,Z5835,Z2772,Z2772⟩⟩,⟨⟨(R Z704 u94 94),Z4108,(R Z7742 u28 28),(R Z704 u94 94)⟩,⟨(R u127 Z1586 127),Z5036,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2171,Z5519,Z2171,Z2171⟩,⟨(R u57 Z2939 57),Z6745,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z2945 57),Z6756,(R u1 Z6 1)⟩,⟨(R u7 Z714 7),(R (R Z4122 u20 20) u84 84),(R Z7751 u28 28),(R u7 Z714 7)⟩,⟨(R u127 Z1595 127),Z5043,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2189,Z5526,Z2189,Z2189⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3339,Z6923,(R u7 (R u1 Z195 1) 7)⟩,⟨Z917,Z4354,Z917,Z917⟩,⟨Z1759,(R (R Z5136 u20 20) u84 84),Z1759,Z1759⟩,⟨(R u62 Z2368 62),Z5634,(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨(R u71 Z364 71),Z3547,Z7220,(R u71 Z364 71)⟩,⟨(R Z1128 u94 94),Z4548,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1905,Z5235,Z1905,Z1905⟩,⟨(R u121 Z2551 121),Z5729,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z3806,Z7461,(R u108 (R u76 Z585 76) 108)⟩,⟨(R Z1363 u28 28),(R (R Z4915 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2032,Z5439,Z2032,Z2032⟩,⟨(R u62 Z2783 62),Z5848,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u57 Z3021 57),Z6787,(R u65 Z28 65)⟩,⟨Z754,(R (R Z4158 u20 20) u84 84),Z7822,Z754⟩,⟨(R Z1653 u94 94),(R (R Z5067 u20 20) u84 84),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2233,Z5562,Z2233,Z2233⟩⟩,⟨⟨Z271,Z3386,(R Z6993 u28 28),Z271⟩,⟨Z1032,Z4404,Z1032,Z1032⟩,⟨Z1782,(R (R Z5154 u20 20) u84 84),Z1782,Z1782⟩,⟨Z2412,Z5658,Z2412,Z2412⟩⟩,⟨⟨(R u65 Z427 65),Z3613,Z7273,(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),Z4598,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1937,Z5255,Z1937,Z1937⟩,⟨(R u52 Z2619 52),Z5750,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z621,Z3858,Z7572,Z621⟩,⟨(R u90 Z1424 90),Z4966,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2062,Z5457,Z2062,Z2062⟩,⟨Z2821,Z6079,Z2821,Z2821⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z3094 u28 28) u44 44) u64 64),Z6836,(R u1 Z44 1)⟩,⟨Z798,Z4200,Z798,Z798⟩,⟨(R u65 Z1700 65),(R (R Z5099 u20 20) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5588,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩⟩,⟨⟨(R u7 Z315 7),Z3445,(R Z7058 u28 28),(R u7 Z315 7)⟩,⟨Z1072,Z4460,Z1072,Z1072⟩,⟨Z1818,(R (R Z5174 u20 20) u84 84),Z1818,Z1818⟩,⟨Z2449,Z5681,Z2449,Z2449⟩⟩,⟨⟨(R u90 Z476 90),Z3666,(R Z7343 u28 28),(R u90 Z476 90)⟩,⟨Z1224,Z4650,Z1224,Z1224⟩,⟨Z1966,Z5275,Z1966,Z1966⟩,⟨Z2665,Z5777,Z2665,Z2665⟩⟩,⟨⟨Z650,Z3881,Z7637,Z650⟩,⟨Z1487,Z4994,Z1487,Z1487⟩,⟨Z2081,Z5475,Z2081,Z2081⟩,⟨(R u127 Z2862 127),(R Z6549 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6866,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z851 65),Z4246,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1739,(R (R Z5119 u20 20) u84 84),Z1739,Z1739⟩,⟨Z2339,Z5608,Z2339,Z2339⟩⟩,⟨⟨(R u71 Z332 71),Z3501,Z7145,(R u71 Z332 71)⟩,⟨Z1098,Z4500,Z1098,Z1098⟩,⟨(R u108 Z1853 108),Z5211,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2504 u128 128),Z5700,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u76 Z523 76),Z3739,Z7405,(R u76 Z523 76)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4702,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u7 Z1993 7),Z5303,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2744,Z5814,Z2744,Z2744⟩⟩,⟨⟨Z679,Z4080,Z7712,Z679⟩,⟨Z1559,Z5014,Z1559,Z1559⟩,⟨(R u121 Z2125 121),Z5499,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2914,Z6726,Z2914,Z2914⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u121 Z2955 121),Z6764,(R u1 Z14 1)⟩,⟨(R u7 Z722 7),(R (R Z4134 u20 20) u84 84),(R Z7760 u28 28),(R u7 Z722 7)⟩,⟨Z1606,Z5051,Z1606,Z1606⟩,⟨(R Z2212 u44 44),Z5530,(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3353,(R Z6936 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z938 u20 20),Z4364,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1763,(R (R Z5141 u20 20) u84 84),Z1763,Z1763⟩,⟨(R u126 Z2384 126),Z5639,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u71 Z368 71),Z3575,Z7242,(R u71 Z368 71)⟩,⟨(R u7 Z1137 7),Z4564,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1914,Z5242,Z1914,Z1914⟩,⟨(R u52 Z2572 52),Z5734,(R u52 Z2572 52),(R u52 Z2572 52)⟩⟩,⟨⟨(R u76 Z589 76),Z3823,Z7474,(R u76 Z589 76)⟩,⟨Z1379,(R (R Z4919 u20 20) u84 84),Z1379,Z1379⟩,⟨Z2041,Z5444,Z2041,Z2041⟩,⟨(R u62 Z2790 62),Z5857,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z3034 57),Z6800,(R u65 Z32 65)⟩,⟨Z778,(R (R Z4166 u20 20) u84 84),Z778,Z778⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5071 u20 20) u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5569,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩⟩,⟨⟨Z290,Z3413,Z7003,Z290⟩,⟨Z1046,Z4416,Z1046,Z1046⟩,⟨Z1794,(R (R Z5160 u20 20) u84 84),Z1794,Z1794⟩,⟨Z2431,Z5663,Z2431,Z2431⟩⟩,⟨⟨Z436,Z3618,Z7295,Z436⟩,⟨Z1182,Z4612,Z1182,Z1182⟩,⟨Z1950,Z5260,Z1950,Z1950⟩,⟨Z2651,Z5759,Z2651,Z2651⟩⟩,⟨⟨Z628,Z3862,(R Z7592 u28 28),Z628⟩,⟨(R u90 (R u76 Z1436 76) 90),Z4973,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2069,Z5461,Z2069,Z2069⟩,⟨Z2831,Z6305,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u62 (R u57 Z3131 57) 62),(R Z6843 u28 28),(R u65 Z64 65)⟩,⟨(R u76 Z802 76),Z4216,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1706,(R (R Z5105 u20 20) u84 84),Z1706,Z1706⟩,⟨Z2313,Z5592,Z2313,Z2313⟩⟩,⟨⟨(R u71 Z319 71),Z3452,(R Z7072 u28 28),(R u71 Z319 71)⟩,⟨Z1076,Z4474,Z1076,Z1076⟩,⟨(R u52 Z1824 52),(R (R Z5179 u20 20) u84 84),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R Z2475 u44 44) u64 64),Z5685,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z3696,(R Z7355 u28 28),(R u90 (R u76 Z480 76) 90)⟩,⟨(R Z1231 u84 84),Z4660,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z1972,Z5285,Z1972,Z1972⟩,⟨(R u52 Z2671 52),Z5789,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z654,Z3939,Z7654,Z654⟩,⟨(R (R Z1497 u94 94) u125 125),Z4998,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2089 57),Z5479,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z2866 127),Z6629,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u127 (R Z3263 u125 125) 127),Z6873,(R u71 (R u65 Z126 65) 71)⟩,⟨Z864,Z4322,Z864,Z864⟩,⟨Z1744,(R (R Z5123 u20 20) u84 84),Z1744,Z1744⟩,⟨(R Z2346 u125 125),Z5613,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z3519,Z7155,(R u7 Z336 7)⟩,⟨Z1103,Z4516,Z1103,Z1103⟩,⟨(R u108 Z1862 108),Z5216,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z2518 57),Z5709,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u76 Z573 76),Z3759,(R Z7424 u28 28),(R u76 Z573 76)⟩,⟨(R u121 Z1279 121),Z4722,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2007 71),Z5308,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2761,Z5823,Z2761,Z2761⟩⟩,⟨⟨Z689,Z4088,Z7722,Z689⟩,⟨(R Z1578 u63 63),Z5019,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2136,Z5509,Z2136,Z2136⟩,⟨(R Z2928 u128 128),Z6733,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z2962 121),Z6773,(R u65 Z19 65)⟩,⟨(R u71 Z739 71),(R (R Z4142 u20 20) u84 84),Z7776,(R u71 Z739 71)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5059 u20 20) u84 84),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u108 Z2220 108),Z5539,(R u108 Z2220 108),(R u108 Z2220 108)⟩⟩,⟨⟨Z247,Z3372,Z6953,Z247⟩,⟨Z961,Z4378,Z961,Z961⟩,⟨Z1767,(R (R Z5145 u20 20) u84 84),Z1767,Z1767⟩,⟨(R u126 Z2391 126),Z5645,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u1 Z389 1),Z3593,(R Z7250 u28 28),(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),Z4572,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1922,Z5247,Z1922,Z1922⟩,⟨Z2596,Z5739,Z2596,Z2596⟩⟩,⟨⟨(R u76 Z593 76),Z3830,(R Z7502 u28 28),(R u76 Z593 76)⟩,⟨Z1388,Z4931,Z1388,Z1388⟩,⟨Z2048,Z5448,Z2048,Z2048⟩,⟨(R u126 Z2806 126),Z5864,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u121 Z3048 121),Z6811,(R u1 Z36 1)⟩,⟨(R Z783 u12 12),(R (R Z4174 u20 20) u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1669 1),(R (R Z5091 u20 20) u84 84),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5574,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩⟩,⟨⟨Z295,Z3422,Z7017,Z295⟩,⟨Z1051,Z4430,Z1051,Z1051⟩,⟨Z1803,(R (R Z5165 u20 20) u84 84),Z1803,Z1803⟩,⟨(R u127 Z2435 127),Z5667,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z3632,Z7301,(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1203 u20 20),Z4626,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1954,Z5264,Z1954,Z1954⟩,⟨Z2657,Z5765,Z2657,Z2657⟩⟩,⟨⟨Z635,Z3868,Z7612,Z635⟩,⟨Z1461,Z4980,Z1461,Z1461⟩,⟨Z2073,Z5466,Z2073,Z2073⟩,⟨(R u127 Z2853 127),Z6425,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u62 Z3193 62),Z6850,(R u65 Z68 65)⟩,⟨(R u1 Z814 1),Z4228,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1720,(R (R Z5110 u20 20) u84 84),Z1720,Z1720⟩,⟨Z2320,Z5598,Z2320,Z2320⟩⟩,⟨⟨(R u71 Z324 71),Z3470,Z7101,(R u71 Z324 71)⟩,⟨Z1080,Z4484,Z1080,Z1080⟩,⟨Z1831,(R (R Z5184 u20 20) u84 84),Z1831,Z1831⟩,⟨(R u108 Z2481 108),Z5690,(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨(R u90 Z485 90),Z3712,Z7364,(R u90 Z485 90)⟩,⟨Z1235,Z4674,Z1235,Z1235⟩,⟨Z1976,Z5290,Z1976,Z1976⟩,⟨(R u52 Z2678 52),Z5802,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z659,(R (R Z4052 u20 20) u84 84),Z7673,Z659⟩,⟨(R u62 Z1510 62),Z5003,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2099 57),Z5485,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2878,Z6714,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3320,Z6895,(R Z163 u12 12)⟩,⟨(R u90 Z895 90),Z4330,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1751,(R (R Z5128 u20 20) u84 84),Z1751,Z1751⟩,⟨(R u62 Z2354 62),Z5621,(R u62 Z2354 62),(R u62 Z2354 62)⟩⟩,⟨⟨(R u7 Z340 7),Z3525,Z7176,(R u7 Z340 7)⟩,⟨Z1114,Z4526,Z1114,Z1114⟩,⟨Z1876,Z5220,Z1876,Z1876⟩,⟨(R u121 Z2535 121),Z5713,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u76 Z577 76),Z3775,Z7438,(R u76 Z577 76)⟩,⟨(R u90 Z1328 90),(R (R Z4907 u20 20) u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u71 Z2016 71),Z5425,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2769 u125 125),Z5830,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z701 u94 94),Z4098,(R Z7735 u28 28),(R Z701 u94 94)⟩,⟨(R u127 Z1583 127),Z5030,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2160 u44 44),Z5516,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u57 Z2935 57),Z6741,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u62 (R u57 Z2970 57) 62),(R Z6783 u28 28),(R u65 Z23 65)⟩,⟨(R u71 Z746 71),(R (R Z4150 u20 20) u84 84),Z7786,(R u71 Z746 71)⟩,⟨Z1637,(R (R Z5063 u20 20) u84 84),Z1637,Z1637⟩,⟨(R u108 Z2224 108),Z5556,(R u108 Z2224 108),(R u108 Z2224 108)⟩⟩,⟨⟨Z267,Z3378,(R Z6972 u28 28),Z267⟩,⟨Z969,Z4390,Z969,Z969⟩,⟨Z1773,(R (R Z5150 u20 20) u84 84),Z1773,Z1773⟩,⟨Z2401,Z5653,Z2401,Z2401⟩⟩,⟨⟨(R u65 Z418 65),Z3606,Z7265,(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),Z4582,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1928,Z5251,Z1928,Z1928⟩,⟨(R (R Z2610 u116 116) u122 122),Z5744,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z611,Z3839,Z7533,Z611⟩,⟨Z1392,Z4954,Z1392,Z1392⟩,⟨Z2057,Z5452,Z2057,Z2057⟩,⟨(R u126 Z2813 126),Z6003,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u121 Z3058 121),Z6823,(R u1 Z40 1)⟩,⟨(R u76 Z790 76),(R (R Z4182 u20 20) u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1692 65),(R (R Z5095 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5581,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩⟩,⟨⟨(R u7 Z304 7),Z3428,Z7037,(R u7 Z304 7)⟩,⟨Z1058,Z4444,Z1058,Z1058⟩,⟨Z1814,(R (R Z5169 u20 20) u84 84),Z1814,Z1814⟩,⟨(R u127 Z2441 127),Z5675,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u76 Z467 76),Z3649,Z7326,(R u76 Z467 76)⟩,⟨Z1212,Z4638,Z1212,Z1212⟩,⟨Z1961,Z5269,Z1961,Z1961⟩,⟨(R Z2661 u116 116),Z5770,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z644,Z3876,Z7622,Z644⟩,⟨Z1471,Z4989,Z1471,Z1471⟩,⟨Z2077,Z5470,Z2077,Z2077⟩,⟨Z2857,Z6497,Z2857,Z2857⟩⟩⟩,⟨⟨⟨Z87,(R u127 Z3254 127),Z6860,Z87⟩,⟨(R u65 Z843 65),Z4241,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,(R (R Z5115 u20 20) u84 84),Z1729,Z1729⟩,⟨Z2330,Z5603,Z2330,Z2330⟩⟩,⟨⟨(R u71 Z328 71),Z3489,(R Z7130 u28 28),(R u71 Z328 71)⟩,⟨Z1086,Z4491,Z1086,Z1086⟩,⟨(R u108 Z1846 108),(R (R Z5190 u20 20) u84 84),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2489,Z5695,Z2489,Z2489⟩⟩,⟨⟨(R Z515 u12 12),Z3733,Z7378,(R Z515 u12 12)⟩,⟨(R u57 Z1253 57),Z4684,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u7 Z1986 7),Z5298,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2735,Z5808,Z2735,Z2735⟩⟩,⟨⟨Z665,Z4072,(R Z7692 u28 28),Z665⟩,⟨Z1553,Z5007,Z1553,Z1553⟩,⟨(R u121 Z2117 121),Z5494,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u52 Z2897 52),Z6720,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3326,Z6911,(R u76 Z182 76)⟩,⟨(R u90 Z908 90),Z4338,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1755,(R (R Z5132 u20 20) u84 84),Z1755,Z1755⟩,⟨(R u62 Z2362 62),Z5627,(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨(R u7 Z344 7),Z3531,(R Z7192 u28 28),(R u7 Z344 7)⟩,⟨(R Z1123 u94 94),Z4540,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1894,Z5229,Z1894,Z1894⟩,⟨(R u121 Z2544 121),Z5722,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z3782,(R Z7447 u28 28),(R u108 (R u76 Z581 76) 108)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z4911 u20 20) u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u71 Z2022 71),Z5433,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2774 62),Z5840,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z705,Z4110,(R Z7743 u28 28),Z705⟩,⟨(R u127 Z1588 127),Z5037,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u108 Z2173 108),Z5521,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u57 Z2940 57),Z6747,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z2946 57),Z6757,(R u1 Z7 1)⟩,⟨(R u7 Z716 7),(R (R Z4124 u20 20) u84 84),(R Z7754 u28 28),(R u7 Z716 7)⟩,⟨(R u127 Z1597 127),Z5044,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2204,Z5527,Z2204,Z2204⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3341,Z6925,(R u7 (R u1 Z205 1) 7)⟩,⟨Z928,Z4356,Z928,Z928⟩,⟨Z1760,(R (R Z5138 u20 20) u84 84),Z1760,Z1760⟩,⟨(R u126 Z2377 126),Z5635,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u71 Z365 71),Z3550,Z7221,(R u71 Z365 71)⟩,⟨Z1129,Z4554,Z1129,Z1129⟩,⟨Z1908,Z5237,Z1908,Z1908⟩,⟨Z2556,Z5730,Z2556,Z2556⟩⟩,⟨⟨(R u76 Z586 76),Z3808,Z7462,(R u76 Z586 76)⟩,⟨(R Z1364 u28 28),(R (R Z4916 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2035,Z5440,Z2035,Z2035⟩,⟨(R u62 Z2786 62),Z5850,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u57 Z3022 57),Z6788,(R u65 Z29 65)⟩,⟨Z758,(R (R Z4160 u20 20) u84 84),Z758,Z758⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5068 u20 20) u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2241,Z5564,Z2241,Z2241⟩⟩,⟨⟨Z287,Z3388,(R Z6994 u28 28),Z287⟩,⟨Z1038,Z4408,Z1038,Z1038⟩,⟨Z1787,(R (R Z5155 u20 20) u84 84),Z1787,Z1787⟩,⟨(R Z2425 u63 63),Z5659,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u65 Z428 65),Z3614,Z7275,(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),Z4600,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1945,Z5256,Z1945,Z1945⟩,⟨(R u52 Z2620 52),Z5754,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z623,Z3859,Z7582,Z623⟩,⟨(R u76 Z1426 76),Z4967,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2064,Z5458,Z2064,Z2064⟩,⟨Z2825,Z6245,Z2825,Z2825⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z6840 u28 28),(R u1 Z45 1)⟩,⟨Z799,Z4204,Z799,Z799⟩,⟨(R u65 Z1701 65),(R (R Z5100 u20 20) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u108 Z2289 108),Z5589,(R u108 Z2289 108),(R u108 Z2289 108)⟩⟩,⟨⟨(R u7 Z316 7),Z3446,Z7059,(R u7 Z316 7)⟩,⟨Z1073,Z4462,Z1073,Z1073⟩,⟨Z1819,(R (R Z5175 u20 20) u84 84),Z1819,Z1819⟩,⟨Z2454,Z5682,Z2454,Z2454⟩⟩,⟨⟨(R u76 Z477 76),Z3675,Z7347,(R u76 Z477 76)⟩,⟨Z1228,Z4652,Z1228,Z1228⟩,⟨Z1968,Z5277,Z1968,Z1968⟩,⟨(R u52 Z2667 52),Z5781,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z651,Z3914,(R Z7643 u28 28),Z651⟩,⟨Z1490,Z4995,Z1490,Z1490⟩,⟨Z2082,Z5476,Z2082,Z2082⟩,⟨Z2863,(R Z6551 u28 28),Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6868,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z853 65),Z4248,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1740,(R (R Z5120 u20 20) u84 84),Z1740,Z1740⟩,⟨(R Z2342 u125 125),Z5609,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z3503,Z7146,(R u71 Z333 71)⟩,⟨Z1100,Z4502,Z1100,Z1100⟩,⟨(R u108 Z1855 108),Z5212,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2507,Z5702,Z2507,Z2507⟩⟩,⟨⟨(R u76 Z525 76),Z3750,(R Z7413 u28 28),(R u76 Z525 76)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4704,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u7 Z1995 7),Z5304,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2749,Z5819,Z2749,Z2749⟩⟩,⟨⟨Z680,Z4082,Z7713,Z680⟩,⟨Z1565,Z5015,Z1565,Z1565⟩,⟨(R u121 Z2126 121),Z5501,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2920,Z6728,Z2920,Z2920⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2956 121),Z6768,(R u1 Z15 1)⟩,⟨(R u7 Z723 7),(R (R Z4136 u20 20) u84 84),(R Z7762 u28 28),(R u7 Z723 7)⟩,⟨Z1614,Z5052,Z1614,Z1614⟩,⟨(R u108 Z2216 108),Z5534,(R u108 Z2216 108),(R u108 Z2216 108)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3355,Z6937,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z940 u20 20),Z4372,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1764,(R (R Z5142 u20 20) u84 84),Z1764,Z1764⟩,⟨(R u126 Z2386 126),Z5640,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 Z369 71),Z3579,Z7243,(R u71 Z369 71)⟩,⟨(R u7 Z1141 7),Z4566,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1919,Z5243,Z1919,Z1919⟩,⟨(R u52 Z2576 52),Z5735,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z3824,Z7476,(R u108 (R u76 Z590 76) 108)⟩,⟨Z1384,Z4923,Z1384,Z1384⟩,⟨Z2042,Z5445,Z2042,Z2042⟩,⟨(R u62 Z2792 62),Z5858,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u127 (R u121 Z3045 121) 127),Z6807,(R u65 Z33 65)⟩,⟨(R Z779 u12 12),(R (R Z4168 u20 20) u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1659,(R (R Z5088 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u108 Z2273 108),Z5570,(R u108 Z2273 108),(R u108 Z2273 108)⟩⟩,⟨⟨Z291,Z3415,Z7009,Z291⟩,⟨Z1047,Z4422,Z1047,Z1047⟩,⟨Z1797,(R (R Z5161 u20 20) u84 84),Z1797,Z1797⟩,⟨Z2432,Z5664,Z2432,Z2432⟩⟩,⟨⟨Z440,Z3619,(R Z7297 u28 28),Z440⟩,⟨Z1184,Z4614,Z1184,Z1184⟩,⟨Z1951,Z5261,Z1951,Z1951⟩,⟨Z2652,Z5761,Z2652,Z2652⟩⟩,⟨⟨Z629,Z3863,Z7599,Z629⟩,⟨Z1447,Z4976,Z1447,Z1447⟩,⟨Z2070,Z5462,Z2070,Z2070⟩,⟨(R Z2849 u63 63),Z6325,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u62 Z3181 62),(R Z6845 u28 28),(R u65 Z65 65)⟩,⟨(R u76 Z803 76),Z4218,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1712,(R (R Z5106 u20 20) u84 84),Z1712,Z1712⟩,⟨Z2316,Z5593,Z2316,Z2316⟩⟩,⟨⟨(R u71 Z320 71),Z3454,Z7073,(R u71 Z320 71)⟩,⟨Z1077,Z4476,Z1077,Z1077⟩,⟨Z1825,(R (R Z5180 u20 20) u84 84),Z1825,Z1825⟩,⟨(R (R Z2477 u44 44) u64 64),Z5687,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z3707,(R Z7356 u28 28),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1232,Z4662,Z1232,Z1232⟩,⟨Z1973,Z5287,Z1973,Z1973⟩,⟨(R u52 Z2672 52),Z5790,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z655,Z3947,Z7661,Z655⟩,⟨(R (R Z1498 u94 94) u125 125),Z4999,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2091 57),Z5481,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 Z2868 127),Z6653,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3317,Z6889,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z885 u20 20) u26 26),Z4324,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1746,(R (R Z5124 u20 20) u84 84),Z1746,Z1746⟩,⟨(R Z2347 u125 125),Z5614,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z3521,Z7158,(R u7 Z337 7)⟩,⟨Z1105,Z4518,Z1105,Z1105⟩,⟨(R Z1867 u116 116),Z5217,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2521 57),Z5710,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u76 Z574 76),Z3760,Z7427,(R u76 Z574 76)⟩,⟨(R u121 Z1280 121),Z4724,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2010 71),Z5310,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2764,Z5824,Z2764,Z2764⟩⟩,⟨⟨Z693,Z4092,Z7724,Z693⟩,⟨(R Z1579 u63 63),Z5026,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2145,Z5511,Z2145,Z2145⟩,⟨(R (R Z2929 u116 116) u128 128),Z6735,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 Z2963 121),Z6780,(R u65 Z20 65)⟩,⟨(R u71 Z740 71),(R (R Z4144 u20 20) u84 84),Z7777,(R u71 Z740 71)⟩,⟨(R Z1630 u64 64),(R (R Z5060 u20 20) u84 84),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u108 Z2221 108),Z5540,(R u108 Z2221 108),(R u108 Z2221 108)⟩⟩,⟨⟨Z261,Z3373,Z6964,Z261⟩,⟨(R Z964 u84 84),Z4382,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1768,(R (R Z5146 u20 20) u84 84),Z1768,Z1768⟩,⟨(R u126 Z2393 126),Z5647,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u1 Z392 1),Z3594,(R Z7251 u28 28),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),Z4576,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1923,Z5248,Z1923,Z1923⟩,⟨Z2605,Z5740,Z2605,Z2605⟩⟩,⟨⟨Z599,Z3833,Z7506,Z599⟩,⟨Z1389,Z4933,Z1389,Z1389⟩,⟨Z2052,Z5449,Z2052,Z2052⟩,⟨(R u126 Z2807 126),Z5866,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 (R u121 Z3055 121) 127),Z6812,(R u1 Z37 1)⟩,⟨(R u76 Z785 76),(R (R Z4176 u20 20) u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1672 1),(R (R Z5092 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2279 108),Z5575,(R u108 Z2279 108),(R u108 Z2279 108)⟩⟩,⟨⟨Z296,Z3424,Z7022,Z296⟩,⟨Z1053,Z4432,Z1053,Z1053⟩,⟨Z1805,(R (R Z5166 u20 20) u84 84),Z1805,Z1805⟩,⟨(R u127 Z2437 127),Z5668,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R Z462 u12 12),Z3642,(R Z7310 u28 28),(R Z462 u12 12)⟩,⟨(R Z1205 u20 20),Z4628,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1955,Z5265,Z1955,Z1955⟩,⟨Z2658,Z5766,Z2658,Z2658⟩⟩,⟨⟨Z637,Z3873,Z7613,Z637⟩,⟨Z1464,Z4983,Z1464,Z1464⟩,⟨Z2074,Z5467,Z2074,Z2074⟩,⟨Z2854,Z6427,Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R u62 Z3194 62) u64 64),Z6856,(R u65 Z69 65)⟩,⟨(R u1 Z817 1),Z4232,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1723,(R (R Z5111 u20 20) u84 84),Z1723,Z1723⟩,⟨Z2321,Z5599,Z2321,Z2321⟩⟩,⟨⟨(R u71 Z325 71),Z3471,Z7112,(R u71 Z325 71)⟩,⟨Z1081,Z4488,Z1081,Z1081⟩,⟨(R u52 Z1834 52),(R (R Z5185 u20 20) u84 84),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2482,Z5691,Z2482,Z2482⟩⟩,⟨⟨(R u90 Z486 90),Z3713,Z7370,(R u90 Z486 90)⟩,⟨(R u57 Z1248 57),Z4680,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1977,Z5294,Z1977,Z1977⟩,⟨(R u52 Z2680 52),Z5803,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z660,Z4056,Z7675,Z660⟩,⟨(R u62 Z1515 62),Z5004,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u57 Z2100 57),Z5486,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2882,Z6715,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3321,Z6901,(R Z164 u20 20)⟩,⟨Z897,Z4332,Z897,Z897⟩,⟨Z1752,(R (R Z5129 u20 20) u84 84),Z1752,Z1752⟩,⟨(R u62 Z2356 62),Z5622,(R u62 Z2356 62),(R u62 Z2356 62)⟩⟩,⟨⟨(R u7 Z341 7),Z3527,(R Z7178 u28 28),(R u7 Z341 7)⟩,⟨Z1115,Z4528,Z1115,Z1115⟩,⟨Z1879,Z5222,Z1879,Z1879⟩,⟨(R u121 Z2538 121),Z5714,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u76 Z578 76),Z3776,Z7441,(R u76 Z578 76)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z4908 u20 20) u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u71 Z2018 71),Z5427,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2770 u125 125),Z5832,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z702 u94 94),Z4100,(R Z7736 u28 28),(R Z702 u94 94)⟩,⟨Z1584,Z5033,Z1584,Z1584⟩,⟨(R Z2162 u44 44),Z5517,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u57 Z2936 57),Z6742,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u62 (R u57 Z2971 57) 62),Z6784,(R u65 Z25 65)⟩,⟨(R u71 Z748 71),(R (R Z4152 u20 20) u84 84),Z7797,(R u71 Z748 71)⟩,⟨Z1638,(R (R Z5064 u20 20) u84 84),Z1638,Z1638⟩,⟨(R u108 Z2225 108),Z5557,(R u108 Z2225 108),(R u108 Z2225 108)⟩⟩,⟨⟨Z268,Z3382,Z6976,Z268⟩,⟨Z1023,Z4392,Z1023,Z1023⟩,⟨Z1776,(R (R Z5151 u20 20) u84 84),Z1776,Z1776⟩,⟨Z2402,Z5655,Z2402,Z2402⟩⟩,⟨⟨(R u65 Z421 65),Z3608,Z7266,(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),Z4584,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1930,Z5252,Z1930,Z1930⟩,⟨(R Z2611 u122 122),Z5745,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z615,Z3840,Z7540,Z615⟩,⟨Z1393,Z4960,Z1393,Z1393⟩,⟨Z2058,Z5454,Z2058,Z2058⟩,⟨(R u126 Z2815 126),Z6005,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u121 Z3059 121),Z6831,(R u1 Z41 1)⟩,⟨(R u76 Z795 76),(R (R Z4184 u20 20) u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1694 65),(R (R Z5096 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2285 108),Z5582,(R u108 Z2285 108),(R u108 Z2285 108)⟩⟩,⟨⟨(R u7 Z305 7),Z3430,Z7047,(R u7 Z305 7)⟩,⟨Z1064,Z4448,Z1064,Z1064⟩,⟨Z1815,(R (R Z5170 u20 20) u84 84),Z1815,Z1815⟩,⟨(R u127 Z2443 127),Z5676,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z3651,Z7332,(R u90 (R u76 Z469 76) 90)⟩,⟨Z1217,Z4640,Z1217,Z1217⟩,⟨Z1962,Z5270,Z1962,Z1962⟩,⟨(R Z2662 u116 116),Z5771,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z646,Z3877,(R Z7633 u28 28),Z646⟩,⟨Z1472,Z4991,Z1472,Z1472⟩,⟨Z2078,Z5471,Z2078,Z2078⟩,⟨Z2858,(R Z6539 u28 28),Z2858,Z2858⟩⟩⟩,⟨⟨⟨Z88,(R u127 Z3255 127),Z6862,Z88⟩,⟨(R u65 Z845 65),Z4242,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1730,(R (R Z5116 u20 20) u84 84),Z1730,Z1730⟩,⟨Z2332,Z5604,Z2332,Z2332⟩⟩,⟨⟨(R u71 Z329 71),Z3491,(R Z7131 u28 28),(R u71 Z329 71)⟩,⟨Z1088,Z4492,Z1088,Z1088⟩,⟨Z1848,Z5208,Z1848,Z1848⟩,⟨(R u108 Z2491 108),Z5696,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨Z519,Z3735,Z7383,Z519⟩,⟨(R u57 Z1254 57),Z4688,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u7 Z1987 7),Z5299,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2740,Z5809,Z2740,Z2740⟩⟩,⟨⟨Z675,Z4074,Z7698,Z675⟩,⟨Z1554,Z5009,Z1554,Z1554⟩,⟨(R u121 Z2119 121),Z5495,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2902 u64 64),Z6723,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3333,Z6919,(R u76 Z185 76)⟩,⟨Z909,Z4340,Z909,Z909⟩,⟨Z1756,(R (R Z5133 u20 20) u84 84),Z1756,Z1756⟩,⟨(R u62 Z2364 62),Z5628,(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩,⟨⟨(R u71 Z361 71),Z3534,Z7195,(R u71 Z361 71)⟩,⟨(R Z1124 u94 94),Z4544,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1898,Z5230,Z1898,Z1898⟩,⟨(R u121 Z2547 121),Z5723,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z3801,(R Z7448 u28 28),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1341,(R (R Z4912 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u71 Z2023 71),Z5434,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2777 62),Z5841,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z707 7),Z4112,(R Z7745 u28 28),(R u7 Z707 7)⟩,⟨(R u127 Z1589 127),Z5039,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u108 Z2177 108),Z5522,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z2941 57),Z6749,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40261 ok40261)
