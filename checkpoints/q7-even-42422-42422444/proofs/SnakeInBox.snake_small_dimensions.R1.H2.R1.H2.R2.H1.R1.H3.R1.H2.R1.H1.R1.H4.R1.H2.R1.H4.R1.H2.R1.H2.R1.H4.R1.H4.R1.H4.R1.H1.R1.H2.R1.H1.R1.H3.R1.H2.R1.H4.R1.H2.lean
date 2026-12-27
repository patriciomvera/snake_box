import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s40385 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457353) (lf 8191210149419573297200) (lf 90117)) (node (lf 85837127663781805736280084) (lf 92369446043676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228341815) (lf 981886979791339578) (lf 4228341815) (lf 4228341815)) (node (lf 52232909938767) (lf 7231799293808627335180) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 106507) (lf 3473789) (lf 8560226107782356140102) (lf 106507)) (node (lf 11611218053) (lf 8043555127638289121320) (lf 11611218053) (lf 11611218053)) (node (lf 7047012421) (lf 1026938369496318038) (lf 7047012421) (lf 7047012421)) (node (lf 127008828350631) (lf 7674566191972782178324) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14026940553) (lf 112159514951756) (lf 14026940553) (lf 14026940553)) (node (lf 129204361732267) (lf 7527109346167288709164) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989323) (lf 1044931878828441648) (lf 6375989323) (lf 6375989323)) (node (lf 62129856716849) (lf 8781587010278994346006) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118209782145171) (lf 7822194189957278826520) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959857203) (lf 8412679166894570913844) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748119) (lf 7231871349203642138632) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244303) (lf 8560172043696106668064) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1138823) (lf 3359063) (lf 8781623053369664536624) (lf 1138823)) (node (lf 4228112411) (lf 7822239228152575868956) (lf 4228112411) (lf 4228112411)) (node (lf 401441) (lf 8043744298613848326220) (lf 401441) (lf 401441)) (node (lf 53332287299617) (lf 7231844329804901122060) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112710479126669) (lf 954848892238331932) (lf 8560262142076933308496) (lf 112710479126669)) (node (lf 88858040197222780681601030) (lf 819747497601056808) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047094281) (lf 1026940569324912730) (lf 7047094281) (lf 7047094281)) (node (lf 62129454227497) (lf 7674737328758622568468) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 12013756563) (lf 14362001419) (lf 12013756563) (lf 12013756563)) (node (lf 90673421238059478307651596) (lf 954857685445673004) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436465229) (lf 5460866824533992112136) (lf 5436465229) (lf 5436465229)) (node (lf 1859795) (lf 6494019610548032061466) (lf 1859795) (lf 1859795))) (node (node (lf 18143619751945) (lf 7896026202248525037592) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148162708) (lf 1035926877858742324) (lf 12148162708) (lf 12148162708)) (node (lf 9076798002144061472918) (lf 7969786148149640167432) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326235) (lf 8781415882289246978086) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 7969930293024530235454) (lf 4630618117)) (node (lf 2214830105) (lf 8043735265026314502172) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 8634112166567665778764) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 7969849200743446724620) (lf 15772442819) (lf 15772442819))) (node (node (lf 1187979) (lf 837764098019508268) (lf 1187979) (lf 1187979)) (node (lf 8486322024707295297670) (lf 963862685677174824) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314784459) (lf 126459138850916) (lf 129207314784459) (lf 129207314784459)) (node (lf 129207851638955) (lf 8781370837496880168982) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 99516339658901) (lf 1053968765970890854) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 94565516967980) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 5682272789415183171592) (lf 14698586323) (lf 14698586323)) (node (lf 16577650871) (lf 7969885237237047148570) (lf 16577650871) (lf 16577650871))) (node (node (lf 119307280490633) (lf 8412670144302153367576) (lf 119307280490633) (lf 119307280490633)) (node (lf 1107986125593821334) (lf 963870382258569270) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564368537) (lf 7674737322161552801800) (lf 14564368537) (lf 14564368537)) (node (lf 3244331) (lf 7969885243834116915238) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1237127) (lf 3375473) (lf 8560199085085080240196) (lf 1237127)) (node (lf 1368227) (lf 10469769244) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 1035944469373648980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616135) (lf 6125012668180596998164) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1140957193) (lf 12080734260) (lf 1140957193) (lf 1140957193)) (node (lf 128104984289447) (lf 1053934679298490408) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912724082885) (lf 891800695404544032) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 7969849206241004863510) (lf 1957999) (lf 1957999))) (node (node (lf 30238247673875) (lf 8043483061248158040088) (lf 30238247673875) (lf 30238247673875)) (node (lf 62125695672361) (lf 102266661453876) (lf 62125695672361) (lf 62125695672361)) (node (lf 117112149942421) (lf 7305604282303086018568) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 7674638256163890004000) (lf 3195139) (lf 3195139))) (node (node (lf 102814874558611) (lf 8634103130781108699160) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466155454634) (lf 1035927977370370102) (lf 104466155454634) (lf 104466155454634)) (node (lf 120410617757850) (lf 8781695088973470040072) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244351) (lf 7969786166841337839658) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548871) (lf 3244363) (lf 7674728336952530599984) (lf 548871)) (node (lf 88521223397517) (lf 8633850931400998748188) (lf 88521223397517) (lf 88521223397517)) (node (lf 860289795624386718) (lf 125356808634426) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 12913148743045081579550) (lf 6125012663782550487052) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1155211) (lf 702645114081869848) (lf 8781623065464292442182) (lf 1155211)) (node (lf 15369314437) (lf 8633850937998068514856) (lf 15369314437) (lf 15369314437)) (node (lf 5436399625) (lf 14362083414) (lf 5436399625) (lf 5436399625)) (node (lf 135805189808295) (lf 7010510426915794632724) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7674638256168252833928) (lf 112159515082828) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 129205167055019) (lf 8633913990591875072044) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449862223) (lf 1044942873944719428) (lf 7449862223) (lf 7449862223)) (node (lf 13577312605488510795824) (lf 6125039693076896153626) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7896026202252887867526) (lf 774702706307989528) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12148170915) (lf 981883681256456244) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 7969741112153366380552) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195157) (lf 8560181050895361425440) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204363) (lf 3359067) (lf 7674728344649111994430) (lf 1204363)) (node (lf 6375858207) (lf 819740901605031964) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 8412697194487219961932) (lf 5033730115) (lf 5033730115)) (node (lf 12986944727638820388896) (lf 7969714092754625363980) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 6346382602072256233604) (lf 1053928084040663068) (lf 8781695128555888640080) (lf 6346382602072256233604)) (node (lf 96218610196643) (lf 918826689403387944) (lf 96218610196643) (lf 96218610196643)) (node (lf 1663051) (lf 14630649946) (lf 1663051) (lf 1663051)) (node (lf 128108608659625) (lf 8191291198819703324692) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 29139004497941) (lf 14630838362) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390292621) (lf 8043744281021662281772) (lf 97318390292621) (lf 97318390292621)) (node (lf 7584096337) (lf 7231754255613330292744) (lf 7584096337) (lf 7584096337)) (node (lf 958565) (lf 7305703371390492999706) (lf 958565) (lf 958565))) (node (node (lf 2214797321) (lf 819738702581776408) (lf 2214797321) (lf 2214797321)) (node (lf 3691307031) (lf 12080513076) (lf 3691307031) (lf 3691307031)) (node (lf 5973401685) (lf 7674701293364533772296) (lf 5973401685) (lf 5973401685)) (node (lf 3490077) (lf 8781442903887011250214) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3457381) (lf 8191327250706466537534) (lf 13221568645)) (node (lf 6509830169) (lf 8634031075386093895708) (lf 6509830169) (lf 6509830169)) (node (lf 55531042086981) (lf 128656551526476) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139264581) (lf 7674737324360576057356) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1695889) (lf 819754097288069172) (lf 1695889) (lf 1695889)) (node (lf 57727649128487) (lf 8486484150990983086120) (lf 57727649128487) (lf 57727649128487)) (node (lf 8634004080183119200394) (lf 1053968764158951526) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 129207784521898) (lf 8191102048734865047574) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 117110136316053) (lf 15436177510) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 125355869110316) (lf 11879702695) (lf 11879702695)) (node (lf 14430134467) (lf 7010438362724686807048) (lf 14430134467) (lf 14430134467)) (node (lf 1908953) (lf 7969930273233320935450) (lf 1908953) (lf 1908953))) (node (node (lf 972865490711134356) (lf 116558433779736) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 450585) (lf 963870383332311094) (lf 450585) (lf 450585)) (node (lf 52233044189211) (lf 8781541966586139164680) (lf 52233044189211) (lf 52233044189211)) (node (lf 3375405) (lf 8781559997477323096102) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2751602697) (lf 3482023) (lf 8781587035567761784900) (lf 2751602697)) (node (lf 11476983971) (lf 125354795368476) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 8634103163766457532500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118798918) (lf 7305604288900155785236) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2214731785) (lf 100064618610742) (lf 2214731785) (lf 2214731785)) (node (lf 15637749897) (lf 7527082324569524437036) (lf 15637749897) (lf 15637749897)) (node (lf 114362968260804) (lf 999887086058979360) (lf 114362968260804) (lf 114362968260804)) (node (lf 13503521126143398363182) (lf 7453367393773962166294) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 84022336846697872777953286) (lf 702645112269930520) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695639569) (lf 8633995059783214399540) (lf 62125695639569) (lf 62125695639569)) (node (lf 972894631594852500) (lf 8781343808202534502408) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3383707) (lf 8781442900588476366880) (lf 3383707) (lf 3383707))) (node (node (lf 120409073868947) (lf 1035911484695953432) (lf 120409073868947) (lf 120409073868947)) (node (lf 855786745484361882) (lf 7822338323837052616762) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241869901) (lf 6124985642184786214924) (lf 6241869901) (lf 6241869901)) (node (lf 3375425) (lf 8781505956480817807402) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286739) (lf 3457357) (lf 8560181059691454447664) (lf 286739)) (node (lf 86321998758028) (lf 7822230220953321111580) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015575691422) (lf 12483166266) (lf 105015575691422) (lf 105015575691422)) (node (lf 1004422578034032798) (lf 7305604284502109274124) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1155085) (lf 83571944194072) (lf 7969930299621600002122) (lf 1155085)) (node (lf 15369412741) (lf 7822230227550390878248) (lf 15369412741) (lf 15369412741)) (node (lf 5973352517) (lf 126458199326806) (lf 5973352517) (lf 5973352517)) (node (lf 9076843046387410583718) (lf 7305703368091958116372) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812127763) (lf 1026937272601968724) (lf 1812127763) (lf 1812127763)) (node (lf 8633913991695816810634) (lf 8043699245025388494892) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040730831) (lf 1044943973456347206) (lf 16040730831) (lf 16040730831)) (node (lf 1007667) (lf 7231844337501482516506) (lf 1007667) (lf 1007667))) (node (node (lf 18143619768341) (lf 8043591147639215128600) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282388627) (lf 1026919677798645812) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068487) (lf 7010528434717234380808) (lf 135804653068487) (lf 135804653068487)) (node (lf 3277079) (lf 8560226086891635212320) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3539291) (lf 8781532989073698357310) (lf 1597587)) (node (lf 14966595743) (lf 7822338307344378200092) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 1035940071327137868) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 6494019602851450667020) (lf 7181492323) (lf 7181492323))) (node (node (lf 253969) (lf 963862688562855976) (lf 253969) (lf 253969)) (node (lf 127005338443943) (lf 112161460944936) (lf 127005338443943) (lf 127005338443943)) (node (lf 99740291179273090748661770) (lf 1053968763756265568) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 8559982887014198624278) (lf 1925227) (lf 1925227))) (node (node (lf 83417800140907063963435012) (lf 128652189450336) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 117659287601196) (lf 1433647) (lf 1433647)) (node (lf 114912791199888) (lf 8781280757807751200776) (lf 114912791199888) (lf 114912791199888)) (node (lf 7986798679) (lf 8191210137324945391642) (lf 7986798679) (lf 7986798679))) (node (node (lf 88520954929301) (lf 918817893310365720) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642841239) (lf 918834387058524214) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973401625) (lf 8781505937789120135176) (lf 5973401625) (lf 5973401625)) (node (lf 3162407) (lf 8191210143922015158310) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1220741) (lf 3359083) (lf 8781695118660283990078) (lf 1220741)) (node (lf 725166411895472272) (lf 963856088607408156) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 125908377247941) (lf 8634040113371674230868) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604257418382426180) (lf 8560226075896518934540) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1302663) (lf 981883684142137396) (lf 1302663) (lf 1302663)) (node (lf 3288670217) (lf 1053934678895755304) (lf 3288670217) (lf 3288670217)) (node (lf 1679437) (lf 792708309462679560) (lf 1679437) (lf 1679437)) (node (lf 7315742797) (lf 7010555464011580047382) (lf 7315742797) (lf 7315742797))) (node (node (lf 117110136283269) (lf 1106032) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819226795) (lf 1053936878321745964) (lf 12819226795) (lf 12819226795)) (node (lf 8043744303020015894674) (lf 7674521149379438624776) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007675) (lf 7010510433512864399392) (lf 1007675) (lf 1007675))) (node (node (lf 1269787) (lf 8412697165899917639704) (lf 1269787) (lf 1269787)) (node (lf 335897) (lf 1026920777310273590) (lf 335897) (lf 335897)) (node (lf 104576584825608357357961242) (lf 7969930263337716285448) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522861) (lf 8560262118987189125158) (lf 3522861) (lf 3522861)))) (node (node (node (lf 92919001325701) (lf 3252619) (lf 8560289157077627813956) (lf 92919001325701)) (node (lf 15235113123) (lf 1053928082228723740) (lf 15235113123) (lf 15235113123)) (node (lf 127008023109831) (lf 1035944470044786772) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726957799) (lf 8559982885914686996500) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 5436088337) (lf 12214255627) (lf 5436088337) (lf 5436088337)) (node (lf 58827831877675) (lf 810742497369554988) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713499443340) (lf 1071944680097038368) (lf 112713499443340) (lf 112713499443340)) (node (lf 131407344877774) (lf 7969885235038023893014) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 84023517546408279781031942) (lf 756688306724732952) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 797232803100295312) (lf 8043735278220454035508) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232775721031) (lf 7305631303900850290696) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260681) (lf 7674701306558673305632) (lf 3260681) (lf 3260681))) (node (node (lf 8043618171440365453450) (lf 10201464856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094124061) (lf 8043735281518988918842) (lf 4094124061) (lf 4094124061)) (node (lf 6510321693) (lf 7231790286609372577804) (lf 6510321693) (lf 6510321693)) (node (lf 3522881) (lf 8560226092389193351210) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 8191291214212866113584) (lf 1138821)) (node (lf 2214846487) (lf 8412526031313100505116) (lf 2214846487) (lf 2214846487)) (node (lf 516129) (lf 8486457149184428113996) (lf 516129) (lf 516129)) (node (lf 1004422578034032798) (lf 6125039685380314759180) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 80999653353768227677749252) (lf 83571944325144) (lf 8560262138778398425162) (lf 80999653353768227677749252)) (node (lf 1026919682362589316) (lf 810740299420041256) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 5973254153) (lf 1035947767908532314) (lf 5973254153) (lf 5973254153)) (node (lf 62129454243941) (lf 7231979442191768993812) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14161191059) (lf 117657073090646) (lf 14161191059) (lf 14161191059)) (node (lf 33538393350187) (lf 8633995055385167888428) (lf 33538393350187) (lf 33538393350187)) (node (lf 14966972615) (lf 1071971068376105040) (lf 14966972615) (lf 14966972615)) (node (lf 111830139851395718072385586) (lf 7969714100451206758426) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 48930482233367) (lf 810731503327019032) (lf 48930482233367) (lf 48930482233367)) (node (lf 1482805) (lf 8486529193584326639668) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 7010555456314998652936) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195163) (lf 8781623044573571514400) (lf 3195163) (lf 3195163)))) (node (node (node (lf 872488965) (lf 3375457) (lf 8191246185913173721150) (lf 872488965)) (node (lf 12819095703) (lf 8633995046589074866204) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 8486529206778466173004) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 7674638245168773726220) (lf 15369789603) (lf 15369789603))) (node (node (lf 385055) (lf 11275395112) (lf 385055) (lf 385055)) (node (lf 6715398561535624495238) (lf 8412670153098246389800) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410416455883) (lf 15704342624) (lf 120410416455883) (lf 120410416455883)) (node (lf 109412288167125515646877738) (lf 7674566193072293806102) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 99516339626131) (lf 1053967666459263076) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449485359) (lf 119858310889516) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 6493920521460625080328) (lf 5839167571) (lf 5839167571)) (node (lf 2023639) (lf 7969876230037792391194) (lf 2023639) (lf 2023639))) (node (node (lf 119307817394327) (lf 112160387203096) (lf 119307817394327) (lf 119307817394327)) (node (lf 135802505322647) (lf 8412670160794827784246) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288921) (lf 7969876220142187741192) (lf 6510288921) (lf 6510288921)) (node (lf 3309863) (lf 7674728331454972461094) (lf 3309863) (lf 3309863)))) (node (node (node (lf 188423) (lf 3260783) (lf 8560181070686570725444) (lf 188423)) (node (lf 88521290481808) (lf 1026906483659112476) (lf 88521290481808) (lf 88521290481808)) (node (lf 1026937276964839618) (lf 8486484175180238897236) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369789637) (lf 7010438369321756573716) (lf 15369789637) (lf 15369789637))) (node (node (lf 1695903) (lf 1053941278180196404) (lf 1695903) (lf 1695903)) (node (lf 11879653543) (lf 8634103139577201721384) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 720657312494387220) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 7969786155846221561878) (lf 7584194605) (lf 7584194605))) (node (node (lf 7822230218758660702340) (lf 6715317487938654404632) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040583343) (lf 8412535051706494795828) (lf 16040583343) (lf 16040583343)) (node (lf 102762974708232082422267924) (lf 5903651732698609958920) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 892989) (lf 8781415878990712094752) (lf 892989) (lf 892989))) (node (node (lf 85232590831888008332066826) (lf 1035911484024815640) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276715) (lf 12214599734) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410684874907) (lf 8560262102494514708488) (lf 120410684874907) (lf 120410684874907)) (node (lf 3506485) (lf 7010555475006696325162) (lf 3506485) (lf 3506485)))) (node (node (node (lf 756683911430455428) (lf 3375485) (lf 8560199086184591867974) (lf 756683911430455428)) (node (lf 12148121763) (lf 6715389554328785485864) (lf 12148121763) (lf 12148121763)) (node (lf 1035945575865442438) (lf 981902372954128470) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 135805324288167) (lf 7010483405318030360596) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11879456909) (lf 102263910432826) (lf 11879456909) (lf 11879456909)) (node (lf 90068884478223274941366282) (lf 98967589650476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 936845487771353136) (lf 5436465223) (lf 5436465223)) (node (lf 131407076245678) (lf 7674755344256643710998) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 100615985504407) (lf 92369177608216) (lf 100615985504407) (lf 100615985504407)) (node (lf 97318457376912) (lf 954862084565925940) (lf 97318457376912) (lf 97318457376912)) (node (lf 103367511432038939215151174) (lf 8560009900915381501960) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244301) (lf 8781505950983259668512) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236557) (lf 7895963154052764991516) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094074925) (lf 954865383100809274) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 7969660049559096819724) (lf 1826911) (lf 1826911)) (node (lf 3260743) (lf 7305766433879904206896) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155653) (lf 3490121) (lf 8560145030894435418160) (lf 155653)) (node (lf 85837127663780156267462668) (lf 6641602571436743295004) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11732412989545260630046) (lf 119859250413626) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 105784551419033653416149022) (lf 7305586270103599759372) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 221195) (lf 3506557) (lf 8781587036667273412678) (lf 221195)) (node (lf 15369347241) (lf 774711501327269928) (lf 15369347241) (lf 15369347241)) (node (lf 4765294601) (lf 1035945568885276758) (lf 4765294601) (lf 4765294601)) (node (lf 135805726941383) (lf 7969714097152671875092) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11879587985) (lf 1026932874555457612) (lf 11879587985) (lf 11879587985)) (node (lf 102815948431523) (lf 7822257251347178405932) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 936853183950094398) (lf 7449731147) (lf 7449731147)) (node (lf 62129454063665) (lf 8191327228716233981974) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118209782210711) (lf 774702705234247704) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959873587) (lf 8486466143189543338036) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881991) (lf 7305658325498614562824) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260687) (lf 8781532972581023940640) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204359) (lf 3408215) (lf 8560289146082511536176) (lf 1204359)) (node (lf 6375596059) (lf 8412535038512355262492) (lf 6375596059) (lf 6375596059)) (node (lf 1441185969645944864) (lf 963882476886474828) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 12986944728738600517712) (lf 7305631306099873546252) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112711552868493) (lf 981870490002604060) (lf 8781623070961850581072) (lf 112711552868493)) (node (lf 88859811084653856798556166) (lf 100066832859176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159817) (lf 125358956118106) (lf 7047159817) (lf 7047159817)) (node (lf 7047258153) (lf 7969885233938512265236) (lf 7047258153) (lf 7047258153))) (node (node (lf 14161240211) (lf 119856096346202) (lf 14161240211) (lf 14161240211)) (node (lf 11068532865973856059404) (lf 8412670155297269645356) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6510223437) (lf 5534653800828964536328) (lf 6510223437) (lf 6510223437)) (node (lf 1859763) (lf 7010528444612839030810) (lf 1859763) (lf 1859763))) (node (node (lf 2214797333) (lf 819738701508034584) (lf 2214797333) (lf 2214797333)) (node (lf 1499191) (lf 126455917625396) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 8560081958509419560968) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3391773) (lf 7305703377987562766374) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3375461) (lf 8191291221909447508030) (lf 9463472261)) (node (lf 53328528777241) (lf 954848889352650780) (lf 53328528777241) (lf 53328528777241)) (node (lf 5704884293) (lf 1035940071998275660) (lf 5704884293) (lf 5704884293)) (node (lf 15772442787) (lf 8781505939988143390732) (lf 15772442787) (lf 15772442787))) (node (node (lf 1187975) (lf 94567329038380) (lf 1187975) (lf 1187975)) (node (lf 1384489) (lf 8486466136592473571368) (lf 1384489) (lf 1384489)) (node (lf 120410416439491) (lf 1053967664647323748) (lf 120410416439491) (lf 120410416439491)) (node (lf 130857656139978) (lf 7010510428015306260502) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 117108525703317) (lf 126453166243942) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468967) (lf 11543511084) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 5903633718300100444168) (lf 14295916739) (lf 14295916739)) (node (lf 2023657) (lf 8560181047596826542106) (lf 2023657) (lf 2023657))) (node (node (lf 119307817394313) (lf 8486457120597125791768) (lf 119307817394313) (lf 119307817394313)) (node (lf 1107989974220062870) (lf 8412679167994082541622) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311374647448) (lf 7969885227341442498568) (lf 119311374647448) (lf 119311374647448)) (node (lf 3260715) (lf 8191246172719034187814) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1368199) (lf 3408241) (lf 7969930296323065118788) (lf 1368199)) (node (lf 1400995) (lf 8486529180390187106332) (lf 1400995) (lf 1400995)) (node (lf 1026937276964839556) (lf 1053958868151566420) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61029942616103) (lf 6272586620770541846548) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 2214731789) (lf 837769595577647158) (lf 2214731789) (lf 2214731789)) (node (lf 128104447402121) (lf 128654135607336) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724082829) (lf 936836691275677728) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856929895) (lf 8191210135125922136086) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 30238650343447) (lf 702645111196188696) (lf 30238650343447) (lf 30238650343447)) (node (lf 7583703085) (lf 8043699249423435006004) (lf 7583703085) (lf 7583703085)) (node (lf 119311307415701) (lf 7674539163777948139528) (lf 119311307415701) (lf 119311307415701)) (node (lf 3252619) (lf 7969786161343779700768) (lf 3252619) (lf 3252619))) (node (node (lf 120407060603027) (lf 1026904285441196056) (lf 120407060603027) (lf 120407060603027)) (node (lf 104466155454618) (lf 126456051843126) (lf 104466155454618) (lf 104466155454618)) (node (lf 999919527894007962) (lf 5534689831825006821388) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277119) (lf 7231979454286396899370) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 155659) (lf 3260747) (lf 7969876242132420296752) (lf 155659)) (node (lf 86322065875085) (lf 94568469331996) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015844192430) (lf 1035930176393625658) (lf 105015844192430) (lf 105015844192430)) (node (lf 122610245099727) (lf 6272586616372495335436) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1269899) (lf 810731505138958360) (lf 8560289158177139441734) (lf 1269899)) (node (lf 12148121733) (lf 774711502401011752) (lf 12148121733) (lf 12148121733)) (node (lf 7047159879) (lf 8634103164865969160278) (lf 7047159879) (lf 7047159879)) (node (lf 9076870068535266394310) (lf 6494019607249497178132) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1204243) (lf 13691314252) (lf 1204243) (lf 1204243)) (node (lf 129205167022243) (lf 837764096207568940) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027448523) (lf 936857582399258694) (lf 14027448523) (lf 14027448523)) (node (lf 13577312604388730732592) (lf 6272613645666841002010) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7896026205551489900678) (lf 94568200896536) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12148170899) (lf 8634058110177997701172) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 8191102041038283653128) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162391) (lf 8781541979780278698016) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3391835) (lf 7969876249829001691198) (lf 1335435)) (node (lf 10805829787) (lf 100066027552796) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 8634058123372137234508) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 7010510422517748121612) (lf 1859683) (lf 1859683))) (node (node (lf 7526974222789667537028) (lf 85771236016156) (lf 8560289168072744091736) (lf 7526974222789667537028)) (node (lf 100616656707747) (lf 8412634124301227360296) (lf 100616656707747) (lf 100616656707747)) (node (lf 58829979623499) (lf 1053967664244621408) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638257833) (lf 8781587009179482718228) (lf 15638257833) (lf 15638257833))) (node (node (lf 46731190542357) (lf 14630871130) (lf 46731190542357) (lf 46731190542357)) (node (lf 11611234445) (lf 963864884700430380) (lf 11611234445) (lf 11611234445)) (node (lf 14027440332) (lf 7453115184498247565320) (lf 14027440332) (lf 14027440332)) (node (lf 958549) (lf 7969786158045244817434) (lf 958549) (lf 958549))) (node (node (lf 48930482233353) (lf 100065759117336) (lf 48930482233353) (lf 48930482233353)) (node (lf 7986405415) (lf 7822338321638029361206) (lf 7986405415) (lf 7986405415)) (node (lf 48934106603545) (lf 7969849198544423469064) (lf 48934106603545) (lf 48934106603545)) (node (lf 3522845) (lf 7231979452087373643814) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3506533) (lf 8560262132181328658494) (lf 10000375941)) (node (lf 87046200935750735069642768) (lf 954848890426392604) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111747289283) (lf 13691125836) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076773038304280644) (lf 7969885229540465754124) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1302667) (lf 837768496066019380) (lf 1302667) (lf 1302667)) (node (lf 2751782921) (lf 8634058103580927934504) (lf 2751782921) (lf 2751782921)) (node (lf 8634058124478226456714) (lf 128658296356966) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1071985919098699946) (lf 8560036930209727168534) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 99516339626117) (lf 128652189499498) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819243183) (lf 8634112148975479734316) (lf 12819243183) (lf 12819243183)) (node (lf 14430134419) (lf 7231799291609604079624) (lf 14430134419) (lf 14430134419)) (node (lf 16510681304) (lf 8560226083593100328986) (lf 16510681304) (lf 16510681304))) (node (node (lf 972861642219094152) (lf 963853889584152600) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 434217) (lf 117659958689846) (lf 434217) (lf 434217)) (node (lf 51133398212635) (lf 7674755336560062316552) (lf 51133398212635) (lf 51133398212635)) (node (lf 3391789) (lf 7969930279830390702118) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2751668233) (lf 3506545) (lf 8191327254005001420868) (lf 2751668233)) (node (lf 12013854883) (lf 8634112140179386712092) (lf 12013854883) (lf 12013854883)) (node (lf 118211393151171) (lf 1026937270790029396) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407277777123) (lf 7453178241490100633620) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 3288473609) (lf 1026920779659116598) (lf 3288473609) (lf 3288473609)) (node (lf 128104984289417) (lf 7822230229749414133804) (lf 128104984289417) (lf 128104984289417)) (node (lf 936861435992506508) (lf 999887086461632544) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13503516619794991923246) (lf 7674728322658879438870) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 84023517438318590189256710) (lf 85772107743256) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 91882494582086001678942224) (lf 918833287546896436) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 117112082825364) (lf 6493974564656153624584) (lf 117112082825364) (lf 117112082825364)) (node (lf 3178761) (lf 7231979448788838760480) (lf 3178761) (lf 3178761))) (node (node (lf 6862900449933387776138) (lf 126454038577176) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 499771) (lf 8412634134196832010298) (lf 499771) (lf 499771)) (node (lf 6241869853) (lf 6272559594774731063308) (lf 6241869853) (lf 6241869853)) (node (lf 3408193) (lf 8560172049193664806954) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548883) (lf 3490125) (lf 8781541988576371720240) (lf 548883)) (node (lf 87971467526284) (lf 7896017197248293535772) (lf 87971467526284) (lf 87971467526284)) (node (lf 860289795624386718) (lf 8043735291414593568844) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122610177982622) (lf 7453178237092054122508) (lf 122610177982622) (lf 122610177982622))) (node (node (lf 42333143965709) (lf 83572212629528) (lf 8191291228506517274698) (lf 42333143965709)) (node (lf 810742502202294404) (lf 810740298346299432) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 7047094341) (lf 128657222615126) (lf 7047094341) (lf 7047094341)) (node (lf 9076870068535266164902) (lf 7674638249566820237332) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 1035944471856726100) (lf 10134659219) (lf 10134659219)) (node (lf 8633913990596238000266) (lf 918828888426643500) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893198023) (lf 972891876976427088) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 7305631313796454940698) (lf 811091) (lf 811091))) (node (node (lf 1677910037) (lf 810731502253277208) (lf 1677910037) (lf 1677910037)) (node (lf 12550824099) (lf 1035926877187604532) (lf 12550824099) (lf 12550824099)) (node (lf 122609976533143) (lf 7305676339897124077576) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293463) (lf 8781587015776552484896) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597603) (lf 3277151) (lf 7453376422963449479230) (lf 1597603)) (node (lf 10671579287) (lf 8043699236229295472668) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 1053954470105055308) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 8781415867995595816972) (lf 15504023779) (lf 15504023779))) (node (node (lf 647185) (lf 1026913083346157608) (lf 647185) (lf 647185)) (node (lf 127005875314855) (lf 7896161319033439420456) (lf 127005875314855) (lf 127005875314855)) (node (lf 99740291233317385855918090) (lf 126451354222688) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076604459) (lf 7010483406417541988374) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 86321931657363) (lf 9329049696) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 981879283209945132) (lf 3288719403) (lf 3288719403)) (node (lf 14027440272) (lf 5534689829625983565832) (lf 14027440272) (lf 14027440272)) (node (lf 7986798647) (lf 8560145018799807512602) (lf 7986798647) (lf 7986798647))) (node (node (lf 84122774184073) (lf 8412634115505134338072) (lf 84122774184073) (lf 84122774184073)) (node (lf 100617327796375) (lf 112162400469046) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288981) (lf 7305793433487435923464) (lf 6510288981) (lf 6510288981)) (node (lf 3211559) (lf 8560145025396877279270) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3391851) (lf 7674737355146901635140) (lf 13221666949)) (node (lf 725166411895472272) (lf 8412679153700431380508) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 117111747289221) (lf 117661971955796) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134604257418583777348) (lf 8781587004781436207116) (lf 13134604257418583777348) (lf 13134604257418583777348))) (node (node (lf 1433735) (lf 98965106982964) (lf 1433735) (lf 1433735)) (node (lf 7046832169) (lf 92366493712424) (lf 7046832169) (lf 7046832169)) (node (lf 44535388921925) (lf 882780302010253320) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742765) (lf 7231916392896497319958) (lf 7315742765) (lf 7315742765))) (node (node (lf 6641530511650192507012) (lf 1138800) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 128654404042796) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 7969669054559328321544) (lf 1744981) (lf 1744981)) (node (lf 1007709) (lf 7969741125347505913888) (lf 1007709) (lf 1007709))) (node (node (lf 50031738724379) (lf 981868289167409176) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 1035927976699232310) (lf 1531963) (lf 1531963)) (node (lf 104576584816600607743361050) (lf 8191291192222633558024) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178801) (lf 8781623047872106397734) (lf 3178801) (lf 3178801)))) (node (node (node (lf 92919001391241) (lf 3449251) (lf 8781695121958818873412) (lf 92919001391241)) (node (lf 11611218083) (lf 128653330300956) (lf 11611218083) (lf 11611218083)) (node (lf 963883583311200390) (lf 126458065109076) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407277777095) (lf 6125039689778361270292) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5436219409) (lf 12214951990) (lf 5436219409) (lf 5436219409)) (node (lf 58827831894059) (lf 8412526040109193527340) (lf 58827831894059) (lf 58827831894059)) (node (lf 114362968211596) (lf 936839990213214246) (lf 114362968211596) (lf 114362968211596)) (node (lf 131407344877742) (lf 8191246163922941165590) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 87421443301523) (lf 8412471985918548705304) (lf 87421443301523) (lf 87421443301523)) (node (lf 97318457409704) (lf 954862083492184116) (lf 97318457409704) (lf 97318457409704)) (node (lf 52232775720983) (lf 7674566185375712411656) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293449) (lf 7969849211738563002400) (lf 3293449) (lf 3293449))) (node (node (lf 8043618172539877081226) (lf 6346436651858344083484) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 499765) (lf 954865382027067450) (lf 499765) (lf 499765)) (node (lf 6241820749) (lf 7305577262904345001996) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 8781587021274110623786) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 8781587024572645507120) (lf 1204357)) (node (lf 4228128799) (lf 810733702350274588) (lf 4228128799) (lf 4228128799)) (node (lf 4228259873) (lf 8634031101774372962380) (lf 4228259873) (lf 4228259873)) (node (lf 53332690018385) (lf 6272613637970259607564) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 81000833945388945089052676) (lf 10201653272) (lf 8781623067663315697738) (lf 81000833945388945089052676)) (node (lf 1026919682631024772) (lf 98967321215016) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 7046995977) (lf 1053962166686449754) (lf 7046995977) (lf 7046995977)) (node (lf 7047274597) (lf 7305793440084505690132) (lf 7047274597) (lf 7047274597))) (node (node (lf 10403111059) (lf 1026938372113596502) (lf 10403111059) (lf 10403111059)) (node (lf 26941055131661) (lf 918828889500385324) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 1071971068778758224) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 7305658335394219212826) (lf 2023651) (lf 2023651))) (node (node (lf 1677910025) (lf 98966247473176) (lf 1677910025) (lf 1677910025)) (node (lf 3557187605) (lf 8634103146174271488052) (lf 3557187605) (lf 3557187605)) (node (lf 8191327264458147414166) (lf 7231916385199915925512) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244315) (lf 8560289137286418513952) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 8560181067388035842110) (lf 1409359877)) (node (lf 14966579351) (lf 918820093407363100) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 8634103159368411021388) (lf 14161633475) (lf 14161633475)) (node (lf 15772475619) (lf 7969786150348663422988) (lf 15772475619) (lf 15772475619))) (node (node (lf 647199) (lf 11274616843) (lf 647199) (lf 647199)) (node (lf 8486285992611741450374) (lf 954855487496159272) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129206509478091) (lf 917600) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411962059) (lf 7969714098252183502870) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117108525670547) (lf 125353654616164) (lf 117108525670547) (lf 117108525670547)) (node (lf 3154468903) (lf 1026915279752134700) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 7010429355525432049672) (lf 6107603027) (lf 6107603027)) (node (lf 2023607) (lf 8560172040397571784730) (lf 2023607) (lf 2023607))) (node (node (lf 119307280507017) (lf 7896161310237346398232) (lf 119307280507017) (lf 119307280507017)) (node (lf 855784546461073558) (lf 8486457137089800208438) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564384981) (lf 8191237149027105013768) (lf 14564384981) (lf 14564384981)) (node (lf 3326247) (lf 8560172046994641551398) (lf 3326247) (lf 3326247)))) (node (node (node (lf 319495) (lf 3285391) (lf 8781541999571487998020) (lf 319495)) (node (lf 88521156264080) (lf 1035913683048071196) (lf 88521156264080) (lf 88521156264080)) (node (lf 954875284410613892) (lf 8634058127770183745620) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15638241477) (lf 7305586274501646270484) (lf 15638241477) (lf 15638241477))) (node (node (lf 1695919) (lf 98965375549492) (lf 1695919) (lf 1695919)) (node (lf 11342766217) (lf 1026913081534218280) (lf 11342766217) (lf 11342766217)) (node (lf 100344827939109294114947140) (lf 936830094608564244) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693645) (lf 8781442895090918227990) (lf 7315693645) (lf 7315693645))) (node (node (lf 7822230220957683957892) (lf 7526974227183351070744) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450033) (lf 100067638165556) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400518164) (lf 6125012661583527231496) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 761917) (lf 7010555469509138186272) (lf 761917) (lf 761917))) (node (node (lf 85232590957989897410068490) (lf 1053925882802733080) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276699) (lf 8486529194683838267446) (lf 105015911276699) (lf 105015911276699)) (node (lf 122060489244874) (lf 8781623031379431981064) (lf 122060489244874) (lf 122060489244874)) (node (lf 3522869) (lf 7231916403891613597738) (lf 3522869) (lf 3522869)))) (node (node (node (lf 756688309476966532) (lf 3391869) (lf 8781560015069509140550) (lf 756688309476966532)) (node (lf 15369347235) (lf 7527046293573482151976) (lf 15369347235) (lf 15369347235)) (node (lf 8486466157489704943750) (lf 8412697199984778100822) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608413863) (lf 7231844334202947633172) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14026940557) (lf 12483387450) (lf 14026940557) (lf 14026940557)) (node (lf 90068884532267570048622602) (lf 7822239236948668891180) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6376005711) (lf 972874284790382640) (lf 6376005711) (lf 6376005711)) (node (lf 1076488969238724782) (lf 7969930271034297679894) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 118208171548823) (lf 6641602569237720039448) (lf 118208171548823) (lf 118208171548823)) (node (lf 97318323159184) (lf 116560312827956) (lf 97318323159184) (lf 97318323159184)) (node (lf 103367511432038939215151126) (lf 6272640657369000624136) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260685) (lf 7305793446681575456800) (lf 3260685) (lf 3260685))) (node (node (lf 51129505521691) (lf 8043537106642709839900) (lf 51129505521691) (lf 51129505521691)) (node (lf 4094074909) (lf 116560715481146) (lf 4094074909) (lf 4094074909)) (node (lf 53332690034775) (lf 8191020978444014092300) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293511) (lf 7453340386469849055280) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 8781505959779352690736) (lf 286725)) (node (lf 85837127663781805736230924) (lf 6862963500321660567580) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 105015911309487) (lf 102262098362426) (lf 105015911309487) (lf 105015911309487)) (node (lf 12913153249393756454942) (lf 7453160222693544607756) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 352267) (lf 3539325) (lf 8191327255104513048646) (lf 352267)) (node (lf 12148088965) (lf 8412490009113151242280) (lf 12148088965) (lf 12148088965)) (node (lf 5973352519) (lf 1053959967663194198) (lf 5973352519) (lf 5973352519)) (node (lf 135805726941351) (lf 8191075026037589147668) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14027071633) (lf 1035940073810214988) (lf 14027071633) (lf 14027071633)) (node (lf 129205167038635) (lf 8412553061706957799468) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989319) (lf 891820486613844036) (lf 6375989319) (lf 6375989319)) (node (lf 13577312605488510992464) (lf 8560262110191096102934) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6715326495144419672198) (lf 8412490000317058220056) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282405043) (lf 963869283820683316) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881943) (lf 7453232278088559411208) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293455) (lf 7674737335355692335136) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335431) (lf 3424599) (lf 7305793463174249873470) (lf 1335431)) (node (lf 4228112407) (lf 8486322014807327686684) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 117661435084876) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517664) (lf 7453205258689818394636) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 112710479093893) (lf 85771235885084) (lf 8560289163674697580624) (lf 112710479093893)) (node (lf 88859811120685952419553286) (lf 102265856147496) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12101532535098593296452) (lf 126458467762266) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 7584161833) (lf 8781541973183208931348) (lf 7584161833) (lf 7584161833))) (node (node (lf 7748434236364146507923) (lf 1053962168901124186) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11068532865974057410572) (lf 8486457131592242069548) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7583965261) (lf 5682227753418909384712) (lf 7583965261) (lf 7583965261)) (node (lf 1728691) (lf 7305676349792728727578) (lf 1728691) (lf 1728691))) (node (node (lf 1677893641) (lf 8412535036313332006936) (lf 1677893641) (lf 1677893641)) (node (lf 4228309031) (lf 1053941276368257076) (lf 4228309031) (lf 4228309031)) (node (lf 1777753) (lf 7231979435594699227144) (lf 1777753) (lf 1777753)) (node (lf 3440925) (lf 7969786164642314584102) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3391845) (lf 8560226103384309628990) (lf 10000343173)) (node (lf 53328528777233) (lf 8412670146501176623132) (lf 53328528777233) (lf 53328528777233)) (node (lf 6778626117) (lf 126457528238156) (lf 6778626117) (lf 6778626117)) (node (lf 8634112179769926238370) (lf 7305793435686459179020) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1302673) (lf 11543830572) (lf 1302673) (lf 1302673)) (node (lf 3288670247) (lf 117659019165736) (lf 3288670247) (lf 3288670247)) (node (lf 129207314768067) (lf 128658162139236) (lf 129207314768067) (lf 129207314768067)) (node (lf 130857656139946) (lf 7305658333195195957270) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 99516071190661) (lf 15436144742) (lf 99516071190661) (lf 99516071190661)) (node (lf 7449600047) (lf 8634103141776224976940) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 6124994647185017716744) (lf 14295916691) (lf 14295916691)) (node (lf 2023641) (lf 8781541976481743814682) (lf 2023641) (lf 2023641))) (node (node (lf 720660063086346376) (lf 8634031073187070640152) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 450613) (lf 8486466144289054965814) (lf 450613) (lf 450613)) (node (lf 1794139) (lf 8191246156226359771144) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 8560181054193896308774) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1630343) (lf 3441009) (lf 8191291225207982391364) (lf 1630343)) (node (lf 1466531) (lf 8634103132980131954716) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 116555749523540) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 7010456383720266088468) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288473613) (lf 954863185621057590) (lf 3288473613) (lf 3288473613)) (node (lf 11879653513) (lf 11275206696) (lf 11879653513) (lf 11879653513)) (node (lf 112713566560397) (lf 972865488294707232) (lf 112713566560397) (lf 112713566560397)) (node (lf 110620845065368920025317422) (lf 8560145016600784257046) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 47830836387863) (lf 8412417942723020161048) (lf 47830836387863) (lf 47830836387863)) (node (lf 62125695672337) (lf 918833286473154612) (lf 62125695672337) (lf 62125695672337)) (node (lf 118761551708356) (lf 7969687068957837836296) (lf 118761551708356) (lf 118761551708356)) (node (lf 3318163) (lf 8191147090228696973344) (lf 3318163) (lf 3318163))) (node (node (lf 120409073885339) (lf 125354526933016) (lf 120409073885339) (lf 120409073885339)) (node (lf 104466155389082) (lf 128655075131446) (lf 104466155389082) (lf 104466155389082)) (node (lf 6510321755) (lf 5682263784414951669772) (lf 6510321755) (lf 6510321755)) (node (lf 3309887) (lf 7305766430581369323562) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 286731) (lf 3293515) (lf 7674737344151785357360) (lf 286731)) (node (lf 87971467575444) (lf 6862999529118679597084) (lf 87971467575444) (lf 87971467575444)) (node (lf 105015844192414) (lf 126456320278586) (lf 105015844192414) (lf 105015844192414)) (node (lf 122610245099679) (lf 7010456379322219577356) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1400971) (lf 918817896196046872) (lf 8781650087062056714310) (lf 1400971)) (node (lf 15369412781) (lf 94569274638376) (lf 15369412781) (lf 15369412781)) (node (lf 5973270537) (lf 125358687682646) (lf 5973270537) (lf 5973270537)) (node (lf 9076870068535266394278) (lf 8781415872393642328084) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1543675923) (lf 13691347020) (lf 1543675923) (lf 1543675923)) (node (lf 6862972516324592599178) (lf 102266124582956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448519) (lf 972886379015635014) (lf 14027448519) (lf 14027448519)) (node (lf 1007715) (lf 6493974574551758274586) (lf 1007715) (lf 1007715))) (node (node (lf 7896026205551422750854) (lf 7822230218754297856024) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550856883) (lf 981883682330198068) (lf 12550856883) (lf 12550856883)) (node (lf 122609976631495) (lf 8560036922513145774088) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211543) (lf 7969930276531855818784) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3473755) (lf 8191237178713918963774) (lf 1597579)) (node (lf 10805829783) (lf 8043618171436002656284) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 119860458373196) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 7305658327697637818380) (lf 6913040483) (lf 6913040483))) (node (node (lf 7527046280383705464964) (lf 10470121500) (lf 8781695132953935151192) (lf 7527046280383705464964)) (node (lf 127004935774371) (lf 8633995053186144632872) (lf 127004935774371) (lf 127004935774371)) (node (lf 58829979639883) (lf 125351842578528) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638241449) (lf 7010456384819777716246) (lf 15638241449) (lf 15638241449))) (node (node (lf 46732801155093) (lf 125353654517856) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686285) (lf 8634040091381441675308) (lf 11879686285) (lf 11879686285)) (node (lf 114912791199888) (lf 7674476113383164837896) (lf 114912791199888) (lf 114912791199888)) (node (lf 958517) (lf 7453340374375221149722) (lf 958517) (lf 958517))) (node (node (lf 5972959257) (lf 102264782405656) (lf 5972959257) (lf 5972959257)) (node (lf 34638307581975) (lf 918834385984782390) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288983) (lf 8191210127429340741640) (lf 6510288983) (lf 6510288983)) (node (lf 3178785) (lf 7305766428382346068006) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1155205) (lf 3539301) (lf 8781623061066245931070) (lf 1155205)) (node (lf 88521357631641) (lf 116558702215196) (lf 88521357631641) (lf 88521357631641)) (node (lf 125907840311491) (lf 8043744303011894837332) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134604257418583777378) (lf 8781541968785162420236) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 1433739) (lf 918833289358835764) (lf 1433739) (lf 1433739)) (node (lf 7046766631) (lf 119858042454056) (lf 7046766631) (lf 7046766631)) (node (lf 8634058123378647646346) (lf 15435956326) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584194667) (lf 6494019608349008805910) (lf 7584194667) (lf 7584194667))) (node (node (lf 117108525670533) (lf 15704580202) (lf 117108525670533) (lf 117108525670533)) (node (lf 16040468655) (lf 1035922479812231212) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 7305586267904576503816) (lf 14698569923) (lf 14698569923)) (node (lf 1007723) (lf 8560262112390119358490) (lf 1007723) (lf 1007723))) (node (node (lf 972865490711134344) (lf 117657945423896) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 434201) (lf 981884780768084022) (lf 434201) (lf 434201)) (node (lf 52232909840411) (lf 8191264170624869285896) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440941) (lf 8560226090190170095654) (lf 3440941) (lf 3440941)))) (node (node (node (lf 79790579942186610048679940) (lf 3359091) (lf 8560262135479863541828) (lf 79790579942186610048679940)) (node (lf 15235080355) (lf 1035913683719208988) (lf 15235080355) (lf 15235080355)) (node (lf 127007486173379) (lf 125358553464916) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108608643271) (lf 7674539170375017906196) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 5435957257) (lf 1035927978913873974) (lf 5435957257) (lf 5435957257)) (node (lf 1044931881915957384) (lf 7896017206044386557996) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 936861435992506508) (lf 1044923082332766240) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407411994831) (lf 8560172038198548529174) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 84023517546404981246148614) (lf 6715371531134182948888) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 97318524526761) (lf 112162266251316) (lf 97318524526761) (lf 97318524526761)) (node (lf 118761551593620) (lf 7010483398720960593928) (lf 118761551593620) (lf 118761551593620)) (node (lf 3211529) (lf 7305766425083811184672) (lf 3211529) (lf 3211529))) (node (node (lf 8043492070650799079562) (lf 1053925883205468184) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094124085) (lf 918836586081779770) (lf 4094124085) (lf 4094124085)) (node (lf 6510321749) (lf 6493920523659648335884) (lf 6510321749) (lf 6510321749)) (node (lf 3440961) (lf 8781541985277836836906) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548899) (lf 3375445) (lf 7969903263730184568880) (lf 548899)) (node (lf 1302559) (lf 8043591149838238384156) (lf 1302559) (lf 1302559)) (node (lf 516157) (lf 954875277631717452) (lf 516157) (lf 516157)) (node (lf 122610177917086) (lf 7674539165976971395084) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 42333143932933) (lf 1026904287253135384) (lf 8560226109981379395658) (lf 42333143932933)) (node (lf 1026919682631073954) (lf 8412526037910170271784) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 5436383241) (lf 14362214486) (lf 5436383241) (lf 5436383241)) (node (lf 9076870067985174806694) (lf 7969786154746709934100) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403094675) (lf 116557561593940) (lf 10403094675) (lf 10403094675)) (node (lf 8633913991695749628042) (lf 8412634126500250615852) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966972619) (lf 999913474338046032) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 7453205266386399789082) (lf 811059) (lf 811059))) (node (node (lf 18143619768329) (lf 8412526029114077249560) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550824083) (lf 98963563479092) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068439) (lf 7453250292487068925960) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326231) (lf 8191327234213792120864) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7674737351848366751806) (lf 7158066364012550996100)) (node (lf 12819095707) (lf 918820092333621276) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 112157703012428) (lf 13624729795) (lf 13624729795)) (node (lf 15772459235) (lf 7010555458514021908492) (lf 15772459235) (lf 15772459235))) (node (node (lf 253963) (lf 1035920282600914984) (lf 253963) (lf 253963)) (node (lf 127005875298467) (lf 8043735271623384268840) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 15435874400) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176133265261609034) (lf 7231844335302459260950) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 99516071190675) (lf 1106016) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 8412697176895033917484) (lf 3288719399) (lf 3288719399)) (node (lf 14027423888) (lf 5682263782215928414216) (lf 14027423888) (lf 14027423888)) (node (lf 7986667575) (lf 8781505947684724785178) (lf 7986667575) (lf 7986667575))) (node (node (lf 119307280507029) (lf 8486421091800106762264) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015642742935) (lf 7896161326730020814902) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332377) (lf 7453367386077380771848) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227943) (lf 8781505954281794551846) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1613957) (lf 3441003) (lf 7969885260326791331908) (lf 1613957)) (node (lf 88521290514584) (lf 981870487116922908) (lf 88521290514584) (lf 88521290514584)) (node (lf 125907840311429) (lf 981901273442500692) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474425541) (lf 8560262104693537964044) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1695879) (lf 98965375418420) (lf 1695879) (lf 1695879)) (node (lf 57727649128457) (lf 11275075624) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388921869) (lf 855760903269236748) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194661) (lf 7305703369191469744150) (lf 7584194661) (lf 7584194661))) (node (node (lf 7822122132367603810436) (lf 6198808653873847435288) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226791) (lf 11543642156) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400632900) (lf 8191029983444245594120) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007677) (lf 8560036935707285307424) (lf 1007677) (lf 1007677))) (node (node (lf 50031738740763) (lf 119856968712216) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576050203) (lf 1053942375477149750) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 8560226073697495678984) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424565) (lf 8560289140584953397286) (lf 3424565) (lf 3424565)))) (node (node (node (lf 6198790635083801870468) (lf 3187075) (lf 7674755370644922777670) (lf 6198790635083801870468)) (node (lf 12148088995) (lf 10469900316) (lf 12148088995) (lf 12148088995)) (node (lf 1035941177349128326) (lf 128657088397396) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777063) (lf 6272613642368306118676) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9731940489) (lf 954865384912748602) (lf 9731940489) (lf 9731940489)) (node (lf 58827831861283) (lf 8633886968994110799916) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695823) (lf 855777395541000234) (lf 1695823) (lf 1695823)) (node (lf 1076488969238724782) (lf 8560181045397803286550) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 100615582834835) (lf 8486258962213521129496) (lf 100615582834835) (lf 100615582834835)) (node (lf 797232803100295312) (lf 8412670159695316156468) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48934106488855) (lf 7969714090555602108424) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178765) (lf 8191210140623480274976) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 6715371533333206204444) (lf 1286173) (lf 1286173)) (node (lf 499757) (lf 8412670162993851039802) (lf 499757) (lf 499757)) (node (lf 6241820701) (lf 7453151215494289850380) (lf 6241820701) (lf 6241820701)) (node (lf 3211591) (lf 8781623050071129653290) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 8191327243009885143088) (lf 1335429)) (node (lf 6375612447) (lf 98966515908636) (lf 6375612447) (lf 6375612447)) (node (lf 499761) (lf 954875278705459276) (lf 499761) (lf 499761)) (node (lf 53332690018337) (lf 6493974566855176880140) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 81000834017446539126980612) (lf 10201686040) (lf 8781650089261079969866) (lf 81000834017446539126980612)) (node (lf 1026919682631073924) (lf 7822239234749645635624) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 7047159889) (lf 119854284406874) (lf 7047159889) (lf 7047159889)) (node (lf 7584161895) (lf 7453367392674450538516) (lf 7584161895) (lf 7584161895))) (node (node (lf 12013723795) (lf 117657073221718) (lf 12013723795) (lf 12013723795)) (node (lf 33538393350157) (lf 112161729380396) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040845519) (lf 999917872384557144) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 7969741122048971030554) (lf 2023635) (lf 2023635))) (node (node (lf 48929945346057) (lf 7527091320773662916632) (lf 48929945346057) (lf 48929945346057)) (node (lf 11363716799950764785684) (lf 1026919678603984948) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9076798002144061571222) (lf 7305703361494888349704) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277083) (lf 8781695102167609573408) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 8781541996272953114686) (lf 4630585349)) (node (lf 14966841503) (lf 112160655638556) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 1026932872743518284) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 8781442889593360089100) (lf 15504007363) (lf 15504007363))) (node (node (lf 647215) (lf 11275427880) (lf 647215) (lf 647215)) (node (lf 8486322021408760414342) (lf 116559507521576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 120410282221763) (lf 8634112179761805312100) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411962027) (lf 8191075027137100775446) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 117110136283283) (lf 15301927012) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243499) (lf 1035922479141093420) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 7674512142180183867400) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 7453376403172240179226) (lf 16577781975) (lf 16577781975))) (node (node (lf 88520954912905) (lf 8043735262827291246616) (lf 88520954912905) (lf 88520954912905)) (node (lf 1107989974220161190) (lf 954863184077553718) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 119311441764505) (lf 8560172030501967134728) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162411) (lf 7453376409769309945894) (lf 3162411) (lf 3162411)))) (node (node (node (lf 581639) (lf 3309935) (lf 7674755369545411149892) (lf 581639)) (node (lf 1335331) (lf 1053928081825988636) (lf 1335331) (lf 1335331)) (node (lf 1026932878448541828) (lf 119860995244116) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 127558718603460) (lf 7674521155976508391444) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 7600842271574581133446) (lf 12080701492) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 15637749927) (lf 125355600674856) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114947084) (lf 855771897982861344) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693613) (lf 7305766419586253045782) (lf 7315693613) (lf 7315693613))) (node (node (lf 7822230220957885309060) (lf 7822122132363240767512) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288703017) (lf 7822257255745224917044) (lf 3288703017) (lf 3288703017)) (node (lf 119311307530437) (lf 6272586614173472079880) (lf 119311307530437) (lf 119311307530437)) (node (lf 14020074998952721350716) (lf 7231916398394055458848) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 102815008792731) (lf 83570400690200) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911211163) (lf 1026920778115612726) (lf 105015911211163) (lf 105015911211163)) (node (lf 122060489244826) (lf 8560289124092278980616) (lf 122060489244826) (lf 122060489244826)) (node (lf 3359035) (lf 7305703380186586021930) (lf 3359035) (lf 3359035)))) (node (node (node (lf 756688309946753158) (lf 3416479) (lf 7969930297422576746566) (lf 756688309946753158)) (node (lf 15369412771) (lf 7822194198753371848744) (lf 15369412771) (lf 15369412771)) (node (lf 5436399685) (lf 981902374027870294) (lf 5436399685) (lf 5436399685)) (node (lf 131407143526599) (lf 7305631310497920057364) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10805715081) (lf 954875280517398604) (lf 10805715081) (lf 10805715081)) (node (lf 90068884532267569981440010) (lf 819749696624312364) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 999895882152001584) (lf 7449747535) (lf 7449747535)) (node (lf 62129856913489) (lf 8191291199919214952470) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782161559) (lf 6715389545532692463640) (lf 118209782161559) (lf 118209782161559)) (node (lf 1466419) (lf 8043744285419708792884) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 6494001586253917896712) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162383) (lf 7674728328156437577760) (lf 3162383) (lf 3162383))) (node (node (lf 15944730714125) (lf 756690505747988508) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094009373) (lf 963872581281824826) (lf 4094009373) (lf 4094009373)) (node (lf 53332690001999) (lf 8559955859918876213260) (lf 53332690001999) (lf 53332690001999)) (node (lf 3342663) (lf 7674701315354766327856) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 548869) (lf 3195211) (lf 7305793455477668479024) (lf 548869)) (node (lf 88521223397525) (lf 7822194192156302082076) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911309471) (lf 12483035194) (lf 105015911309471) (lf 105015911309471)) (node (lf 12913153249393488019486) (lf 7674521151578461880332) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 614411) (lf 3383707) (lf 8560262136579375169606) (lf 614411)) (node (lf 15369412777) (lf 8486276985408123666472) (lf 15369412777) (lf 15369412777)) (node (lf 7047094343) (lf 117655261151318) (lf 7047094343) (lf 7047094343)) (node (lf 131407143297191) (lf 8560009907512451268628) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14027202705) (lf 1053954472319729740) (lf 14027202705) (lf 14027202705)) (node (lf 102816082649251) (lf 8486340038001930223660) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449731143) (lf 936856482887630916) (lf 7449731143) (lf 7449731143)) (node (lf 13577312605488510992432) (lf 8781623039076013375510) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7895918115861830975622) (lf 8633850929201975492632) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550840499) (lf 117659824472116) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415303) (lf 7674593206973476683784) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326223) (lf 7969885240535582031904) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597575) (lf 3490135) (lf 7453367415764194721854) (lf 1597575)) (node (lf 6375596055) (lf 8633895967397272535068) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 981896875395989580) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738600452128) (lf 7674566187574735667212) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 112711552966797) (lf 1026906486276390940) (lf 8781650092559614853200) (lf 112711552966797)) (node (lf 88859811120685952352403462) (lf 7822338313941447966760) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101532535098593280008) (lf 128657491050586) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 15638257893) (lf 7674755343157132083220) (lf 15638257893) (lf 15638257893))) (node (node (lf 1220629) (lf 119856096477274) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 116559775957036) (lf 11879686315) (lf 11879686315)) (node (lf 62128917192781) (lf 5903588682303826657288) (lf 62128917192781) (lf 62128917192781)) (node (lf 135255098540210) (lf 7010555466210603302938) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5972893717) (lf 8486322012608304431128) (lf 5972893717) (lf 5972893717)) (node (lf 4228309015) (lf 128654940913716) (lf 4228309015) (lf 4228309015)) (node (lf 53332287348821) (lf 7305766411889671651336) (lf 53332287348821) (lf 53332287348821)) (node (lf 3473693) (lf 8560081975002093977638) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122437) (lf 3424613) (lf 8781587032269226901566) (lf 1122437)) (node (lf 6509830173) (lf 8486457122796149047324) (lf 6509830173) (lf 6509830173)) (node (lf 6778691653) (lf 1053954470507790412) (lf 6778691653) (lf 6778691653)) (node (lf 1876069) (lf 7969876222341210996748) (lf 1876069) (lf 1876069))) (node (node (lf 1433745) (lf 11543863340) (lf 1433745) (lf 1433745)) (node (lf 26940786663433) (lf 981877084186689576) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043708269824413548682) (lf 15301738596) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857655943338) (lf 7969741119849947774998) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 117108257235077) (lf 15435874315) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702699) (lf 1026915280557473836) (lf 11879702699) (lf 11879702699)) (node (lf 14698602707) (lf 6272568599774962565128) (lf 14698602707) (lf 14698602707)) (node (lf 16577798361) (lf 8781559990880253329434) (lf 16577798361) (lf 16577798361))) (node (node (lf 7969714099905612644488) (lf 954846691403137048) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 450601) (lf 8634040096878999814198) (lf 450601) (lf 450601)) (node (lf 52233044189259) (lf 8560181037701221892104) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326251) (lf 8781541983078813581350) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 3457393) (lf 8560226106682844512324) (lf 1122313)) (node (lf 1859747) (lf 1026906484464451612) (lf 1859747) (lf 1859747)) (node (lf 6912925767) (lf 14227865684) (lf 6912925767) (lf 6912925767)) (node (lf 61029808136231) (lf 7231817312605183361044) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5435957261) (lf 963870384875814966) (lf 5435957261) (lf 5435957261)) (node (lf 15637815465) (lf 6862999537914772619308) (lf 15637815465) (lf 15637815465)) (node (lf 114912724033677) (lf 972865488697360416) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503521126143666798638) (lf 7305793441184017317910) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 47832447000599) (lf 8486204919017992585240) (lf 47832447000599) (lf 47832447000599)) (node (lf 7583703081) (lf 8486421107193269551156) (lf 7583703081) (lf 7583703081)) (node (lf 118761551708308) (lf 8559982879317617229832) (lf 118761551708308) (lf 118761551708308)) (node (lf 3482023) (lf 8560081971703559094304) (lf 3482023) (lf 3482023))) (node (node (lf 120409073901723) (lf 8634112137980363456536) (lf 120409073901723) (lf 120409073901723)) (node (lf 102816283967642) (lf 12214730806) (lf 102816283967642) (lf 102816283967642)) (node (lf 6241869909) (lf 5903624713299868942348) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 8560145027595900534826) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548875) (lf 3342667) (lf 7969885249331675054128) (lf 548875)) (node (lf 87971467575436) (lf 7527082315773431414812) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015844126878) (lf 128655343566906) (lf 105015844126878) (lf 105015844126878)) (node (lf 122610177982670) (lf 7231817308207136849932) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 1663115) (lf 954846693215076376) (lf 8781695123058330501190) (lf 1663115)) (node (lf 15369347205) (lf 6862999535715749363752) (lf 15369347205) (lf 15369347205)) (node (lf 7047012361) (lf 1035945569556414550) (lf 7047012361) (lf 7047012361)) (node (lf 8781695141208057757862) (lf 7010555462912068419604) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812111379) (lf 116557561462868) (lf 1812111379) (lf 1812111379)) (node (lf 8633859947400709554314) (lf 7896125292435443646508) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966989007) (lf 972886379418288198) (lf 14966989007) (lf 14966989007)) (node (lf 1007699) (lf 7010483408616565243930) (lf 1007699) (lf 1007699))) (node (node (lf 1253401) (lf 7896017195049270280216) (lf 1253401) (lf 1253401)) (node (lf 12282388643) (lf 119858847760436) (lf 12282388643) (lf 12282388643)) (node (lf 118211661586583) (lf 8781397851398063046664) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227927) (lf 8191291205416773091360) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 3490139) (lf 8560172060188781084734) (lf 1335443)) (node (lf 12819112095) (lf 102265050841116) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 1026932871938179148) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 8781397853597086302220) (lf 7181475939) (lf 7181475939))) (node (node (lf 7527046286980775231620) (lf 819747500218302504) (lf 8781695136252470034526) (lf 7527046286980775231620)) (node (lf 100617059377319) (lf 918826690477129768) (lf 100617059377319) (lf 100617059377319)) (node (lf 99739700883462732043010058) (lf 15301640288) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108541542568) (lf 8191048005539336503318) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 46732801187861) (lf 126453166162016) (lf 46732801187861) (lf 46732801187861)) (node (lf 96768634470540) (lf 963864885774172204) (lf 96768634470540) (lf 96768634470540)) (node (lf 114912791199888) (lf 7969624018563054534664) (lf 114912791199888) (lf 114912791199888)) (node (lf 2023543) (lf 7969849208440028119066) (lf 2023543) (lf 2023543))) (node (node (lf 5972893705) (lf 7822338305145354944536) (lf 5972893705) (lf 5972893705)) (node (lf 105015642841255) (lf 8412634131997808754742) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348761) (lf 8560145008904202862600) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211553) (lf 7969849215037097885734) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221601413) (lf 3359079) (lf 8560289153779092930622) (lf 13221601413)) (node (lf 88521223381137) (lf 8043744272225569259548) (lf 88521223381137) (lf 88521223381137)) (node (lf 125908377182403) (lf 8412679184486756958292) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134604255219359170628) (lf 8191291194421656813580) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 1695883) (lf 954862086377865268) (lf 1695883) (lf 1695883)) (node (lf 57727112241161) (lf 1026913080728879144) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478159274122) (lf 15704391786) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742821) (lf 8781415873493153955862) (lf 7315742821) (lf 7315742821))) (node (node (lf 117110136348821) (lf 15704612970) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 126455380754476) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 7453160220494521352200) (lf 14698569875) (lf 14698569875)) (node (lf 1007707) (lf 8781650062872800903194) (lf 1007707) (lf 1007707))) (node (node (lf 972865490711117960) (lf 981868288093667352) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3557105689) (lf 119858981978166) (lf 3557105689) (lf 3557105689)) (node (lf 104576584825608357357961290) (lf 8560199052099731406856) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3457325) (lf 8781587019075087368230) (lf 3457325) (lf 3457325)))) (node (node (node (lf 84122371432581) (lf 3506547) (lf 8781623064364780814404) (lf 84122371432581)) (node (lf 12013887651) (lf 126454307012636) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 8634112170965712289876) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608643239) (lf 7969687075554907602964) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 3288604689) (lf 12214919222) (lf 3288604689) (lf 3288604689)) (node (lf 1400875) (lf 8043591158634331406380) (lf 1400875) (lf 1400875)) (node (lf 114362968260748) (lf 1044923082735419424) (lf 114362968260748) (lf 114362968260748)) (node (lf 131407411994799) (lf 7674737329858134196246) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84023517546408279848181766) (lf 7822176175558769311768) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 97318390276241) (lf 7896161325630509187124) (lf 97318390276241) (lf 97318390276241)) (node (lf 1761367) (lf 7231844327605877866504) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 7453340377673756033056) (lf 3227913) (lf 3227913))) (node (node (lf 8043618172539944263818) (lf 128653061865496) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4094124077) (lf 112162668904506) (lf 4094124077) (lf 4094124077)) (node (lf 6510321741) (lf 7010429357724455305228) (lf 6510321741) (lf 6510321741)) (node (lf 3506497) (lf 7674755355251759988778) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 7969930285327948841008) (lf 77978150488493595035746308)) (node (lf 2214846491) (lf 810733701276532764) (lf 2214846491) (lf 2214846491)) (node (lf 516145) (lf 8412670172889455689804) (lf 516145) (lf 516145)) (node (lf 122609909481630) (lf 7969687071156861091852) (lf 122609909481630) (lf 122609909481630))) (node (node (lf 42334217805837) (lf 1053925885017407512) (lf 8781587038866296668234) (lf 42334217805837)) (node (lf 1026915284316078212) (lf 8486313014205142695976) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 7047159877) (lf 1026940568519573594) (lf 7047159877) (lf 7047159877)) (node (lf 1908841) (lf 8781442893991406600212) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 117654187327499) (lf 12013707411) (lf 12013707411)) (node (lf 1417261) (lf 8486421102795223040044) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 1044949471014486096) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 7674566195271317061658) (lf 679987) (lf 679987))) (node (node (lf 2214797335) (lf 8486313005409049673752) (lf 2214797335) (lf 2214797335)) (node (lf 6863008549520194945170) (lf 12080382004) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116066455) (lf 8191120055436793167880) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162395) (lf 8560262115688654241824) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1089541) (lf 3342687) (lf 7969885257028256448574) (lf 1089541)) (node (lf 14966579355) (lf 8412634117704157593628) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 13690994764) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 7305703363693911605260) (lf 15369789635) (lf 15369789635))) (node (node (lf 385035) (lf 1053934681110429736) (lf 385035) (lf 385035)) (node (lf 127005875364007) (lf 954855486422417448) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813212455107) (lf 128650377511008) (lf 113813212455107) (lf 113813212455107)) (node (lf 109412288176133265261609002) (lf 7305631311597431685142) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 117108257235091) (lf 1035953267949748324) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228259887) (lf 8634058105779951190060) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 5903624711100845686792) (lf 1728595) (lf 1728595)) (node (lf 2023655) (lf 7674728324857902694426) (lf 2023655) (lf 2023655))) (node (node (lf 88520954929289) (lf 918817894384107544) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802505322663) (lf 954863183003811894) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385241) (lf 7674728314962298044424) (lf 5973385241) (lf 5973385241)) (node (lf 3260711) (lf 7305793449980110340134) (lf 3260711) (lf 3260711)))) (node (node (node (lf 73735) (lf 3457387) (lf 8191246189211708604484) (lf 73735)) (node (lf 88521290514576) (lf 119857237147676) (lf 88521290514576) (lf 88521290514576)) (node (lf 125908377182341) (lf 8412697198885266473044) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241507) (lf 5903633724897170210836) (lf 15638241507) (lf 15638241507))) (node (node (lf 1433759) (lf 1026919680415924276) (lf 1433759) (lf 1433759)) (node (lf 7046766601) (lf 8486529186987256873000) (lf 7046766601) (lf 7046766601)) (node (lf 42336231399437) (lf 936825696562053132) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194637) (lf 7674638250666331865110) (lf 7584194637) (lf 7584194637))) (node (node (lf 7822230220957885309074) (lf 6346382606463792283672) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16040452263) (lf 819754094670823476) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632852) (lf 8559964864919107715080) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 893021) (lf 6494019613846566944800) (lf 893021) (lf 893021))) (node (node (lf 85231410240267290920763402) (lf 1026904284635856920) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 94905178124558541550665770) (lf 100063075106870) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245001371) (lf 8191327221019652587528) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473717) (lf 8781650069469870669862) (lf 3473717) (lf 3473717)))) (node (node (node (lf 684626317392527492) (lf 3219847) (lf 7969903275824812474438) (lf 684626317392527492)) (node (lf 15369314467) (lf 6641602578033813061672) (lf 15369314467) (lf 15369314467)) (node (lf 1035945575395639430) (lf 14227996756) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805324288199) (lf 6493974571253223391252) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10805715085) (lf 981886982677020730) (lf 10805715085) (lf 10805715085)) (node (lf 90067113590792198824411146) (lf 810742498443296812) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 891809491497566256) (lf 5436465227) (lf 5436465227)) (node (lf 131407344681134) (lf 8781541974282720559126) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 118207768879251) (lf 756688307798474776) (lf 118207768879251) (lf 118207768879251)) (node (lf 97318457409680) (lf 8486457135990288580660) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232641372183) (lf 8191075019440519381000) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 8560145022098342395936) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236565) (lf 7822176177757792567324) (lf 18143888236565) (lf 18143888236565)) (node (lf 499741) (lf 8486457139288823463994) (lf 499741) (lf 499741)) (node (lf 6241755165) (lf 7674512144379207122956) (lf 6241755165) (lf 6241755165)) (node (lf 3227975) (lf 7231979457584931782704) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 8560262124484747264048) (lf 1597573)) (node (lf 2080595991) (lf 6863008536317934354460) (lf 2080595991) (lf 2080595991)) (node (lf 499745) (lf 116561923440716) (lf 499745) (lf 499745)) (node (lf 53332689952801) (lf 7010483400919983849484) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 95118293082253) (lf 810733704162213916) (lf 8191327260602071187536) (lf 95118293082253)) (node (lf 1368103) (lf 7896026211044618059816) (lf 1368103) (lf 1368103)) (node (lf 5973352457) (lf 14630518874) (lf 5973352457) (lf 5973352457)) (node (lf 7584161893) (lf 7674728321559367811092) (lf 7584161893) (lf 7584161893))) (node (node (lf 14161207443) (lf 14362402902) (lf 14161207443) (lf 14161207443)) (node (lf 11068532865974057410602) (lf 8043735273822407524396) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1712209) (lf 1044957167193227358) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 8781397861293667696666) (lf 2023603) (lf 2023603))) (node (node (lf 5972893719) (lf 7822239225953552613400) (lf 5972893719) (lf 5972893719)) (node (lf 12148170901) (lf 125356405981236) (lf 12148170901) (lf 12148170901)) (node (lf 9076770979996205891734) (lf 7674638242969750470664) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293467) (lf 7305676356389798494246) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 8560199081786545356862) (lf 1409392645)) (node (lf 1318945) (lf 7896161312436369653788) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 125358016593996) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 7674701295563557027852) (lf 15504007331) (lf 15504007331))) (node (node (lf 81605370723245044590002182) (lf 810742500255236140) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8486322024707362447494) (lf 8043744278822639026216) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 129206375243971) (lf 1035953266137808996) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411765419) (lf 8560009908611962896406) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 86321931657349) (lf 15301959780) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449468971) (lf 1053936877919010860) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 7969660047360073564168) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 7674737332057157451802) (lf 16577781943) (lf 16577781943))) (node (node (lf 119307817394325) (lf 954846690329395224) (lf 119307817394325) (lf 119307817394325)) (node (lf 1107989974220161174) (lf 116560447045686) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564384921) (lf 7453376393276635529224) (lf 14564384921) (lf 14564384921)) (node (lf 3195179) (lf 7674737338654227218470) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122439) (lf 3342703) (lf 7969903274725300846660) (lf 1122439)) (node (lf 2886000675) (lf 85769423945756) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276495052932) (lf 1026937269984690260) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 5903651739295679725588) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 12080021515) (lf 1187857) (lf 1187857)) (node (lf 97318121824393) (lf 126455112319016) (lf 97318121824393) (lf 97318121824393)) (node (lf 100344827939109294114897932) (lf 891800695001890848) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315497005) (lf 7674701301061115166742) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237015) (lf 7895909108658213191704) (lf 1237015) (lf 1237015)) (node (lf 26941055115281) (lf 837768494254080052) (lf 26941055115281) (lf 26941055115281)) (node (lf 119311307530389) (lf 7231817306008113594376) (lf 119311307530389) (lf 119311307530389)) (node (lf 3187075) (lf 7305703374689027883040) (lf 3187075) (lf 3187075))) (node (node (lf 120407194837147) (lf 10201333784) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816351084699) (lf 125356540198966) (lf 102816351084699) (lf 102816351084699)) (node (lf 122060489179290) (lf 8781650052977196253192) (lf 122060489179290) (lf 122060489179290)) (node (lf 3522875) (lf 7674638261661448142890) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1138699) (lf 3441021) (lf 8191291226307494019142) (lf 1138699)) (node (lf 12148121769) (lf 7895981175048344272936) (lf 12148121769) (lf 12148121769)) (node (lf 5973270597) (lf 119861129461846) (lf 5973270597) (lf 5973270597)) (node (lf 131407143526567) (lf 7453205263087864905748) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11879456905) (lf 981896878281670732) (lf 11879456905) (lf 11879456905)) (node (lf 102816082665643) (lf 100067101294636) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 1044931878425788464) (lf 5302214727) (lf 5302214727)) (node (lf 62129856913457) (lf 8560226081394077073430) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100615985488019) (lf 7527046284777389129752) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691421747) (lf 963869282746941492) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 7010510420318724866056) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211535) (lf 7969876233336327274528) (lf 3211535) (lf 3211535))) (node (node (lf 18143888187405) (lf 8412471988117571960860) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 117660227125306) (lf 1564735) (lf 1564735)) (node (lf 53332690001951) (lf 8781316788803793485836) (lf 53332690001951) (lf 53332690001951)) (node (lf 3408201) (lf 7969849220534656024624) (lf 3408201) (lf 3408201)))))))
set_option maxRecDepth 524288 in
private def p40385 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbf2866c08d2199485602490dca3ff016c8ff478381fa01da05fc783017d470627b91c0a427041c908c50d01b9483e083920d8a1e0372610c577184146d68da809c8f1f0bac03c478180ae02fc02b877d0f0221d4438876b0f1e01b40b482c307460ae2905c085238548263cc87f4a40f10ac8f7519ba33602fa902c33b22f9480e083920090ef1fd4403c877100d4806046834701b9132e04784caa3ff0e9415351fd83f222228cec0bf233a05aa267c08f099d47ee031834901b947de110808323ed47e61d68772a3ef04448fac3ad238547ce0648378a303460405f47878f0e02fa8f8c057032a05aa8f7c6b3096947b63be80bea3d70a7415151e983361dca8f3d1e7017d469e0ca80e9058e0cd43b95189818a035c1bc477380ae1dcc41a87b90542004400291888ee7015c3b98793234d466e8cd82a4a3cf1e0c3f1c85b0fc5464618b83708ec3467c3cd4017802e02fc8c887608f8b20d43e251e581b614ca8f1c061047616140c351e18532477e131832e8ffb1f9c3fe51dd906a1e7a8dad1b5017d1dfe13182928edb1dfc05f41318eda04c28edc261052547663b78778a3af04440b442f787aa0bda8eac5e50a7a17ec2e8517580c645d28e9c34b081d474602f804501fe01e28ddc08901f20cb48dd51cf86920ae203ac0c501a201d28bac34922e920ae43e882a902f467c3e047858f0a02fa3eec87d102d1e2615983bc8ed31da43ee476d8f1221dc3b651cd8a2203728e5c51d0c294726022807aa2f3031406591788f7f02fc8c887be8f7b21d43de51c784be199c15351c590e21ed23b7c8710edd470e02c80bf233a05c28e0c0f3017d46fe44387dc8fa7041412c477790ee1dda1b5c7d306d5433e38c875d219e21b28dec64d23071c648c18842a377013405451ad810a016c12f91ad05f21ecc8dcc8770f7d466e8cd87b4a36f016c8d651b58efa21d43ba51b38f0202fa3fbc8710fed46c630a8598a35f1ee441a87faa35b097c1514c0b85e2302a8d5c42b0aee11a28d4c19b22f5446e022911aa1bf04448c24763808e437a3afc05901d60b440cd80bf0efa1e043af87630ed61e3c8d3c06d000605a2875c04721d501d60228074a34b023c8d1c50b01b946868ce80bea30b461405f519f90e21e3a8cec78f233721c43c051858f06445c0b4478b90ea1e2a8bdc06d017e45ec3b5479d90b61e723d8d1850f61466610f816880ef017c03b519790ea1ec28cac05f00e91e6643b8798a32702fc3cc919190ee1dfa8c7c75f231b1eb41255181a3021e120f7c08b03dd462e08981848f231e4442d87b6a31305a403691878f16461643a876aa307221c436518185421d963b287b8a2ff0d541e0485390fa214a14ec7b9017e1d943c24295852a007414e41f3811607ca8bec25f054107ce08d81f28fa702fc3e9917b90ea1df28bcc04b015145de031835522eb098415c407b80be01ea8b9c06306aa098415d48678e0e1d9e3b38866a2e3007c0198292a2df012486f516d8a3e13a2206c08b03e5102e20680d7081545ae135826d0e4d45a60be83c0a2cf0284279516583a608028b1c24f042545860a0915e8af31cc42338578a2bf0e141d0515d847a103c8adc0db0c2d1fa688480348ed31da43f451578a7e16ec8ab5159828245528abc14f0acd45561c383a0a2a7093c0a1820ca2a314fc2de914f8286159a8a6c38702920e828a5c5ad08ce42228a4c7a5103321cc40c514782421c9a8a2c8151053221c41451438af22054410c887104145061f183e507260c3a3eac8730fa944fe01780310c8944f61388353061d44ee1a8830ca2730d3c187513788a213a229ac4c109d114ae29580c90a6944d639585a90a721552899c01b0062116a898c26504c60f9a897c3e307ce02341318351061d44b62c9858d024944ae02f80ff05ca01d22d0c4350b4144a60478513086a133a893c11302a544968928dd1090e370a892d11f1baa122c6e0512386d61ec443a87d2a243032406c8252a23f12742428dc6a23b019423a873d08e5446e02f80fd037a01da88cc7f9222f216c3c8511580ca144c889c4750cef19b433b8726a223033c06a8034a21f1b54886c7290ca6442e3ae884710e621fa884c26504ce1c9a883c0650a2611ca882c7390c1d440e28e80dca20304642a850ff8e361c842ce50fd8462184287dc7370e9543e601884310866056c1cf8726a1ef03f411681b704a543d607e805f038601da12dc11302a9095612d80c504a943ce2878532a1e3035c12b50ef8d5e1cdc39350ed80be03fc1728078a1d7017c1748078a1d3040c1bb50e7826a09e401a50e5869a1be22d0c08f0a26131a2cdc5a10e3a166a871c50f0a66031430a50db811e10bc86d50e18a1a184e032842d08e9183e30980d90c1d437e02f810100f1437602f810100ed436e270850b098d43662868472a1af15242a590d5852209f401a50d38bd21d3c25586d10b9e43463ae8829219f221c43c50cd86a60c42865c2690619211643e8844863f1d3c2f486df063e43263ae87cf10d22202863c7250e3a08cc11a83bea18b1d3c2f484ab0ba5430e34390baa18317942e850bf824607b285ec5430a8a00d21ebc6d906c61c2a1c1c751070610041f583d6a17709a41a782c0a17317943a785fb0a7a173a85bc5ad0a4642c285ac6d70bde136a859c3630db20c7a858c4670949) (q (ReplayFast.packedGroup 6 0x3b8a96ac0ed01c203ac71c4e3586720d1471a52d38462041490652d180b215dc443911902e14b3601f805901c64b3444192cf8f161dd2966c1ff01314b2e31d86c2a35b039426b804123594b26964900f0932401a964c483091a402a963c60b0a8e176a962c233023607aa961c63b0ded4b061738374a57f0e9c0b4477781321ddc12552bd82420e1c0f552a781fe012495352bb8cb6117295cc185031a16140e752b7822a08ac10381eaa56b039c02084d901394ace0f581ef0246176a8c0c08300b60d0411091808f830cec12f83d5075a1f02913c643244d4ac633e86830e4d4abe1a58376a55b10e421b87268f7f021419e83d50f7d475e1d691d70f220a82955d21308b54aa62868474a54f0bac03c4817902e0bf23e0c7c105f94a9628d8474a547041c1bc52a18a3211ea94fc42d0b12436294ec0610472037294dc23b03094a6600d9194a31b1e2c8c65297803201e294ac6350cb94a4e1d29204a433018490c52918b8a076a947c3d50442075a946c40f25171044944c38d07cd4a1e1a5823d241d440e11e9102a50b1be437b92838c761b22940c113031948a611c8061245149fe32f8474a4fb061c01884728f5f092c04d87778eee1eba93dc04700f149e6909845ea4ef006c03b52758a3a493a939c42d08e549c61dc83b10e4d49be19a86630dfe1b92881c359220549b631d8690a4d71e4415252698e021b9a933c51908e549961d49198a4c7195c393526189b2026a92fc59308e549760198298a4b7188412552598a1a14b292bc42d0b0611ca92ac03308b9494e8848296a2470cd433186ff22460a8a928c57702e1493e1ac86f8a49b44c4149524b87461022924c6c90c6a190c14d5247885a11ea922c56f0cbe11ea8e3d10905351f068e387c0a48708e4920c113030948fe3f8875ca47b0d6491dc51b01b948e61ac840ea46f00bc08e83a10535209e41387188f2f03d403c47798222085c3bc8775233e1e5c0b481d707460f4c2045235885a117a919c1a500d948860238782a42710cc2188726a40f01b48c39198a3ef0d6420851f181fa06f40229194a3df220441f8622a3db204c44051eb808e01da8e3d1c5240946d60c383c38e820ef21ddc3bb0e3e0f0a3c0c0630f0118061148600a35b02048da51ab80b647aa8cdc05b2335444e0329112a1f3014c87c51a7808a01da88ac4352229439e0a290e68f6b016c3da42f7810a0bda892c08723dd447e0439206a183142430450b5868247da859c05d238d221e28091aa910b1a5c8924883843248823c7c0650f1d21f6032921290f708648f848758432469a439c33b235921b624f911e80db015c03646b98e9a1ae235bc74d0d6d1ad63a686b48b9f1d3c2e7464f8e52193a328c7290ca1075e04181d68543016c150409d8102027217cc08505f1076604181d883b7020c0ed409981020262258c087096111a602e8468854f016c15342a380b60a8a152c05b054905c602c817082d701640b5416d80b205b20b7c05902dd05a602c8168895f021c25744b3810e12ca04dc081013521a629390b4873b1cb41ce45598e5615622adc72b0ab5155e395855685fb021417e44b5810e12d22e9c74f0ba517463a785d090bf1d3c86045558e56155217dc08505f521761fa90b28ca71ca4329464b8e52192a326c7290c9920964398824908f21cc423484190fa21ea3e5c87d0f951e8e43e87a2900b21d48f647f390ea20123f8c7f30fe11f7e3f987de8fb71fcc3ed47d18fe61f423d5c7f30f5520fe420883e905f210441748279082209a40ec8411039204e42088129007210440147a990821ea242bc86910ad20464348810900321a4400484990d2212242dc88710d921464438850909f221c42747e78fce217a41bc7e7106d20d641a885c9067216c419475d910a1d72440c8830eb921ee43d875c90f321e43ae487f91021d72437c87f0eb91c66437871890db21b438c520580b648128ccc11100b246628e7c063239d47563a791d4a27b023489e5139811a44e289dc08d2275436603290d8a463041487944c7811e131a057c089015d02b604480aca187018c86142b980c60ae2264c08f0991133604784cc8583018c16042bd80c60af215dc06305750afe03182be862b023418a430d811a0c32187c08d061d0c460468310a19702348654313811a0c4a23ac06508e906160308184831701840c5418d80c2063203ec05f00f902ae04480aa81530224054418980c206220c3c061030d42fe04590be83db022c0f641eb811607aa0f8c08b03e111de032847688f3019423c447380ca11ca883c435220d48be08090eaa45b012487a50bb80c642ea915c04301ea01da914c3592399462e11680610362462a913c64100691f3e43487cea44b18d43644e259c4a07e40fb8df49c4b38940fe8e7ea3af088402d83ad23ad488e2f290d0a3cf008c01884748c0318040b887930fca100a300c60123ce100a23dc06508f5470616391c0a3d3185430b91dd8a8e17823f2c8350fc9470607591e88f7347743dc517d843e21c61d487728f6b0d0411083d522fa100c3da88710fc1203e3f3880ea257011c895479790ea1e5a8c7c51109dd1df60778087238218848c7877ca44304340c88168a43f022c11b920ea43b00c400d845e80f3017c03c521b822a00d2876c04721d9486611680dca42f098414b47bf8f7e) (ReplayFast.packedGroup 6 0x509e06980d100c60184a12c3bb0e760f041c6840ea83b079410641a1832a068472e4eb980c601841c283c091d3018402f88e91aa2065c6b948e98352066c75c48e591d2239ca0e88e4a847019403194218c661a42a0fd3d925ed209e39888270af150762f6941b8a7215e43118839904220e2a0cc6bf0d821a2aa0bc335235521c60cd8870a82b048408b820ca8270d0c15154118aca0562a07c04900f550368888474a81719ec9c2540981b203240dc8258a80f1bb431d868aa80b1394a01c42f098d500608781fd03b117562ea840ca7ff45ac15c53fd8b9a076a9fdc229068a100a9fcc21f022205c29fbc059044e1e129fac0f7041202a29f9c54927e310f439353a5818603042178053006921ce0d881868f8f0cec153436980a611721b2c22502e10d7e04386b304be0d7c8d582a310e61eec1b287e70dc90d7e1af82f90f8e46e43f3876d06d21b921afc36106be4e9437253ef8a2e1aec21e84c8a7db4fb49f78965025a29129f7c129025e27029f6c995143204ac5ba53eb80c60aec01580dc92fb25f404b8958a7d31b7c26d53e78a7e4f963a08726a7c7111c9f0c62f0c954f7e0be874127bb151c2ed93210b454f6e1179356a7b31b542f685b30d3e4c4e2239312a7af218c38553d5898213c29e9c81310954f4632e805526390c0631a83010d894f3e43f881109bd4f363a08598a3db12ec27748698bde47b443453cb8dc618c435a53c9835206bc31453c7814e0cba9e2c04f015d4a0e047808d25054f0e32386ae90cb211c43253c1811e023438d86c88e671ccc31890ce9c0f023c04585de9c034f0470384d31c014f0626a84d71dd54efe77183a91f614ef629493aca7774d6431247198e324ee640e8554a76f12ac85c53b588ba15aa9d9c8490fad4ec60938210a74b20d43c24e1b8c5e1932705c08d1c16386c0fc81fd1ce9386e7058089011a37ac0fb8e1a9e6b16d4796c53b0aad233e047808b1e59223e79a88cf111604bc44748cf825604a44674f359112227c09688a09e5b15042f04f23807201b2498d3af274a23ec01480cb030a06340668409126119ae33587269263033c06680cb0182023c04685bf274e185412b92850d8e24c445681d3125524c6047808d01163c8c7968f2f1e623c3c79a861d0d6624c29d7d39b11f54eb643f87670e09219e433887e9e1721fc731c8490c95382e044808d0116382c78581ff1cc54e6e20088f2920f21fc3b387089207023c04686cd0dae1b54483922512053836706939b1cf207f470f4e0d9c1a3c3a098c0e1026201b29d5c53309dd4ea67978f7303f239029d3c08f011647729d2c08901164e8c8c58210a7470224045820ea74302240458210a73f0f144654e1583fe07dc70a52f3a5e621ba9ced31b0aa9399642288410e1a1932706ce6503fe38329cdc1f703f237ba9ccc1fd1c514e5e1a782690575461e8c38168a72b0d2413082d905754e4e02780aca7232ae42228aa6a71f05f429f85650b3a167c28c8612a71b09bc1388726a7171c9c13883e6a71320ac41d8624a70f02141998784a70b098416e82ba90ef13fc215846910ee12d29c1c5030856199c2345381822246729bfd32f099d4df61a082292365181e30d8606a6f708d41ee81eaa6f3040c11780dca6ef040c9bac23101b94dce28d8478a6e30d1c193936d84c60c327d3c031269e42f40aa4da3a6da368c1658fa6a6df03f403e536d85a60b141688d8ca6d71b5499a53698a8e4bd29b3c62f0ca14d9602a9278a6c74d5c06e808b07cd4d8626a84d31be14d7e6fc819d1bc54d7608280f71bed4d6e77a8ef70cc63b1296ec05102b1476634382c083ab031c12c40098a061acc19f80e709aa026c3ba87bd0fe612c42598009002a4b740ea82fc8133476404c5359907e22029abc08d06a203729aac6c522514d4e08681111bc9467602c919ca6a3015401a534f8c7a4d3639f8726a697036c06493498576007403c53478b124d16119811b03194d0e2c193418a3211e2990c5132641468610c91a102dd4cfe11a83dd06a210223d3c3dd22750ff62fb83fd012e137c3d3820286f703e4056437386f6031c1b9533d814e084a99dc3f316c14ce60228078a66f0e9c76353358c5a1932999c5390b4e155a8dec62d23794cc60a083a0a65f151c2ee415d822a07aa0abc15d0036055a996c7a310754cae390865ca6530d4420853278a821592992c72910fd4c8e28e86f8a64310d423a4463908e215222cc459003e118a98fc87f0ece1c2a98ec42f08b54c6e40e8880a633179431253178a82159a98ac38707cd4c4e3ee88450c961c4c2aa53118a8215aa987c54108a215aa986c7410b454c061c29300a6171d041df46b990fe215c35c53098e42197402a843108b54c1e29f8566a60b0794981c4c10bc14c063a0817d077d4bfe18283e6a5fb18d436152fb8982176a97cc7a911014bde41d8622a5eb07942ee52f39032155a978c351081d137629386d709b94bbe0a6856aa5db18e431b8034a5d715042ed52df8bce4b7a974c3050d894b9e18283e0a5cb0e1c1f052e384c60c3a970c62f0d714b7e29d85d28f4f20443d347fb80b61fec3fb87652366003415152dd810e140c40252db811203dc06e52d980360a4a96bc04f01553abe1ea84029d5b3ab410f92d69d5b3abc75682271e613abe112822104523aba96bc2230442))) (q (ReplayFast.packedGroup 6 0x2f725e3c3c5178d539e11580dca9cb115427954e380aa13ca8d0c059234153862d2874aa9bf091c9ac446388c61932a6ec367263d536e2239366a9b3015422f54d78d3e4f8a100c24704015356294931e989f16b462754d38b5a3142a68c2470c524cb410054cf84d20d3c18a4e779cee105c73c54cd818e031418a802f03d5532e08a815a8d731d34367862f0d7153261a986f6941b0fdc1f58a0ca92b1d345d34b9ba92a2e6c3668b9ca92b1b543678ba4a86f08ac12b52bb80aa4aea3bbc0e30eed4ae611d92b88f7f08843df517d859645f291bc113246d1ebe07187ae90e30b2c438537d80b64df21fec6df07f9181e27d8606a71f16f49c752d1844e4b42757c33d1d5d475e1a091d6a2470b2489151c1866a47028d3c101234d4e663679398a2cb147ca4a43f187e24592919c03b246550a62479428a86b50d4a1b4f358bce3cd29fec22327f94f8e36793e2a4c3039c9305259820e49629bcc34b26f1531e1188616a583041c96052bf844a4afa17bc33d05ed44962819124a23f13fc88f50c184524302859c33f2165221e02e8886a3b70b6c8ed548780aa521aa62c1c326dd51c611b9470a89700fca254873845a21ca9b3c6cf26cd4f2e36693caa6d71a649b551d986ae4762999c5ed2665220e02c88828f1f03fc3c745d5846e17527eac5bb1fa91e5e0218796a27b1af489e50cb869e432aa5ad4b5297e02b2a61c04d0535530626584c9006610ec97a8312a24306e489054bf803a007ca5ec30f01b61322a5dc1e50bbd52e60f294b78bba1c941f354b5818e03241878033099152ce28e94b186a6037292bc51924ad43260f294828643432419054af871a0ef2409c81310d552b6017801b053152ae089801b00624c1c22f54a984c20af2a53c6d50c9552963918690a947065434947b1854a1ec403654a18e4a0f028edc04723b5527e1c383e2a2eb0b648ba549d83164a040e7549b8a3a08f430a47c784be1f1aa4cc05102b54e6622493669e333c649cc86d70daa30ea9cccf1919861b6c6234f198d9a1b443678c3c9c2f385c9cc8f189a7f23b46a981931a7d069e476819f034e34caa48d4910e821cfc9a054918a321c9c956847308ea1a04a48549781f20cb41bb549589125132a15c73f0c661a2a442d42b1109524e07f8378a8670f9c193912e90db50ac6ea886d1bb150aea19942aa9231d042c983c0a91f1114622409980720262a46c8650e0d175609185d4a9171e440b75489808a044c0d98154a90f0b9c193865b290b098c14b54838a821772a40c23702b945962f59164a8ff1c9c909947d8c7e00d2a3dc42d21b151e61f38412a8ef19cc952513984d244e2a3ac341074a466a04cc0e1013201b2a39c1a901d201b2a38c5150bae1852a37c641097e1b0aa36c10304b1504600f842f27e60e14a08546b84721042379c26105811bc637880db0de551a63b081daa8cf013c0545465809201daa31c01f08e5518636d864aa8bf0fcc1bf90cea827199ca09545d8bce14ec2aa545b8fba516641d86288f5f00fc3d75359a6b218a2a2bc5c50c21515610c80ef2339514e1d1933ea233446423454518ade21ea70bc1ff03ee385aa27c4470b524152a26d44d092a126c840544da0a6128482c544b83fe038c04d47af83fe1ebaa24c65d0e4215aaa23cd6f1ae611f46b8544588fa3542a14c4872851510e1d68874a88318cc32e543f85e20e0aa1ec06500c21c8438d85a2a87703ac1638335100a46743b5800300d950e624584971b6550dea1b905509464162a1bc4990936421aa1ac483091e12348365433891a122424790a0a863097c8d551b7867646da9c7c741271d50be6e3847f1b7934b66e584d71a593cb62f38f2ca85b3dec2448f7ca85750ac24f84a1210d50ae83e84a3210150a62408db6a70318bc367864ca15f1c8438d859e9e27201c3d94ef38c5a192a349c34123f11a3e349871b0d1d388e2ed81ec9c23384478981fd1c4538460ff81f71c2135663c581689a4f13043614d25814e13ca473c21f2701226e44d8d371a4207e469a489b9136349c0fe8d58913707fc0fb8d2491231b74329416391ce1d2444d816301a2030c0c782591de622440cb90aea84b17b431250af80ca018402f8d57090e3532779c06500c212842448ef5032a3e22448c06500be35e42438d7082c7226c77988e701aa034430b85bf1121058629c8578802f058c0b080169f871b549dd4ef380ca017c44c908b0942371244cc489090e3772448c8910a522262473c8e71136019402f8fc31bae12248424d8b8a721552473c89b00ca01847e1859b284e239c24f8d8a91cf239c2428ef29d731cec75c4fd58e720194030853f0b3d362e032806100be375c6aa85751b89226e44d80d301a20194031806100be3f0c2cd8fd51bae35546c58dc5075215d4a1288e69fab226c7e1806501aa030c299909f091a41fa7e1c0d501a2019403086170c2a1ce42a3859e9a87067c6a14e57832e34ca48fcd43032634da476c1a9034a066c72b48e9854e1e440b8489b9136063c06a80d10186096429988e891cb23947ea8fc30cc23f5a472c8e52116198c84648e58cca199c857489b8e92226c2df85c10b4a509ca14891f11ca23b248fd42901a203542df86171de62514233891ea8530354069806500c61cdc961c69125861a4a779c06500c6018477983a91f85) (q (ReplayFast.packedGroup 6 0x5104539812f0bda28243968247078a2f94aba950f27be055c12a8cd8aaeb17b4437888110321ea499982012aea324aafec3630e1157e6aca95ef87fa32e4af79561aac2333aaf9c38d0e7653b2af7cc5b0e5a0fcca209529999e329c5a98ccb0e9e210443194f10d3a0f5aa68c3f916a5316e2f685e518b5335e448886507ad1e9601a839328fd0ff6a94854119720ff466190c9141217740e887a52a52432453943fdaa5243242a085dd03a232e466b844108a231245a98a7329e257bc1fe4cd7aa5215042b285a50ad6049c86485dd197228240e88a7329e25342623cccf18922d4c53994f110d2025c66b4b199632311c36f8b50aac31b645a95529abe644a465c95f9194e330ca94872d09525582afcccc30952329c29f872d2ac317941f99560abe757cc228842f099957ce89484a9197257e4266843b2be6329c39695ff16320fccafe4b198dae1b6458c55ff8e5a311c5a883f90dbe57f6a949560abf332e4afc8ca6abf714fca9455f9abf257ec6678b530db20fe43a791290e5a12a443c8829217254a464955fb804e023c39085430cba133c064850b09e6013405490bd2262082c3a4856cabf3179465355f78e921972661ccc30db21b545a255618e9e220441795609987330c36e8b50abbb11442b580270e4618e421e95db099e045406c850b2bba07b2afac1850b4557ce2f785e5185557c60a1856c8f4b17c439695ef0f4a0802af7c12702524c5c2e089ee94130fec1fc8a088f4b1e943d587d50eba1c441ce42018be20802a68c5f129a157b62f785e5185157ae03c81ccabd30f145ec55298b7654a2a76d4ed07c1579e39f863f0e4d57962089140abc7012c07c80a8abab1c8438e95d4aadb0e34ab6811507cd2bc61fa8af0abc30fd4acb55df971e17945cb55dd811e4bbc01a842f09e6082c2b555db87ce0f8c1a8830eabb3576450b85eb171157662f285f11429575eaeb85e50bde30b2aebcc370bd2327aaeac2b50d29574e1ff83e4aba3127424b848b20a5573e39183e0ab971504ae555cd8e7a1c9aae5c565262e10bc1b455c9871a10141f04a3d947a30dc2fb8a60947b17bc2f88a3caa97150402a954aab8f1cb463695af164d57161c6873b0e4d2c7e58f85e51641570eae185e50bd6290aae1cc550be22902ae0d3e127734ee442555bf87ee0fd450155b78bea56da868c3f321a156f62f385ed193556ee2d984470aa956e6093839cab6f179c2f68a54ab6b10bca6c55b383a20bbc1f355b18a764e72ac3c2b32b0d56be1fc9568ab5b0e6c86755ab87ea2202ad4c5e70bda2e22ad3c5e70be617b461355a58bce17b464f55a395fe2cc40b3898aaadb0e341f3956d03d9568639c8726ab3f04ac4cd528b83da4a2c1f254bf8e9a52fa970c2ef25c155e6abc884aab3b00748e7559b8e760ef2a5fc5f3297d56661e689c8ab2f09249ac559583ca1774ac9c725225d5646391912eab1f0e34ac6c73f07812f563958bc117aa14e436992f2ab171764393539d8e564e72ac1c091064954ce050820f2a660842544c3cb151155f63a0817d0b3953b689c94aea983013405754bf8da21cacabe53f188764fc2a5ec6cf2b0552d636986d115d109bea5e94bf296a44e404794c103ca4da410780db01b2130c88885dd04224504137871d10e653b2ac4cbe506fe0e72ac3c73f295d5616ac286dd0db62c62ac2cb450dbe30eaac1c6d30da22c52ac0c71d0bb952f60178031297928c6ac09583146217bc52155838be217dc60a55818be617b42fa8a34aaff0134055557d90fe1124abdc84926cd55e640e855aaaef10f4322557583a24cbaab9c54f03d2177298dd31b0ab555c621a8513099155be1238c5ea51707b4945556d871a101c1f0556b87c208d40f655698e9a18bc3679567a2161932ab2c43b02464444267556389c2142c2b285430a82133aab0d0b91925557e2858532aabb1cdc34a5525818e0324a92555b8192133aaacc2470482275aaabc08f217a15942b3842f2aab04ec01a55538fb60e72aa8c4cf0a1613caaa7c0d90821486e04785650ace10bc90d52ef88a64bba42ac855108e4f82aa6c5650ad6170408a8152aa9701442b55549999a1a6c663554781b20612aa2c235081d4bde41592f6aa8700c400f8158aa832ea45cb8ba315361b3437193cb2a6e54c2a9fc01f053154f61e58adcaa6314a43528704804f009ca98553b8a9200d2970c6cf25c154e60e892deaa6f21444305535849a0372a99c24f02b154c606a84ceaa5f10f4267552d8a6604141074a0d87e62832a95c86f0faa0e72a94c7390b31549e40e884aaa4b0c5401984cea9d30fcca7455238e421c6c2cc552188821972a8fc233023607b2a8ec7d50e2a0e72a8dc1050a65546628b86f6aa2f1a9c319950aaa2b18b434c86d51e1551063539440aa2714a49ac551190a6218c382550fa9e229cc63a945b1925543619382ecaa171cdc34555098daa4c7aa83c3cb15c954161e583c51545540e097812d12d5540601a8395110b152c393486d910a21b28a2c53b25be45142aa54ff82260f02a7ec54b03024c32a7dc3c517a153e61e58ae0a93b52740e6523f87e648fc21154f781ae0962a7ac6e318e519a62338668a9ab1b34a6a54f3888e44d2a78c529199d53be2398694a8b7169c097824728b64ccaa76c3c1082153ae1fb8a1aa9d30fdc50e4bdd878a) (ReplayFast.packedGroup 6 0x14a4852509d971e17ec5c34a738d5a1a9c5d38b8f16da12acaa047d58faa29cc89b84f1029a568c05085650a661d2406a909d0cb950f630a943cabe30fd457c55dd81a60c3aae9c277051242f2ad1c7250a8644bc1058f4e96d31b7c5b45597905621041fa8af515d243145774b638bde17945b1559187c60f940469550ab13022c04683e4aaeb03040658259274555ceaa8803503c2576aab1d563208618847ba55638c3a186c7b855619ee6410430f9048aaa30e4c1ca8034a13b18dc84e80891e9d551e89484cb2a8e168aa99c52907ad5346106821101ee0962882c5fb21a53d3eaa884f0929b13c4495c0fb0a65059e0b38541119e43240f285e10a2a1c5430b8a09121b114421784c882cf059c485c60f1412115c227860f0a7e17e488281630b76159c09d85c9006a44443f6c0cb0c2917261c986390e4d059e0b383fdaac21b4c3668b5482cf172439683fd0882114422784572bae1fb44958ca7167230b44948f4f0e9a0fe42918c7f0a564f3c2d6809126b208fc109820f0276050c2b0856303ba00d44ea81870c723becae28167179d1fb639687ed121a242c1fc88c5118e3d3c2d68b3092171d3c220887f102216b4485490d929e25347a785ad19251fb6228872d0fda0fe44628b53163a231c2558f4f0a4655ca3f6c74f08a2110443f8881102220fc3f695331217558c228890d12163d3c61247ed88a2253c4a68c491e9e148c3f643fd87fa575ca688c2d141231fc65485270f9227542d78ca70e9a1cb459c83f92b2d534639694d10b4a15942b6853f028655d4ac483f9166216bc4c555898b4a159429f85372b1216e44e655898bf616bc86989b8aaeb324c2d789eea9a353441fc8b5316aa2c745048527095655ceaab8b30a9a31d3c3968881107e53443a7872d2a6655d4ab98a0926b2149c64a557594123092a99c74f10f220a42fd90b923aa4eec25581d1047e08341248143137153466678c491412149c3f6cc930bf6188a1fec3fd073213c4a9983f30fda17943a791370a3e1cb44409359107e53442fd9573941229cc0a18249139954ce0528089125254caab1c4ab0a46136aaabc5fb25ee42e258ccb190da21b4c3668b1aa1bf016486f55558b72565aa99d09d14e6197410591312a1f1ab414954ed8d4e1d2aa68d13709e2147c31187ed8b4a15943f6856ca7d3148c8494c2b8e7e0acc31986a90d192cde59b86df185517263968cb91686327c3a683f90da6172422084512bae30dc43f84ab10224fa42928cba8b9332e45a186d307f21d3464f83fd0e5a32ec2e495d7186e21fc25588572796510465a45c9997632e45a186d30e9a44dc278944114e6147c3788cb504161b8c2e447898e7e1e22995c3c51799427639086390c6e55542b54f4f88ae113c29f95fb0b764c1c09d8f470e7200d41c987269e8f18e4319940c988f1cec2e0874a8b93172443f87670e0a1a5c5e3d5910cb9172e28885328b93172c84e85c91e8d172e2e385cb1e9d29ce2b6856b0e924caa409c8130e09289e36686d31681282629f85bb0ac92766348868d0faf146c23943fd811e0ff428a94710c2a1c5606b823d22810ff61cc90c92252009c38a83fd2bf61f5426584cd01b2142c019801f087610f421795570ad657142e0928116aa2ce459895a3163a17ec2938efc87fb1c54864912907fa1d3439684a907f21b4cafd87d50996145ca8b95d70fad1f5622887d50cba1d24ab185650ada13cc3f6c20b2b251f6617795d28faf21fc43c885710521f5c9e58ca5217232423ebcca92172325238ac71507f91f5639095dc8e2b1c545a147cd83a2174a38ad0c90f9a32ec1e28bd90e9a0fe439686d310fe1f3c42e82ef10f220a43ae87db09520e3438a83e7073a074438b85d3193d1f3686483cd2bae277c22887c98b8257c23d4c3cd13b11c5639d838d07f253b41b1912909520ffc20295192a2e1ea421187eb10a61c523d4c12706c61b4c11f821301220c943e488510e2b4f2c65a471186c61f343f6885d064a0bbc04883e104260ffc11f842287fb2d4c1fe8c47178e31d465c85ed1412330c6628ccf0e2a1ea4386870f0e2229cc097839d078a1f5c3ec8be51092207439d864d0aae1a5ca7047a994121cb42f6887f0f9e217417794b70e5a17b443783c5108e22043d481d10bb21f5451395c50c56111c32847d5825e080238ac5ed14121cb4539812f297221bc3ea884710320e749b593330e2a1c5c32685570d2e16943a590fb0e723242a5cc74f194d4ec6396886f10fe1f543e7839d064602449d853df8b7e4f1635590faa6c708fc1064bc787fa32e463a8bc72a1e10ec97a94d1188e4f125e3d4d119720ff463a93df03ca4da4a5c95730972177439283e32bb60d4400e80252a664f6c9b1820d080e049c5e39333103e1f6cac453df87fa311c65c8c75278b4f142238cc4a78b311c661960099b71a5c3a54c47aaea28249ef842f08821cb42548cdb16324f14264850b188e32e266dd57527be0ff427084551972558463a85ed1412110439696012ae6056c53994f1025e16cc66d931aac0317b465395ff8b6657baafcc6ad0e9555d69ef842f07fa543caca8cb92ac2534462d9575199d57be3a795b0aaeb10bc26785170192036c89483772a2e2d4c270872d06c653c46658cf90d3a4c7aa87c4cd04de52e29efd5612bde32e4afc83fd18ea)))) (q (q (ReplayFast.packedGroup 6 0x2f1e39c943d0e4d2e2e2d98af496530fd459c4b1787ea2ca257ac72b070e2cdc440881d0ab62a2609383a089b72e5c5c784d116d22dec2688af50b66136a399c3990e652a1e41f886a94f758140278210944f148caaa477f8e9a21e4428884110c61dfc255852727960f5c98f8367150d1dfea998b172a6229ea399c16715121ccc0f295950bf2058cad28c128e670fcc5448a2702ce45143998b8b0efe2da49d58b3716322f1c396924d095621a41e28443177d49361e28bb2978f31dc9268c4a9253110c9ce4733a28a2cdc513872d02ce24a458c8b69108221e44318851178e5854a728b190a761ccc1e28be28e671cb443c88510e660dfcab9473390f22144399957397ce584c5d94bc782ce4fa40e88bc6a9cb30b46548ca51672149c37195fc978f2cdc58c8b691082218c5e38ca9194a56c459c4bc7966e2c64440882f1082218cab995eb218a3114ad88b1c92532a24513892902ce565c5e383fd01162cdc3968027088253946548ca518ba2ce429483630d3a17b498f54e58e5a179442088632bfe53866398b272b6231da494d1451512289c1fe838d1116009c2209597166e1cb40b394e118ba24a42f695dd29c953862f2957329c257ba013d597004e577432e54e18e765382ab9cc7318ee1a74b0854e58e761974ae284410a6e53849ce53ab878a2f3a8a2ca89144e059cb0b8b8b0efe2c6462d8b3729c91dfe39b94230c66565cad2865d22a6077422693ab2ae61dfc13091f70d192e2e39b8167171618ccae2816726112e2e1c6888b284618ccacb865d089a2e2c9d583072ae61dfc13084052b452f1e5e395a5089a4512b0bc72d02ce0ff4a94cc5b2a5156c634e9532a9cb31d46248ca7249b110c2d995b095130fcc35694e515120794aca94f10e2a4ca439285e10a2a132400f924cac2b307c62e8c7318ee584e25593caa9731d3458c8881105e210443196112bd654cca5c55eb9896431465454e58d5a2a240f29595249a0294a729231041d4ca61f3932907c553e611795ea95132a2435386ad0d2e289c0b383fd0e9a1cb4a7c85ed1082218cb098b55151a54c45a756138e9a1cb42f6884110c654cca8355318dc654c2a7cc72d29f25846593874d1082218c6398c770dc6583e1b18706a9f317941e58ab4a9e307949f44a898d5a0dcc513872d02ce1d2463a960f29e253e4544560f96a6333c1b185b319f553c62f6869729e153e636c94f8a9e321044318b5329e20f5c6674861909e2182b05c6ad2c062cfc6198cb715a20d84b054a27944e0f145ec93e9871a44ba609d3e9182558362f98c34ac171a5c292931eaba71b8c65a514581a2034c2089144ab4b2f1c22a91532ba531561b183671505289e0f28c5503a21cb40b383f3144e580c5b48881105e32e46338c37218a327aac1c34707c1289e1f981e518aa1cb4ad2960b1972289c420875d1102218c3e8882f197607940e88b43193e0d8c96f84a92b061acc42e55838db21c2428f958309dd56960f295a52c17059c6335609ac0a013410856078a2a1322ad3c443226952d62a389d898274f4498485e096d3569c60944db8a76581c26d48118a7612ac2d984db8886148c2aa84db1022206a57ad4b516d22bd2b03c4ab174d217e29d885eac0b083410880f7015952e658e8b39218b14ec8624c9b803a00cc22d4c558e9e1d3464d4c1398aa17bc2f28c1298ab30542f48c54a69b18cc9a64b378e9a52e2588cb370da21b4c5885603ac061b443698b12ac0730cc36f8b3eac03110c61b55dd8c7218dcab955d3a7d2197422691312ae54eae35494232755539605294e4ab471cf4348868d225211c49425597803e029422a8f4e8eff1dfc149954187260f82a1ec1e103ba079404586390c6e4444a1e9572a7d31c8c31c95daa28b0f8c1f29145072623529d5c2772ae5069e0d38d3e8e2b032c38a52f78a2a185a8b3c363263d454e044808f0182033c9d5514581160084ac850918bce4512754d0a11f2e187c8554b8b9d5255cc011855117153aa601785510b913456aa883e0971717243d2911100c6019406986f70d292d8e2f685e518b92356aee957291a711cc347488b811600acaed47d5820a459a313c5e51749009e06180d5004e0c7629984e8860f4b8c06983072ae5059e4c7831d08a214ac22792f7099a115c0b386270a7e45442dd8fd50e721724ab988d311b62364466888b11a214a42dc84ab2121189e18e84510a562c6497b8457089e059c3078b971752427429481631a2a189c3ea909f0aba158c9d08ea92ae600bc31c95c503123bf40c9899a8c4f2d8c5c581430b82454c2b381d10a6e565c41d8627047e084c9c980f5039d234e46a88d32ae54bde2a090c903ca178428a890ca2a7050c8a993930421424e0e8912e974b47542fd92f695d30fd45744b8d8c621b8c35b4b8b8e9e1d345c5431d863a150446790c903ca178438a85151412185a539c6910d160ac437b431d863a263e1c3890b829e0e8218ec7c91412059c5cb831d0fab16e42d6898e863b29cc0b38a090faa2e5c84e816316c6525458c87c9121614ac5c6856b029a2ea429490650c463454240849b107641fc6e988410b4248ac03b80ff2126393c80c84d7063a2ba25c6d09d0e4a150c266912f0116574c5c686a515352e365b58b8d174a12ac9f44a7382ce28243ea8b97213a242c2958a731752) (q (ReplayFast.packedGroup 6 0xf345c7482d87ea455c62e85ed0d6f21043ae87eb0fa22bd225cccc30d9a1b4c3678b46836306c40e88163166e009425c8cc71692323465183f523aa17944168831105e1f3c3f888810e5a2e7c8ac8af50492279225cc6b722b21ca40d881d102c62cdc86883f5194e32a491184b8a1a32cc459c8af90bca43448ea4ca7a2b20fd49d885ed0bca317465381430f924da431784410e4a4b8432853b187ea1ca459b887910524ec45c791d5170d4ec63948b5923aa1c546494b598e52329c38ac69f2b5d1ade0d8872903a2058c59b93e927621adc1f98b590bca1c525accb3710f220a41e284b906c62d6491fd23f07fe0f34af989aaa7d32cc459c898b0b5e17948ea85fb04924e229d8c3870e520fd49b185ed0bca242c62e536390fe210443c87cf0fd620a425c8af516b309244ea91d513992bd61b1842315ea217225ccca923aa32520d8c025097254a425c81b102c600948ac8b37173e331c5a48ca30e5a0d8c2f283c517be0e3439d95f31e6a0ffc0a19363247d12e6012950f09711f662f68b1e89731ca40d8915902c62cdc25c83f30fb20ffcaf983e307ca1c941be82ef16b24ec42f685e518ba4da60a191418b82159a5acc729166e2bfc5988b390a7a1cd42f2945f0c5e2d4a3ecd3e907e62cdc1e28729179e2f9c57f85e506c621fc91f87cf047e0c94048820e89732cdcaf88ba717522be45c395df06c62e2c420881d0fd612e4108820d012208fc19087d9084512e6093814326662dea0d8c025097244bc1c68387036112e6012950f225e0e1caba84b9024e0df40b18b3716b21ade4cd8b870b5e1ada25cc20d097253425acc3f30e521c542f2952a8e2b0f344ea46b78e524274af88ba91336577c1248fc28973035c1179140836306c45ac426f879a0f141e5896c83ab18bc35b41b1879a27920b1c1e502c6075439c93a726d2151c306860b0bc24e2cab884c9070e0e341ca801f085e5794b028a09018e056405685bf041e06c42cf41d583ca54c438e87250a9e576c1f3801d2272581413787150c2e4ca406480ad078221cc107416383ca12e439c93a726d2151c30685f90bc2058c25e938b071a554405295e529ca0754107538ba716576a25cc1e52b2612e2137c1e504de177aa98c1e525ea178438a92f6aa53330c36686d3168d543e3678cc2a9e31d3488593e0a9cb04fc052821086430fd41b18320897307942f092f509721c5430b54e18bda179462b54bd8bda17945b854b988965542a1ec5292aa92d665ac83c913295096432870aa83f14a4a0f44eb8a3e13aa970c8470e2149361fa8b34a477019491d516d8d364cd25d7c3c5175d42461fa93ba90af12ac224945d2122206c0e8885725c20f9a4e0cab907a227028a2c82110f12ed61e28bb4951314f454450cf8e6a433a882d4bd2b092ba61f98ae89e6b576c1f3802f1e694316956847a9e6b00cc2a8938c9d731ca4ab44e47aa4e194a609c59d0b3e146430a4bc78886418c82f84d51c8d2e96106820f00960562399c8111371059e32e805505250096012873302ce2e945bd4025974a1ccc0128b9689b7032430b4025804a07943998ba5178e56542fc81632b4a1a9c3a486ad09b52f1e5d2802503ca059caca871529e24ca4392871f07260e542f085150992185c00f960502b216fca87874a974b00940f2802697171d3436995aa967f03642964b29870e0fd443c88292126431258bca870c452c4639585b52bc12bd61ff82ef25c920e641c942495130fd488249cb895245b2483c54921a923561b183f5120d222e5448f348997145426548678a921c9a32bc44109d10c1e5448556804b009435386ad0e66059c18387490cae2e5a3bfc36310cd195e5bd84db86e61bc45d38af917522e8c2d983630dc64082183c025070e0a4418387430742195c13e865b225e082c393956509e10c1e0b3830718ce0c1c0128b1902ce2da434b8b370e56136c5998c27193a0fd4292916689b72cdc012816716d20c1c39584db004e07448ac8c3713be580425585b72121136e59f83f52c150c1e01281670d4e0c1c63a94e12a6e5852183c167004e07445b480250d4e1ab434b872b060e2ca458c94b92a510c1e3958b19166e2c5c6258b1d18920fd43bf4027870e44ba012c73309b6565c8a98027089a00945cb84db2b2e454c013844d004a1ccc0b38b7b09b6565c8a98027089a00942208733171e17b439985b32be20ff4af74025860e0e1c97283e7046a078401244db89b630dc0b384db183e136c61684db0e662db459b84db02ce2da42d9872b22b2222c58c8b1d184a26e41fa85fb04924eea26dc73302ce136c1c3912f03a2222c46a8c6709a2580c8ac816716d22cdc5888b330886272c1fa8af496231344b01853b0886272c848939d09560fd459f49cb8b5216dc4e548d589a2059c39984db11160e1c89781d122b22da45888bc70a462e92445c387052244bc0ee81e111162e2c012d0d5004a3ae446a4ba593762e9462949bb8b5a16e44dd4bc79622059c268873309b60e1c89781d116d22cdc58b4b8b8a922f1a46ac387111600d446a80d308224b9258bc53b0e56134422185b30aaa424440e8b19095622041fa8b529623059c62e84d11622059c39984db070e0a4489781dd03c245645b484430a4616cc5c593090a562f1c30785c3030e2c5c77d9063213e116c2bb842d20f9) (ReplayFast.packedGroup 6 0x1d6c408885f07ea2ccc5a087118a761c42417c7290e9a1b3c43f884929b51c46367869f088e16dcae045d38d9e1a841b3948d1c3516ae64f8c3710ae319a013c1630362009c44585ab0e220e34367874d0e52327c64495d7186e14f443c84ab1052174a388c1b1004e20ba2d5c1b1004e16ac388882e92170f344ee4711871a2d0c5cb8cbb0d72050c38846b9879a277a2e9c5d32b661ae2445c3f315e120be5ec83c5172d16ae01381630c5e1b3c3a68729036220bc2d5837d071a222c59a95e915d120be0d88b428b5706c40b180270b561cec79a81d116a62caa2d5c7290d9e0fd43a6888b168a2cd45c58879105e214448589cf03a216aa4e7c6cf1e6a0f9c39b82ef144e0752485d32b171116ae27592de804f0e1c4858027070e45640b1872903622da42d583f5139e1cecab4869715e516ae5998b130b562c824e7c1b102c6456401386cf0e522da43a683f510fe1f3c42087eb19762bd44e783f5079206b40d18bd5176d273e5b4874d139e26fc59489b0804f0e1c485816303622d5c0138b4296af0e1c8ac80250e7657cc2038f350742078402881870782485c16e8af38b861d2a013c1b102c6456401381d115e52d4e5a98c9e95e72cac5798b538bce319a595c6cf0e9a1ca45c5882f197613ac63392df193d16ae59589830b56215a5a2cbd7078a2e52388c3f50d9e1c44423869f1c352cd6ad485e72655222e4458b72963b02941094af3979a0f244e74ae997122d5c5bf8af116e614ec8674a27aba632ea445c3c5176d217e1fa898290230fd459047158b66507a2d7c80310950c1e2dd9306836300940b18b3703620c1caf685af0e2a328c42f9105187e33145cf872d1022289c636915113c9217e65195ed070e45648ab8cc5111631b238ad5ed220a0fcc92683f515e62c545a2915710222c8a2d7c163004a06c41838715194616bc61f8cc5191a2e7c29e85fb0e5a434a2d7c02502c606c41838ca322b230fc6628c8d13ca12ac2fd82490b5d20b61fa8af28e2b009418383f516910c7e2df874a860f20b40d88025220a0c7c183816310be1c52544c447183d1c5688287150e6617943948b3710fe21246678869888a4d9a399c3f32be11c568828ae90bca1ca459b887f109221e44148b6d0e2a309462491d5078a4d9c0e88bb308820e3439d87c91e690c1e18f8025036244140b18b37105a21a48ab85e522b2312c18389ef0e662722183d157070e2a241838b529513179439483f5144d21a68ac838710d116be2f285af271242e2434c7290e2a21a44f7898b15122732434c5e50e52092443485fb0b5e4eec31283f510762d4c41593b690d3324c59883f5297e242c62947158bca309458e89b90bf61c52416c31f02c632a238ac2490b5e424218fc025036244140b18b37105a2d6418f8729220a2cdc38a8b1d16a62be425583f310d211042248a09164d1c562f28729220a2cdc1b183f50e2a3124293869f263d1c562f28729220a0fd438a8729166e2db42558869297e11045048b7a863f1ca418f8b1d16a62cc459a8af8863f1794394836307ea1d7443c87d11052315c6538ba71926475418f83c503a20bbc9448be4994f0d8c2f2872907ea21e441484ab217221a4a5f8b870882314c3e483c5139a092491f4c5796da30948ea885d078a0744177928917652d660b181b1105a575c59c8b59171d2cd629e85fb07e6434a416c729004a06c48828163166a455c5b4915722b20e1c3948b37105a315c58e8b5313160c1e1838b2698af0fd4420875d0fd61f4457a8249137227bc59489c8905b456459c89d5049220b259ad159004a06c48828163166e575c59a8c57163a2d4c598898b0a4e12ac2d7955698af0e1c59b83f521264d8a59acc7f1672275461683f5049216bc35bc52726b10c1e2da8856836300941838cc7060e009425c81b102c62cdc35b8b3522a253842df8739198a2d245cf872d18ae1b8c66083cb0e961aac56e4c5787ea2104431836319b61c1a59ac6b7060e00944e8c9e511ab0f345cf46b7860e009425c81b102c62cdc8ac915729c21adc6368cc522b20e1c445c72b169227945c5881d11151adea708b3513a2315c1fa82490e561ada183c025097206c40b1830710bf1ca459b8ca916aa333c2f283f510fe21249b384411412118e2238c76863318bc383831908c60752183c729004a12e40d88163166e0c1c8ac915110be2d4c59c8af9164e17941f9887f1092535a42fd1510b7e4564394873909722cdc1fa8363194e17943ae887910fe1f443ed882910924344911885d064a0f149b582ef01224b840e8885f25be17e42758ccb17ca0e340be91690e9619ec2cd44eb89520d8c1fa87290eba1f44192809110ba21fc42493670d66110427588d4a5c30f9c108837d2b71488ea6b8ba6a1a32dec63a8cdb2b8d329e5c78c5d0bda2d62183c729004a12e40d88163166e329c2f2830721a2262c57c83f3287943460b18025097206c465385e50e522cdc1fa884110c61a7ca994cc3ab322dea190c7390a7e28247ea814d29724e2a183c163004a12e40d88ca70bca2cdc8ab830722ae2c9c9ec898b22ae2c9c2da8249107614a43144307870e179439483f510821d7443c87eb0fa220a457a823f0492272429d830710be07441f3820f05de024419043078e5221bc40c861d060d329e3948b3716722754124882d1063))) (q (ReplayFast.packedGroup 6 0x586e2a4843ea97f0e3427548678e82219a148c291297d5866a4f9617845e4ca2b0ac2932c270984275534f870a4d3a573c3eb15cd584622884f2981f1d443a68c0e98071d3c3a88c02ac17113c2a1856a910b1cf44425603811602341f35601983e319c2f98c36abff103410755d3811e574a8b1c14122c557f611e83e2abe717b455e55f18a1e185aaf6c5ed0c5152d631b844d0cb90dc606180d306e14f9638e94b4a123078c8484c9d8a8e4f92469cc9d11a5498606d9260967f031459f55eb8466061aaf2c0550cb9498606483708083010493055e184c60c4a0b3c72304ca059aaefc23302360612aeec23508194b6601792d8aba710bc01a55cd81b60c32ae3c10d02d556e635982f8ab6710ec26355af829e15acad5c725074156961e083bd0472061a137c63504dd241eabd94b7120d2f3639287231799568e39085e095eb031457a559982fa13ac985959786aa0aeaacad2f70bc1564e28c8474ab0b15dc473557b870a4f928bec19b22f946d68da83baaae7367c8048483201955a62408dc2aacb152c09255578a9e078caab96070bc1555e2ed85dd0992078c88841df8c1a077c2ee54bfa1aa51f4a5f55478e7e508c3935539a8fa1c9aa9bd47d266154d6216947caa6310041788be4aa572a8c2008aa4aa534ae40e24b5396c62d4aa87c3c12a0b047c39354e5818e031420754bf82720e82a5cd08b11324292a5bc7411109523609c8034a8fb0e241c58034a8470e3ca11545f81b211d22c5c58b0b021c9aa1dcb43167217ec598426f84de1b12a11c3910069507e287852ca82b0d5c15d435f86860d7aa02c2090416073a9f4c05b28754ede12485ef276d424e84994d0a76f148c3144c1f8bda17bc60f53b18e82152c1c88726a73316cc2d68b6ea71342f401a813b0acd4d8e1098211049a1032995c17d2afa166c2a48474a61b029c27752e182fa0eea96fc72507794b6e29290b0a51b105c20c8f62935b10044d6524d879a2a6a4ddc5b3137548fe4ea85fb13993d967b2841708423dd27b2d00108323d92911cc650b52321a8eac1df0bc1368e0c1930c9afb148c62542cd9b460b5c16982cd1af9434e39d90d2822f045c08c8726a2d3032406c8258a1a70e441de50d1849e54d2867c22f081d42e61088fd525b9424e118820c9fab083c0df82109e6b1cec3a583bb036a06e41064813aa0a2a6a137c63504de09ec141865d00aa1b242178517011e204c79a8fd50c6a1cdc37794230e4e00d408b9415024208442ee823125b53f5631a86c904de197402a828304f6204c2178f350a2e023c37c80d301ae00d40f185dd0c2e1ce43938117063e5342409c42f0a2e023c2639405278e0d341bc80c3020600d499e8115041d09be32d94410c6a1b2428b86f9051e09ec31a86c90a2e023c37080d3018e035c1a6826f098a00d43a481e30a9e1d0c2ee94770e4e185c26ec11d0b3d09be1978091278e14c432d828d050618d436484a904de131c21d86970e9215945b490931faa42e426e83cb1561137629386d7102613727eaccbb0e5a301c56a8c370ea20fb41b385251fa942e665d8c771896386e2918e1aa1272e5c5b68a9b17522dec294836708864022848c54f0bb93f5636b931e9e6b145c047871d0a9e00d406994230df109be31a83050d8a09bc0f294b707ca0d6411e928c9c37110c69fc5b320c509be31a83050d8a1b2428b8fd5098e10ec217865d1c360a34141801f0b423cd438f94410e921be4872924f0aca031c06b832f07ca01e430a8209041616649a281cf0b6234fc137899a9fab18d418286c9011e1b14053828f278e12fc1a6828304f60de40618103006a07841074f3587ce0f840ee91f69c370c141c6934f249e0f822d8c5b10b6e16a44e645b198a616c44e44cdb87f244325dacbb516dd329e22394f0993b1cf43464c93a5c64b9263eceeb1a9612247734c578b3e4a6c2cc4c2583ca17825eac0c7018a10425e6c43f2aa12e2e2168476971347ac1764b598a7614e463e4b578a722afa59ac34b08212cae3a68c74965315249f9843e8cd31b8c3344b1396f60f145df4af581921862013c6990dc6009a265c4cb2a8d2bc62f68b7a95d31c0c1b549cf815a083a485c73d0e4e21a631e947c90bf18fc156869090af579c01a4855889615aa428c033052d20be09384410ad91f3e13a8285006916ae208835906aa1a3a275c74122d10c862a4863d2b990c662249579273107562a4934e8363549ca2e40278dba1ca4ab48319004e218a0b1c85503a9009e4228e1a804b06c40128caf036232e42758321004e058c0d8888b0b56575c50484410d9e1d34394957b10fd16ae394888b0e9a1b3c5b4887f1092536c4348c1489d70c84013816303620e1c8ac91570b562ccc589898309d62c822d5cb69070e1ce439483f52ad21a5c3a585a50b5513ae2db8856864313ac0d8888b004e058c1908b950f9e31948a8890a8f9f1f3c64e432189d6009c39c81630c5e1b3c0d8882f22a214fc2dd8a091faa55d497785670882112c09d832104161e94513874b0d2e4f84421884510a2218c35a87050952147c277482f91162d4c394869f2ad120462dd874a8f9f179c41744eb804e058c0d8915922ae20442758b3316822c844c185e70e2113ae65d8c9f22ae2d4c394874d0d9e21fc3e7887910520e1c275885d05de0f9ca9c8c669023) (q (ReplayFast.packedGroup 6 0x24c34b8095019616ac06780cd0e7e0ed496140958cbe24940478089005a00640458d411a4635546a785cd0a0a088c2158095095e202440587f70f3a11a4a008571090234cc6a98d4b0ac6117a04ac08f1a9e0224691802d0032134426b845d1a95024e49297011a8d005e10f8111085613fc2bb85cd25a2221c43b87f50ff21e64403911727fa0764257816b05e60bd40498095002d351e067802d0cbe03340658021011e022400c808d0056022c34b9283250a47a4ac8868f05720b641978d471b2236c46cc86ff1185351e4988d4711f654c44634d47811e02340458d5d1b2a351c6cb8111074e4b42b80c737019a03040448019011a00ac34b96ff06f20cbc14b56ff85661a4439183bca62b02340459314a413221c90493fcadfb04449688d969187230c4a582f111f15ade2a385e2924b022c6b0808d1b26023c6df80cf019a032c94291e90bbe372436396b70d662492b7dcdc90cc6360ab7cc9370d3e250ab7bc03300620e5ab7ac0312de71534b57c5e12d5e176ab78c5f10bda291252bca570be2327ab77c08d011e489207cc0f9015551669ec9458addb14a45c253d38bae43f292ed1fb0d1914be02a925d08bd137e36d84df27a6194a271c4e301f6142c2975183a306192ab75c76b00d95ba63168f0aa9e31b3ca78523fa47e277ab73c63b0d895b96182830b052d5b8634a96e1075e1c9ab71c583220d5b861aa93feadbf045c01a56dd8a82159ca40c5e12902176ab6dd38d061d495600e9254adb3149438556d7892a402ab25c4510ac957f6b258034a6ef14749bb55b38daa0b44a12d4250ca552ee26094ba9f4708dcafe4e2d8a8e56ca334c69d0cd100267df8fc71f46002471656d5867e0cec1998fa8ada714fcb1ec74102fa167a021c0432c795b460298564a287362c29c9142ad9f05f40e5558bab160f9ab66c72b0e5a2632b65c11502321772704c1ff03ee3822b64c34105494b7e38e92dead8f0b6c13083b506aa0ae283dc35306293f2628684789f7b1114a304f118e5617d44204e219c423ef43308fc89c431994331907a9c1f383c0fe81f71c41383e70781ff1e2139a67348df29cc339846f4526d8dee49b437c4e6f9bf239bc0fc8e829ce7399c0fc8e7a9cd339f40fc8e689cc339840fc8e72ad8b037401582b8ad870d6437b41ad832e06a40d68d52ad830b1cb3456bf805e054ab5ec02d08b95aee9c6830cad7308d41ee92b2ad6f37142e68dbead6b17140f656b388661172b58c11f03195aa600d96a8ad5f08dc0f54e57834608fc4768e56ad5b015401a844f2d215aae32c9690ad5300c422e47c19bde378c6f28de90f8237aab53c03300620e5c9095677875259daab1c0470cba0a62536c69f14d92f365e683e0a4b703c492d5561aac65582b52c269069e0ae2b51c11300ea0612a68d4d1045a0832af5c11b2bd5449e022912682b301140ac56a181fa096293bc18b0312031493b569f8a2610d423d569d870a01441d0569b801e00548d55699ad32298412089dead330924123896aa3e70d348f990e4ad2f1424375569582260622b49c17d03994c662fd9318ad23015414d568f8be24eeab46c2b101b95a2ea3e8035026a0e82b44c63d08de1a42b09c3852c265662b43c14f22bd581e39085dd0bc210f4b0355118e4a1c7c2ce51a3a17a1592556c4c50bb51ad6a8886b490270154ae9480d80c2564408d80348fe71b5c55647bd90260f2c1e38b5a86134b4c286859885f70c2417f802485f308ac04581052345027611581ea80131acc19c850309aa002418d8007000a12c417c87c51019002626a831b0d660ce40798503001202743ba87bd0fe60bec0e984b2ad0b0a4c8aa913aad070b6cb40c26105714836080805f047a4832a25c43522524d5431d847aa59f02341a780dc84e30c4418682710d85494611392509107512c9678882a83f0404a0f54c98d7e5322aa9c6350d89207eaa9881eacff1f743ff567d8c764ba2b3dc38d078159e60768628acef0e9c7d656758906419a764c3a7074a3b22b39c5f50ab559c6391871b078159be97483052b9d59b63439414acd7457c14c420187ee0802757c2211d5d47061d491c0ab8f0644ae355c3814e13c2adbd5b72b8556fe1f995bea7c31b3c9f04873822621ca7d3c0331f4d504621d9410802f016400b460180b218027e1c7291f85461602c9184a35f199c9c191af0549571e10c95c6acd31edc3b8806d000a0a8a473c08311cd599e02387e8accb06d4aef4e658e5239928a4c2412291598e3ee95a78be6569ab30c38b0741597e08291ccacbb0fd41b18422a29317ac29d812b0aae45241f85377869a4ddab2dc2470be21892b2cc0c701921bdab2bc0d701b21bdab2ac089011e13c2ab4d4351b7255a46ec5653830242bab28c1812c9f167cac9859cac9b06041e0564ba84652dab24c1750781591e1579544ac8b05f4abe87252615590e1ea85cd11ed590638e871f024958fe39f82b313b158f607a80acac7718dc227865cac7343d4109528da51a3ffc2108f72abff031412795feabdf179caf756378e461c6c1df563582f2103ab19c6850e4d58c611e840eac5f433c0e2562d8e7e1a42b15c10105d958a615d83baac4f4e840a19574a9ef031ca7b562584561032b11c213041e045496e562180a60562b0fc3910819555e9d395570069587601a81e12b21) (ReplayFast.packedGroup 6 0x1ba4303883310b1364e0808d918a1a14ca6c7c0090dfa1bfc6fb8ded069621f2338c667084e141c234466b8ce219aa6c2c09f042535ee6bd8db90912418a6bdc47d09063742614d15f17d701440aa4a37936628dc6148c1722922faa6b4c3eb26753576606840117c5351e5ef84011811350e2c3857f0e4d350657f8401161926b64d689aa9a7334e46ba819b1d7534e60d78d4295d723644e445978b2e1c9a503d4232615280e0bd81ca92f725ec5758a07025a280a575c12902562baa4bdc98112ae04bc4bd4d378d0e4dca69ac1a903363ad2574d3611d3d135e5748ea709ae37da574c4d909a637d24aad3390391253e00f8474924704348c2491f80a6056a47fc04900f1238e1fb88e291f73b249df48f787ce08d41f048d9aa06567c50e416782ce0a52468c8d911a123b62f685f113ed2366124824113f923464b8824712a9233630a87ed01b9232e09081ea918f2efc2008bfa91832ffc2008bca917f23b472b891e9157122423e8dbc9153411420c8f90914f124c83e48a58b7e183a451d3d108b1228600e803308bd227e6e9848f20fd0fbe0a793a080bb017446583ef117d22260a093a08e23032c06082568d6f17bc35b43e591a2227c46688d909560f92298ce171cdd0fe645b96ef11650f960478089011638941f28f1503fe384a1f2c08f0112022c7128e6a83431144b2a40938e9e1d4447b407f80fe24042f288fe80ff17a42f7892280bb0fb41fc88c08043061c1df4009801200b401480190056503400480cf005a1a5c39b847300420c7caba4021819e00b400484730e6e1a5c18f80cf005a002423987370d2e2044067802d001211cc34b802100ba241415985310b120eea02ec021019e00b4004847300ba032c0148185003205540608257019e023c045853301264c54143827f25064774adb88c700fe222445088ab1152229c38888a2812700640148155018201dc044808b111e024c2508df71cda3a040d091fc812702240458d351a6e348469c8d3d03f21c0c455405d819a032c20880190052055434b802100ba223c067802d001211ccac480930196030412b808f011643ec2c191dd2d320f9202ec0cd01820172010c5ab003200a40aa80c100120334044808d0d2e22f400c802d005200ac14b8f472dde1cdc06780cd0196008406086f70d1a457cb6245ab803203040668089011a00ac1bc832f05250f96047808b1cf23a1472f96431cfd024e06580c104ae02347058e7511120924452407f80fe382a004c3e50126002414385aa80bb09fc1bb400987ca4c5404980090d2e0174159928304fe253c47d80cd019610449cd8ae905e2231a574c08d091e3f924a9c71f0e461a2a49cc2b305d90f961f2809291e74a1436343e587ca23cc47043e5819a032c046808b05e610441f248f38d2e0334065840f11e61cecb7f89530d3a2522479c3c511e5249634b848f2899241639d874a8127024c00448c3819a0304044808d117b0de419747f59c3a07f478645d1819a032cb01840e8a630334065892481270b5c45e405d8e6e1fd200bc53d0ba100266a0805d1a8e005c45880cf019a5bbc37a91530056033415d80cf018214c400488b5128624bc48283670a4e367a004c0091ad2363a02ecd471a82024c00b80cf0196023c04591e905e62524b77828322a6033c0608531019a017437a808d118624e433082db1b2524e60468fed090e3fca461d6ef0d3a230a03fc8fb05e2253a02ec08b011e033c06686f505860304044807f011a454c29889491c423574b6a8009127235ec02e866509fe3c7c7178fd71f9e039418d822315d135ee044807f01163f1c7a28e4d211a420c02d80e50636088c2808ae8801302346ae808f1c42022404586630cc2002478d4d5d9aba198c3308f9e9abb3fb43328fa09a8f005c6ae8d469ad319946e44d5d819a03046adc28306ed353e0fe8e189a83024c00b869728565bbc06780cd0ded024e06080cd1a820ddc0494d419a82024c6a3c0cd01820de26a0c283002d34ce06680c106ed34c67088e688127024c06680cb0821238e2f894de8127005c4718d311292033400b96ef019e1bec01582c101265bea698d6ef019e0334691c6f72a2d024e332809291c7238cb778089011a0cbc4798953118e253c20083631a45238eac488e311620a1c9cf4d2385e23f6249ccfa90cca404a00bc939002d250638f94a49273030400c807912721cdc2d549398b561a5c16d87f4924b0bcc20748b181824a5a00bc0170b575be449f869912a50bce1c696028127033401582c1019e032c046808b1af6356c04986fb012a1c8ca3c8d7f07d20f5447d4093819a00ac160808f1b0a02340498d8f0cc21b1c4a04095811e023436440939af61acc6c74017819a032c046808b0126005c38f873f28f1005e3f685ab012a057c049865f124a0334065808f011a022c34b87f505e61a2c39087230c76168ca3c83a3056624e400b8dcd0aee247445886a11235005e044807f0116348c3598d311bbe005c6b44d23811a022cb7e8d5c927322dc49c86a112951fd606780cd25851fb6047808b0bbe033c065808f011647a2179c0cf019a023c0469284812b24940168019012a0bcc2d588cf0902117c6a545ab819e1fb2179c093019e032c34b82f3274e185217ac1f904950bce06780cb011e00a4045818d0c320ed4ad1962c812b))))) (q (q (q (ReplayFast.packedGroup 6 0x6a46f356c58a0e14242818df31bf65b8c6fa526fa31237b2910d221045e379c937819511623482910cdef24425b12b75d6eb1bcd5b16690819b1a4237bc1a292971bce08ac1188de51bf6142416c96d501d637b2937c8b104c208f46fd8509046a37940419353042a036406b8d2101d25b14ac2926f1be55c0e1d1970181ae5a02b7ec3a71bdd5bee20d8deeadf352dc23956eb883637b2b6ac111010608541d39184ad8b0cfc1a283391bd637bc6f69643a2ea101c9b8526f8106239c3c0856f007a49cc6f84e1180ae0d0c33191ab100a0014b754d9380ca002406e935706620d541a58deb1bd237b412f8e1105461eec3f384a124de37dc3598d931be9568e03c8d20ab3f146c23d559d84720632a81d1751bd9537e2478d20a98b0ccc19f8ded1bfe041c28891faa8ff03fc16f927aa6a3234c6f383b5252d48660819218a5770ed470e455180c60ecc3939213023e42f42a8520d85c64aea8b7c2e32233121c6fe4ddf91a6365a458c2df1bbd109e1aa810111a6379c10c88b122de01e49068df1003a37ec21382bb0aee197c88c816e9f43234c7d08de6a47b234c7eb522d874e378a910c2df29bd234ea81878381fa1e0c6fc81c323d51e0e91e8dfd0f06125c6f847838b4a1e0ca6288d31bee3c546f9842d278a4a92469c78301fa172a3c1d4c5058637a491e8dfd0012017c6ff8663244248b40248df90f06063c0db8de307524d4424e848b0f6e37dc6f9911721c251ec286842d0e7a234c2b787210e4605b4085947e8f0701243c15221a47a37f46f89221092e37e2910c1c3244154c68768deca98b48f46fe94c51bf212746fb849722de37c2a92c34d06f1541607e927aaa0703f402382db00f149ae935816ea9fb126c23a842d1be1537e20b8deca47b03f48754e11801219943318df3247a37fa6cacdff0e0213f4079865f0662036c2b78d951bc6016411288e91bd20d3c6f58e11270d23a61128059075a00348d991c3238a0044153400d801600344744d9588de3652a66c33106920d2c6f48def04be0eb4a52c2a70f224fe2a39cdff018e13f42848df721e637ea1afc50306bd51366f183b51bdd50c61da818d28030474a8253bf831e06540c28de29e8b15bc2bb8f44a7370d54017812127361c9ca5b873d05814e6e018802f06aa19fc16092a524ea53f29b0c78b26c20e8c1da8de3033605ba9b0d0c3217637cc33a877d891e37f22eac23d0d7e178430c459187ba1754032823d0a324d5c06f85911bda03fc690877d228f21c46f4477da1960dbcb5293970e7e0ebc34087268b230f742ea8519047a4d5c3be8df5220e175ca928591081a1b048a3477da7360f742ea8519047a4d5c06f835100b2021c27b8787101e1df46fc92570b0637c49b08473085212c4019939f8d620c523bec05907ba02340cc877d03ea4deca66933f003600c431d9546a73701649909593268637d40188df926f606640fa877ca6ef15bc9bb93510cc648bc6fe53778f6e445c1d4816ea6a30d0c1d482a4a6770044151533985861d8a95dc67b269611d2953c05f01fe037275ac3a3076a3ad46f15297883237ba901c4e10a5547f608391231bed47e63088dfaa3c737b4168823f00ce04240e780df018e51cc01b80051b92196ca0b8de904c20b74b3582b8a293021419e91b2a11b13e427b84fb09fa37cc6fa8dfb1bfe023cb4f93771c4237b27f9cff31a4213d40be908d1bee13e46f9913ba4e6448e24a8df0a11b3fcc69080b3017a13d40be8179031e1ec48468df28f630e8c9398fc908e637c432f873f255a00f41d98de905961ec286ec335067637b49018deaa11b141430b8dfa9fe705f40db8ff31bee3f5c6f783b1077242346f985071cd20d646ff508da55a43627f9c17d09f213dc6f991071be93f5e20c8de69f9f06e48f14fc7a4264d427d4c06300da00dc130803d006a484c6f84fa19bbe03fc8754f9f87ba5392705cf151bce11f46f884871c153d1e0dd8df89e8b06346f14f1f9bbe379a78dc26105b60aea734c5051cd237ea78ac489090a11f46908df9245a37c2786c2df2b3a01e2764c34706f13ad60cb91989d4f10a447f8df09d3f016c3c391ab101e005425a4e85810a50c26e4c215043a08646fd8dc91bc539fe152919b232e0004b7549479cea0d0c33385070dc20a7c2328047245e04046fe868f128e120424580771be237e491681bb1bce378c07782190752466a73ac2c9058e37f46908e6f245e37da737c4871bfa122469090eb01fa365a735c23d0a1e017c080935706b2440c04792849cd313fc27c8df51bee023c9064e5f8dfe198c16483351c5e0214041800d1bd6379489182a307ba0d4418b87bb06221f9c35886e49c5f0cd402d91ab0f0a0dac12e825f106a0c5c6f586e50f4e44ec35883d92bb5364e28980650dfe198c164833526ae37ac8db87bb0fce1b94358957109c237c424d8d931a413886118851900ca19cc6fe80091c424b4c06e8df701fa12846904e25a382378a710c3591c3b105c6f74e199bc64d7c8fc4e17a57637f2709c2db242d384641a86e89b9b08e46e6818b030a161400d8df9090a12346fb90dd1a4137366e68d21037606dc6fc8de708fe122c6f88e0b9bfa4a9c6efc4211bd9373611c848d091237e46fb8dc98b0a57c26cbc4211bcd36561a284fd08e611d42b785930b12197c6fd8df90452) (q (ReplayFast.packedGroup 6 0x11cc2c98de30b1a15bcac9865f11a6379c02f8013016e37dc59f91870cfa37f43368673222637fc1a188e711d216446f28def0586011c04583db00f2551c06384128cfb2cfc05b8df70a32234c6f38013001219f42c88331066a4a9c6f64591ab26197c28c84730ade164c6f182190f0637bc8c38e8511ce37ac2c88de4967f02dc6fb88d31bce146423985931bc608642b795930cbe02f427e8dff28ee37f433e83a924d51e0e1d6948b2d9119f61649530816f234c6f3851908e6164c6f182190ade564c32f805f0026040405b8dff28ee39ac6fe8def00120eb406e816f06a61e4c6f583758eca1f1a05bc8d31bce378c10c933926ed004e59f8d2111a6379c0098dfb047a4a5a009cb3f1a420314009818f23d5004e59f8d2111a6379c00983751bc5004e33e8df709f62cfc69088d31bce461c3c18df3002637a406c9265046a37bc1a083ad016e197c23c93210ade37d404391a0a4cb004c6f48b3f1a42499419a9530a4cb379404193530cfa37dc27d9187002637a410a83a923092cfe33e8df7230e1e0c6f980131bd2036424f8495094237e46f88dfd0c2649cc92b865f0ce615bc2c48dfb1bfe378c59f9707068623a44738def046a37920bfd4771bf902de0098de90cfa37dc8c380b7042a0d043c18df3075a23a48cd856f058605fa05bc67d1bee461c3c18df3002637a406c8087010602dc6fa8de5086a08cc11a8de31bde23a42b78472a47b16246f1518781da03c433c47838cfa37dc3c18fd7891234823c1c7831bc63f5c0dd91869faf19f46fb84851bf11e0e33e8df709f2004c6f482150f06379c0788fd70aee37ec11e82371bde37949a98341075a020c8c2818f032a34848c3c0c523d53f5e33e8df70f06379c07884f91fae37bc11a8de5230e065c4735187802637a419a8ded0cfa37dc24491d69faf19f46fb8489230d1e0e33e8df709f2004c6f48783045608c41178d211bca37ec6f780ed0aee42d233ecfd71bda19f48ebd0ed1a41461e91e8d209faf19f46ef8d20967f14149608df28cfb004c6f48fd71bde08e411a8b3f1bc6379433e911724c919f633e8dfd1fae37bc11e8dfb046a08bc6f380e9230e37cc9608de50106004c6f4805b042a475c05f52c18a1214046ff94171be9475e0098de901ae0cec19a92c0a30f3f5c6f782351bca020c1178de701d208f46fd82391bc62cfc33e8dfd002637a410a80d70a0a15dc9f495851bda0cec8eb8dea9faf461c6f1822d1fad505e21a9476a693106c6f35187ae0e004c6f483ad068208549a491871bce03a44385349802637a43c987650596004c6f483ad0cfa37f410a80d70d26481407592c19bd637b48ebc327258119f60098de9059e19f40748de7045a08ac1178de31bca37bc1d69707230e475c3c99117000a1d943b893490cbe5b2233ec67d1c23123c6f9467dae0e19f259fc22f0472379c0ca8de28cfb2cfc6fa8087002637a416794631bf6528c10a80d901a2032c7088dff094637e4b36849b00da37c401b800524e610b4870873d0afe197c33e87272356505caa8833b2d0737b49b88deaacdb021c0098de90ed61dbc3c5937d1bde08e411a8de324ca3792b21d38d0629528e0098de9059e02cca318dfb0a0237d459fc49b1be2138459f5463802637a410a823b047a08c46f194631bdd4a4618a84cf07a64a42a31d4a31bcd4d4606c80c50a6549be07780eb0cf3379c4698d208027004c33c8427884e348233cc0130cf2488616e8dfc8cf319e400980d901ae126c6f884a3091e37e46f986f30d0e49cc6ff85892442378a33cc013056619e469082dd1bfa126c6f884a1091e49bc6fb534980da03b424d848f1bee37c4937d0e11be5461e116822b1bc646646f248b188f237ca33cc013084f234c4588de68027004c1168de706eb08e494b4013ae12004a12ec67b0575004e6f180d71a425c1c12e80131bf2128c2468dfd281637ca1b0c19b1a410b4e0cb8de684bb379c1178def046237ec1158de504c259b46ff8509068a5b54075926e8027004c6ff82612cd9004e690819501d20854b62970300260004001918506720cfc94b8ded2c8637aa009c19500265c0c074821504ba01b4005918684bb5c1c02b8013042a03a4b81920722f637941a282351bdd05fe06c80c528c601e2009c0d705860974009968305860974009817f26a2378a12ec2c3018a063c12e807d1a410976b82817f858609740bf8d210336004a12ec2c3018a035c15c801d04ba063c8ca97071a41097616180d7057200740628079002505fe0bf82c3018a097433a867b1bfe37cc169818f00f90b4e28380c511fe37c41d1847d1bee109c91e8dee84bb37f4a3f82d31bd905fe16180c501ae4d22034c5071bfd004e06b970b1bfa4e14b858dfd1a42015c10a80c501ae197c33a867b0cf237fc6f985070026378c11c8233045a37bc6f28de7068a020c07484830eda1e146f891b9106a1ba403482b92d4a09746f582f7062e0d841ba8dec80d3034406582b5076605fc7e34013ae1637f433a8dff0cf637cc2838d212e025c346f985771bfe197c10a80c5074605bc3ca87fd08d201a40078013230a0ce419f8ded1d9237aab85c2d71a4159b606b82bb0cea59b4b858df2ae1b37ec11e8231252e379ab85cdfd29be5c26469947f1e3d1fe641987f8ae0f06a46f3822d0336378ab82cde3045a) (ReplayFast.packedGroup 6 0x379411083ff066237a4041811f023a0b7c014802f00263abc32f92b10cd637cc6fe912123fe37ac7eb85950d621afc6fd8df50a0a173474f51ff84420b7c085803104be0f5474291b703b613fc3d985c51bea46e426786b105f9448600982c9059e37b49538d208b2b3f5c35e86bf0e4e17842ca86189d5f1be412248598bba133a2cbd59f2672165a405c5932b3d1fe612287c30236379411083311bd2016c041811f023a0b7c01880bf0ff237ec40584f909ee37cc6fa859325625a7a405c031023a047c122811b1bca088404182df066237a402d87c3017e00a4011801309ea03743fc8dfb1bee4d7490796ea8ff314146f992b125491f0e01180290026037c8c380dd0a2237da122c11b1bca08841ff83311bd2047416f810b004600a401780131bfe1f0c06f918701ba37dc286850f0a1637cc6fd8df50cce17343fc85711bf2091442c880b2d2e447c302c6b11fae37aa122d1871bee143c6fd850b1bea1734059879d1066076430281f5048a44846f347f9a7061fe486047c39bfe046c6f28221066237a402d808305be1f0c9bb8785017e46cc3b288330fee3abc2b792a11be6199c234801523fd4a862b7811b1bca088401885930b1237ec6fc8607255237da757c11b1bca020c16f8221066237a402d93770f0a20d401892a11bf63abc33384771be53abe16f96970d623aba950c3311bd2046c6f2808304424ddc01892a11be6199ca3a939b9cea0b2c8eb8deca6ef047408d85090a0e140c6fd8df31bea44b4b4f47c39bfe0cc46f4805b023600c432f87c30e7a3abc9bb84fd0a0e37dc86c8df2a6ef1ac432f8dff1bca088404182df0f0a20d43754eaf823637941ff83311bd204740178fd71bd60e9475747c38cbe37fc08d8de504420ffc1988de900b6047c08e82df003600bc393863b0c663f5c6f5825f07aa1f0c17b831724423a141618296a443047408d80310a1213f42838dfb1bee37cc89690d88f87020c16f810b0f8646e43ce876d03b6141c28185c51be644a46fa4fd787c60c52757c7c70f6e1f8c757433180260cc40ba83b51bde105c20c8ded28da379a344d35d020e3c7a301d16f1fad0cc608f811d005e0b041988df30bab1a0434487268663047c08e802f05820cc415c458d891237da213c4b5067b0f4c9cf43318df60cf41988d20867b1194469858d1e3d0cc6247922085bf00a419880230026180c16f8dff005e175421382c10dda037433a8dfd067a37cc7d0c4870efb37dc08094de884f0b7c6ff833d1be6180c2ea810b0052004c1d18391084e197c33a867f0dda1bec6fe94b7023e153c6f186191bf64b446fa86bf1bd6121c9bb8df6884f0cf46f985d5066200bc15d8427270a1df216fc33d1be6180c2ea8331005e1b8419c8ded1f424b2c15d82df05c21df46904fa1868a37bc19880130822180c19f8deb0d820ce46f683451bde1b8419e8df30baa0edc9ca868b27363e84690539b8906521c6f8433d8c06175419e8df5283e37fc1a2939b1bdd507e018802f23b21a1c35d839129154e6e01483310046004c19e8df50a2603745ea833d1bea144c301833f1bd61b0401883912df10cf62ea941f07220cf46f783b528c64e6c6ff833f06725a0a9cdc0310d0e567c2a5939b02490cf61c886030baa00c41a2833d1bfe37ac34386bd291752dcacf5211804600a40809210a8c717548aa84a90062518c6ff86872549518e301801b005e1b8419f92fd1bd60c1414d541f8952180c2ea8331005e0b048ec92ca8c0717543018dff067e0ce46f58ded064e44e2301c6030a22146ca0bcdf7241337cc705c4891c163482301c5d5066200a401780130c060c546f583331bda4a9c69086f50cea1a1c8fcce111bf9180e014833100461754018801b2aa2180c37a86fb8cfe58ca301c03107a61754198810b0026047c2a781230a96378c2678de51bea1bec32f86871be648248fc45d58062006c01180291bd20d0419a833b1bde37b46f5941f2aa20f74a198de9067637ac1a08def283e0f7401880290046006caa89417068637fc01780130d7a180c6fd85d50a9654042ca81248bab17542a786188c0737a419d8deb068637fc35f8df50d620d046f7941f07ba37941e983351bda00a4a0b802326f2379c9bf8df7017a02e408580310c3e17349fe87a1101e20dc25a8603085615bc3eb8df2a83f37a400983411bde0cec9788deaa82f37a41a08def0662004c20783431bfe145c6fa851b1be610ac28e8dfb00460cec6f583351bda0d046f780bd021600c400d802907a655441ee8de50b9a4ff43d0880f096a1ac4a19537f868637fc009851121b94ddea62833b1bd14ce628b86bb26fd4b061a185770cce529294bc4fd0a0e140c6fb8df31bea023c43e51cd844a01648c3876b001620141a083371bd237b4a3f8d21239a4e52932c4190206379a8e6c687230312246f94fcf844a01648c38001000605a48cf9395091237cc3438dff1cd713f41a291b2967f016c12f8085230e0b2c1d29181240a37948e2937d229237ec10d82251bce378c08d8fcf0f1f127c6fc467d869a47322c8c1b90fa5163617582df0d1d0f6e19f95b8816f02dc1ed8dfd003e1e3c6ef8dec87b702dc2168df107b6124c6fb43db816e10b421a84f1283d02de28c805f0026564c23985831bf202dc6f4867b1bfa002424e8df702025a343b140b78a32))) (q (ReplayFast.packedGroup 6 0x4d546fe8df50dfe1acc372433d802a378c11282df021600c423d856f074e470a077c3570d0e03ba17ec015006200bc27a82f723b21a1c1c8956508f50bde27a8dff0a12140c6fd8df528964d54391912c848b00546f18225010a016416f879b0f3a467c05f805b1bd209141ab9472848b13d400a8de3021600c40118029005e004c06e80ef0d0e37fc27e8df726ba48446f3847328a23482077c2c108f60e8c2b793f880b71e7c3e2879b238a097c1d682f706ba0a8200ac2df021600c408d811d023e379404180ef067a00546ff834d06b20d4c1ab8ded1bde37ac6f4926f07aa016c21482451be6202c6fd85971bea4ff42809192848b03bc00a8dff069a37b41ab8de9058a0d646f783531bd64a4c07780151bfe0d5c6f4805b023637941ac8def06a637ac1ea825f069a37b4937833d01b6020c16f810b00621ecc8e291b90f3246cc17e81db09fe1ac4122442981de00546ff83571bd20d4c6f5825f069a37b493783591bde036c08d8de5023e047416f865f256219ac6f98dfd059247fc3dc82a2802b03bc00a8ded06960d1c1a48def1bd637a421487b30b2a197c1d287c68b2b10a43d980ef002a37b41a48de9069637bc1a38deb0b2a37cc1d290b28b2b03bc06d91e68853046c6f280ef002a37b41a58def068e37ac1ea83491bd2097c19e80db05be042c01891b90f320bf40ed86b10d6609162e284cf1be9005607780151bd20d5470e401581de031c00d801505860b1cad14015a4de0cf407780db0236379404182df006209146fd8509002a34840bb8df324fe49bc7428deb06a251d46f741779cde251c6fb4015867a016c08d8de501060b7c8d987f70f0a1d9400981771be6199ca09919b002a00141d1846922f615bc0c7818a82ef03bc06d811f023a00c40098177222649f46fe85890773128c6fc4177806205dc23942458062091427e85071bee1aec6f9424580b649bc19e80ef02363794041811f023a0b7c01887850eca09146f7833d0236379404180ef01b600c492f8df30cce51d2122d26f01b6031c1a88e5f1bd637f412f90eb282634841228df2867b03bc06d80c70236379408f811d0062008c01480bb0446085c1108dfb1bce37bc88188d326f20d546ff8d211bda37a416382451be61224198c5331bed09160098d930b2637f433b847a81df046c6f2803101de16546f982450446497c6fd42458052008c00980ef01ba0cf46f3935d077237fc90c8ded0e0213f421480df048a37bc1988de90236379404186091c5d0cf61dc8dff24420cf235dc59321b10cf608d8de5042e182419e8df5077237fc21480290046004c07780dd01be0cc46f4805b01060b7c0858031005e02fc3c2879d106a3a143758deb0d624a42304c5951be603bc018927e8b2b0cf46fa83b91bfe10a40148023002603bc06e80df048a37bc1988de900b6046c6f28083023e0b7c01886670a0e2b246f382170f0a165441a88590b231ac4375433d877237fc21480290046004c07780dd01be09146f783311bd2016c08d8de501060b7c085802f0a0616446f986671592379c10b80bf0f0a1654742879d106a37ec6f593fd067a1baa2c8c0ef006211cc1dc8dff0a0600a4011801301de037406f83311bd2016c08d8de50106047416f856f225a37ec11185cd017e20cc30443b981de1be4009811b023a047c1228def15960ee46fa865f256216446f943b98d761afc1dc8726959703bc37b4591885200a4011801301de037406f82451bde0cc46f4811b1bca0b7c08584ff0b2237ec2ca82171bce2b2678a935c8b2b020c8cd83a31b99164602d80830446466c05f83a30f3a104c1e993fc885300a407783311bd2047c08e8031224237f421491131be510a6014801301de0cc46f48e751bda4a9c25943b9877251e2077c3311bd210a4077939b1be503be21482c3066237a407785951bd613d4064805b0236379404182df0a32144c28d8dfb1bea37fc11185cd0f0e203c8928ea709670b2c6904429866237a407785951bd6097c27a805b02363794041811f05be16446f985190a26146c6fd85e31bea37fc11185cd0d661e1c8d584b3101e198c56584290d5a37f22c8c5910ff3382c6fb459181de16546f584f5019209146f783311bd2046c6f282df00521434914850f1be637fc6fd866704463a12077c3311bd2046c08f8013230e1f0c6fb850d0a1e142c6f985e3273603bc69080e91bce16442468df881df37948c38df70a1637d42878dfb0b9a14346ff80ef245e1a3a077c8d31bce03bc6f68de9230e37dc2868df30cce0b945644595823637942ca8223042e37ec6f385190a1e37cc302cf151bed165600d85950a26142c6f98df7019212242428d211e8e01da2cac11b1bca020c16f84f5066237a402d80bf0f3a1e1c4078427019209146f7810b003600bc6fa84b3062a0f4c9fe8dfb0a32143c6f98df7091234846e6817500ed12ce6fa8dff09ea020c16f805b0f0e203c3c288350d624bf421485cd1bf614642878df31bee199c21586e50a4a12c2214c4f50062006c25a84b30852134422e8df0884f13d4085802f0a36147428b8df31bf637d42e693fd0856109a122c3311bd2016c08d8de50106047416f810b005e0ffc11082450f861fe43ce859509ea146c28e85170f0e37cc6fd8df5101e17349fe842b07aa181425a45958ff21e7412287c30236) (q (ReplayFast.packedGroup 6 0x37c8c380dd1bee143c2858dfb25a237d205fc0b71be600546f1810b004600a4017801301de02fc06f918724de37dc6f6834923f619f490782c10576142c6ff8dfb07460b846fa8dfd0cc24b4205fc16b002a378c05f834f06aa0d246f58def1bda0e9c0b640bf810600546f1821f05be01640e880ef02d602fc88b80b71be6042c017801305820aec1d183910c06470c92881251bee15bc6fd854f0a1e18420b5c0b71be6008c01480130a0e141427c8dff1bf637dc1ab965f241e3c7a077c1d1016e37cc00a8023005200bc009816b06aa0bf42c88ded01de0ae41d18391024a153c2a5859509ea141406e8af51bf5165600a8de3043e020c16f810b230a1d7c0cb867881df074400a80b70b2a0b7407745958b2a37dc0b58355016e37cc0118029002619d42888dfd0efa03722cac0b70c0637ca2c8d175010600546f1821f05be07440b5835505fa016405b8df30b2237dc27c80bf222e042c00983a31d6a46146f3818f28d916460e8816b06aa02dc00a80230052004c083867d01de0b8495142fd8cbe02dc6f980151bc6042c0118029005e004c06f918724de1f0c06e8df71bda03bc287850b05c2473c6fd8df507464b420b5c01503a25904017816b1bfa0bf4937859085fb05ac6fe801503a2590401782fd0b2337b417091cf07220efa17ec0151bc6197c6f7816b1bfa19d46ff82f700b202dc6f98507043e0b7c0418785106a05b46f581d707a61644a6741d7802a378c041821f02160b7c8c2818f00b21db43cc841b03ae379c0fa825482db00546f18083043e042c16f9185031e01643b68799251e07d420d82551bcd05ae6f781d1016e37cc00a80230052004c34b80ef06ae05ac27a84f901ba37dc9ae81071bce5bec6f6416b802a02dc0e8869701de0d5c3e18de3043e020c6f9805905be042c0118029002602fc88b82f724a237ec28e8fa101b903beb2089530d161c8409240b782da02dc17b8dee816f00546f18059016e0bf40b58de90b2a379410f82df010603bc3c288350cf637f43438dff0cbe004c6c786e881df03bc17e816b1bd20ac401180290026037c8c380dd0a1a37da2cac12102461752256c0150752378a077c16d002a378c077824486c30d2c1a88ded1bd649bc1638e8481df05b41d1802f239e5a9415c8ded1bd60d549378def080203ba0b5c0151bc60ea40b640b782da00546f183612dfa05ac69084f5004600a400980b701ba0d64a3940b7820202dc6fb84fb1bf50d860b58d2111a6379c00a81971bc505ae00a8de306c2066c0b5436189ea0bf40b683a3005200bc0098361018e12b46fe82d5059e37b48fd8de8895b19ec214c2cb1bd10d861618013057237a416782c71bfa37b433992971bfd05ae05980bb09ea0bf432f80151bc60b7c085803108e615bc0b591172cd237a4343867b1bfe37f4b6283b886bf00546f180230052004c1af42fd80620bf423a435fa50e041c6f791fb075a37a217ec16d074600546f1802f01b60b04122c3a91bd105b60b685191bf600546f184f5044e14346fb918702160b7c2898df5010e46140c780c9003601dc1b0416d802a378c16f80310036004c23984750ade197c17e8df702da348446992110202379c03c807704320b0c158818f24d637a20b6c2451bda00c4239854b0ade11d400a8de3021605b42c18dfb044e05c488b819b24de197c00a8de305be5b046f485d50d0e04846ff8de50a12239a0b6c2451bda49bc01884750cbe11cc2a5911d002a0b7c6fc859d26be05b488b96c11bd219ec2518dfc848b0bf46fb80230052004c122810710fa19f4a3942fd806211cc00a8de305fa37ec2c18df906be100e24f8d2086bf234c05b81991bcd0cf66fd85830f1d0bf68c3803108ea197c239854b0ade00546f182df0216089c27d91c3010600346f28de9024217520b6c0151bc6042c2b7858326be05b2122c0151bc6042c018824506920d2c1a38de91bde37ac23984750ade197c1b282c98f221f1a122c0151bc60b7c0858031004600a400980dd10fa4a9c06f81031bee34846f38195043246140418de50242048c25091131bf903be04280151bc60b7c0858029002608940778ded048a37a41a4887d1bee0b248fd92a7020634846f3819505ee461494b84f71bfe37d4343941f0de90bde00a922c859303bc6f682451bd20d2400a8de3044a021402c82df005e13d428c85130a3602fc3c28dfb1bea37fc3f188350d664fec1d186eb0cbe0b02122c0151bc60894042805905be0eb416484f50a32146c05f8dfb1bfe1f8c9fd40ef802a378c112805905be042c01880ef1bd20eb412284f50a32146c9c38dfb05fa37fa077c0ef1bca048c09080151bc6089402c802f0baa0bdc06d84f50a32146c16093871bf637fc1d182fd8fca4fea17bc0ef1bca048409185d523cd0b2600a8de3044a0b7c0858031075a091612287e1080509168cf91c502e249143e340ef802a378c11283ff05de0164085803103a209140ed85c505fa03bc6f4825f067a37d489486b10f821efc164817f05ed0cf608580151bc6089412281db05be02142e282fd01de37a41d686011bf6097c02c8031067a11ec2b791c327f212b440b433d8cbe0d7c6ff8e2126910bf628c85131bf617346fa40ef810a0b7c00a8de3044a016417781d105fa02fc88b9387106a00c401780ef1bfe0cf432f86810cf6) (ReplayFast.packedGroup 6 0x199c4748def06960d446f68deb1cea39bc8db8df70f761ff49c186711bea436c6f8417181b603bc05f8de9001a37ec05b8df3002a378c08580b1230e49bc6fb8ded06be0d341a381711bfe37ac3c9866706e90a7607780bf1bd200546f182df02160d641a98def1bd608941d6920a82ef03bc05f8de9001a37ec02d8de5002a378c16f810b0bae37d40438177053a37fc1ac8def044a47d214ec17700b637940068dfb0bae37d42e280ef017e37a405b8df3002a378c16f866711d221dc6f786b306a237aa0bbc0db01de00346fd80151bc6042c058918724de37dc6f6835f069a0d1c0b88dff1bd61e3440382c881df02fc6f4800d1bf602dc6f980130ade03bc8c3926f001e37dc6f680db06be0d341a386111bfe37ac33387c71e260b22077c0b71be600546f1856f001a37ec02d8de5004600a407782191bce05dc0edd2d30c0905de06380db21fa078ca1b40ef802a378c05f8de9075200546f1856f001a37ec16f810b01de05dc6ff816b03b60b4c8c2417781de02fc6f4800d1bf6016c6f280b71be600546f182df0216008c3338177230a466c0c78e751bda487c6fb8489225634820bbc00d1bf6016c6f280230052004c0438df50a2a175c57a80dc81df00346fd805b1bca004c06d8177010e03bc6fa417782ee37b406380bf1bd200546f1805905be042c00d91b3230a47140c7829d1bfe0d4c6f5920505860b1c8ca8d20853b02dc6f982df0cce39d41524177817e37a405b8df3002a378c02c82df069a0d1c6ff8deb0cce021414e87c6817f02fc1a48ded06aa37bc0bb93488593016c6f280b71be617142eb911f1be905de05f834f1bd6021416f83491bda49bc00a8de300b20d546f782250f0e203c1ab8dff01b600346fd805b1bca02dc6f982c90ade05dc87e8df50b8a447a164c0bf069237b493780151bc60d546f78225069e37ac04280c705be042c009919d031e096205fc0bf0592348402d8de5024602dc6f980310036008c014802f22de0ae415d95470cde4462164c0b71be6122405f41db8a3a531a0bbc51527a503be2eb8610817f00346fd800f00b6379405b8df3002a378c02c82df021600c40118029005e004c6fb92d30a1e379c06e8219020234840ca80bf0ade18442e285d71bea021c215876d0f02201c01e84af0efa37c42688e16817f00346fd805b1bca02dc6f980151bc60b7c085919d010e120c6fa8df10bae436a007c0230052004c06f918701ba143c6fb400d801a37a400783a3017e49bca8140bf80b6379405f800f074600bc0068de906aa0b0499f8deb010a197c15c80151bc6089c05b8df30aee016416f810b004646743c386030ffa37dc4438df5032e0be46f3400f801a37a405f8355002a378c11380b71be615dc02d8de50246048416f810b005e49443ca87fd01de470c0428087001e37ac6fa846907ba197ca6782c10d820edc39340ef816e37cc017926f0f8603bc6f681771bfd02fe0068de9016e37cc0118029005e004c6f782f7017e037c8c3926f1bee37b433e83491bfe03bc0bbc6610cbe37f417082ba817f37bc05b8df3021600546f182f724a21e543fe919f001a37a4113857700b63794090805905be00bc8e19149001e37ac234834f0cbe0b049858920801b12b405f8ded016e37cc0bb8dff0cce076c00a8de3044e15dc16f810b01de00348e141db816e37cc00a8de302160d1c1a58deb1bde0eb4164925082ef02fc6f680151bc6089c05b8df30aee016c6f282df0216004c1a687c302d646748e18177031e0e8c1d68de71bde040c20481e104a105ae02d8de5006200bc04280871bd605ac6fa4177817e37b41a687c3002a378c11380b71be615dc16f810b043d02fe00a8de3044e02dc6f9857705be042c93780bf1a42234c6f381db1bfe05dc10fc197233905de0178085010e37ac6fa81770d7e41ea0edd26f002a378c11380b71be615dc16f81d78cce39d4035417780b637941ee96fa817f49bc05f416b8a2e1afc18a81e9099d02fe00a8de305be089c438406b8ff65a6c234405b80b601ac6ff80bf1bd200546f1821f05be00a4009834d0f8605ac95388711a4105ae0358dff016e37cc28887f880b700546f180bf1bd20ea46f6805b017e37a405b8df3002a378c0118029002605ac6f7817709ea13e473480dd26ba348443a8de682ef37b4937806b1bfe00546f1821f010602dc6f982df0216004c8e1856f0aee37ec0b6c51d0c2d05ae02d926f00d637fc05f8de9002a378c10f8083016e37cc02c82df005e004c0b5876d216a05b40eb8799100e15bc2bb8deb07a637ec21383150d621afc6fa842b28ae12d20b5c0b71be600546f180230052004c27a84f901ba37dc080935d1a42510c6f3405ba4de01ac6ff80bf1bd200546f1821f016e37cc16f810b00260d641a98def1bd60eb41ea805b02da076c28285c5239637ea035c0bf1bd200546f1821f016e37cc16f86670a0e05ac17e8ded24de05dc0358d21075a0d846f742fd82d6036c05b8df3017e37a433380151bc6087c0858013068e0d2c6f58def04be53341ea83ad258215bc8598dfb0f661e64a2b81da82d702dc6f980bf1bd2199c00a8de302d60ea4077416b802a378c05f8de9075201ae05b8df30a0e00546f1821f05be020c05f8de90cce042c8c2919b1cea37b403591d681df02dc6f980151bc6042c01180290026)))) (q (q (ReplayFast.packedGroup 6 0x4692011c2451bf6005402d8de9066a49bc16f8d21058e05940bb821f1bde02dc6f980650046440a122c01500b637a419a926f05be3484163816502ee087c6f780b71be6019400984fb0a1214046fb8dff1bea0d648d2417789ea05dc6fd84fb066105deb628dff02ca378c05b8df3002a0b7c92b85831be205ac6fb800f1c424dca0b5c2df092a34820b2c0b71be60034009816b02ca061a0b5c0b71be600340098ff3031a05962c98dfb09f614241648df6816f00340098165017605ac05b856f030e3fcc0c6416585be34840068013091a37e41a38165074605dc6f1818d030a16140dc82d31bf505de0b2805b048905961a38e0b1bee0b7c690801500b637a419a82c702ee37fc2418df1077205948d78df50163142c0584165831e0034009856f02ca097a1dcc05b1bd2382c6fb81d705be348400a82c7066a0a948cb876b0f761ff41a3926f091a37e4006801300da001c6e484691bce15bc1af8de3044e48c46fd435f8372061a1a3c05b1bd2382c6fb81d7002a0cd416f8d21058e49bc006801302d602dc2b7818d030e0e8c0c78e7e83af199c16440b783ae13fc2828df5016e37ea0ebce0b1bee005402d8de9066a49bc0eb82c8816f382c6fb850f05be348424180b6859305dc6ff416b802a016c6f482df02d5097e0c38de280b7016c1aa8def082e005202dc063002a0b7c690801300b637dc8d28df5059237cc168825e8593016c6fb80630026143406e802d001237f433d92a884bf016c6fb8063002612a412f8dfb0a1e4b3c06e8deb02ee37fc359800902ee37f436382dd116d097e02d8df7002a0b7c690800d0026123c2468dfd02ee37e46ff825f059208741138de71bc606e40c2425f867210ac27f808724de0b7c6908057001a004c8d987f704be221c2348de325763d1212fc65f2709016e16f8d2100b601ae2508dfc80b7502c90440159bda00546fe835f00b637a433d939480b70b7c69082cb068e37dc6f6835f00ca016c16f8d2100260ee46f591b70f6646e412f806b1bea023c06e834d069637fc6f784fd167d01ae1dc8deb1bda016c8db87b32372097c03583471bee0d7c03280151bfa0b7c6908013095213dc59f8def0696037445a866d0ce61b2c6ff86b3116d097e12f806b1bda0d7c06d85130a3637d46ff919107b50ee60358ec91bd901ae6f6801500d50d1e1a38dec86bf505c1a3c3470a650d3e16f84b2868f005403580db06f101ae1738dfc80b700546fe82e700b637a432f95251bfe199c6f9932100d637dc92c90e109e101ae764806a85fb4efc6f3406ba30e54946ff805b1bd2199c6f9865f264237d4281808706860b7c6908deb04be12546f8842d0c2611dcac992611bf60c5c1ed849f0f8a37e49fb923c80b7197c9ca4015802a197c1a780150012004c33186651bfe37cc1a6923a802b005416f8d2100ca384200ac2df1a420b5c00a8dff00121a5c16f801306be01ac6f4868f068e480406e8deb00b60d2c04291b71bde471416f8d210936128c6f88df924ae5b149be8dfa80d701ac17e8df286eb063c0c2406b85be34841a48009002601aa1b0d16b05750d7e16f8d21068e384416f94fd1a410d1e00482df1a42004c06d848f00d637ca00ac00905be34840098015069a37dc1a380dc869f4e546f443478a36460217ec2df29bd0bdea188dee85c301e49a5894e85bf377ca9842d3843a379a164c2270452513214ed3430f1d097616b8dfd0cea4e5210fcde3044a38620edc4390d8505de077851f0b9605c69ae8f1e82d7389469040ef8a2203a6083853280b7348402d8e10816f37c4058c4e10a59016e690926f1bda0d246f482cf069a37fc33183471bd646dc3db88330fc60d2c6f780e91bce02c402d81b90771016e0068013030e06142b78593074637ec9fd90c10f6a0f4c2e2805a8163378c9378ded069237a4167834d1bfe198c1a58def230e37dc058819b0f0615bc24d947b1be102ce05984831be502ce1a4801304ba37f4a3f80091a4201ae43e84a11bed016e2068de4802b041c33e400f9a4202cc05d80bd002a008c009800f069a483a011c00d00560064016808f001237d46fe84ff1be619cca06401580c6451a007cde71bda5bec6f38d21004637a427a800f28e237d427f8df30d0e493a007c01309ea185c2b7800f032a02cc00693531bca00541e9887b0826445c1d783b70ee20b447d44023816602ec05e8870802b02ec27a8617293615bc2e2946910f5003e1ab83591bd2510c6f7400d816e37cc02d8de5001a141427f8dfb28e237d2006c05b1bca00546f182df0216008c0148013001a37ec077817100d637fc0b5851d01ba003c6fb935d243e04046f38ded1a420654a2a400f82e200346fd806b1bfe05ac00780ef002a378c16f810b02ee379c10c821e82ef02dc78a8df280d700346fd8171001e03bc02d8de5016e37cc00a8de305be042c00d80230052004c0bb8ded243e37dc03582c303b6379c10c84891a424a9c07f8515232a37d40c780872339076e03582c302e205dc6f680bf82060de2035c171001a37ec011805b1bca05dc6f6921f1bee02dc6f980bf1bd2199c00780ef002a378c16f806b04323c546f34177816e37cc05f8de90cce00346fd8171001e03bc00a8de305be008c0148e7500d608640ed8de682e303bc05f8de9016e37cc00a8de305be05dc0b8829d1bfe) (q (ReplayFast.packedGroup 6 0x60118de3002a037c16f8d21000202ec0078003010e4d72007c0b51bda0b7c69082c7002637a2001c00105be02d400a8109001e37d46f3805b1be6008c6f18d2100d237a4001876b0f16465c88393210ade197c99d887a801f008c6f182df0a06140400740039bce01a46f480231bc60b7c6908195016a00540848ded0166000402d8df301be01b405b80031be24384a3d865f0ade5b0488b887a80d302d46f680b30002016c6f9826123b201a46ff40138026000205ac0010176008c6f1801501be0b7c69081071bee021e04391468167000402d8df30176008c6f1801501be032406380c105be34841d180b31bd202d427e84f71bfe37d421a81650206379c0ca8773224205fa0b2c001074602cc6f480b509f637ec28f805b1be602ec0118de3002a037c06182df1a4237b408482c7211a1dcc2c1935e816b008c6f1801505be34846fb935d020e379c43a8dec8167005404386891bed021e02d8df305be348427d84fd1bf637fc343829c80d3005427e935d1b2d016e0118de3002a0b7c27c85070a0a37dc9ae800f9bfe003c6fd401384c2005406382df1a420b0c15d80131bda0b546fe940b0cea01a46f94013802a031c0098107252e37dc6ff84f90d0e37ca002c015018e098416182bb0e7e030c06082df1a4200341d78fc705a237c40598dec8003005406180c105be3484006805b000a37a400082c300160ebc1db82d11bda0984042c171016637c2005c2c322ed00060118de305be34840cd808700b600146f480010046378c00a80df05be348402b917b006e000c01e91851be20e8c10f40018046378c00a80df018e0b7c6908013010a020c05a8001001637ac6f2806d07ba1dac3c5924b02d1001616f8d210046378c0cd834f00b605940028087802a008c6f182191bce4d741138dfb05be348424a8df11e2a127c6f992571bf100160438ded069e008c6f1801501be032416f8d2100ae46cc8bd93e9238a00142b782a308ce197c45841658046378c00a80df05be34840428083016a37ac6f294530ee5021e0118de3002a037c16f8d210206379c10c887080b7008c6f1801501be032416f8d2100ae37bc11280871bda041c0818df71bce065402d8de9075a1a4c16781651bf9016e0438ded00b645d2043c05b05be348404382c702d609846f44087802a037c16f8d2100ae008c6f18def044a021c8d991c5233e20143b5805b019202dc6f8821d1bd20eb48cd81d702ee197c008848906ca37cc2b79246843b016c0118de31bde089416f8d2100ae005406f8087100a1dac05b8df1043a00dc10fc261002a031c06180c105be348400682b9006a10b416e91f8843b008c6f18def044a0b7c6908057002a037c04391a8816f0b7c690803d016d021e02d8def0046378c00a80c305be34840068085010e00040058deb1bea098c4098df102d602dc3b5878b03364afa0ebc3ad054105ae00a80c705be348416182c7057237a205bc01501be0b7c690800d00261254036935d05f9016e6f780150186003405b8de900b602140438deb1bea09a40b588131be105ae00a82df1a4205ac6f68107092a37da0b5c01502d64d749a44177802a37dc9ae81072dd5016e0118de3044a0b7c69083a300b61d7c6f6417184c23f1a0b2c165236646148e28011092a0a9c6f884890cbe184c6f94165802a041c6fb82df1a4202146f59487224502de011829f0775008e00a80b7020e37dc01182df1a42127c6fc8589230102de01180b71be616246fc82df1a42127c6fb8ded002a04146cb40b785be348400a848902e1008e0068013031a02dc6f68023257637a2011c0231be60b7c690816503ae16320b2c0b71bda0cd416f8d21058e008c6f9800d002606340c38ff3031e0e8c00a80df09060a9473f848f1be212248cb80b51bfa4d743b591e31bcd02de0118df3002a0b7c69081070b19016e932801480470034009801501920b7c690802306be49cc02d91fd0211016e0068013030e063c0c6801501be032406182df1a42041c3d88ded21b23f2486e83370c7a1cfc17b8de8804700340098187002a0b7c011935d039d008e6fc82df0805005616f8d21001a004c05b8df302ca37dc00a805b0a3237ec10e82271bce378c011835f0f1d016e01181651bee02dc6f982df22763482011c01502ca37dc05b8df305be34840118de3044e0cf2011c1651bee02dc6f982df1a4216243c7401582ca37dc16f8d21224602dc6f9842d043e37ac04681651bee02dc6f98065002a004c011847526ae03742398def06a63652011c1651bee008c05b8df305be348400a805b1bd20b1c937851b0a2637fc6fa8701010e091423b865f02ee38bc6f742458ade005402d8de9066a49bc16f8d2100ae008c05b8df30a2637d404387870fce20dc16381651bee146c6ff870106d60c5c28c8dfb01b6087c6f586070dce37e4358857f0b0e5b6a10fc1651bee008c05b8df3002a016c6f4833505be3484163926f00ae3a149c3865f106a12546f8842d26424a946fa8dff0d6649a20bbc023002a016c6f4833505be3484163926f00ae003400991ab233600141d183ad22f60dd46f14165816e36446f9402382ca008c6fb4165848a37ec00a805b1bd20cd493782df1a420b1c0b28177043e37bc05b8df300ca13f427b8dff1bea023c8814023802602dc6f98065004637fc2818df528e6) (ReplayFast.packedGroup 6 0xd432193e692e70064b5e494f88ea368a4a3c9e31016238e29488e29243103cb22491f8dae1b5461f48d991b22bac526812916f5241e018801f02b523a6391872103020492473d593215d234e37792ca916f06b41aa877291570334a1188aa916b09cc1408034916344cc48f48ab8e8245fc50340e181c23c8a14fc29f137a04bc4c848878cda184a43eca4d0be2319a43dc401145521de788883b0e56110c29185b309f618a40ff93ce90eb17b450b487190e23d8437f8f9290e31c0c37e8f6890cb33b467886fd19c52166395872d1521215e2f68cba906f20d436a87f6906b20d44bb83cd153120d61e583d1133120ce06394e52c51205e1238a68901f2e441238a189017202c4f186cf13d9202e36a86cd13c1201e1b6836f11991fee4ee824712d11fe685d82c106ae554a3fbc7f7152a0f344b947f787a20f2c4ca47e98b0a4b1499747e7a58a166c2ce84350a2644723f2ccaf0b7227923f1c71f0e4a590a090c12103e10bd609b81470069085e10b82f48fc31b64b0747c78bda56ea3e1c48711551f0625e96f48f7f16fcb67478b8e421e2a1dcc05f07710b2639e82c88f7703fc78647b9808e384a3dbc1b3224d1ed613396aa8f6706ccb5147b18b7a5b4a3d0c73d2d1108ce28b94c883e708cc0f9479f805a3e9a3cec74128211e6e02f96668e331cac38c47998a0a56123c9c3912a1d1e4636795c08f1f1cdca77478d8bea516a3c5c54d27c90c662f983188f0f006c91b41638d9e058a3c1c38f2bcd1e06883947b09dd1df636186c90a3652c23bdc0510fd10bd607182f48ee71c74a50417782ee35ec246848508fe36da0bbc1770ee612642488dc08ee7414c24f8db282ef05dc82a476d8e361c8c1af476b829a04ec434462384ae52722e7c6231396173a04dc62d01361a64a9382d48ed31ca498f47658a824da23b0c7390e951c562f687148ebf1cac97946ebad624a042b346e98a3a1bda373c73f2dfd05de0bb907c8dcb1504aa592528d77181c85d83e08d6304bcb3946939686179459c43ed8c9a4ecc1f641d39952074c53a4689897a11342784687a57e1d849474685ad1605148af43158c7618fc18a467d823a0e5a33cc6c90d8619c61a986f88967158c25946118b3e044c62b431f8e720c7a1f6c38107da0e72304c3bf07820d541b0460786aa0b02302c23508210fc61f8932d2631180e1c289068c0305f48b882a7284658522ebc5b3164d165e8af8145242d1656009868c8137169c04d4593883235ba2c8c2b30d0a1bec8b583968b1b111c2228c1c8b0f119c84545838bca16b42fd91ee8a5b1b3c65345098e9a535202dc63500d24f54131804d0656016a280c3f507d6281227fc0652a6913ee395931a89ef07ac0f882370bb512d66db84d51b6910a67008ee887ab0f542148aaa8967014caa1845e895f4ab423944ad803a00bc0aa442988864e42213c14b027221a2201c05324f10f56223939087a7013c93c43b981fa4f6a163c057058e0cd48bd43b790de1c343254383823254ea1bac5430a8a1f3a1b5c385269e215a1b2c11503d90d7e9568476869f5bb45bf434788020e0c3b48422867b1a7434f8ad6866300cc186831306a651ba17ec1c1234d0bde017801b052d0b7e023807a85ab1124a3042d388a615aa167c38526160a2c0c08034859318f4237868a854f014402381ca854b0e1427542a387ee0fac51642a18062007c0a9412b854204ac0968a1a8543292c0948b78853f0a74520812916e10a76095812d1429097e047851526e9097612e8e5d034a354212ec193033634f2122c6ff2031087e2fd8c94843b0e34b0f41d981b61b1426741d783ae3af40cd8d7683af06a40cb8d54835b1c7439283be82ff035c15d41779af612546e14171848e339c471416b8daa1a64316870510ca192a0b4c06302e1059608390f2817706b469c40b78b7a4c1a05ac6cd1719021e1c68086816712a4ae1409b8a7211242f98554810f4bd46128fa325ed021611e861680db0c14364406b806a190c185806989821b2202dc0a9018e03ec29a830e807b00d485e8854806f13a4011c4f1002b03ec05440138e461c6c1de400789f6039c26a85cd03b21e843ce880f0ef612bc003809a801f1734610400d869a0dda005c6f10df2145c364400581120294b0e400389764b2a000c0050746002c6f4917505be000c000800d0029001616f800300020054002800d9bda042419c82c8800b002c6f48001002a030c06082df1a4200349ca80131bde00146f5833f1bfe45d413082d90d0a0ebc0424005802637bc0058de9000a008c6f182df1a42000c6f38195002a037c0068269001e3794903803705b20c9cb424013802a041c6fb800b1bd200140118de305be34840018de7032a000405e80b901be0d147e78dff00da1dac8e68d58801f4dec6c287a68017000c000800d06820cec6f78deb00163794109937a8017008c6f183a900020cec6f5801501864dfc6fb83351bda001416f8d210006379c0ca80df240e00f46f8948700d5001616f8d210852000416f8d21000a37bc19b83451bda09746ff4003800200540818ded066a0cdc6f48def00060016002800a800700549ae82df1a42040c6f6918100020cdc6f783331bd60ce46ff83351bd202e40118de3002a037c06480c105be3484006868721860ebc1db90c5033615bc7d493610ed5))) (q (ReplayFast.packedGroup 6 0x2f616d95050172108475b40b985b60b7c87695052d8e06ec946400f85b6011c03c80c71e36017c16f80c104c22e346cb866f074643b4a828797001e386401f8317017a0ccc05c96c7037640dc19b900e866705bc19c8e4d21123e2c96681c11d4905be8078f5f1c6e07046e640bda1da003c70c82db008e01e40638f1b00be0b7c0608261171a365c337803f020254143cb80bd0d4e098470c83170e7e0a642eb8deb02de420c248905a82df0ce46fd8491200d02f6007805f008e0b6c03c80c71e360b7c0608261171a365c87686a72cd606cc05ccef706723b52020c261008e0b6c5c68079018e3c6c39f950505be5b1c1d78e110391003e16d804700f2031c78d805f05be03041308b8d1b2e19bc00787b9008200fcaa9842b017100fe02f804704c20b6c5c68079018e3c6c39f80c123b60e146f382df22c20314865803f0e4e42fc1f140b9a1da0b6c16f8e1d1c5206ec05c404180be011c13082db00f2031c78d82df01822e346cb866f0e7e003c8ed83851bce45843dc865b031e040406290ed2a0a1e5c0af8df12dc242fc01f9553085602f419f83391e4238c47ef8f571fb607e43bc8040817b02e40e0915e817340841998ff4807f0b6c023807904c22e348ed83850f72031c78d873f2d0a44e470892fc801f017c02382db00f2031c78d82df018209845c68d970cbe0e8c08090ed2a0a1e5c18b803f001e0d1405c80bd08423e640e0966b0cb611f47c140bda1463e4c72981c1259a3aaa05cc0bd0172063c1d1857502de1e543fe847f08d2121483484250cb61a1414c4345a0361214717400f80be011c16d8079018e3c6c16f80c104c22e346cb8e330e7e04048768339001e121423f90090cb6175a007c339007e017c02382db00f2031c78d82df018209845c68d971c660c5c337873f0746040406480c521da54143cb8345075e5b846f388671c6a37d459f8e11086237a427683dd0c32003a71ac2db008e01e4060826100be031c78d82df171a1ddc6cb434586720d1471a8f5b1ffe4b340e08e8e807f0b6c16f90ed1c760d1419c803f1c7a5b1c0dd8ffe9c7b0b6c0238079018e3c6c02f82df018209845c68d9721da3b643bbc1c11c4100fe71d8339008e0b6c03c8317020243b401f84851dad00fe19c834501720b6c16f818f008e01e408090ed2a0a1e5cb6381b31c6a3ff47ad8e8f0c4200fc0ff87769c770b6c87695051c763b6c7b496c70832401271dc2db05be541419b8e3d1c765b1c2108f789c7738ec16d804700f204042428f009c7b06ec2108ec09c773c1cb63904c9c670c5c16d804700f2031c78d82df04c22e341d190ed2a0a1e5cb73842b1c66387471481bb1f3210848104e339c660cfc19c8f571c623f8496681c11d1538ce71783331fea38cc7ac81c1259a3a32717d0211c7a3da40e092cd1d2d38a68768e1d1c5110ae16d804700f2031c78d866f04c22e3439f865f05be063c08080c9018243b402f842b1c3a3894714cecf06663b6a712c2db008e01e40638f1b04c22e3416f81b31c431a9cb354e1da1da0d1419f83391d9a5b1c7ec442b817a02e41d1857502de1e543fe8469084a10ac24294231bce133c84b833f1fdd386670c9013067e3f7270cc33306723fb270bcdff2dc1089610c82251ee1384e04190de9c23023c393843b167d382e82d84d91c99381683784d32135380610e83e1081937a63618de89bff022c8638de706c937ee6fd90529bfb032c98a840e86bb0d745aa400fa01e402c80e9015202e3cac269800e9bf701648068e4920ea3e1419c8503043246b26fcc7410b3e42bc392886681e3039c0788e289bef42f42b54245a14a0914853486790ce57f26face3b1ec64b3474a479981061e626f9cdf30aee15cc81b4df3a07215d482442b986ae0ae26f8c73f1bdf0e141df4ded883210847684deb811e377c3424de9a99e0cba6f3c7271bcb153c2a680349bc7011c14c86332ac5377e21d934e885338042148e0509b23be26e6d2cd1d21085e8078f5f1e5238dc310821694e329c43688a3a9b9308bc12b4d978e7e0984a15868b053218f43424d95890a404a6c9cd930aea106c8064d939dbe15d481a4d918366044c03a81869b1f3e747c486671ea935ee31a88d391a619e26bbc06d0a2e4ba26acc4671a6135560cd81931a7534f672c81a51a9134e6182832e8feb10641ff84170fea39da690ca27196d338e2a7812485c30b8c906867b00660b8406382ba994f0234a594c399832111c61c4c2597a6119c5e0487b90f628ba610c6410c860bd2590d0731fd61acc83048e791ce43fa30dcb211f22186c7544b8d80f2031c15c4b7187523b9259fc05f008a5b7a590c61d1d512bae8aa915f08152b5e0958969025e266237fd0a30dfe405a565c40b2aa24ca2090c8cb024203443e0947c95931c9c1d081191f8d2aae1c2915f0e4e158493c45d780aa098414c8063011a5a941c2915f1f8e04f493c44498bae2c82100c2010be24be216ac5f3089255e416a4a998ae215cc76e4a958e3e1c8c3464a2d89de519c2744a2ba592368250bc5a9226a59fc2524a058d3618b47de49e1895e1a52413c5ad0a7a17ec41349cb939616e42db8b729397264c2d9898c83df07c40f7951f024600c406c899588ea168a4c8c72929e11ec61e689608b7b149c38540b78a7e02dc2de87b105ea10b42b24977a846) (q (ReplayFast.packedGroup 6 0x12d625a8d288d63120c7dc46698c6219a2342cd5703523afa33fc19b032e35e2332c5390ebd197e2418f8482c70bc40b145d7888e18b4a798507aa4e529a1f6c12707d9035637187e081a717b458840d18b8a131a061d0511f6a199481e40659be63b8a031ccf92739018640d86d50d3218b4731405fa84e0184477805f0d2e254449e83c711721aac4a283c511ba0f1c45c86d504fe4cd4462884506c6218c385852912690186477805f0d5a0f1c45c405f81a60344208806500c6018406180d50a0e017c2478371acee3b7202fc06300c2017c6bf83a91a910356032806300c2017c2eb83a7074a35142478ec48187034c068841101aa018c02f88eb018622bc1e582cd11920a341b840c381a6030c031805f1ab60bb206ac9510d3e03542eb88ee81ab0354061806500be1a7c81d8daf091214cc822461d9a6a352c30cc1971add175e03180610aa30e9c1d28eca8a0f018c030850596e23eca234d6771dba0e94762442b8d9a1b8c38243fb8d8a00921edc5771e0d0e8e6f98ee0868b18b434c864a867f0c2c1f343398e52545219bc541217d0cce16d8dd52cea420218dc6c30d920d4cb5d42e186a21f8a16dd1650f86371a125c5230a522fb2113c4512891089688392fc84330fec05c42178b7e1ce4afc41fda0a240fc3598fe683ef1724a80416f82de07f40fc8e8082df00040fb8e26817b1bf438190208083022ca734011a13a2e5a007cf9b0c424292003c05f008e098416d8079171a0b7c06080c701923c6c00382e10d02003c216942310ce11ca007c73f0182017c6f18385255a1a12003c261008e0b6c5c68079018e3c6c39f82df018a030402f800f0cea19fc003838522c2379c39390bf002201041f38ac9017a5962087c481114d02f694a96e48083011c03c8df1018a48e201fd06d210e11f48504011808e098416d8b8d000e004416f4007807e43b416d804700f20404064800f018e3c6c33f867504c22e3439f83a3018a0304a8282df0f2e017c1498de3062e010487d86f7038216fc6c2832f060a506430b92b325e2001a05cc6b1025e207a003c0b901023ab47b280071bda1084801816f090e3ff2003cf0f1cf23dc47b78e1f021e001a05cc419082e3d9c7af84871ec102063fa8e0c80b3421484f8487215500fe02382db00f2031c78d800f0cea00fa020c3b302fa379c2a8403f8b4a43ea008c1b322bd003e130804705b62e3403c80c71e361cfc16f8101018254143cb805f1b2e19bc0078333017238940088485007e11fc7be403f818216946fc818f0746037c06480c50082185c01f85710a0a245c23f91a11dd501061d1861d0c2e00fe77e90a71c9e15d428380812341004602f804704c20b6c5c68079018202e42d280c71e360b7c6cb8e251bf2040406480c52a0a00447c2803f0c3a185c83f403f85b6011c03c81010022420ca828f8521da403402f80c71e360b7c0608261171a365c05c85a50cde00fc28190750082106c81a403f80be011c16d8079018e3c6c16f80c104c22e346cb80b91c4a04040088eef2a0a3e1410c87971c92020402c800f0cde1cfc0c783a301be43b48d08805230a384c3d6810d1e7e092c75081f51b260ebc70b401180be011c16d8079018e3c6c16f80c104c22e346cb80b90f2e1cfc33783330022124472240118022011c16d8261171a0b7c03c80c71e36017c0608d971c4202e402382db04c22e3416f8079018e3c6c39f805f0182365c33783330366124477340118172011c16d8261171a0b7c03c80c71e361cfc02f80c11b2e19bc1999505002212447bd4011817243b400884211b29004616d8797008e01e406f8261171a0e8c16f818f001e031c78d873f00be03046cb866f066602f405c821902be016404084fd230a384c4028785021600443ba87ad0f8a496c0fa803f09223a6a01fc04705b609845c682df21da01e40638f1b0e7e017c0608d970cde0ccc10b803f062e4ad42109006842f02e42d2804705b609845c682df00f2031c78d873f00be03046cb866f0666085c8d19498842f0b6c16f80b90b4a011c03c80c71e36017c0608261171a365c337873f031e43b4a828797070a37c470b80411e4a085c79e831b07b502e616d82df21da541405c82250382403c2108f86844b011c16d8261171a0b7c03c80c71e36017c0608e211b2d02f610c8081021a220c8c284fd1c1502e616d804700f2031c78d805f05be03041308b8d1b2e1e5ca8290ed02021cfc3378333017a02e471c84211c4d02e616d804700f2031c78d805f05be03041308b8d1b2e541487680df02020e8c39f866f001e0ccc05c80bd066e063c04083391d023e4c0868507230a089c1128f8f075e379c4338af48673020416d82df031e09840238b8d074601e408080df21da0864210901b1d26141c49143378382405c2108f8c8667098432d8aab053102f623e826105b6011c5c682df00f2031c78d84f900be03046cb86a70172057c00782db008e01e40638f1b00be0b7c0608261171a365c337873f031e0e8c06f9505053259ac1c291611be2070470b8f7f1e72086470940b980be011c16d8079018e3c6c16f80c104c22e346cb810121da02f405c83331dae3b640e0966b0cb611f4769433385b6011c03c80c71e36017c16f80c104c22e346cb877701720b6ca8284211d7502f687682db05be02f476a81bb201d) (ReplayFast.packedGroup 6 0x13743934a47948e17b42fa8a5a948f31842f88a469f1b179451a47f38d9a1fca525cf8d149617c46324f8d8bda17d452f4f8b866e0f9a784c1cf02260732730c5110ded08d611a91f683bb527c97281dd05f603720f3c1e71c12177c3928fa29c13079c2f046f38de60bb2583c3f507d62c1a6a7ce611c12353c7844e9f97ea2ee4634943f164539367268e9f185d27ce1fb83f513e53e0e0ae83a09efb0a1413a8c929edf00c47b4c54918ad3d8e392838b18ad3d6611e82390b35324e5f6877507412b9e1f983f515cd282e1fb83f5141525f64be899c8c0b0e1c6498605225d3cee3a68be49c675bc47198c5e91db3cec4768ab69eaf00c46ca409f83c2356c10883e7041a049404f9409159137062a28a8695ef0fd41f98af683a7074c6084925924a50a46d984931b813d5608a93289e8f328c2fd8c8c9e8b2fb479fce5d0741183629f85db0bc23a3430688ca96170fac1fa8b0a9e7b1c3c2aa4f3b8bea17b44fe4f2b8bea17b45304b0587d60fd45824f29818e0ac45c44f2590d21a32599c26105752c7e06483768fb31f6458f85e716653c8e1a682ec9e43045c0aa4f1f809a01441094f0f9a96084a508c633284210b44ec487590ea28442f88b729dbf3c3c76f46098e46182278dc54b1da53c562a28ef89e2718aca904f119bca176a787c6cd0db22d2a618c9dd0bda271a369c9ed0da6262260ccc19186217cc6304f0d8e9a332a60ecf0d18ca17bc60e4f0d8bda5832785c74d199d3c1e6598c711c36310a780c74100121a5c31a92951dba0a0c13b8ef9102637ac218838d06353be613b828900693bde362840500153bae3a68ae29dd32b4c2f68aba9dbf33243698b4c8b974e745bd42a3acb2172a05cc55528ba0a8c05c4edd8c6a4ec276dc3f315253b5e0c0860886030aeca0a83009dab05e420383ba97f71d445fd4717a19e0eea05cc53b0a722df438b853b0a7202e45274ed38e825942768d57f065d3b3e6528ecd992217ec65a4ecb839654140e446398c720bd2760c0c901b2095a75dd13f022d26ce4b289b3012e261262cc5e50bda316260cc5ed0bde3062084c0af02113aae2fd8eaa9d6f30a475ad13f27613abe21782f49d5b009432088669d570fdcb474ea781220cba752c033003e0a5a1b0c1ad06c13a8629f85a29d3f17cc62f41df8a8e077a138c2710d8d3a6e2a094809d2f29a45a48097187d3a4e2f685f315513a3e06280c90c29136e06284da809f013c1094e8d8a821c9a745cb6d0bde2e5a742ce6900693a064a28de89cff06e41e04b5d87d62d723cfc01f0f3d2bd67348af49cbb054472e4e779cea159c2b2844b05e939d62a1894505ea114c2b64e6f8c7e1c8431e82f50acd0f4e27483d309dd14061fb85009803179c2f68c009cd35b442b34e638e42163cb164e5f96e20ef2727c5411c9d21d62fa88749cbb04f401a45958e7e0d2c1a685949ca70e44b244ce383c6338a727d54b238d39362f785ed182d1ade36b86b69c9321a46f34e459bca0daa71ec74d198938ee0ba80349c731e4cad24e3596e21c9a719d6f10bea2962555caab22bd38c698695b51a4938be2a4890a9c530e1c142912f22aa389e08a81549c4b13140364e21814e083a70fc6ed0dde0372289c6ed280e144c9654e1d8e523c2a70cc0551289385e17780689a5b054409e853f121534ae0a4915e8dfb1bf41dd44d986da0dbc06e44d3818e43c225ac22d031510a6214819b096a34b426984d91a551de63bc82109c275a9c22e4e11ab964baa705c0a726c537feaf594d09bef5bdc25749e18e421c944f0405f80be37da653c05f194d010602f80409bf3017c6fc4dfb80be37fa6f3c05f1bcd379602f8de490cf017c4334c2180be30820fbc05f03ed02de02f80b692ef017c4bb477b80be1dea1bac05f06e922d602f88b4900f017c40342f580be0bd2455c05f11552b2e02f8aca8efb017c3be460180be18023b5c05f0ed5097e02f825e859f017c167438380be0e0a434c05f10d1242e02f890a884f017c2134df580be54e21b5c05f06d5001602f80049be7017c8d24deb80be3f1a409c05f102500f602f803c940f017c5034de980be551a6f1c05f25d9233602f88cc9b9b017cb564d1580be34525e6c05f1799371e02f965e9b2f017ca9b430980be0c226cac05f2d15364e02f95569ab7017cb0e4d4b80be43426a2c05f2ba50a4602f82908c07017c3014d2980be4e225f6c05f28f92dc602f9422967f017caa84b1180be56423d2c05f0f492bd602f921a9593017c9ed479f80be1e7a556c05f241d2aae02f90e6950f017c86a495180be435a06ec05f01b900d602f8034928b017c85e493d8f9e4ba217cc05f014e4cf469295c305f2084249ad35908424c7a48bd39d10de1c4c423865091df0e1425747cd814e570c10884a90f9923ae1f5833891bb41c483085cd1e7501ae225845300d5232618295cf00d923161c9830b07c122be45783dd260522e628e91e8915f130403486c70c7649d2453d2fb29761c8440fc4c100d25ae42ef480580be3794556803480d7017c22e930303d201aa3fec7cf0e4d1f8e1e68ba68f9f017c91347c5826a1f0e02f87ce8f73017c13a87cf0c82379a3d6c09f1a711e563a98629150e0f5a3c2c0a727a91de6b12821284a308ac10382508eef112c2b2477580be052ca46475f8226061a37ed401030d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1441cf8275110a19b434082ec9d3b428c2774de1a11e42346f04e47854659645164dcf870a3c8412d8e469a9f373c2d1489b91360b2c6a74e7d86b24a726e7c1b50b3136f639e88690d29367e02a84fe9b37462cb3081849b0313341628d80899b13346cd8499093e40226cdcd9f0922366a266d0b51b41132e2658031099936e64f18447138d36de82084952055128e2e68dce892f36f46dc84a3092e12746db4e67aad250d4a1c90969c5f38bc7dc8483092a40d2717d0291b4a12248124dd58c7622120fccd311136120c70780011baa07e47334885910a38bc01a4e7ba80619e2574c4950912401a26bc4d715d23a726eace7b090639f26bbcd77249d36f66dc8dbd093212446ea4dbd9b7a127c83350838d9e1b3456d4aafa106148c2948aaea1072b4c554c52515510fbe1f790832b5d0b4e1f7814f05a5386622c897324aa053c70c8566a18f368480b8489201d376629591070a1a13c4271c0a10a6512de9a8852b006212f427184b7081a54b26dccdb9218e124c24a8dd8a18f374424d90a0a13f11cc1994fb99b4e11f46d44c378a4a14a461b4f979f2e065c7824fb780aa023c2178f449e93183c4d8923f213d26c67a089dd0a4a26c2111d10704453676883937325f91866a238619032e51146a646b18d620b147db8d9d2ae611f46cd4f418a4614a44db48ad83f222b277dc08f097e3e623ccc71d087d1a1622c845f085e51bc01886410d920d4c186815522a9088e9b986ca81cb1a1477d82231aca370c6978da11aa6375c07283350f31088e2448f411de24214807822323813bee80b8dd11df641f47a4909f066a4b543cc4d819b02361c24c8fb89b03127c2488d80a1875214836400b80161b12860d0af12f142f61a9830ca0db1b14363808f0f9d06567cb8dd9032a3c126dcd06d20c612846dc405380a6117a85ad6d7202d42ce8598d87090a360a859c48d093e3efa857d0af058a0b2c6d050af9b120b447d2509da13a0ea41d28ee0a13b4cdc7d746859b123f042448fca8cff19fc34246b18d6242724c3c9ed0db2261a854c76d17161972428c85108bd429e018801f02a9428e409842f04fa117a84ecd871b0211f46c14fb785961ac6358849509123eda358c6b11f7d00e601d8039000124966cd847d1b390cce492833298fb066c84e8c7c8c33186463e509d892a120c777509b8d3a1a7c6604b178a522c5a84bd435285d423624490a8a107158c169c44b05a541d6228852a817b02f4856901f0e02428210fc21f197541c6391843e9e7f1c8c31e8f3e9817302c5a64bf585d24722591cbf505e22c8a7f0c4472af24f8a7c6c6e314dd087e10f8ca8962f2c5c385452d8e5214b212dc3a100a2096a723c6810781318e63185b30b523212631d4d318c532f62238e4729e5322e395887f1092111c32587132739295665e8c3b19163e3434e85250886285a16ac6990c5a0b522fbcccd169e3f8462245e98bde17a42fb8a5480bf0684228960b1e9e013402f827b0152032407d84cf226d3f3e2f585e9146937064fe85eb158d29761c687c116e1292652485ed0bea2972619c1a10292370260dcc1b0be617b461947cd9e5a517409387cc9f074af47c14d85849e361264bcfcf29c2179c64b407f919e01fa834c1432c06418417a4e75834209ec73a964a9b83114442a8dc10ad541861c9830320b70f9c47b8364a0a711345f65021a96a2a1a169c2d3074140561fb83f512ad3fb62f885f5137d2b6656c86d515c109061208feca027148c5b54c17982e149c62f500d829a04ec6f15005a2ee5a9497250039a4a35149864c1b983617bc6314ebb98de281460d4ad79d760552095cad70256271a7facb2701aa31ca215c52908552c061f583f516012fde592943f17ed3fce2948c2e9f1b119c65e4a1f87ee0fac50f4a339f1a28ca7f7ccc906c62d2a7f6c24914bd2966aac8a589f8f11dc21b85648613036c18442d38e4a0b4a2cacfc72b7d0f661a48594868b1b541a2437587de0dd2170c3d905c121562a188548b9f17942e743b78e520eda2c1c74f0b053fae02b917a8f3b00c43ce42c781d60b1a7f3c2d72b652f36ac48bcc8d6b1b3435a4309819e0c22343c1110d0d0d1e1f58346901b56244064d15ab123452334c7310cd129664b2824914b13f8629283d696070fd41f58b0296130fd41f58b0898f7110cad3945d18f5278638e89e09fbf111460d4fdda07636bc241902e9fb741ec3474461a426014c2304fd9888e11144d74f699a8e1b746a04be9888e11145f44f3f8c7e3cfa4e9c9d30bca27726fec0cd1bf9242e9d38547121532ae1c2873f05660f040c081d50f85292663185f11491316e65c85ed18e9300663685ed195d2fce27f890a8f4b4c543d24a5794ae17942f58a6094cb29946554bf1ab7a316a1c4c03108de3da2169c3891cba0b4c5f647d98fb22fc4ade82f118012fc662d82f117e217945f94fcfa9c2317a62dcc5b18c51bfe25b8a72817b02f437f4fc7804a2b9a7dec3f317093ed61f98998905b0fcc41647cd88821f327d4c3f316f12d7e1f583f316bd3e9e1f98b908dd3595c37495f49f4300945854c81804a2c12529cc810be2294a749c9d70be22592532c5f114c92a9e7498ab70bde2a9a7cccd95005e1f0a7c7c63d2c350dee196837a98c30624b4a85450acd1f163e2915494b7527411c81cc89bb) (q (ReplayFast.packedGroup 6 0x4f14b2c80c9018a12e42808c0f081609543a5873909b611e42b28ca1088207ec4d69103251a48fc24e904283f7102c4b48d4710f6357451b910d1b1e07ec758468592fa47ac0628f8304ea0a147a28031030a0164b2c8101000e0ba4876922b128a0a1c20582550d0a0e8442a8a950b76136c65087690fea25a2342c031018a0614b2c80c9081609541cf85630d0a1cdc2dd84db08f232844ca89ad220648fc81684932085265620589691aba28dc20c8d8e8d0b00c40c2840b097214046078255255a4fc47928e9b09da47a47508d350d0a25a677290db12d125f613a82851e8a00c44a2828704aa2b2c4be83a110aa15a498b871f015e1da421688bf18ae06224bec03104ea0a144a2840b04aa0e7c4ca80bb135a25f439c85651a8a112c74d860f247e14ac88949958062062439c92ad13292b2e13a82851e8a00c44a2828704aa2b2c5758855117e02bc3b493111a8a5aba575c7450ac60e7c1438275050a2b2c7a2894500b212e42808c0f0816095457585bb1a6a0c3495693f10c323a6c9a895f1247e36b48168483207134d66a3887b1aba28dc3168f490bd617c49f88e9b193d2bae79f872695973d1401885bb031125f64d6840b0aca3514225842d1d3614ac4d88c570c1e25f24d9c6e317c925f691f904292d33b8c0cb8f7489971fa42c484cb087d1e1e06d8b1e8d0b48fc889405984fe0162214cdb71b550396295840b01ca26b44d89029208a126c6d440e5881619fc072830d861a06a40cb8d48861b3acc0cd8d6c81cb351c34f858d1a6a164a02cc28508521e1c1d0830d02aa046408a93030062096c14382750d0a09544be93c500b24ca41f186bb018a03647d1935112b645e456591eb08ea16c405d80e480b34f141428155022a04640188255081638fc4ca85b100b2469c4b449958e7218424bec1550232045498180310b861ce46ea897d1c7e168c8718e8f015213ca3c3c38717da0cc486f4429861a0a1c14282750a5610a49e28efd0f0e16c44ca8bed006a11dc1d0811500b316c4143828504ea1a149e2828702ee47ac17484db00b200fc3a5958121b526560578255006205541d0915515d61c947048f4d0ed11e1e1438285061a10a477e93c504ea1ce44d98bed006a0e842a5811512fa38fc3084429850e14ac14280af061a09d434285c30e721e1c4d98bed006a0e846ea854b022a045c315842912fb4ca406c8fa3132910a6143852b050a02bc12a840b085247ac1748007019211d44be8a371e82296434f869b18fa27a27a0cf71090e3db263ec69f0d360f245f04a379aba1a6c6a344298a02102c2e185a5162a14ac51882550c324d0c23a932101b60324b5b83770de6300c34b8f49146e296463e8d4708523d047b84f498e52559a30cc40b1c5e18644d64e3f88ea4a9499080db04e126ce142803102aa2bac8aa86410a5602bc14382750d0a3d244d791eb018e435a4d7c52b04aa22fc4d689b1205238fc4d789b29e931aac23787a1000e0cca3c3c5c304aa577c12d87870b120e1c1cf8185018a47ac88c4acb9596517c7ac4efd84b61e1c392871f0e460e1c5f6818921e23d8a704c8bf21da4a32186c275050a3d143208031128a0a1c18690e7070e1c9c70491eb018a136c40286ca9c1300c432089451dfa131470488050c2e14743614efd8062062412a860f0d96035c06c821526a2256c7bc8737247e1aec37c84790de651bc3a38f49136242cc6e98efd23824062873c641050a0a1c13a90e723d60ba400380c7223e1cdc34891070635447e32090d6a22726c482150e7a1fe00c40c4825521ce215445f80af0ed143fe0188f4ca1cf102c01881890c8209541cf90e70e4e183c7bc89ad21fd3de639b860f03ae02ec86d87470cfd25a605d89ad1ef10c3613a82851e8a19044a28287061a0e1cad0495b81ae03141bb46cb83da4ca2306d5df24860f8a186cf450062095488983a110aa1c7c057911f0c1a1da445f91eb018e0314064830d0c2a1b2a306c641098a18323b4c9ad162a14042058255180607c44c58e0d12c625a44b2895b136217bc1b1869f0ed1447e7a283a10062251494d95fb09fe16242b447f58fea21ea88cc40b03f221ec71751139e8a19044a2839f2b41440e2058255135a5a647bb4f798c1e48fc8244ea1830a18547504f5b9eb63de43808f708e073d6c3818f709dcb3b940cb8f768d971c8c38f8ea1086a11bc37c86caa1ff48fcb4c8f74a1fb11e4ae68222a1e310d418d50e7898a3a6a86fc723216a2fb286ec7c10fda00d286dcf47043d435e186800a9e9b1314b574eb19e9a067c75850d5812a219a868c64120da444437c50b5897e1b2284bc4b92caa1f3a635c7290e5631aa796c6e319813286aca85dc987b31ac7968ca0968f1b745aa4b1b8ea2302258acb1b0db21b5c36a8b1496372c6c5a386df18792c6e36d86dd16353d1e84b90b50d323d1a85acca50bf6324284bccb50d3232ba846ce51131140268f78cba9ca31b6436e89e292fb25f44d88e51032e3e2423e8f809ca33bb423e8ef492fb3bfc7e68f911ca20ea40cb897ca00f4ab42cf4c9384f20a2c6494d21888e319a65bcc5f088630ba4d7c58d182a1114223852904ba26ba61dcc69088630ea632ccad088e319263ec4ed13ae10a46174c15888a111c60a4163995a34846028b4102c632da30ccc7d0c313ee69418dd48d03) (ReplayFast.packedGroup 6 0x2654657875d0fbe3a7c2d986ff2099192602c828512fa07c43408287015e18649e286488d0356dc3e087ed1f3118664be8287015e1a046638d4700b207c430c84b90b7e16946078501081609d414295e115d632bc294899523de3d1c43b49958e5633d45918c6890ef4eb437fcf2d19891a06057805912fa07c430c82870c9312e42808c0f0e5221bc423916d18e6332ca6b8ccc8c330a1c355873722a609d41428d9515d618f42618037246a391ca8544c38c7a44a437f41f1850e02bc882897d1462303c280840b08b207c49e2852b033e130c6638a2f195e1d743ef8e9f1c3630fa261ca310e5221bc423861922da18bc5358cb11d7621dc62041f180b216fc2d280af29820a1c882897d1462303c280840b0a56192426186f103e2331c517875d0fbe3a7c6608a550dc63a5c72141f18a0228c40f844c3881625f4143852b0a0202bc51885a50c921a046638a2f0e6e1aac02c85bf050a09d422c89950012365401884c313b928be3958c171a0527768828c0f10de1d7440c87df1d3e31ec61f4995a05e290c82246818a0225f414380af146216940f8d10503e1130eb79863d2ae2130c53941f1981e07c2324d105181e351c0f8c6190e2618bc0f8869f0c924e7463b41f1a21a322c7ef41d39a8e3574394910b035d067e6a38d5d033e28dc0d740af80b2277402c8681278a2c3402c8681132a4f14613828712fa116420580330062007c32080af21fa28bc66a80590a564f14143897d08b228c4205860f03e2074c0bb82e90e962b2c38f95d10742413c81781bd0c3632da0e9c60f162a14042058cdd21b63cc481681d30d32523a66ec72910de211c8869335291d26569e28739132a2c3613a82851b2a023401480cd21a202524cac0330062007c320854921ae265418d80d701b610d48d84681984e0a1c4be8459146201642df8b0d04ea0a14a608d950052033c23987ed25061a02586c0590b7e309c143897d08b228c40198031003e1904057852b161a43f43408cd5898a153421f46818a56102c0f88cd51c5e07040e181bb05d2001c706868106e2288a66ac40b145e2c5429585010e5221bc4238e2f22da07040e18e0d14dd315e3958c6c984f25f451882870a02351c7b48729184e4f1451b8d5d035e212c424881d10fe1d4438788c70f8e301a613c059184e09d414293af1b29309e02c85bf12fa28c41438f691a8e11642958b0d146e35740d7884b103a231ca7988c0961b19043558737161a0ccc0038690961b1904883843706352bae86e87c100523652565d02b2082124c01f4a2f8ea233545178bef012e2c32521c529196d277614282751df626bc32091531b2926be36490bd0d852656b57808f098a3e624bec05912d305241d0872522812276438889c92bb0954b4c89c913ca27344ef89f119d6169c7e148a99f2e436c7ca81971e0522766778f488feb17b44ae47698be2277a381c62d1e911a167cd842120451a0627f88a90cdb11f481744ff890e120481444f78daa1b6c62542fd845a366a0d7c62d0c9628142238be908022eaa0cfc8492649066e0cf8ee1033636aa0cfc19f035e35220fdd041024336ac244903680b3016406093151bfa47ac4988255113a4ebc186405984fe0162072c5f1184d016602c81fb1c5207ec02c80e502420e8438f82fd05d21d2a17ec28517da0e2c38f8725050e102c12a93c50e960b9c17e928d0b623d8c27f843509ee00dc057876885fb12e4280840b04aa02ecaef92b9030a06242cc85dd018a4d4421a95b7015228b433682fd2ac238342db8a4285fb0bf46a3466d881609549464121824247ac07f82e9081609543a58739099716c494641218816095434280bb135a0a1c9e2828502aa44fc08b87390b625a647b940e583f601642e1828701ca0e84142838b17da04848f5922b01fe0ba40629659020219b41648f8309963a7427944cb8972140412a8a3105fb303c394887f1092102c30c916d0c5e35747068a6a82430a145f6838b0e461c9413a82870972170c2d28501181e102c12a82fd02424374adb8703015246ec06380c52cb203ec0c284cb117e1bcc4d686970d02322c75c89c48e0709543b488bf030a4d443814769881609544d68e0d12d51c0e2e18589030a035cb2b895b09961bcc34b95b709721404607840b04aa44643fa8441221a1a0652c8f5b198d132e35582c885fb0a1c2e1840b08b202bc4d78739099503960fd8059050e12e42e187390a02303c07291eb2456011417e80ff073e0ba479084030c5613cc51886190cdb102c12a8a59198e351c3818f768c331ca47a4869f10fe1634424865081cb07ec25685c30e720a1c02c82550d0a0a140aa83830062117c07295e3015203ec6fa86190d0244fa072c28701ca0554018845f0972170c39c85a50a02303c205825509e63c8428f913f0d5600dc7a796cb0bf25b8c33689ad1fba1da4719869f14951da612a876914b2275c66e93ba8ed31ca434f91ef13b919b625c8501181e102c186867f1a8e1a7c3948a4b201103960aa803108be170c39c82550a561864790913f0cda0392342c39f04b507ee02c81fb070e45543028275050e0a1409e8e5d01ae036c4a286cb0d0a1ddc9938e111bd61ce430b46858d0a1d149f84685a5d616ec30b41fb80b209d41438285128a3d14018897d23d643b41748007020203140c28f830d0a))) (q (ReplayFast.packedGroup 6 0xfbc2168dd909d1067e214819f085a076c14380592b5e0fbc01980af08de074c13f840b062619b436587dfa136331a365c52b0d3e1a6c621858d1966148c814466da05e41440fe8c3b0c33111c04b41d3946e09fc0e9446f833e10e402c83ef015e1b0a214c19f03b60164057846d08de10b4ad78439003e00b439b93c50d1a170c158827f0282352cb028007268e07120edc27f00b202bc0cf83ef085a56bc35581db00660c4c3a496010816016405782872b5e1a5c0e9843b1e32303c29582e90c321d740f887df195e3a7c2d984288c3313fc30c41d3ac02074a27fcb0b16121b8c58341d39e32303c6a083f503a510fe33186611f5906be5dd8bf718e9067e1438059015e067c4be81af086619cc218801f006211640a7827f14f6455c9b486cb0426010c9c9837b018e1bca0d7c97d033e19b401980af00b256bc21e827f07420c4c1438127132a06bc3a5871d0e3610fa0d7c52b0816169427f8d47118e28dc0d784471642306a4cac63d0ce525f602c828712fa1d2470c443d8e4a41c20cfc0af087a19cc1438059085e56bc336801f132a09fc2958f19081613fc1998d47118e357451b844720b2119c460803f0086067c87a8213041e1d14a38966527b919b605786410d86265405786410ce6016421795af098a09fc295828708162c540cf84ff8cda13fc8128493206919b681d866d2089067e5b48c031a820fd40cf4995885e25f63a482e9111314ac0bb41af9a8e231c6ae84f7088e55e40d746738d56542a057c059015e0fbc33986831efa10b44be842d054613a2339c0590ce61ba67be8683911255d2339c0af0066476402c851b0d061bc437b8673278a0d3479482ed04fe05043e0468388720fbc28d8679086e10e41f7868304fe0c6a261c71f06350fbe04784351ef902be26180af00b20a1c4ca86f10d561cdc9e283ef135e015422f8059015e130c4ca86f10d561cdc4d7805510be41ec9e283ef0b4a595c6078287081600c4218843314e61a4415180db0a3a400c2ed84b9081a1ba40a093df041a001c11f89cf0876277410f86490d3e2c1464b9513195d27766d69039091e413a4e7cc0f1a8e231c46089cf16a653ca4e7c7291036207442494db16122fc444046e98dd2170a4d7c6f12caa13a47be85110c7a29ca4cac28712fa0154169845f006610cc13f89ae92fb5954ae18f7d0f33190419890b4898702bc02c808f1efa12fc25e86f10d561cdc26140af850e02bc02c8799050a4cc40a087250e464da422c843f2742365a44fcc0708022f623ccc287015e016444f879900aa116422e96a9029e0dd48ab843304fe0e84b02871f0d96084c9c9831b2cb11e66aba8f7d006600c400f897d278a1d2c35e879892fb56bc2938f8f0b85227e13f86ab11320a1c0578059113e015422c96a92726053c1ba91572c0a1b2c109489f8d5622648f5852b015e016429381769133031c06486f88d9745a4b1294c70bb5149e37895af0b861b2c1d08275050a04e435e80950a4e3df235ec6f10f9e1af406690d08d971c9439186ca8f83010c0e182128d9710fc04a8f7c8d0342740cd89aa8c47188c1ab8f228c471be458f86f2815f016404785171efa00c400f80af04fe050434093c50c451a0602c80af2662050413f808f1efa007c018851727de16fc3409605268a1b2c37c86f101ae131420646cb8e3e00c45398941098a001cb1281c48d0302bc02c827f0282023c7be801f0062145c35586238df21bc406384c5015a1de217ec2e91c5d02be13f8059011e3df421795af0a2e102c05785c305f90c666408b0316120c64580443b8e522652057d3ef00b2023c7be80af087518160bb82e9007d10ee2178526815f01640478f7d0e3e02bc7b1842f2b5e145c20582fd8b624f1437c90e529ee4a32057c0af00b251c41cf9092815f01640478f7d085e56bc2e1871f00b2023c7be843b003e00c42d195df05fa061406289ce812f31dca7a8c7480b31a0404b80af262a01643e2827f0c461f0401883870d9615342ed861701b61474a3786048f8302bc02c8681262a1f1413f80d701b2181432087c10e6e19e243bc89f094222646e247c1815e4c5402c87c504fe025c340838722aa45e4909935109d9188e057931500b20a143e2809704fe1ce43114681812e02bc98a80590f8a00c413f8387050a3bec25e860501ae1b2a311c38727e2484c01b410f8e9e317201fc03f2ba221dc833848520b100fe087803e812f0164057827f262a1f140199155050e45341c386810d76188c04b843926424ab439c847901b6032406c877d0c09025e29584590f8207040d9874b0e72025c295897d0a5600fc2d985a910ee308c911852520cd025e2958459012e25f6ae8810f821e418c2439054812f00fc43b8fbb1dda0ea404b4877892211fc84047c188b20cca311c287262a1f141c382e90f824ab439c874708f2032406c86228f8314ac8a684590e9205da293c7391651025e57d80971779137e0838376812f28c45d58bb9176e288404b852709bd1a0602c80af050e45348aa93150f8a0e1c3558737278a116429592ad03820cca057c27f015d19266d79045091240ea30ccdb120621254823450198ea4e0442288631fea31da0f8c72910de3ae48868847088e3aea057c97d050e02bc3248cc71a8e016414281f10d0218649e286f10972303c280840b2bc2) (q (ReplayFast.packedGroup 6 0x46498596311c7e168a513c1dd0a7e009c1c282870b7639a49f396b3141107765138027050e1cec4f3838508b2288414281350a5609d4517874b05d207740bb4a2f84ea009c4f38a27144214ac09a8285050e11641c2873b038206d41e082dd03ba0cca513c0270e76279c1c2813d02920544ad282ab000e0b7448282550ac6077429596990cbd288639d838504b60f0416e85c31209280e86b80db1cf527a6176895b23a646d24f3d15f004d273e394872b139d27766698d07091234124e7d56f1489270e2948525146926be39086412769269e7078e730001012e65686db186900567a7804b002a02a427480c92a5d2696a7283bc93474fcc1e949a184ea4c04152817d055e001c86781c51d6a26763a08385050a4c040be8dfd2c62219c1c180350872168a4c2c28504ea0e143a090d507820ef4320818113091a16342867f247d04961c29301054a05f44ce8dfd055e00c409a854b024a1f14aa2499f855e26524cec285070a4c041528dfd05561f3c4334995aa8a58c42ee49859bfa1f0a4bed2ad2c7922a609a81751ca621f600381ca9013213c43c451d8a3a19e23efcf2b10f91f6636a86dd16991dfe58a8a3110811dbe65686d916751c2660285ed17f112c6258908c8e0b572cb6e46ff987e32bc9db89e486cb576c18783648cbf511ca1684950cbd0c3e06b830f11ed1ba6aef932904720f8a365c3f50efd1af6a678fda8d034b8c336c3e111ee1042280c5630a01088e3b682228c47036c1604527820e4abcac183768a07280c12b41a58a063f720d1c1a31a7606a473c41a3834a068c6b645038a06369424790248a07126c2408da68a03429c02944ff8dba1b545a04197845a1baa0c9c1930346065c72c41939cf2064c75944cb8c860cc2262d3f1006912de9f08ef313cd12c672886d5130911be6a38447118d11ae7b684211ff10b4e71f82d30c8243f221ec45520a510ee760951a8853557c278442590f623046ac8d5c86631f3c35e808d20d90c360c681c485a74c8471f843908d619e20eed2ad2222431202cc0590ef106be75983a91ea1058e20b84191ad63d7c2418f5c815f1a7c34d89e88137355469e4059815a0314206402780b2009c98a8f7d070e09fc01280af050e09d49989155131e058c0d782d3061a1aec0ee83310c1e51bc30683e30136081c2d888a8866307942a684c50bc10c369e282d3835e009c02c83872662263c2e1409b8c1e48fc47d89a1133e26a44d3899d134a026c4d141dd97aa4abc5c441af804e0e1c02c93151efa067e13f80250c8206ba0b1c02700b20e1c13f8025262a3df4057946f0c8245549988285050e09d44c782e705d2058c22c852b035e170c2d8819f03a6076e23c817683a7036caa741af8a9256820cfc3e3040e4a32057c059004e4c547be838704fe0094320828504ea4cc44c780af02c622648f5862282c74f1444285c2815f0164013838704fe00948aa93150d5622640b183e303ba02bc105851123d9058e92783592a9d02be02c8027131e0a1c22c86ab11320b9c98a8f7d070e09fc012864122aa4cc41f183e103ba081c119851b0a4e586c265402780b2009c3744043808658e2013c0af00b2067ca3781d304fe0cc40b194b5097206bc22082d3004e076c1cf830d07df1a7c164c69b1999076e20590511fd20b243ef40279aba351c34d8026835f02bc0cf805902c6074c0d781da873f1bfc66341db881652d4a37827f2b5e0cc421d84b9181e076c5828cc7195e31b42f688410a5216cc43193590dfe108438441dbab5e51bc13f83310816076c04b8447205e3f8c164c69b0d3e302c66441db881656bc828903103b64cc438f874b0b7e0b241f78fc909d10b2681884812079076e223869b18fa270a0d7c0592b5e02bc0cf946f04fe058ca5a81d31a8e1ca44638d5d0972303c2238a3720e63bcc27f82fd2215058e0cf8059015e51bc13f833103a6303c205869703b606bc169844d097210ec16480af033e51bc02c827f035e113425c81d305a611040ed869702c60c3660784ff221a0bf604b85ed144e316a0b1c4410d2e51bc13f844d0972102c1988653108a218c42482e91b6210b481e843b05fa1224382816285fb51bc13f86970a0106be02c95af03b61a5c0cf80af28de09fc19881d3181e102c14384b9087606bc164cb05198e32bc63685ed10fe1d9c29486ff0e0906be164843700b20fbc057819f28de09fc0e98287097256bc0ed86970662303c2688425081606bc8188fe3204e13fc04b86b30a0612c4404876f05fa4d0463185db0fb2322a17ec2c30e724ab417382e9073e3fdc6d28e9901d648ca0d7c0af033e01640e9946f2b5e1a5c13f8447035e4e0463a42c988160164ad7819f015e51bc13f81db0662074c143869700620b2421e933105ce0ba416e842908de0bf471793510fa6061418689e488df40c48128fe3204e3fdc7d586b30cce3fba214c1890b8616c434042fd8972586c315864d035f21144318843237e111c6908c7718ea10ac0d742c980b2076c25b840b05f9076e34b8059033e02bca37827f03a60a1c0ed844105a6009a0edc059015e067ca3782871a8e1a5c13f81d32b5e231c2238027918e351c3948d5d181e350425c8ef31092058c0ed872910fe009c58441638972303c7d081630bda21fa0edc5ed113d074e05786ab0592067c02c863d0ce6) (ReplayFast.packedGroup 6 0x54fa57dcafb1ab52c0e18586c495d740ec3338fb2872b0c145758a45072a22d2580c3050cd92bee1858d1480d715040358534914f130403688c90e42229a0ebcdc10be2075a575c3052cfa1bbc3364ae987ee293256cd2552d212b5e1fb83f314312b2e15584ea9507107c314404b8daa012a53dc07102b529c62a090fe946717a451942df804e0b7a535c0311e35230e01388c294ab009c8024a4f8bca3f3a522c64121691dde2a1877694871c946fd4a418e52460a100c3f704011646013859094734e8478748eb8db6471a413c74f104d22be3a888ea8baf1a7c2eb48059c0e2012453c8af114d28d606d8d7a8c3717e430d4a27a7c23bcc6654a21860a4ba447b8e1f00151196232859a9417305465b495d92ba29c24f4c71b1ca6378a4f3cd451e21013e09f804e939f2ffc5f792db182126de63b8d8b192926be48189088c731c9c31c85668eeb1f743ba429f87e653aa14ec55b28ba0a7414f896084db1c6c39183bd0c1205d413649a58e4240342b546098e4218224d1c15b039d268608b9498933b0c0c7404995999a149462249878a7e4c1c73482a11da6054a3e0c1c10f81261611d948292fb2e8c5c38b6d216e2e5a36fc6df0dae2d5204fcb3f1a52251401a8563013d257636686d7147124963a88aa491971c3c2aa810e917b232c650489d9182119c6ae4865845a0632420c8ff01fa07223bacf3d10811b4e09c838504f21dd46f58ddf2b85016636986cd130d0136b048779009a01623e9ca830bda29f23e2c0272c251f0e1e081b522bd1ee68418ad884db09b46f180cd05751dfe6f18de68edf162c1e046ff8112030445e46db804e494a365d321254a1b1a360c4bb01b91a0e09a814500690dee026837a8cbf012c36b8c2e8a03484cae144c38b66322a16ecc430db632fa13fc27f147e14f452042878a762d5a142c027295109fe29d8539149d09d636d86d5176108f614582791e89017e987805e83af17944fd41a5848e3aaa0b1c2f72185049609289890dae25fa092c6df0db226da013c12502c64f7c9e285bb004e0e14159958d04b655d4655419f8d3e322a0b1c1250e6e4f140138385056656348af8113036a5692092c1d7047a1a0c7be8125070e067a092c23d024a075c3418f7d003e00cc8ab8739050e009c1c28163120a0b744d18867255a0ef4a9194e521e5058e0eb8739047a0494013827f050e457c3418f7d22c20e1400f803122ae130c201827513d20abc16c89a3255a4d443e9840f02c6069213ac28703ae1ce411e91570d063df4013838522be100c00f916109860b7417383c1077a060c2c494e5081e096406d8533063108f60eb8739047a4c541c3915504ea0a141c180270a021f142df897c8a0308f40eb8739070e4c5413a9155050a0e0c393865f04fe0a1c0928a3515ae389c16e83e70e961b0428080368d0b13fc3b7423d83ae009c4f3823d054a04d44ce423d804e0e144f3865f03ae1ce451a82af04fe0a1c14281550a9608f475a465f83ae04942dd853f027a1ddc8a987c286330c64210865e86cb291c3718a4883af075c01383852d0e0d920ebc287024a009c13f83850e76279c34286cb050a04d4201827503ad1b2e01389e714421a1639d838504fe049409e81510292569415582dd0e96158c0eb458d9f1a299a262c2dd1209118636c86ca863355cc574892485a70c1482d420b9bca12f42f085db23aa082caf884ee847b12b43a0815502260efc207823d05a6368a16ad3f109e1075e01b9655098904960eb8125262a0e1c8aa898f1efa09fc9988275050a04e40138ead05a904960eb8027070a0a1c8b0915f2d0e052c09c827505aa049470c95750a56219c7be84390c0904960eb802704fe0e148b0915f2d0e052c09c827505aa049439d84c30632364c2a38c9d27e6176cb0387490b0a27a4b23930a8633009c1c281d722c2457c0a5873b04fe0a1cb43813904ea0b54261852b08b2049409385a50632441460784612aea219c7be84390665130e00389a500ed11865b4869703e2315c5b4884110761bfa1bad545219e083a0a7c359132904960eb814f004e04941c2915f029604e413a90d52aea1f3a0a7c1d7029e009c1c28365a2c2457c09c82d58b861cec48282dd2b49053e0eb814f2b5e0dd4143827504fe0a141d08fb7135e130a0eec5251fe5075e4d09315070e455413f8275050e0a140eb8de5004e07743a0886705aa44bc32292ad144e389c2df963c85ab26841c38027050a4c5413a81dd10ce1d040eb87b903d20f9c36091dc83af26848aa8127070e09fc142828704ea4c5482d836503ae009c4c2812521aa0b6416e862b227a19047a289050b4a11843a7810f185a328c65282d51951118612a852b08c231ac4e7886488c3282c58a8a310a561dfc440887f107620744248461187a1634328446184aa5a6444e86fe83af26841c39155004e1cec0eb827504fe0d9498a87c5050a290c29592ad050e1184302852b038206d41e082dd0665075e4d0915504ea0a141c3827f06ca290c013860f14621cec143825b146a095400382d905ba1a1486d81d7202a2572521d315027a25143e795c5004d28be2ee823b1941267615582af133926860ee8027050e28bc4d08a2f004e0a1c5138eb703b928d6013838504b60f02517c9e7144e009c0ee8741070a09fc09290a7050a26140aa825b055e)))) (q (q (ReplayFast.packedGroup 6 0x44322d0cc371a0d13ae295864708b2092c1f7cd071afa32ea125c72910fe21bc424881904961a6c779424b991e44d463842238e7614ac323845905664f7c9e286ab1ca61694b008281044621a479286910a3612bc1c683ef0ea2341c1258c0687df1ca443788190d3e26da111cd09221907c60ec8223098a07c21bdc697120907c632393c503e205f43a084eb0ee65444b1e9593003e23aa0f8c647162a009c39989050a56191c22c86970e761814883876d08ee4dcc9a0835f0d8610dc2ed838d181e2da40f8422383b20dec2df82b30c8e2c5401385a10bee0fbc39d85a5000e14ac32384590666088c1c6835e8b431cec15985a50c8e2c54013869705c617dc3998223071a0d7c2d042238e66432cb0085a10446303c0f845a18a56191c22c872913ba5804b74887f191621244488b2486f7191c0ec837b0b7e17a439d85a10e8e1cec295864708b20bb43b2838d06be0cca3b2c95b0e7614ac323845923a64b7c475801f08ee0cca2d0c5a10e8f01c40dd877311d5168672982ed12b60f641bb80c90b420e3425792c28b4303241ec937129ca07ac3c492df0dce32842d045e98d2e07641bd80272b7e16943238b150d561d1c0dd87732ce257142fb85e88e8f076435587470d2e0dec01395bf0c8e2c5417385f70b4a14ac32384590bd20e3473f835f063117de2228a8886f71f042fb82ed12b60dec39d8705071a0f0473f81b504251c168e983bb036a06e410945f78c8e2c540ec80270d2e1d1c2df86ab0bee0bc499a88492c021c141c683c11cfe06d4a0e873319ba11143a78c2c8e0b1ca4573887f0ea22fa22fbc5a50e6617a41c683c11cfe17dc0da941c8bef194c425881d16d2232c88645e98ca62114431884b100617a4b00910c8bd31d444e785f6801b226400642f18c8e111461c41d983b217a417881370b821ddc45a42f185e207642f481470c8e1c141c685c10e761b3c8309069128a484c2b247058c8e0bc40ec85e9098e1fc478c80270e52283460785c1188e1c1434b80e510fe21243b285430aca110416e47f1826e051c61087650fe20e349738d7712791fc62a18027141a29c407285c1188e1a5c2b2844109ee300c8864765826e22d22f4c1d9228215142a188b4886715046108237a5f6349c034930309b608dc65341d988660bc432385e90eca051c2e0873b0eee39dc5b882ab077a0f040bc951f11d644c413382630ac2103c91c81d9006d1d9617884330bd2009cadf8a570b821cec623856d0ace39dc34b84410e4a0aac1e0951f0eca32748864765a262300a2f4c0270c8e1cec72744c78b824f12219c647162a0bc401395bf0b821cec62393c50a561a5c9c784c7028e1b3c07284330aca1c944a2835f05561dcc0d9817688671ca4323844124aa11744c8921308660e345018c03174e5ba44178b4a81cb17a407246cf8a821c1499396b32b89131e2e093c5188e1a5c3238b15004e56fc98b91410ada1c8439285430882495422e8071039e072c760951f098e19e4aed8c0f2bae4432349c54119410c8e2e082731ced0bc61788273050225149b442f18c8e0bc458a86dd0daa1b3c01387c926d22d441918cc885e30bc434b8c4685e32b64013864705e21fc43b2802715ce300c3e484410d264432178cad9004e191c17887f1804a1f24191c14310aa114c57d8b4d080a12ec2728a3885e32b643b28143004e191c57393690e3a1c942a285c10f922414220816919920ba43bc865325be073c048884d07fe08fc3f887d10646597460882f1199d334e5de96349993151439287210e3a114cb488169169a098c96f877309761b14a728e7c95b3191c0138ad90f9132fe39491bc98fb277c2f689c8905f20bc63e4cb793aa17944ef4b21856656323b4c76912d528ce028829a905f20bc59040e59466293c0724b218e522c82656d5f315a932ae5a185ed164d327636a8b469903563408995a498fb1b7466d4c7b854a165e013859695e32bc45cb4acb871e2b2a635c1e7004931a660b840e86130c24a8d4315862a533cb16495582fa2554b494c578e7e2dc41de83bf056a38ea621c4471575304e3cb927b020213ca4a7c74114d6304c2a48034915722ac4a74c41903a1f1a420c841039530f618195408f130acc94291d3152a1e224a7c40f2c6203644a74c3b9ca600d2010c3850052032c6fe802084b71cfc1c28c2904b60464ac683bf0cea19ec33796e0986b377c9654c278e820e1413c915f214e096c1678c23a2e60f0260dc1392005305e062817929f130561c2873f04b630a4ac681190cde1c9a605c02b00320a6234ac73f2b1a0ef434a8179247130169e484a697f314ac32384591fb226c48314bf7841600d25f8c0d71daa05e41ba83ba97df050c6c24b5d87e62d725dec0db06b253ba5ddc40f0359258e7f687f512c52ee6017838f0556569216ec6470c9e194c31686d505b92eae024845e96af0294a714b4d8536098c9244b41961200d228ec51d0d852cee0e081c32679079e982872103cd2ca6ad494bd16e512feb2a95c3097e324a591c7771a512c86437951d1e910bee31d82fa84e3036c25d8b1d04e12c7e185800a963b12ec28884e8961b053458e4b07960e1dea585d46f0d8a0c2c01a42fb9c3e0bea584c13f163922e678f829a8d8348ac27842fb8d8a1b0c17d86c083cf130469394bb03ca079c45c4b078066) (q (ReplayFast.packedGroup 6 0x5342b6407f8722044c590405d80fe191c013809105e601743ac80cf018200b400c8a0d2c4e2d74299845f1a4a111c1f7407f8122033c06680cb01820e6c03f85bf119a4caa03fc09105e6024406080cf0a660e6c0478089005a00640138647063a01fc22f84ed01260bc44878901123217cc2eb42f185e20b2622382c885e318b436a800911ea23f43a885ef1e91024e489892f05e20b2203fc02701220e6c18e86d50012233c049915300fe1c0c4a4431d8e52236c4998943123a23e431687510702209c49388cf122a17b4223831c8737033c066808f005a023415993df0d5611cc942868e863b16a4327424b8c5a29020f8c69b1915076636a819e8167111c2d0409183b202440598447004e17a2059c09103e2076412584630986111c2df837b08820c741cd8c67012e2cac36a872907da4ef4294862d09fe1f7c05986b487db1b5439484eb27790c7663383ed063a138a231c24b012207c40ec84630986111c633844118a614a439486d50d3e14d4639862d0446160c36a8c5d18ea1f447a4453589d618b42f285f10d3e14a429a8a3f189a029cae193d50952314404b86b48a6b088c27fc5f1149a2d8c3c28c5a89d71a7c5238c590a52029cae193d5095231bc04b862f0d69130e048844703b231da231c091088e07640f880910496319c23184c309c61a7c1f644e38d3e1b5459283630a5239949eb44c38d3e0fb418e4223844610aa236d3d504e2138c29a43ed964e4dac42288632a650c7634f86d5164a316429483d710c621143e5864d270221743158e1718dd0a7e29c95ad0cc9092e048844103e2076401386470e7e0acc72993df0d560354192824b0e4218f4b3880130f3605e48e9893884972764348803329861e0206ac281116a21a4348910708da0c743c04091804e024406a84c51ad10356048875b03b207c4013864701aa092c2f48747068a212c40e8605226a0fcc5bf424b8e76009c15986ab1ca6092c14088b510d21a44883846d086e49ccae295c31419092e013832515cd03563ac80271f523ef4275802715ee1cec9e286ab053d02460ec81f10b5e024406a824b159616fc1bd8a6b07360fb436a84ff1322130c19c85598a0e32e2261ccb11e1a130a27fc5ed05fa32d40b5851f1e56349402a900287db16fc1bd83ed1322333a1f6c5bf120a0dec01387570bda13141748cb3172a1c243df862d07d90e6e2df8a6b105d092e0ec81f10b5e024406a802704961b54164869f0736264427f83390e9e1d442eb8c79190a229c5fe44ff990616a489a8c8b10361c34325439b8ea632d4644834510962074421862d0e5214e42d4873110b615641cd8b9685931b5439485ed0a0e2204437881d108e1f1c389869f294d092e0ec85af03e20244164802703b216bc0f88091049613fc666464f8a721cc438c44ff8c5a3254327913484971d5c3c440d5849616fc1bd84ff01aa1e644c88cb506721d3c64f8891197103562f685e70f82211443187d919562d4c2a380d50fe232e23eccb3d19321f842a387f105f913fe65d8ccd168e1682125c027049613fc3cc869f0daa1f642eb8c888fb332f464147998d3e1b54283910c89ff1a7c36a85ed0ea63cac5a98cb5172e322463585390e62301c1c08cbe8497092c3ab86dd09fe1f6459785b30c5a1a6c6c5864f9036192e424864e8497009c3c4824b0e1a1c3c164864b1096207489a87c7190d1e263a985ed190e32cc5ca92230d3614e43988ef3197e212c1cd881d0ab1024639d82b327be1aac7298091050222d44348691220e11b43c09273063b028c18e4781a20e1e0427840918d564f142d293df05661cec3948647064a1c1425c86510bda215c34f809116851c1631d879913b116be0f881d90e0a31dc63388550a521a7c4c886d50e5216bc0be85bf18e605acb748c750dc2043c3c48d2690ab21542df852910c122462a387f090c331cc5a9816b0a8e1fc404b48558d3e16be2948c7318a60d142d685af216120be3f8854911691fc60be87892afa58f4990851c8f131904473409181222242382c1d903e231dc36a87290f121c1434f87c1109221fc0878b2b0fa3229c5fd47058e760acc72993c50e0a0e34ac782731cfe06d499e82811c9256da382c7df0d564f1415980a716762fc438289388f831b54329478998ee1aac9ef82b3164e1e2434f8090864b1aac9e282b30e760e34ac3958f080a06ec49c94970a4e4d942794091908a218c42687d10daa0d8c66b87e1064a147c370809109e61e043474789964e1a7c4484651922e1c3438793b90ca1141e386870f0f8e1a7c28347658d1e48e437345a18b6617b427b8ef30e1e310442544f78e52245a0f8c1d90bee07c2111c8610cd107c60ec81f109ee088c1f7c5a10c8e11641f7852b004e1d942df87890f820fcc5cb47c18a5234fa3c4c027098a2d723b2c75b004e17a43a385d70c0a32223a3c0270c0a0fcc5c946058eb614a49ec85b310762a0a2f4c3f316f51686323845907de009c7d48b5f098a13ac7de44c58b7e1314a5f44eb85921d6c65e43ef8e7614ac01393c50d560a7c34f90670a5214941f98b64853f0acc013829f16be0e34ac78e7f036a06ec109832d1271088e295864703b211640f882232c0213ac2df837b07de168488743ef8a56191c22c87290bd20fbcb7445e98a563c1a275c52b0c8e116427585a10d3e) (ReplayFast.packedGroup 6 0xf444ef442b807a02bcb4383850e760f4432384b1202a1a8c4c5842b10c654cc4f8442b908a399432685e50be218ac7468960815f2b54b43873b0c8e10ac057869f15c910ae2dd853f1cd223aa057c9f306c225e432380af0dca075a057c5b911a2399475c883b276e10ac3128ab10a5217e410f80af15c112ae4e583cd0b6625ba231c46309530f441e5899a88c700f422fd24d12f1111622283d10796264a222c971079a2a4a215d6990c5110a6256817f82fe565ca7f95a482ff0efc1de817f0ebd0f4e214852a8363111c65e8653036231fa1cdcc89197a319a1c0cac5197a2af21b0c6d50dba2a2a178c13b042507c639d836107750176017801b00624ec474085c2807b00f40f8802705e60174aba8a0c83e300f406680cb00ba07c417982f1081e0e02178c05d007a00a401380190196030412c93a302a6191c067808f011200b4015940d0a660bc422f888f09da135c48483d311190bc601e80cf0196233c1cd86152bf507c601e81df811e033c066808d25061be436340b5871a4b9c97f840505e228841b787ac807b00f402e8027016a11147da40b5807a077c0f8842b00ba009c25b80b505664f14ac79587047253a45cb84630b7618142f440b5804e2e9c215838d0eb20174a74899b05421a64371841d0e0e218c4228853144e02d49e5844105de12a4ae183e716da07942558830896f0fcc01e44638ebe37fa215c0271ad10e0639d82b3278a1aac1dd90d300261b9c34685892cae061a0f8c1df007a017401381f1071a4b9c97f8305080a053400582f129d1053615993c50d56053431d8d432c590bc632081e1116907c60138d690079077e01e80270e6502ce1c8964c815f130497d85df0e3a1c8439295eb103e0efa035c209065d00f6035803d03be0bc402e8027015e02cc1e9838109c615ac78584c30b6a07c2059c02700d602bc01e81df0b7614fc1bd8565088226443f140af807a01ac0ef82f100ba009c323880b08560a84057869901662722057c9c713da02bc296442b8b760dec5048441132227ba178c05d004e4f142d285bb05e210ac34f837503b2111c29685588857009c1c08729004e15ac2d283ef888e19421c0c647079a2e6a178c2f113be272418ac1d9088e141a178c6471016271c7858db909ed077e035803d03be0174013831505e20e041e9c5a106e90e0627185ed0ad50bc63ab873b00ba009c2dd853f060e2824535837b08820e041788ef3108a218c1e983ed0bde10ac62443d389c617bc27f43818eee1dea18ac1df07020174618802705421a6402e8027062a111c4e4438180ba009c2dd8a0906f611044f883158eae12dc42288630542277c21589ee83bf1cec02e80270c8e0acc9e286ab0b760e0463e83ef01220c540ef85890ec90e06159838d2b0e563c20285890d1e0a8cb619519258e0f4c5b44093938a17b44ed407f879a2e9c0498b7e807b0e6c01e807e863b0acc18a95eb145e0b2639d87210e4a38e2048c3cd10e901fe1648380807b01fc0358027007a0fb439484450daa14a41e694952aa900f60138091007a0fb2048c5410e7601745dc80270c8e4f149938e69063a112c5918a5d0c8a3a3201ec0270c8e017439d8bb9007a0f340488ba683c757ac4c28692812317c439d805d1772009c3238e8b143a2e1c34f82230a360a8425986ab1bfe0c5201ec54109c617bc2f884ff09d60244977851b0966112c01e8b7103c64244671823b0d250c56159814fab1e56341dd8773029e2a5203fc05d00fe118c1c0407f80d614d403f864700ba202c01387290d3e17cc1508315068a11042eb93268be71a7c323805d10161ca49e285d78b4a277c4f7874d0a1216be210951280ff017439d8bb9004e01fc18e82a1062a0d1422087690a374c442a092ef02762fda18ac843109e27bc33489cc80ff191c405873b17720acc355831508824c4403f95a512822a5428d91072cae185c975431593be1a7c29485ef0be226e44b58541004e191c04392ef05365094053835b0f020cbc79483148a6b01744f844ff879a2daa275c3cd143501ae035805d004e14d427584ff06ea11142d0c4470d3e0a841a2884b100620fc1f685b70a5217b460244eb89d601aa2b5c3cd16f114d6035805d004e13ac27f82a1139227c436a8699016702cc4ef44ff8b7614fc5358565060e39a44bb87cf0f3a10b428e93cc89d71cec02e82b3278a1aac31d962d0f421a349d88d430b121bbc1c683bb29ca2e2445a837680d701ac164c05d004e118c22282c907d9138e1e68b9489870f345d0446393be0b244f843ef879a2ca2035c38100d60e6e1cd802707da009c02e839b07de1ca4418874f088a1b54a1e4445879a2ea21cdc02700ba0fbc91f89df00ba1ca44ea89cd13e21d3c1cd43ef996e20c42f283ed879a2e5a1cdc5ad0daa14a48f7438180ba009c6614375879a2dea035c05d029a1cec013864700d60a8434d8375140a1114425880312fa0f344ef90b713990dd64dc83cd16d90c761ba85ef063a277a1bac9b9063b0f3474542f1863a17bc178406b8a8208dc97d93030e46136caf590f3077e01ac8ae431d8f522e4a178cb67079a26d2150c9eb079a2e8a0a6c73b278a1aac159863b0d1a1bbc71c838d0e4a58b428d9273004e170cb1f91070ad60a8418d92852a1a0cac8f58375018a1bf2049c8090cd102463bb8d2908a6))) (q (ReplayFast.packedGroup 6 0xa5a010c8cf070a033c065873b004216ec29f86150e961c9cafd88871411008639d8020815f0e14256915f04f205fa049c1d704ba02bc13c915f00a20e1405b873b007a024c8b08aab026a292cadb88ed0a9a39143fe83650ba62922049c1d704ba02bc13c915f00a20e1405b873b007a024c1c1839b19264fc490995c32c010e6e1e88962870723b45538c93097a1402049c7572b6e2da460d851f07020f444e986a106ce1c2ca1288630882211425f938101250e061c08ab70bce2b1a1c0c5e50bda2ad20ebc25d015e09e48af8051070a00f43238d2b027a0e04323803d016e0974057915f00a209e40eb8d2b07a232da0ebcd2b027a5a1c1c281d70703391429a425d89c602dc2f6825d0ad602dc2f6854284bb1cec12e874b007a02bc05b84630c8e0e6c1c180b7007a191c1e583812bb10e6e2f885e507360e0e8a8814307050e6e4fd8381896e1aba12ec03d016e118c2f685c1047b15acaf941b187962ca2087c52904b902de057873b007a191c11e80b7070a457c8b08aab1a5604d40a28033021e06c43a5869721f24f0c0ea8e4507021b541cd43818c1e488c10f8c6520d506c669591610b4a16fc1c08cbb0e521b540d8875507dd0e066958c6683631b5426b86a103b232f41fb8a50821f08f405b80af1556457c0a28135024e34ac8b0873b07021d2c34b8033070a00f432386af03aa39149a78537021e16cc2ab81b10fba1b542ac410f821e31da1c0c0af016e08f4555803322be051409a81271a56458439d803d0b4a16fc0da84eb1c8a0e0463b8b590aae1f742acc83b14ea087cb2d43819a560e0434f86d503610e068b0810f8a521a7c36a872907022ba408794dc8a0f13ac0da86af0e9513b62d38abc89d70e146118dee895712ac55b40b7816e138e01e846589da2b5205bc73b047a138c2df874b016e13ac213823d09c616fc39d874b0d2e05f4232823d016e138c2df873b0e9615ac275c03d0d2e2b940be803d157a11962d9844727b21c5429487ff0bf2119425244e3816e00f427584e31db62adc5608ad3088e1a7ca7986d51036206442483b689d7141c35185a1084e13ac2ac45a18a0e15ae1e58b7a8a8b0f2c5b74507807a150c2d98a9b15ca111c34f83f30daa141c2b54543807a2af227bc5072739138e27183cb1729138e36a84e289570f2c5b9442787962ea205bc23d0e7600f432385c10e961abc05b823d0b82191c01e873b0e961abc73784b7015e0e0c0a1814705321cec019838f056a1e0c830877319a60ef21c1c5c10e761d2c3578e6f096e45042b687250a8a150c42081790706007415a9255077a2ef4207899d25162fbc1bc93c6870715141b5c7251bd508f62f484ab015e09e414583850b7237548af8383047a13dc1b585a1024e1cec213874b0b4a0f4435185d6884f0e1401e864704b6109c87745b98bd213dc25580af22be08f439d85c30b621d2c2dc8c148bd308f401e84ab015e457c13c83850e7617a40bf45d79fc2276a2d0c3d1137d0dae05784ab22be0a2c13c823d09ee175c1c182df024e0e1439d85e91baa16843a585a510ce0dac213818104aa17bc2f986a31fc219fc4f645f38d4215622d0c2790516457c1c1803d0b4117be1e889c88bd3191c01e80af22be0b7c1c2873b184e1abc6498403255a4fc4ae1852b0665175e01e80af22be09e41c2873b0b8626ec0bf874b04b616e636983d117f113de01e80af047a12ac27b82790516457c09383850e7625c455b84470b6e156c40d884926ce2b442dc83831f721ff409c8c268b732b4c36a84d689ef00f4572803d095602bc11e873b0e521b5427b8abd0b721d2c2d2860507dd16e68af828b04f20e0c32386af0b43096c213957a89ef1cec2e184f6895708f401e8445106a12ac35185a10796272a2d0c3cb0ab20f444c644ab906a191c41b84450956168454884470c0a141c34f856a8b430fcc1e6831512dd129e22393d9094d15ae9ce87131c39156622393d90a52129e3ff8fe7094d08f62319687015e0e1411e915f006600f4323879f0a6b1cec357881102fd146e1e889968953028c06e445f8952117a261c3eb07e62a3a215c975079a2a5a1b0c7290ca102be32380af098631ec1b091611a561f7a1b0c0af0986191c21580af09860d8428d803d06e6191c6959161070a1cec454859722be3a94a6c877b077a0f040a291010e42305ca449485177a42bc296c40f2b1600dc2958d808a37191c27f803d0d5d10ae1c2873b085513fe1c2873b0e9610ae2cb87c286c334ac8b0873b007a27cc1b0842b0b4a13de3a58697070110ae1b0842a89db0f2c5cb44eb87964e62271c4d70d460f2c5bf8cbd16e5135e55b8ac115a61a7c65e442b8e520e0434f842a8987191c01e8294816f14fc3c180b6896f17047378541264e4c5c8a787832b8a3abca4044ad870a0bdc177d5a522e62ccc1df80d7030d052e1c2915f029604e490b95a481a717c43fa40af815e034c25687290c8e0f4425882ef1312271c6188db907ea16cc32842ef8c8e12c435083670a5250943858fd9088e218c4c088450f960fd49c0864d10ba3994049862b05de179403489bc81a702bc069442b9886194455d40d3807a2b544bc83610e5216e40698a8b1dd2310c55d83f50ca1034e2dc82490d3e14a4215879501a62af2215c5290fa6516453e40af807a118c057842b095b) (q (ReplayFast.packedGroup 6 0x246395872d16f1021e02186ad002a311c04b8217010e1b64048869d169d024636686d70db214a4048812b169e2c9c1fe8467252a110450b412b961e2cb4087d4b50c6a08dc2a78ef881231b643078b4f07fa2cc4a1d8d9d0b0d021e02186ad002a311c1fb80150086085c3568c47012e1cec3a585a50122021c2948277021e1a746398c9117461e3429c8a6f02561d447868c0d252a0e340f391331bd504ae9ac91ef125208fc2fc8c45212252d45a0410f8a52043c6398c91169e2e8c3c683630a1229bc98f8b1719961d4468b85f9181a52ec295410f8a5224d43a88d171f9234442338b3117fe0d8c1c685271a01021e57395bf0b2a021c0f393088123183c048872b0e5a00445bb869d1a3d02462948733021e1a74048410f994a160c64840918a5224d43a78b371806345c63f8b391b3a0e34293846706c64042021c03d195e005404893df271e00f4600803d002a02442df93df271e090c416938f06f600f4663803d0256010c087412b9c7a224403b410f8a524c7c2d785b306c61122048c03d002a043c657803d18021cec01e8091029a331c01e8043007a20b40958b48829b1aac9e282b30f16053c3c181bb12720f6414d969106ee007c0648107213d04ae2948129048604ac58d8b9f191a3304636838d06c61a74233878d06be2c5c6858a690bf214aca5d8e3c825721fc3b395b11981024601e8cc7007a04a4121882d0e7614a404886ab056604ac58a84b9064a1c12095cc8d0b06328a048c043012104a62d98c4e812301dc41691ef21b60242087c03d195e0054263803d021e17c42e0812b0a824c9c094936917161bc45328a5314c616348a5412b8bca328a087c73b1c9e00f40878cc6825317042a0931726d239a421986ce821f14a401e810f0b5a3232087c015188e1a5c2e0803d009a010c048c077105a459c5a440778e9e328a026c60f0e5a004468e40438db22d2200ac45f002a1cec06986ad012e1d2c13b85a5025204ac0488595004a303c0a681810cba0dd41448ef925ba0fc42168043163201344f385f90b0a07b403b852b021e07a20f6c52b0de20bf460c8c1d0d3a3782087c72b0e5a5b340878b7883d34eec8f78e571361060631b8ef8829b006c01881810a9622ac503412b802a034c094873b0d5a2bca094c2a10f6a2692069c03d13a1005639d8129002a1a9c319874b2882025c96c816702d21dbc71c40978e761a9ca208633056650843c9842d1df1005600a807681231ab413b863501a60e341ba407787da277a00ac45f02520954356890504ee00541c6814d0b760dd40ab863500ee04ac124829c80ef04a400a873b071a1ab413b814d06ea18d4390938b061e24142dd809102ae1694adf82552d3218d431b8721012e07a40f68b372a3e006c9ac93bb0a3e17e42d184752252032403b8a2d0735053600a81290d5a24140f785c3071a1ab439d82a10e4218d49c58b1908a2053411341ef82521ab448285c3002a0e3409486ad120a1694adf873b2c760a8439086352716078c0f4c1e91df1078e59b831c802b04a4356890504aa00542dd815703c604ac14e824901a7034c2a381ee8493092402c429d9d0e3c041fe41e3ad32078a0f7c6ad04ee1cec31a8edd252a204c18d41e382521ab448280150b7602440ab85a52b7e095439d81e30fd24f742fc8625107e025c44088d919b1025e6768f01012d078e09486ad120a00542dd80910b4a09dcadf82550e76300c069809711024d640f7881d0cba0dd422083f103c5025e378872b012e33c20f7cc0301224eec2fc81ef05390dd632e805510cd0a760ab863711d23be20f1c9b1053a0dd2069c6ad04ee1cec31a8edd252a37ac1f88a02802b04a435689052b7e034c00a85c2825725ec36c812a802b1ab4b1d82a10c6a078c58c8451002a089a069c6ad120a0fbc2e140918122034a1f7c6ad120a16941508635181e078c18ec31d2bb217942f887b0863b5a643078255063a1cb40088ce8863b4eeca89821e83c71c840f19637133e59c2150c6ad120a0fbc32e414d80a25532094d5bf0e7600f452c84bf0fee12f425b82a1278a0acc2d28129071a563c0a68e3d063a0e345dc95eb2bb504a601e87f7278a169425e84b714b22c6c094831d8b76090c2564129807a2c6c3fb93c50b4a1aac25e84b714b2095418e860f025233a49dd44bd97220f344eb42a1807a12dc25f8a592b7e095425e82a109ae090c0ab93ed19b21f94256c4e31432238c5ce42a1871a00f425b8a5904aa1cec1af8501054212b225bc5f1096e2862256c03d09590a8667082a108ce3232280c72d19be2e642338b8089c70f34a8989e289af16ec4c344bd807a12f425fc8d5096112f601e8b1b14b256fc5cf872d096e12b63f284ac896f0f3474944adaa26331a097ca69025e2e7a231c72511790fde39583f688af1cec2c583be87ef1cb45bd43f1889a11545b843ef8e76115c2ae844f1c6904be0978c6c84871cac3968b748253004491f8a690252090a1cdc8bf1361090e5348c09195e328c4f28c8d04860fc21c1cd9107750b4e32082d286cb1e7c72e42d39c4a0b4a0ebc2b7076a58ba05bc73f1901024e22093d4807b075c05b8093007a191c1c280cd011a1cec2e886ff0b2e0ef212ec0cf019a032c047808b0b7e47a4179892083af191c01e8c0b012502de0498019005600f432384631186) (ReplayFast.packedGroup 6 0x10b40e2860f047e004405c8167843e059a008c60f0956059c5308219002102e651885290c5220ec3ee80b902c1075e39f94410d4e284400382b7051e18cc22683f11bd2088c62b8de72202048c08f81d725fe0f9c0e2832b1d821e046914093812208dc0498014834b197431b8226810308dc00a8091009a024c0409599072252640b7c17d0b7e3b2a07cc16f1e2e05bc70a8e6c815702ac21084191ff902ae7b084171ee1020611e852b0e7600540268091046e024c05580f904fe394c04094af071a10141af83c1034a1e5c87b8d9129260cbc9bd828f01aa4fc4143824907962dec5098a0f0b522f1a143ca010493269c298847f1a61069611e80ab0e7603e4040838d02eb0d7c4444081846e1cec00a804d012208f407c827f1ca6024ca4c8ecb002a02440268237012608f439d80f901561d2c13f8e53293214ac0bc92c502ea1e5c87b90eb21da136ca7292df194202040d28f6482eb073c76081da81f31cec02680f9071a09240ba83c084934e5cacb83e081f3013411b873b01f202ac00a8091012605d4304865d051e035448381c5049243aa13fd3970576031c1a48ed082eb08dc0ba80ab002a02441478de32bed069614f8a6081f3134c0dc82a1057659ea055c73b012202ac32d874a815700540488237012608f4899873b01560e346f540ab802a01340488237012608f445882a10156071441988fe815708dc00a8091012608f4055817922661cec00a8091051e118c3bf40aba58a08dc0dd804d054228342d280150122024c11e913311621104518873b1806069400f80ab050e09fc15780f925ae031c15d865b05990abe157889a84ff28c413f895d0796172a143cc0308820a1a157c3b31bd502ae0d28431085e024431b801f258a00540268237012608f445883011cf64bf493880c923e602ac32d82cd010228020d2c015009a024411b873b051e0692143cae50fe62af4143939c8543134c0dc82bb0e2d08f600a804d012208dc11e874905390a7e14f83cb142617ec50a429f93f217ec4fd429d8e7652d414780d4847b1cec11e8093051e03544838ecb182605e40e78257020a03dc27940d596e2035211ec44d07e2115406a4093812608f2124c00729ca0eea11ec5c12282159422782f4846f013422f40d38e4218dc06942278cba1c6c1478c3a844709ec147803483bb270c52f41a596e209ec06ac03502ea394cacb83be81a71d045b88ed70069024e14789448123013401e8090809b00541418015009a034c0be85bf27be241404984c501aa093412781a50fe258f4abe93210a322334403949123d20abc10492e105c20cba0d2c8b717750356174969281274f7c9c785bf14d6024c760932b0462095c03994990f7d02ce115946c812705f4b498a7b0391021e3a080b2809b0054141803d198e0134043803d191a00f40ee84590a56393406a8fa70cbe30bc62f8a0b0b5214e404940d5807a077422c852b1c9a16b46368b9f187e247c29c83f30886024e6838928809b021c111873b0b8201343e493692d5249541b5404d807a024c6468cc7009a16b4657404d809a247c6578a69034a328a049c5411cd21b3a043c03d198e00f4646803d195e0054113803d04460c8c06a80a7025214a46608c6d18021a740a68467010e331450b80931945089e01e8227046e331a06ac73b05661aac72980d504e60a046f59235128108de01e8caf14d232345cf8c6d0a521e32113c0150646088e00a828301a507be21583cb0a3507a6038803505d252d20d8d3412d3e11dc21b85da834b1d3c0d240878bf614ec398857908ce208c41280872285059e43b94b8829f340467f931e829b1a74111412b8a5224d2021c7771e2a592a00ac0150086043e2138ae4802b010c00a8464812f06c41c040158086005439d8097025617940a685a50b5a1d2c353814f271e043c5be83cb157d05360958097029a053e09585ed008608f20a6c5e50a52010c1b980150e7617043a586a7021e4e3c0a68363202e14ac7e4876308a228aa0a6ca8107962bba095c043002a04ac2df8600825704ac04b8043029a06040b386d9029d06062d985ad0a8a2aca0b3c373029e059c352869d15bd059e1fa83632a66218c1fb8529263e33e47e48cf70ec63344241877502c315ac55e414f951a0f2c57c414d8e761a9ca2092d902ce05a4508412b812e010c1b980150e7617043a586970d4e4e3c087860f02561b640a685ad151a0f2c1b38011203904ae307852906e604ac2d6814d07ae0d8c1fa8767029e21fc396801119f9053e3a78c7e829b2bb41e58a7e825714a41b9804d0e6624d43a78cfb06c62ce2087c541264e39a42278b710c71025e01e8043012354f45cf4087888220ac41e85ce8087005439d8043042e1ab404b8c470e96169404390a919760244644960116a632d4233810f0d3a1bc417e908e8123222c6338c89196a2e5c5a1872b08ce1cc429c869d0db234440484087802a010c3568c47012e085c043812b0bda31da095c5ed183e2d4c6398c53021e1a741118c5a81234e74789829e810f005402182170d5a025c39d874b0b4a311c043809118ee32541fe8ccd0dbe119c94a873118961104087821f228502460488af70b4a09dc63b8c9517523334095814d0c6a4a5408791330512204c28e8804829b1cc47858ccf0c620a7a095cc95043e32a40b0874f2289))))) (q (q (q (ReplayFast.packedGroup 6 0x39c200ac011007a22541e683d111ae009c459401180460054008804f0c66180a027c01500220e1401181d5009e0a945558596809f00540088385004607543a08027007a013c696805113821cac02e8279192600d47dc88851b9e594c2d28e3d00ee0f444b2894713ad01de3dc809080bb00f40088027004600541c2804f1a5a270439580510e820bdc1b986db242e21a42a3958d192e162c731858f0d2e36f403b91c90dc2021c02e90ae810f2a142308ada804700440118015004e5a7413e80d30c05008e00a80110f8a00543a08011070a009c01e915f024e0144049874b239216ec4e08403012e021c1e083bd02aa060c2c585890046099c19883332aee570c29540978e82009c8af83850e9616ec201805122e62ccc130921708ae031c06d82cf087214cc19940938022009c35740238e82009ca4282970db6099c29b8547192e008c77b802480471cac011881d0aae017665785b513c9008e03b9239160a1b1425c8880802b004400a8023009e017409a8149070a4d34353902126110176008801500460e1402780b7056a18cc39f838529da01746f5944080470044011804f026a051400a8093155600cc722886922c21cfc1c28027007a2b7404b958d077a06d46c8951f0e9643bc21884370d2a5574169840528663984358409780460054008804f026a05140498aab00663914434814922c21cfc1c282b7000e025c95690f91bbe542c199852b26a2144425484f0812f001c15b9161029200cc0a2873f070a19d433d8c35012e5714ab690f914863f5c1da8749039a3b0410c40978cf6001c15b8145070a009c04b90ef086231a405592a302ed02ae01e81491be221cc9468129195d025e33d8007056e05248b0873f004e06d40df8df129ca103c1bc935121f20c62049c011004e0dcc011804f026a00540a288690292458439f8385007a13fc56e80932b1a0ef40bc81b51b2243bc8578ea5290a21445de852d2201024e00885970045024656789ff15722b6c39588e2804700440118385002a457c05b800702721cfc013814b2d0e170c3a5867b02d21b4c2e188888047004401380150e7e013c011825b15e502064388f911f3a1c047b34023802a00441c280b7056a0d9200ac011004e00548b0838522be04e439d82ee802b004400a828d002a004402780270e7602041c28429028a04d42758a87036a36443a5865b06be4fc40bb80230a55020639d8385004e34ac8af827d02fd013e8af8010809b091caf640158022005439d80270a0e457a00ac0270e7602ba008c04f0e820134008874b0b7e117a008c04f01220054008804d0d4e08dc2df817d04f605bcacc813f071a37e4990809323ba081cb49808112a9024e0be95992a22253c747824d12a9013e048804f0c661cfc11b801500220134a2086a729da09ec1478a110b820adc003809327a24aac22d913326120e341d983af085a545c055809706f20cb4aff4097812e1192055c9e723aa05b204bc52b0b8222940b3838d0a56063c294809706563f54b1280aa812f14a429581f504de595c1fb8e0102ea1a942618acd0fe6160c56240938c66029ca5a8fd50446048c6f4404f846e0054048804d01aa013c13d81a50cba565c147826c809f035411b873b0e9617040488015009a09ec14e9309002206040d8809306960de412794e5009e27a4ae240938362060400a804d0122035413d8237053a1cec3a585c12266110498485a500220a3c32c95c524e253948ae927b13ce0b3404b95dd1806130c04990b9021e08fc19581c504de049c3f984fb02c106c60c08015009a024406a827b046e0a7439d874b0b8244cc2d290a900223cd400983bb295e07cc9e881bb037206d414789e7042617e428e832d03da303c16688590986119408787f3155e47ba0c0c015009a024406a827b046e0a7439d874b0b8244cc0c7801103ea4e5c15d9597282a4e540b480d701b6572414783b30c2e279c20684650a56043c29481750d3a3b3c12241759dfe3fc47a58687208903560d88091009a1d2432d80d506960de495194930192076a06ac04d0362005404880110e92196c06a87972a0a49ec1978f9f041d0356026873b046e0054048827b00220a3c06a8c170302073c0e6820b076205d20c0c28f182e09ecacb873b047e060419592f1071a0f741e08873042106063e493c7065e0604a029288836308dc00a80910022013439d81d704f60a3c06a8031043e1d2411381cf039a08740bc8327065a082c107852b03623802113c797000e0e0c109421d8e76013411b8015012209ec008828f01aa1f240e781cd02f2082c295821d295e060421084cc843b024400a80110e7609ec026823701aa073c0e68179041614ac1d9835f02ed082e05395c30416083c10e93f0843f00c43e4873b047e54143a4821f077652bc43982270a5606041968779036306c40bb41818a5608f46c08180847b14ac857892510b2130c2328aa715ca544c0bb8d9d0fe5089e01880a70d12382a10fc27b0576036c23c8219aa3605da0ebc65b012106060c084ab017316a456040938986119442c810f0d6e2ac2040c00729ca4b82008c015012209ec04880810e7e53b400885bf046d004604880810e7e53b40498091010218cc39f8237002a01342d294410d4e1104508828f000e075c2959309116244cc95588a308b657141be83b32d5e) (q (ReplayFast.packedGroup 6 0x4d92113d40f239215b2112c86d1716125a108c2112d51088e1d383a9206e181c7e0422188ee11e4019862280bf354c6eb85771b8500de3bb805f08a2051c993803681032b944688080840f04541038bea843f14fc308421d80aa23aa108c02f005239dc90e420b878a0262102c45100be014408c41ef86ce07ba100c99b0293009c4bc4119823215b202ec05d029101f60dd807c834300043de40438342010a001c6ed000507fe84b8b1483f71cac3ba41f38a92401a0f7c6d70b7906a631d84ca83370154851403d8fba20ac01e416d95420f14549404b8096197a0b4c35d15c905760ae8a6d14c5057634d869d14cd05267c48f81090635e2088cdaf2076123482540ed8816230402740eb8002104a073c1b502d102de3bb8e84815300041e683d101522d6a04cc09900020f345ad809907a202ce00080a9804e2a8a04cc0011355020e91580b2809f19240279035091e36a203bc16d1351015e2ec90be806f3d3c054955b006d00f629d87cc803f00cc00f829a804701dc01e806700ae54ac7d780b71b56020c8c580e703363ffc0118098810701dc02b952b007a02dc6d580671ee606a404c814112da4a34041909c816f01dc02b952b007a019c8f887b31ee6427405b896d0282026601e806700ee015ca9580991b5647c43d98f73213a03864fa82471541026601e806700ee015ca958faf01323ffc073928c813301dc02b952b024e00f4033835b013208fc8c592b7213a3b847978a1f13ea25b48cc84230292445c3f58a9d0ee21e8c2fa80e10409026601e807700ae54ac8dd8e4123120dcc0ae831727520262073c0eb066a462c95b8ee122fa3cba011c1410045020e8c4924080af00f403381ef23a20f4403b803d00ce07cc20c89ad026a07ec8c58141083207ec04e805709a64a8a02bc41903f6040c02b82cb1aca46eca9280e71a5d015e20c81fb02060f1c1e88fcb1b123c7476380ed00ae020c1109199233e54947358fd281cf088404183c707a20d041658ddb1aa6374427e811101ce46120fdcf53059635d20f9cfaf059636aa03bc03d25ca01dc193837280ef00f403380771ffe3e941d28aa3007a019c8aa81efa15e47c49464077807a019c8aa8417251a3ebc8c582c5213a2a8a01ec06717aa102c3de803d00ee49ec857416f97ce26cc5f140778f7a102c8aa8077026a0e1c998914d024e01446fe8bd503a6280455e8ae503e605bca3581ee83e71cac20580d706a20d6499481d103e63bac57186cd04022b520f9c7cf0d8907be56481eda4f6073203bc7bd081645540288bd5232a490c1c380770176019c860803d9d9200f2033d17700cd079e53b83c514f1019e033968104c252a400380c701b643ec095867b0a6607ec0bb952b00aa295414c4067a2ea079c03382d105ae407cb4094a9018e036c33d8533218d079e0038da122ee105c6d541e380022edc1e283c716e6009c55b400f8c36003c75441db8d060e820ebc22300490756063834d24b906c635f90cc834b1714267411982ae054c08c8564833b302c5834169822605a20ccc1ff231a571a0c4c2610571060e0c18189078a2bc20c4c02703060f1c656418380022efc2f68bd883031c949b2417f84821fea0bec4bb231e4bf20bccb71078505d637883572176002a0b7c3870cd900f61c3803c80cb01941d1416d878a26620b4c5632c41059e154826b0cd90586394824282ab0074b5f414b8aa2141209fc5c50c1d04ae39b94ec824700045ea410f844a545a072c5710aee3c1206acb3f07d1034e132867c817f3f042b98ec4816f00040c7823f00fa47240c940b38426083c08a8158815f167c2cd85471d1d01f603e807b018a006c0c240ab831606240629298812f00941884093833206746bc4091892e4aa4733405d80ba120424d8d70811b098c14d8027290901b697f872300d902269128a3526d9021e35296d880ff37dc239405b8982016c0f395c308d901de128961880cb2a64032405d9ef6123c6b7404f8942121c6d3403d8cda0d2c972402d842602cc1084023a8da035c05f4021ac2e0f8a00cd1692a3500564f584671399004e109821104565a82008c5110df10026017801b05350006008800104ba004c39f8011000200248b08711070a009c06780cd0182006469583790a6601e447780152dde348a00ac01924f20c62009c011019e032c0048dfd070a009c06680c127d6566a004c001001209740084009802200042d58011005a002439f82b3009e0082004c0230022033c016847b0012004406780cd01960304044802d0032022c35689050a66454c1798fd508b6103c38882830cba34cc00980070631002600880cf005a11ec0118009018200f446b891b125a24ec49b891104860fcc2f685a70a66005423385291a1604aa027c6330d522762011c0210d5a311a010c011007a24fa00ac93b22a6240a000c001002200a401095751851000600880152dde033c0668019011a00ac00086f718561bfc149400180220054b7780cf019a032c060803d0dea00040f78379106a111412c85330a52008c3718897174e0f3c1fc4023a03610847c9400180220054b7780cb018200a400c86ad2aea241412c87ed22a60bcc6078153141a000407285a507ca008c4a4830703c61cb4499807f1125008e48189af0da2252a000c00901960304044808b04a6223c7438001115a) (ReplayFast.packedGroup 6 0xc04274413d84565ad209dcf4b214a173484a408b805e0e4c898826311ee5ad2036c30706da1ce42dd800100da087c504825100da022c22f853f0b7639a42b2873900da022c1b6813d0b3a52ac09d8152827b16ec3bb80010e7201b410f93c52b2504de118831a80db14fc39c836d011601b4263819c816f0a5c1b5406d827a04dc29f836d0b7601b48a980b704e6096a0a3cdcb0b9a374a036c36d04b600041b6853f26d216ec39c874b0d2e2824220813d028e022c70981372212351403682511a9e28f42cf817b056e0df44b982c3024e054417b831109b207441ef8ea71e321bc4126839f1c7a2b5c150875d0f561f6c101839d1431093616e884d0fb653a4886839d2929054678c874f149e0544a74910c82a3293c3a78f190de20e7c56b82a10eba1f6c1ce82ca827b14fc045836d0e7216ec12e40cba21a52541e28f3a811f2f745ce408b811616ec000873912d20c1c10f853f141210b41ba8612811728242dd80010e7225a4183821f08e2093429f813d02a21e945f9808b011e032c49891e90b390dd606c92412c9d0db62dd8a090cb61d821b5d56108c90da6356890486bb00bc019835c86cb074431381e486bb190c01a830b20da1b2428b80d086b316b43134351814e0c0cac48e211e3e0f7c1438d5a869b417c83585cd1e710d2e2d995ee867f0664168433d9bba128c6b3433586663e147c8848f1ae50cce1998489090e35e2199cd7109423e22197c32f20ea5522198cbd503a614ca197c32f0d3a1a7c295845100022f6a197c52b08a21a7c34e86a5067a009c196c3c517310cae1e28ba2864f0b342b343259ffe2ab48244323992a30445f3840100c90c8616682d0863b0c0418b431b8b8a185218cc5c5081909662ee8258862f177c12c43118bc20962187c5e304b10c06260825885fb176412c42f78c1609620f2c1e504b10bd62a68258858b153c12c41998a8e09620a2d315028906261aa8188829b18fc0a6403d8bce00f2011c0270045064606b819882cf09a40b340e381c60642105c0a90415019e000806680ef000403b427d88620b12100c3c5040107560138ae4833303340ea41678556059a0c8c19103310676a56819c80ef02a403b40e5800257a204ac095161502fe13e80e5017e4d6a072c66101c909f613e935b0ae64222179d5f104d502fe05f85730cc6421a177cffb1e4e173480042e191822274463944f1a8d0b5e864825885ab140c14542d39e66413c2e6903e859b150412c40478f2e43b402391e080eb2fb401a83a11b2a0b3408a80752651027e225809e85a3176c12c42cfa9060962165cb9f004e2b72163c72d07e621e204fc453013d0b162b08052840f0e1c8aa82072c310aee6af85cd1b690ae67fb84211ed5092e3a7895f0a7a092a15bd21306d1092e4ac895f12ca259c1bf8735049502d605383051a7202d4522828106da2cfc58042b3881609ac460889f1aba17ec47242afa8321af201bce75006d0aa63c0850d12550a9613087f8852f012ca95420b8416266a100c04b07920802034c643005e0c2c1c9829700d255aa132ca5b293d05161c3832122aa1a0c0a281350c7e242c13242a18a561cb468c829f810e2e5a14ed1070efa18ec3b6429981421f54107429787260cfa147cb57053501860308d8a851b33cc68d86671a150a2e78489a2850f484c16a427f809625e213ec57107b509ae032826d018709ac061422f845e2cd213cc46b082e10647af426f89a63b0402082570042101c1f1426d84de009c1368b8284df012c561426d80020f145e2426b887e2baa12ed109043a28cc2b44235846a248a0fdc235058d07be11a8fea83b708d48ce416982d20d8c1b38a8c8163226437880110a2202c44694189858242ec1359478829b1c8c31e81da810f14a4809404b878e012a042c28b04f2365203fc1d30109012e025805b80022f9a025c0010796012c0c4809880970264000825d030600045df83cb0d4a016c02580011765012e1e586a500b614ac02580010a4a1b5c221814d06ce01fc0438bc12cc6218a0a6c5bf063e196c831407f8dae07bc431886b03f620fc20f95ec80971a9400083cb04da02640a6818300b601fc5e881e3175a012c989836710c6021a03fc07f029b053404c426d813209b40a6c3cb029909b6000825d84ba16cc5df425d80022f620a6c0010311016e02d8001029a06264b48b5a829b00045ec807f80022efc12e8bde801f003c612405b8002016c6198b5a80b70b0c000805b0b7e019c8a98b5b051a008c1b983a1215e10f4609405b8586000402d87370d4e18cca208a11296a57948a996a522ee5a0413081891a2a036c6ca807f0d15016e0008bcb00022efc0a6846700b505360008be280b700045ec80010a52285ca0d814d088217ec02d825884cb0e1c82d82631109097629486a50b66129a12dc6af063d09660008bcf04b20f1c5664259804e2e3c00093aa84a712ec58e86c2846b08d412988df004e0f1c45d4253878a08d600088f080db0c14464806d046a1b1a054c3c9015105365f38bcb17b205345f24251885a0da20d5c0a707a6349209dca0922a20c1c000853f0e7216ec308842d027655d43bd4195a132395426a90a08127065404981aa849f30f4012424d8e7a0e22124c56d008a0462122c0c723c906ae6ab81ab1d7d090e2a390be847b152c26e42378cb6))) (q (ReplayFast.packedGroup 6 0x36a203ac49b09061254822867b206900ee013804b017225e401c85a50156031c06b803b04ae001c0e6403b828221f201cc0750182009c02e80b9009625e44b4818300723b0c07091551cb23acc025897915462a945628abd0756169c29c8ee10386352401d810d107215ea086c3eb0bfe17f40fd8423068e1fbc19d883f2cf207ba070c0c1007201747598027009602e44bc8969037e008c2768ac48183012c0138ad4807300e403ac23f004e012c05c8979008a07140a0807515a902ce12389f680eb009c1238a008073009c0258aa3016600e4013804b017225e44b4805d213a0ea40d781c31afe06fc76080510742531c392838b11f601d4040830f0336441c7d5848306e102ce01c8027009602e44bc896900ba02cc0d78027009602e44bc896901663b04a6388fb0ae62acc2d98ac081672a7c55085a7153900e6013804b017225e40a080390b4a3b2a01cc02700962a8c02e8027009602e44bc814101660434998838b0e4a07d41cc909d075206bc0e18d7f0072082403e813f01023ec201cc039026238aa059c0b31d1102e6025802707922a8a055c0272d01027604e80ab1b4e126481b40ab88fe120c6d5409da05636942469024813701442054085810a02ac25a81a2810b026c9b781928103009c56280270bf62b5203ec31104b21454a63952880eb4b1404e81c480df4d4421d830c808b009c3b182df004e1e5c022916324f50116013927b008a25a401387970002014420580c1018a032407e80ff00de01f439c85bf1f0601d413980e1113e02e43d99511015e1674956895128ee02145d5816309e61324177804b18aa075203ac051018a3e0c39c80fd004e1e5c06480c1000247a418d8199010202bc3d980b900ea231c43d85b30a6101d600080510816009c03a40b9800201442058027113e383402589fc810310d45f6911480fb136c03e80fd12d2009c000808101c2078c02580b90045038600080510816009c088409980ca012c560408181fa01f403780c5018200040e4818d005e3d5a03ec0fd018a07041d081c10002009c3cb805108164af402e80759c1a012c500405d80a200040138296808b25a4013879700020144205831f030601141d087250e3e1c8c3a5807d0386001c93d90ed0182031c06280c909b64af412c805d1b3e1e04883865d00ea052c10f8ae50d46331a03ac74f000201442058027143e01d4a9588c71a8e1a8c2238275221901d670682ef13ea0d9c514405d8e3e1c944a0926d0816109412c80c31c1a3b3447d8a24808b0c7c0288001004e1ecc0228135038201e43a590fb018a032426d871d11320a140f5847905660962028c027262a04f403a809922aa01443cb91c924f625a409a81c10202408401f88a1274a13ba028c081070e0004028805d2c320414a1b405d80a2038402e405180a2000409c816902910386028915501320204025813d0002295498a802703aa4d4419888d101c24a0409a814b2042087a02ec05122aa02640408075027a0e1c98a800100ba0cd42709351265257c408a90212d6a09f41684051827a0c7c0368081070e00048aa813900a2389c0b84099827a05ec18f813d0a5602040258075013105ee295808100ea04f41c38001004e4554028813912d204d40b4814924f6070406284db0e9600fc994871d263a388a0b4d155036a05a20a4c075027a000452a814902f607b40598ef509123bfa0f6cfcd09123f120bdc13d000229546c680b31aad05260008a55029205ec2438d87016635420bdc075000229546c180b31a99052603a800114aa123c2508fbf1dde02ce1d480b2827302040258075027a02661c38001004e1ba416f814904aa234433f83331ae6123c7c24081809645640a482df070e0004374898f00ea04f452a82070cfe020430e84810936360c6a683a9013102061c380810e72263c98a921305224d92040c04b22b2052416f838700021ba44c782070b8602ea03ac13d000229541c39315004e4554028817b0e720c7c3b092ad1a8615fc3bd82670272045499480d923124d4423a8075256202020bdc38722aa014409e800114aa4c54013817b0e6e11e47e480c924f61d14112417ba55a0d7c25787d701b23d547924171a6a24ca20a2c243265104f609e874922aa0e1c00080270c1a45640b48739028a05ec35793290486498a0b4d155004e1ecc1c3860d23164d14132413da2aa05a409a915900021d24011838714aa4c5401381ed0cda098c341813d21d603140648bd526525ad417a817103e64fc430b82d082e3012c01387390e6e02cc30b847911f611a42b88ac4827b455498a8169070e0004013874922b207b433682630d0605c409a81cd2c323b04a1b813d020a0bd40bb92ad0cee1ce423c41ed818e134c0f6417182d225a41c38743046d05a63a4804b05be052405d8001040e263c12a40b3809602ca021d699015209540b4802705ba339c67295bf06c6255c4c186b712fe010c258852902e10b760ab8e8306c625ea161c27908fe4a3205bc40b016d044614b95608127024c4d6811085431c9447b8f8a84bf0a8412f42b7844a196c0bb42a981160b3488442a181ae456a0cfc5b3033d09ce0cc82590fce0b4212ecd8b2cfe096e233869d0949094629b82d0849b441c2748231855214aa040c2550101087e352869f15b9080e2d9855a833b1ba408e818482a3) (q (ReplayFast.packedGroup 6 0x22840bb8027014614aa013c0c90066026c23a817701f603140638409013a009c055802f003a07ac0ad81f910f5026e87d802b005e007443487370066026c5b8816b02e205e439380fb020e0ad400e803300562dc401186a70d5600bc434816d02d257520bcc17101360ad400e8033005605e20b8c09b056a0074019802b16e2566c04d82b500660324015802f003a21a43c7816b01f6041c01190fb0d4e1aac0b6c0c92d86539469c829482d7026c15a801d006600ac5b890fb0d4e00bc4348737015603240b5847302ee1c9c13e81cf059105ae04d82b5003a00cc0158b7121f61a9c017886900da22840bb81698d4e1aac877858f2b19026e01980c9013611cc055816921f6163c35580bb039a09fa04dc16921f61a9c35580ab018a05ac450827d00da1bac0e3809a82d705dc08380fb23be43ec35386ab00460a520b4c73722110536572852902d904a644f85b3118d03de572852908c902ae055813481d717ec09840ab820a03f401980c9015601b42398177003a049c11286ad08ba03dc44c84ef298e00040648bd504c600cc017801d20da34540d28327059a4adc12c40b9878a2f02055c0f7020a03f406480c7006600bc015801d04ee22840bb8475223a11cc35582ad1e4a1bdc27988b504c623ac71688f2814702ac13b80a3114214cc07d80e90d561d0c03391df05322264019801d04ce098c47586c5034a0bf2055c27701462284019853302024f1404840a38a562284288850f0a16143406c80db006600ac00e851f2b8602e401280eb01461cec1558e5e8147228400e80b92b860094607802702c2028c0c185951102207406c80db01d6049c0558128824f1cdc355885e815706340c28739067e02ac093820d036e0274463889f08de0d2a093c183024e06cc04e88c7113e11bc101412981b2036c45095c3003a02e401280eb01920ddc013859b02520b8411f814b85860ae2094c59b0306058445095c3014602e4012859505c2303c4408065107e09b4644862918c604a434d8eb8817306a412940a383fe1b0c25c405582ee0154036873929b21164218842f1ede008c10e930d09de241c05182d48133102c44f809880a7241c05c805281c3196c297404991fe031c0248b8d057e1a9c450406395f6093a02dc05b021a051c09a84c70b82046c03680e1078a008c5c380631745038609a805b028e0004086806d0b82131c5e5811b17c6018e233814920f9016e2a9818300b6012c01183c51536008c02d83c50002051c2a9804b11c22ea407093c527be1aac2d28b87172e14e403182cb088e1a7c0b190670f221ccc6b48459072a2e9a031c05b078a008c0a380e127be2e1c29c93c50b4a2ea4060828328820b6457c873300c50386011805b078a2ea40a3804b17461a7407082cb042e1ab45c385a908ce053412e40e18002008c02d83c517522e8c34e84470daa18b41a288af02d621145b086e10dc6218c5d383d70e162be420e92e9060a59bc70e86410d96052c146405b804600045ad8023034205a429c856f00b60fcc2a980010b5203840c1813102c62f7c060828328820b6457f806388820d8c36c806282c7111c36a84f681c305a42a9805b0306038435681690b5215bc02d800102c62f8a070c553030616a40008be317be111c0704169800204d45e5805b07e61cac2a9814700020c7c2df821703061a5c0988bdf0b661b54689893482cf00041968bda82c7119c12e869d029b4204220876d0cb9052e20581670c0d05262d68130828f008c1054047808e0a520a0c619073d04f62948d7c827700cc09ccb3f06060f8203ac0d90192036c2878074826b008c0d04131804603960728b96823701b45c58fc6821b008c0008b1281c3362c40d880110920d1412d8529195d03362238060817319544d040b384be04fc0f283e30e4a0c42055c3190a96046c2d14081867a02ac2438080815737146df85cd1ac1026e011845e80eb37cc1904067929a14aa02ec2db0942124c2438db2809f013c02e806700ea126c040c1471ac501d682e85cd1e6d019e25084930575017602e84a1092636ea02ecdd309364192027c33d11ba125409d403b807636ec6e9847d1b8900ee01d84950912415a01dd065090641fa01cc5291551008e000802700962b5401d823f0072009c02580a912f216fc0368045039e008c0a085b3016500ee0258027007201b401d85b3157900ee0258027007202a44bc85bf15ca0144205805d00463dccad587390a520c248204039813600ec9a88081008a017401d80d908f2013c01c8749013900e6022808100ce01d44b48039009601740138b8b0156063490e86590cb6013c05880c315bd02ae0408b8b008a01740139351009e196c357408180ce01d44b48039268a012c02e8027008a00ec06c823b045a4d448c480b9018203349398459015602046d690390912410a055c0d90155033602e82b881831cdc3538a11288102e601c803b045a08ec03a806712d24d142209441004e462406c804b07aa3d9404080ab863a0964b2b89e0807700ec01c4085857e0af406b802f031901d601c804b00ba009c4bc96950109019e01380392d02035c01dc18d2502598201cc04b00ba009c05c8979007200ec03380452d0252a48ba80cd018e036c1ab853315ca05340558075018249cc3a4950a81833fdc8188701205102ae6d88d990e02) (ReplayFast.packedGroup 6 0x265201cc6ad0e961c6c32e84410e5e1d841b493c5113e00e40c188c71182169c6c58815104214e46ae840b215222748a190870afa17e434e815f064500e61b486ad08161d2c38d865d0e3a1d849e28567023641d415b889d223643b413c4037881600e2015c04b01ed007600e802b0086002c01b88a104ee01e464d802f1bc601140e9924f012a0adc019801d00562cfc01787391eb217240eb8144808b0144005801d04ee01e40198b1100c650dc07d4043806e2284005801d04ee01e4205805b0086127c24282971b4d010e205804b2a56048201bc00b02ee43ac01f4027878a2e12009c6f108fa12440a0908880170004013810100b6031c06280ab004e03d4009800b0086011401b80c7018a02ac01380f50026002c02180450066007402b80c908ea1aac0e4807a808b00cc00e802b167e00bc0c68739042605149c6866c808700bc013801d008a056c5ea8062806f010c0138101008e2f5401b4047804e00cc02b800b008d010e05580270066015c00580450086012424884851ef62eac13b80688093015c0058027015600cc7c3847d1efe011e32d8baa808700bc005801d004e011400983ff015600cc015806302b604e402b80f501fe025c0458529172e078c023818f025a010c74a4047804e03fc07a802f0156004c019801d07fe018c005804502b6015c04b809908fa037c0238bab04ee0122045c0ff01ea026423e804501be05fc1208073008e0126024808a8133106c80740978922121431083ff008a00bc00e806503c616dc031815b012d018e019802b003a018a04bc21b012e026420d8e908133086c071841b1c6d025e7738e031cb6326c26887ae8117022c20d8ed88117022c20d8fa48117086c1a083ad0116392c75188830a4208d2045c47d01c2011a034c491090a03847bd40658b5216b40f14047a016106c7bf4037806e40dc820847d205500de01b903508fe40a201bc491090a4092009c013004e040402d804500960532009c0270202016c00580f5008a02ac06480c5006600bc13b8073278a2eac0ac801308ea13cc0f58037008d015e0058027020202ac06480c5018e00cc017876121f61d2c23986170e3e1cec01f818d175609dc131866d00c9002e06480c5018e00cc017802b003a01b4005861700ae0b3c0f58b3f00d224145ea88c502721a02034c033003a00ac01780c5004e002c193805700da032430b82cf03d62cfc022815500e60c841668565018e01a46f1890d02562c7a034c02f00560074357886921dd015e0058327028601b40138227000200cc0648473024e03140178187018e185c37c8bd505ae2fd4003803984d6357446080bf11c9002e013800b00ae00e40a18277044d00e602b802701ea04040059611008a0554039805b053e012c01c950680cb031ca7281f10222026202bc02701ea04040059611019202ac062806d006611cc2b38213066e00dc02d804783ba148c2948a3a806f14c4698848501f1002e00e802b005e03240198027020200dc92a80f509de06943e780ab018a01b4a2b847301fe011406380970116159c10991df00d2015c0058127008d015ea7280c500ae00cc0648473004e03d4055802f04d206c4aae92df0d5e0634212807300ca064c706895e812f0074015802f0f9e03240629457018e43ec3a586f900161cec04a826901270634159408b806e158400e802b005e032401980270202495407a84ef034a1f3c063808b167e0c2c051866b0015022e01b8561004e040400e802b005e0324019925501ea13bc0d287cf015603140369457008a022a048c0a900ee266c29486b8811703140178319020203d43a1820f0e4e05541c78073016d00de0648027020202ac062806d28ae03d4022802f0aca15b4279803729ca0c6410782490f6e01cc0d680b6806f03fc07a91df00560074049835d004a0a843db82690ee5009e013803706160074015802f0f9e026c063800a806f009c019802b003a048c09c8025003a00ac0488123004e00cc09c808b012e02ac0b5803702110246091809b004e00cc015801d0272022c03680910d2e014405580c5005e05c425c949d031a093cadf815302320c9c0d384411336092c2f580cb13c905c6048809b0d5e022c0368033003a00ac0138b3f015600bc39d82ab2b4a073c0a182a882d701440128205021314ac08440a3805e00ac00e87cf1605022e0488027019200cc04d8475005e05ac35788a102ee05c45ea873b0a56028c045910922620bf40334171806600740158027167e098c1f0416d8e5604320b5c0c90066009c04d809102d611d40bb827b003a00ac0178de301920314063874300ce44c429586f90b920254012805682d7196c04840fb8516117a04bc09b0122025c357827b06e5025e1738091813600cc0488097193601b42958224812f00bc04b801d004e09ec0158de30136032406386f9012a00cc59f89050d01025e04d80330122009c06480c5114249540368225020e03ec27086170642477c4828093806600740158b3f018a031c01793290cda5ad41858096804f024c05580c502d6009c482949c8127026c01380c902d60894019809129ca11d405580c5005e061c0b688a1065e0004049416d804609dc22f416b8066009c04d809100da228413b8134804f000406280ab026a1ab4013806d02d352740a34027819200cc04d8475005e)))) (q (q (ReplayFast.packedGroup 6 0x4c285850d0a56570c02a8141004a0144237847f20790156295850b2b860324361946f04e20f4c321800480a30504012846f2099004e00e800b002e003c9e2805b007e195c99084bb002500fe00b801d007e003c011829f0bee2eba01fc4430a46078a00ec023004e0072019c29f078a2ec2013c1310a522ea41e28be6803b00740058017030608fc02d92310a16043409895ed10761f74a2e82510aa9007601380178002014400581d3006600740368017004645a401f8327039604fc1718039213a15c447d403fa2d2050c7604033800200749e2806d004600e42338be2803b01b4011801d0002052401c401d802e4f1408d800b01b21a5c00780231a1a343c00081d300a240dc01f801d00b648c42858075210a41dc2e38bdf17ce2d6c1f984172a11007600b93c502360004005805103a640dc054806d09ea3b048b4814303960c9c17582e3027e01e2005c017278a007408d806d006600040a380232a36531c02d8055210a002c0758c95069e14a405c400b859a0b3c190914f15ea002ca1b405580a2046c036848900720ba402f405180da065a00ec0330002051c00793c500460074a8d805b2a360154220805108ea10d421c84e90cf20a7c3788141078a38145d9405180a206dc0bb4055aa3601a402a861308ea10d427483c5053d01a6a8d80550c2611d421a84390cf21bc40b7906e80ab01440db805480a31ce42cf859b026e066200ed51b003900fe77883a7075240dc7e08355082100760288023278a003c0a38001006600fc23c801d00d63bc4111800f0002014402d803300d101ae233803880d32f9c0c1852903c62f040668bd080a300cc00080170d2e003c9e2802304da059c08684472a36060c02d8d8b10362064424804507e60f141db86d517c101165cb8529174100fe23c81b7045a06341088218806700040118149007201b4013c1310b660432010cbc3078a2e0200fc0271791007601984750039005e00b91692a36005c8b48761278a089423c80fd28ca00fa00bc017003e1d2c38e89050ec2003c9e28021044a14ac7e493512be20414a8d843b00ae06ac06d851126d2084445082c1012500863a58017120a1c7c00f80210e3a1d8400793c501fa06f42b3805100ca011409f80eb209228dc85540458e961c744828761001e4f1402b805b00d201146a38d5d113a1a6c8434069a20e4d041684057a6a257c4299850b05a101463b089050083008c01ccbcb078a2e1a00bc9050e961c7c00f80210e3a1d8400793c500464b9c1f183e10de207449a2822b05fe42ec181950d01fa5a8403881bd04de01042b380b303c208240f281830e9e00d43c0850d1e32016c14f82c71052005c09e8c88802f03ac00b403583061d8400793c504d600d428f83d30882014420a803880a309b41ac8cb480731d3c47280eb192a0ce46464035807e400c22c402188162f540e98ac9045e0084035826e803f1d2c38d8905003e00d42058bd503a62b241fd8dc8806b007c0a3874b0e3e24143b0800f00720f841f19345054e023200fc1470e961c6c38e89050ec2003c9e28023001a05d444c86f105da4f0400f800900e206f4acf8035169a159c00e85170a6500e64828761001e4f1401c895b0f0e040c69991fb298e014423c803680a3008c021c009031900e64828761001e008c00488650046003c00f81470e961c744828761278a0a9c14d826105da03f40de84770ace00dc879801c801f1ab413b93c506d21d2c38f80390d761d8402883e3268a010c02b93511f4608ac00740438d5a1d841b4874b0e3e00e402883e3268a010c1f093c52152580c13b86bb0e361974af2828306a602c400688990ce21bc41199323056e2e2403d81c9022a07a4056806904f101ee0c784f500b61d849a2874b0e3657949fa911b02fa01a403c849d082e404203cd09d210a3f04778900f1d4608a41a080f3046901a602d8485090e42740ca8bb280af014435693c50ec242a43a5871f0072580c38d95e50cba0a0c13b805700d210ec12b80fd056d01a60128d5b085e1b0a02bc6ad0ec20da43a5871f007201441f1934504ee4f1435d871b0cba0a0c02b80db01921e1c3408b890d86072408a881280af1ab43b083690e961c7c01c805107c64d1413b93c50d760a0c30b800f0a4e58ac299400f8ec242a402d82b721da09e42428487213a003a028c0390d5a1d2c38f876106d2014411c934526510146356874b0e361d849e290a906d20cc415b865d17aa51940c7805b05064abc0e9924f00fe1c7c01c82770d76579438e805104b20f9c99495db07720854361842f10260344272810b00ae01a424e8f8908424042034d089017a421c7e086631999015e242848709f23f4478280f1215a42ac1a1857703b50146b0180230f4e554c336802509a6072408a8dcd2995010e35693c50ec242a413b83690e961c7c01c86bb0e3619741f18045268a016c058935105e500e6356874b0e3619743b08369278a102c01c90a9008a016c83a86ad0ec20da42058039278a1d2c38d865d2152011402d93512be202c414182770e3a010c27092fd06260b4402380492096413482486611d990126631848b03f9011e81b9033207a3f943598c62808b011424e8485207501168258487206d010e35693c50ec20da43a5871b0cba42a401c840b0506228c295808900b60adc37880070186) (q (ReplayFast.packedGroup 6 0x6ec93b4025804600945cb83c515fa1b645eb4025804a000c01680330f0e03a459a861700b60cd420c861f209e12846d640338006063408e96b10066009401a80370df6545a01bc0330006063401a811d005e00949a282c1054a06241228edf07c609e423380ec806b006c017802305da0a4a019c0250152000c002802309621a140dd81b9008600b69a882390476256c02d83350c3e3d92012c003268a02a40029107004a12c425c81bb036a06e40ef802708e649cc0188437031a4ae41879351009d009e06480d9053900968838005004642a406094411a6e039c94f9273021e0324a048b19041a28b200cc18b26a20092003d6ef252a18d4a5a84550b1607dc0694003803215bc09a80030d5a001401387370c66030432e82b1000e00cc295935120ea08c4a5a91530b86545c0168ef8804f009c1228033803a016a013c135006a009c039800500060a2487a82e504ee00642b786ad003a016c2959351066257c42998df3296a444401980eb1ec900ce16282d0804f008c019802700b500ce09a800305061ab40194035826a000c14186ad006a0094019c245006500d601191eb02020042019c4df0de500b608b8dc7038900660118039000a005601185bf0415000e054801507e600140018019191a16fc4f240198262169400c85c10b7e060c62983151929006609889cd13e201b436a81831392067c38781628007001400185c10089000e00180050b4a060c00c8bdf177e111c0308be680330f1400ac003000a16940118b9f0152266c2e085bf03062dec5c3844700c22ea2001c00300460cac5f140038262008c001852b00b6148c294803280071cdc09a86ab000a454c026800300da170401a80a70f02049c00a8d25261a027c2b182af005a4f1a00ac737026a1aac001806d009a00d40538781000a17048a982450032005499e82f11cc21444936855f072a164201ac0050b8201b40118035046200640938b0d053500d600285c1004b008c008c09100b5000e02681350006147c7188011004600944509690804b00142df851f0e6e1aac279922b014a01742bf88ea802304d402680030a3e38c401180050b8600445848025024e0a6a012d2350499004639b86ab000a008c0e180110f0e43a40c8863f051d0046355802305da0ab41474003809a1cdc09a86ab22a604c400285a50046016c9a882450662000c053804903a200dc2df82312be200941b780ef035637cc4a980110806189c1098bb5047e57b401e883a804b029c39b86ab000a008c9e391df0502009499e835102660e5c14388b4804b1cdc0df8dc705f2254c93c400380b6091402681350d56001401184df000616fc00c808305da0ab445c400380b6091426f9351004605840c1804d026a1aac8a98035026200142d282310b86049c028805301ba14440018673004a1c846078057097247bc03180eb0d3e3232031c14f23de03ac1b18b3080a7008c080810514660712028c0050b4a31dc6638b55088e1b741b0404d8262008c00e805303060144047810d088e013202fca7517521e3464a404d808200142d28023003e362c3ee883b009a29d2028c131006a014c0c180050b4a017c028870f02c6043202fc023000a082c2df802100aa203c12383c51445015608680050b4a008caf6883b0fba04bc9994053800a17040a34051830600142d281d90219011e0ab82550816351c9f68a591cf1010600280230b7e01da01ac02329d204d43558131008e14a402d833126a21cdc1f9804122a6008c01a81350262011c29483f3004635a4002804100b6012412291530b4a008c05a8e6106ca00542df8b86802b454c002802300324cf400a876b096601b412686728093029c7ea80191c41011e1f9802317510106011852b010e016a01bc019002900d6573859500c6144c17d951b014228cc1094015814e588a009c7490009002e9a8800a801f00040f3400b8056016a002c13500020014009833100b50016009805b0016003c9e28023002a01b439c876126a2001490190e1243a00d40c280370b3243cc287831b23d204040e7805308060794069403780da002c007854904fa2eac0e74005802a004c02d852b26a21d8439c806d0016003c9e2803700820324285850f07a60cfca918599047a586c0028319008e0274175814a808f04a4237834c800b1c940a2806300090106009805b001603a4299928d058609e408082b9091a164a01bc50d2642019a01ac739015e43cc2cd40158026016c00a810121e6004c02d800b278a3f2401a8279251a00dc02085750ae237b475e40378026016c9a880230dd6019401c40158026016c005801526a2527200ac00b006a4a3400a8c610b610056005801300b64f147e482790176005201ac01300b614ac009805b020e0d6c9e28fc9001e014417587bb0e9614cc38e871b26a203bc0b280cf01b6142c3c380570d860154038803509ce0ca42b28bcd05c2011c06180491d9a0c9201ac01300b61d2c38e80570a66142c06793510e3e4f147e4800f09e208440c6803707c604ec0e896b51cee00d202ad2150d810146009805b00164d440b44045840226aa01fc023168900760118026802f01141e28bd30a522f82009c0230002009a005c001001500460c082d08017002c06d93c5003a110400986f100222c7401f805a80270074220800b1d82074c00b800f278a) (ReplayFast.packedGroup 4 0x51c2e081830b4a008c5da802103b2007a009c0050006051c0dc93450022008c11080852176004c012818d005e00a400d803105820354122834901da016c00b846704f1009600285c10022035c9a882c100b609dc450805c8023000c00281bb028d001e0018005002216fc0da81b9268a0834003401da20e00c408e811f243a499c1878677009d00660018005036a16fc86c803100dd001e00280110b7e17040038023003a006436a8021004a53ec5cb4025902e015200cc023021a017c01f40118006008c008806d0065004600195df00460044089918b174a055a008c0050b86000caef80070046534402086d5008e00440ce4007800e0a0c09a400f88ee11e401880d90319001e00c8025000e008c00786ab0d5a2c5425c802d2caa009c23c400f8096003c36c8ae4805b0064001802500461a1458a84b9005a016c9a88042805b0014001802d0046147c2948151003e17ec09f803a803300140018019037206d42e08025005a4d1401180350d0a2c5425c921d2b3a063495c935112b60c7402d85291eca03ac00f40358cb6001a00cc003004a0062019c18b00234d440084025800a16fc01280a90961009600285bf000e008c356845e800f000c00280230152009439c85bf0b02049402c8007096100960018005005a00940dc84b4805b))) (q (q (ReplayFast.packedGroup 3 0x6e41068007018217040088019003a4ae40c680d90035002e3558134800f000c003835528d5001e001802300261cdc003866f0d56007c00596b0803f4ffc39380d7023a0632003c0130e6e00140018147037206d42e093450022008c10680072572063403780d900b6006c02e802b003e01f418b872111460c74539401f824e016c02e8813010212242509079211617347a1401ba20e49cc0278316800f000c0028147036a004c39b9345037208342e08011004600bc00d8031023a047c0b9880d0baa1c9c50686330c764874607805d00b657c412c8005028e008c2e0816d000e060c2d2801f01d647bc072401f800a) (ReplayFast.packedGroup 2 0xc3c0ae82d2801b000c00281470016003c00381b90b820044011805b066a00ac00b82ed001a035c06c823b0df2239430f8130801b003c02e818d166a4874141800d0832030a005c007000a051c2e0801100061cdc060800b00261a3c348863b2cae0a8c0c6805b243a0172009c003000a051c0da800b268a)) (q (ReplayFast.packedGroup 1 0x4d40018005028e00349a8818d0b82487408e96b10a560cc4af882450016003c00381b9036a4d14008802305da0024083949705f24ca46f981f9084a) (ReplayFast.packedGroup 0 0x8005002a00143a48007002200341228003026a0bb414184de8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40385 : (runProg 6 (evenMask 217) (s40385,get4 s40385 0) p40385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 46] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h63 h64 h82 h94 h96 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u124 Z3291 124) 126) 128)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have good : Claims4 f s40385 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3656,Z7702,(R u1 Z4 1)⟩,⟨Z675,(R (R Z4920 u63 63) u127 127),Z675,Z675⟩,⟨(R u32 Z1554 32),(R Z5559 u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2412,Z6909,Z2412,Z2412⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3877,Z7825,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u82 Z902 82),Z5065,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u36 Z1821 36),(R Z5796 u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2655,Z7077,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z367 71),(R Z4528 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1053,Z5224,Z1053,Z1053⟩,⟨(R u7 Z1992 7),Z6527,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2888,Z7286,Z2888,Z2888⟩⟩,⟨⟨Z535,Z4774,Z535,Z535⟩,⟨(R u57 Z1242 57),Z5384,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2219,Z6810,Z2219,Z2219⟩,⟨Z3385,Z7466,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3716,Z7729,(R u65 Z24 65)⟩,⟨(R u7 Z719 7),Z4956,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5717,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2472,Z6938,Z2472,Z2472⟩⟩,⟨⟨Z288,Z4084,Z7844,Z288⟩,⟨Z938,(R Z5095 u112 112),Z938,Z938⟩,⟨(R u36 Z1837 36),(R Z5825 u120 120),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2679,Z7153,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4619 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1100,(R Z5270 u112 112),Z1100,Z1100⟩,⟨(R u36 Z2031 36),Z6713,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u121 Z2961 121),Z7332,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z557,Z4804,Z557,Z557⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5409 u120 120),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2240,Z6835,Z2240,Z2240⟩,⟨Z3449,Z7577,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,Z7787,(R u1 Z42 1)⟩,⟨(R u32 Z770 32),Z5013,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1712,Z5743,Z1712,Z1712⟩,⟨(R u121 Z2550 121),Z7005,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4200,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z969,(R Z5158 u112 112),Z969,Z969⟩,⟨Z1905,(R (R Z5856 u63 63) u127 127),Z1905,Z1905⟩,⟨Z2764,Z7201,Z2764,Z2764⟩⟩,⟨⟨Z478,Z4696,Z478,Z478⟩,⟨(R u7 Z1146 7),(R (R Z5295 u112 112) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z6748,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3060 121),Z7379,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z587,Z4862,Z587,Z587⟩,⟨(R Z1391 u92 92),(R Z5474 u112 112),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u124 Z2284 124),Z6864,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3521,Z7614,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3826,Z7806,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u82 (R u65 Z840 65) 82),(R (R (R Z5041 u63 63) u112 112) u127 127),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1763,(R Z5769 u112 112),Z1763,Z1763⟩,⟨Z2619,Z7055,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4312 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1003,(R Z5187 u120 120),Z1003,Z1003⟩,⟨Z1951,Z6323,Z1951,Z1951⟩,⟨Z2825,Z7261,Z2825,Z2825⟩⟩,⟨⟨Z496,Z4743,Z496,Z496⟩,⟨Z1195,(R (R Z5339 u63 63) u127 127),Z1195,Z1195⟩,⟨Z2171,Z6772,Z2171,Z2171⟩,⟨Z3319,Z7439,Z3319,Z3319⟩⟩,⟨⟨Z631,Z4890,Z631,Z631⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5500 u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6883,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3609,Z7639,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3665,Z7707,(R u1 Z11 1)⟩,⟨Z680,Z4933,Z680,Z680⟩,⟨(R Z1600 u96 96),(R (R Z5576 u63 63) u127 127),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2427 u63 63),Z6919,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3976,Z7829,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u82 Z906 82),Z5069,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u36 Z1825 36),(R (R (R Z5801 u63 63) u112 112) u127 127),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2659,Z7098,Z2659,Z2659⟩⟩,⟨⟨Z386,(R Z4544 u120 120),Z386,Z386⟩,⟨Z1064,Z5231,Z1064,Z1064⟩,⟨(R u7 Z1997 7),Z6623,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2902 u64 64),Z7294,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z543,(R Z4781 u120 120),Z543,Z543⟩,⟨(R u121 Z1270 121),(R Z5390 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,Z6814,Z2224,Z2224⟩,⟨Z3413,Z7472,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,Z7771,(R u65 Z28 65)⟩,⟨(R u7 Z725 7),(R Z4963 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),Z5726,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2480 u64 64),Z6942,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨Z294,Z4108,Z7848,Z294⟩,⟨Z944,(R Z5141 u112 112),Z944,Z944⟩,⟨Z1871,(R (R (R Z5836 u63 63) u120 120) u127 127),Z1871,Z1871⟩,⟨Z2696,Z7164,Z2696,Z2696⟩⟩,⟨⟨Z452,(R (R Z4646 u63 63) u127 127),Z452,Z452⟩,⟨Z1105,Z5277,Z1105,Z1105⟩,⟨(R u36 Z2047 36),Z6723,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7346,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4810 u120 120),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1349 28),(R (R (R Z5416 u63 63) u120 120) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u36 Z2244 36),Z6851,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3456,Z7587,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,Z7791,(R u65 Z65 65)⟩,⟨(R u32 Z777 32),Z5017,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1729,(R (R Z5749 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2563,Z7017,Z2563,Z2563⟩⟩,⟨⟨(R u71 Z322 71),Z4254,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z977,Z5167,Z977,Z977⟩,⟨Z1920,(R Z5863 u120 120),Z1920,Z1920⟩,⟨(R (R Z2770 u118 118) u125 125),Z7224,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z482,(R (R Z4708 u63 63) u127 127),Z482,Z482⟩,⟨(R u71 Z1161 71),(R (R Z5302 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2123 121),Z6755,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 (R u124 Z3114 124) 128),Z7388,(R u128 (R u124 Z3114 124) 128),(R u128 (R u124 Z3114 124) 128)⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z4867 u63 63) u127 127),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5478 u120 120),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2299,Z6868,Z2299,Z2299⟩,⟨Z3527,Z7622,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3830,Z7811,(R u36 Z160 36)⟩,⟨(R u65 Z849 65),(R (R Z5046 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,Z5775,Z1791,Z1791⟩,⟨Z2634,Z7061,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z339 7),(R Z4342 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u82 Z1012 82),Z5197,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6337,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R Z2850 u63 63),Z7266,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z514,(R Z4748 u120 120),Z514,Z514⟩,⟨Z1201,Z5369,Z1201,Z1201⟩,⟨(R Z2186 u122 122),Z6778,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3341,Z7443,Z3341,Z3341⟩⟩,⟨⟨Z644,(R Z4895 u120 120),Z644,Z644⟩,⟨(R Z1499 u125 125),Z5532,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2356 62),Z6888,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3614,Z7659,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,Z7716,(R u1 Z15 1)⟩,⟨(R (R Z703 u94 94) u110 110),Z4942,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R (R Z5585 u63 63) u120 120) u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2449 u112 112),Z6925,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨Z247,(R Z4022 u112 112),Z7833,Z247⟩,⟨(R u82 Z910 82),Z5078,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u36 Z1829 36),(R (R Z5810 u63 63) u127 127),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2663,Z7121,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z398 1),Z4568,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1073,Z5260,Z1073,Z1073⟩,⟨(R u71 Z2013 71),Z6647,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2944 57),Z7299,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z547,Z4791,Z547,Z547⟩,⟨(R u121 Z1277 121),(R Z5397 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2232,Z6820,Z2232,Z2232⟩,⟨Z3427,Z7481,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,Z7775,(R u65 Z32 65)⟩,⟨(R u71 Z740 71),Z5002,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),(R Z5733 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z6971,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4156,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z950,(R (R Z5147 u63 63) u127 127),Z950,Z950⟩,⟨Z1894,(R Z5843 u112 112),Z1894,Z1894⟩,⟨Z2719,Z7186,Z2719,Z2719⟩⟩,⟨⟨Z461,(R Z4660 u112 112),Z461,Z461⟩,⟨Z1129,(R (R Z5284 u63 63) u127 127),Z1129,Z1129⟩,⟨(R (R Z2080 u112 112) u120 120),Z6730,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z3032 57),Z7367,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z573,(R Z4852 u112 112),Z573,Z573⟩,⟨Z1379,(R Z5461 u120 120),Z1379,Z1379⟩,⟨(R u36 Z2251 36),Z6855,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3498,Z7602,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3801,Z7796,(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z805 u96 96),(R Z5022 u112 112),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1755,Z5757,Z1755,Z1755⟩,⟨(R Z2585 u18 18),Z7029,(R Z2585 u18 18),(R Z2585 u18 18)⟩⟩,⟨⟨(R u71 Z327 71),Z4284,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 Z987 28),(R Z5174 u112 112),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1924,Z5987,Z1924,Z1924⟩,⟨(R u62 Z2780 62),Z7239,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z486,(R (R (R Z4726 u63 63) u120 120) u127 127),Z486,Z486⟩,⟨(R u71 Z1169 71),(R Z5307 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2131,Z6759,Z2131,Z2131⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7414,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z599,Z4877,Z599,Z599⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5488 u112 112),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2318,Z6874,Z2318,Z2318⟩,⟨Z3534,Z7628,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z181,Z3854,Z7815,Z181⟩,⟨(R u65 Z856 65),(R Z5051 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1808,(R Z5780 u120 120),Z1808,Z1808⟩,⟨Z2644,Z7066,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4367 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1032,(R Z5201 u112 112),Z1032,Z1032⟩,⟨(R (R Z1975 u110 110) u118 118),Z6345,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2872 u120 120) u127 127),Z7274,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z519,(R Z4761 u112 112),Z519,Z519⟩,⟨(R Z1229 u96 96),Z5374,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2194,Z6786,Z2194,Z2194⟩,⟨Z3355,Z7456,Z3355,Z3355⟩⟩,⟨⟨Z650,(R (R (R Z4902 u63 63) u120 120) u127 127),Z650,Z650⟩,⟨(R u62 Z1510 62),Z5543,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2364 62),Z6893,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3619,Z7680,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,Z7724,(R u65 Z20 65)⟩,⟨(R u7 Z710 7),Z4946,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5712,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R Z2453 u127 127),Z6933,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨Z268,(R Z4038 u120 120),Z7838,Z268⟩,⟨(R u82 Z914 82),(R Z5085 u120 120),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u36 Z1833 36),(R Z5818 u112 112),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2667,Z7137,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z422 65),(R Z4596 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1078,Z5264,Z1078,Z1078⟩,⟨(R u71 Z2021 71),Z6685,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2948 57),Z7303,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z553,(R Z4796 u120 120),Z553,Z553⟩,⟨Z1288,Z5403,Z1288,Z1288⟩,⟨Z2236,Z6830,Z2236,Z2236⟩,⟨Z3443,Z7485,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,Z7779,(R u1 Z36 1)⟩,⟨(R u71 Z748 71),Z5008,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),Z5738,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),Z6987,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4186 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z964,Z5151,Z964,Z964⟩,⟨Z1899,(R (R (R Z5849 u63 63) u112 112) u127 127),Z1899,Z1899⟩,⟨Z2744,Z7197,Z2744,Z2744⟩⟩,⟨⟨Z472,Z4680,Z472,Z472⟩,⟨(R u7 Z1139 7),(R (R Z5291 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),Z6737,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 (R u121 Z3047 121) 124),Z7373,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨Z579,(R (R Z4858 u63 63) u127 127),Z579,Z579⟩,⟨Z1386,Z5467,Z1386,Z1386⟩,⟨(R u36 Z2260 36),Z6859,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3505,Z7607,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3822,Z7801,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5036 u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1759 u100 100),Z5763,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u82 Z2596 82),Z7044,(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨(R u71 Z331 71),Z4300,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u82 Z997 82),Z5179,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1937,Z6111,Z1937,Z1937⟩,⟨(R u62 Z2787 62),Z7244,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z490,Z4736,Z490,Z490⟩,⟨(R u71 Z1175 71),Z5321,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2160,Z6764,Z2160,Z2160⟩,⟨(R u62 Z3192 62),Z7433,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z621,(R Z4884 u112 112),Z621,Z621⟩,⟨Z1484,(R (R (R Z5493 u63 63) u112 112) u127 127),Z1484,Z1484⟩,⟨Z2339,Z6879,Z2339,Z2339⟩,⟨Z3569,Z7634,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3873,Z7821,(R Z190 u100 100)⟩,⟨(R u82 Z895 82),Z5058,(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R Z1816 u100 100),(R Z5789 u112 112),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2648,Z7073,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z363 71),(R Z4412 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1046,(R (R Z5207 u63 63) u127 127),Z1046,Z1046⟩,⟨(R u7 Z1984 7),Z6515,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7278,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z525,(R (R Z4767 u63 63) u127 127),Z525,Z525⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5379 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2210,Z6791,Z2210,Z2210⟩,⟨Z3375,Z7460,Z3375,Z3375⟩⟩,⟨⟨Z654,Z4912,Z654,Z654⟩,⟨(R u62 Z1518 62),(R Z5548 u120 120),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2401,Z6897,Z2401,Z2401⟩,⟨Z3647,Z7698,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3658,Z7703,(R u1 Z5 1)⟩,⟨Z677,Z4921,Z677,Z677⟩,⟨(R Z1579 u63 63),(R (R Z5565 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2423,Z6910,Z2423,Z2423⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3878,Z7826,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u82 Z903 82),(R Z5066 u112 112),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u36 Z1822 36),(R Z5797 u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2656,Z7078,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z368 71),Z4532,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1054,Z5225,Z1054,Z1054⟩,⟨(R u7 Z1993 7),Z6581,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2897,Z7287,Z2897,Z2897⟩⟩,⟨⟨Z538,(R Z4777 u112 112),Z538,Z538⟩,⟨(R u57 Z1248 57),Z5385,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2220,Z6811,Z2220,Z2220⟩,⟨Z3386,Z7467,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3718,Z7730,(R u65 Z25 65)⟩,⟨(R u7 Z720 7),Z4960,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5718 u112 112),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2475 u64 64),Z6939,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨Z289,Z4092,Z7845,Z289⟩,⟨Z940,(R (R Z5101 u63 63) u127 127),Z940,Z940⟩,⟨(R u36 Z1838 36),(R (R Z5827 u63 63) u127 127),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u36 Z2682 36),Z7154,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4624 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1101 u18 18),Z5271,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u36 Z2041 36),Z6714,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2962 121),Z7334,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4806 u112 112),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1341,(R (R Z5411 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2241,Z6837,Z2241,Z2241⟩,⟨Z3452,Z7581,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3775,Z7788,(R u65 Z62 65)⟩,⟨Z771,(R Z5014 u112 112),Z771,Z771⟩,⟨(R u36 Z1723 36),(R Z5744 u120 120),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u121 Z2551 121),Z7008,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4244 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z970,Z5160,Z970,Z970⟩,⟨Z1908,(R Z5857 u120 120),Z1908,Z1908⟩,⟨(R (R Z2766 u118 118) u125 125),Z7218,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z479,(R Z4700 u120 120),Z479,Z479⟩,⟨(R u7 Z1148 7),(R (R (R Z5297 u63 63) u112 112) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z6749,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u128 (R u124 Z3102 124) 128),Z7381,(R u128 (R u124 Z3102 124) 128),(R u128 (R u124 Z3102 124) 128)⟩⟩,⟨⟨Z590,Z4863,Z590,Z590⟩,⟨(R Z1392 u92 92),Z5475,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2290 u100 100) u112 112),Z6865,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3522,Z7615,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3827,Z7808,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 (R u65 Z843 65) 82),Z5042,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R Z1764 u100 100),(R Z5770 u112 112),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2620,Z7056,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z336 7),Z4316,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1006,(R (R Z5189 u63 63) u127 127),Z1006,Z1006⟩,⟨Z1954,Z6329,Z1954,Z1954⟩,⟨Z2826,Z7262,Z2826,Z2826⟩⟩,⟨⟨Z499,(R Z4744 u112 112),Z499,Z499⟩,⟨(R u32 Z1197 32),Z5365,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2177,Z6774,Z2177,Z2177⟩,⟨Z3322,Z7440,Z3322,Z3322⟩⟩,⟨⟨Z632,(R Z4891 u120 120),Z632,Z632⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5502 u63 63) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2347 u125 125),Z6884,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3610,Z7652,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3666,Z7708,(R u1 Z12 1)⟩,⟨Z683,(R (R Z4936 u63 63) u127 127),Z683,Z683⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5578 u120 120),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2438,Z6920,Z2438,Z2438⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3988,Z7830,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u82 Z907 82),(R Z5070 u120 120),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u36 Z1826 36),Z5803,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2660,Z7107,Z2660,Z2660⟩⟩,⟨⟨Z387,(R (R Z4550 u63 63) u127 127),Z387,Z387⟩,⟨Z1067,(R Z5232 u120 120),Z1067,Z1067⟩,⟨(R u71 Z2007 71),Z6635,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2904 u64 64),Z7295,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z544,(R (R Z4783 u63 63) u127 127),Z544,Z544⟩,⟨(R u121 Z1271 121),Z5393,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2225,Z6815,Z2225,Z2225⟩,⟨Z3422,Z7473,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,Z7772,(R u65 Z29 65)⟩,⟨(R u71 Z733 71),(R (R Z4965 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),Z5728,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z6962,Z2507,Z2507⟩⟩,⟨⟨Z295,(R Z4112 u120 120),Z7849,Z295⟩,⟨Z945,Z5142,Z945,Z945⟩,⟨Z1879,(R Z5839 u112 112),Z1879,Z1879⟩,⟨(R u124 Z2701 124),Z7166,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z453,(R (R Z4648 u63 63) u127 127),Z453,Z453⟩,⟨(R u82 Z1108 82),(R Z5278 u112 112),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6725,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7349,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z564,(R (R Z4812 u63 63) u127 127),Z564,Z564⟩,⟨(R u28 Z1350 28),Z5454,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2246,Z6852,Z2246,Z2246⟩,⟨Z3458,Z7597,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,Z7792,(R u65 Z66 65)⟩,⟨Z780,(R Z5018 u120 120),Z780,Z780⟩,⟨Z1743,(R (R (R Z5751 u63 63) u120 120) u127 127),Z1743,Z1743⟩,⟨Z2581,Z7018,Z2581,Z2581⟩⟩,⟨⟨(R u71 Z324 71),Z4260,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 Z978 28),Z5168,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1921,(R (R Z5865 u63 63) u127 127),Z1921,Z1921⟩,⟨(R Z2771 u125 125),Z7225,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z483,(R Z4712 u120 120),Z483,Z483⟩,⟨(R u71 Z1163 71),Z5303,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2125 121),Z6756,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z7390,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4869 u112 112),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R Z5480 u63 63) u127 127),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2304,Z6869,Z2304,Z2304⟩,⟨Z3528,Z7623,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3831,Z7812,(R u36 Z161 36)⟩,⟨(R u65 Z851 65),Z5047,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1802,(R Z5776 u120 120),Z1802,Z1802⟩,⟨Z2640,Z7062,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z340 7),Z4346,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1015,Z5198,Z1015,Z1015⟩,⟨(R Z1972 u110 110),Z6339,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2851 u63 63),Z7267,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z515,(R (R Z4750 u63 63) u127 127),Z515,Z515⟩,⟨Z1205,(R Z5370 u120 120),Z1205,Z1205⟩,⟨(R (R Z2187 u110 110) u122 122),Z6782,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3351,Z7453,Z3351,Z3351⟩⟩,⟨⟨Z646,(R (R Z4897 u63 63) u127 127),Z646,Z646⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5536,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R u62 Z2358 62),Z6889,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3615,Z7665,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,Z7717,(R u1 Z16 1)⟩,⟨(R (R Z704 u94 94) u110 110),Z4943,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1605 u127 127),Z5709,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6926,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩⟩,⟨⟨Z262,(R Z4024 u112 112),Z7834,Z262⟩,⟨(R u82 Z911 82),(R Z5081 u112 112),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u36 Z1830 36),(R (R Z5813 u63 63) u127 127),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2664,Z7123,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z415 65),Z4572,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1074,(R Z5261 u112 112),Z1074,Z1074⟩,⟨(R u71 Z2016 71),Z6675,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),Z7300,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4792 u112 112),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u121 Z1279 121),(R Z5398 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2233,Z6822,Z2233,Z2233⟩,⟨Z3428,Z7482,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,Z7776,(R u65 Z33 65)⟩,⟨(R u71 Z742 71),Z5004,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R Z5734 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),Z6981,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4168,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z952,Z5148,Z952,Z952⟩,⟨Z1895,(R (R Z5844 u112 112) u120 120),Z1895,Z1895⟩,⟨Z2735,Z7193,Z2735,Z2735⟩⟩,⟨⟨Z467,(R (R Z4664 u112 112) u120 120),Z467,Z467⟩,⟨(R u7 Z1132 7),(R Z5285 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6731,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z3033 57),Z7368,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z574,Z4853,Z574,Z574⟩,⟨Z1381,(R (R Z5463 u63 63) u127 127),Z1381,Z1381⟩,⟨(R u36 Z2253 36),Z6856,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3500,Z7603,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3803,Z7798,(R u65 Z70 65)⟩,⟨(R Z806 u112 112),Z5023,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1756,(R (R Z5760 u63 63) u127 127),Z1756,Z1756⟩,⟨(R Z2586 u18 18),Z7030,(R Z2586 u18 18),(R Z2586 u18 18)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4286 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 Z988 28),(R (R Z5175 u112 112) u120 120),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1925,Z5999,Z1925,Z1925⟩,⟨(R u62 Z2781 62),Z7240,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z487,(R (R (R Z4728 u63 63) u120 120) u127 127),Z487,Z487⟩,⟨(R u71 Z1171 71),(R (R Z5309 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,Z6760,Z2136,Z2136⟩,⟨(R u62 Z3182 62),Z7419,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z609,(R Z4880 u120 120),Z609,Z609⟩,⟨Z1447,(R Z5489 u112 112),Z1447,Z1447⟩,⟨Z2320,Z6875,Z2320,Z2320⟩,⟨Z3545,Z7629,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z184,Z3861,Z7817,Z184⟩,⟨(R u82 Z891 82),(R (R Z5053 u63 63) u127 127),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R Z1813 u100 100),(R (R Z5782 u63 63) u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2645,Z7069,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4368 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1038,Z5202,Z1038,Z1038⟩,⟨(R (R Z1976 u110 110) u118 118),Z6431,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z2873 u120 120) u127 127),Z7275,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z520,Z4762,Z520,Z520⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5375 u112 112),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2196,Z6788,Z2196,Z2196⟩,⟨Z3357,Z7457,Z3357,Z3357⟩⟩,⟨⟨Z651,Z4904,Z651,Z651⟩,⟨(R u62 (R u32 Z1513 32) 62),(R Z5544 u112 112),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R u62 Z2365 62),Z6894,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3620,Z7681,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,Z7726,(R u65 Z21 65)⟩,⟨(R u7 Z713 7),(R Z4949 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 Z1614 32),Z5713,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2459,Z6934,Z2459,Z2459⟩⟩,⟨⟨Z269,(R (R Z4046 u63 63) u127 127),Z7839,Z269⟩,⟨(R u82 Z915 82),(R (R Z5087 u63 63) u127 127),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R u36 Z1834 36),(R Z5819 u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2669 36),Z7145,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u65 Z424 65),Z4600,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1079,(R Z5265 u120 120),Z1079,Z1079⟩,⟨(R u71 Z2022 71),Z6687,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),Z7325,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4798 u63 63) u127 127),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1291 28),Z5404,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2237,Z6831,Z2237,Z2237⟩,⟨Z3445,Z7486,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,Z7780,(R u1 Z37 1)⟩,⟨(R u71 Z749 71),(R Z5009 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),Z5739,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2544 121),Z6988,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4187 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z966,(R Z5154 u120 120),Z966,Z966⟩,⟨Z1900,(R (R (R (R Z5851 u63 63) u112 112) u120 120) u127 127),Z1900,Z1900⟩,⟨Z2757,Z7198,Z2757,Z2757⟩⟩,⟨⟨Z473,(R Z4684 u120 120),Z473,Z473⟩,⟨(R u7 Z1141 7),(R Z5292 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),Z6739,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7375,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨Z581,Z4859,Z581,Z581⟩,⟨(R Z1388 u92 92),Z5468,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u124 Z2271 124),Z6860,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3506,Z7610,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,Z7802,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z5037 u112 112),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R Z1760 u100 100),Z5764,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u82 Z2602 82),Z7046,(R u82 Z2602 82),(R u82 Z2602 82)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4304 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u82 Z999 82),(R Z5180 u120 120),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1945,Z6151,Z1945,Z1945⟩,⟨(R u62 Z2789 62),Z7247,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z491,Z4740,Z491,Z491⟩,⟨Z1182,(R (R Z5326 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2162,Z6766,Z2162,Z2162⟩,⟨(R u62 Z3193 62),Z7435,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z625,(R Z4885 u112 112),Z625,Z625⟩,⟨Z1485,Z5494,Z1485,Z1485⟩,⟨(R (R Z2342 u110 110) u125 125),Z6880,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3570,Z7635,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3874,Z7822,(R Z191 u100 100)⟩,⟨(R u82 Z897 82),Z5062,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1817,Z5790,Z1817,Z1817⟩,⟨Z2649,Z7074,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4420 u63 63) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1047,Z5212,Z1047,Z1047⟩,⟨(R u7 Z1986 7),Z6519,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2877 u127 127),Z7283,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z526,Z4768,Z526,Z526⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5381 u63 63) u127 127),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2212,Z6806,Z2212,Z2212⟩,⟨Z3376,Z7461,Z3376,Z3376⟩⟩,⟨⟨Z656,Z4913,Z656,Z656⟩,⟨(R u62 Z1519 62),(R (R Z5550 u63 63) u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2402,Z6898,Z2402,Z2402⟩,⟨Z3649,Z7699,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,Z7704,(R u1 Z6 1)⟩,⟨Z678,Z4923,Z678,Z678⟩,⟨Z1590,(R (R Z5569 u112 112) u120 120),Z1590,Z1590⟩,⟨(R Z2425 u63 63),Z6911,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3879,Z7827,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u82 Z904 82),Z5067,(R u82 Z904 82),(R u82 Z904 82)⟩,⟨(R u36 Z1823 36),(R Z5798 u112 112),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2657,Z7079,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z369 71),Z4536,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1058,Z5229,Z1058,Z1058⟩,⟨(R u7 Z1995 7),Z6603,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2899 u64 64),Z7288,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z540,Z4778,Z540,Z540⟩,⟨(R u121 Z1265 121),(R Z5387 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2222,Z6812,Z2222,Z2222⟩,⟨Z3388,Z7469,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,Z7769,(R u65 Z26 65)⟩,⟨(R u7 Z722 7),Z4961,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R (R Z5724 u63 63) u127 127),Z1659,Z1659⟩,⟨(R Z2477 u64 64),Z6940,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z291,(R Z4096 u112 112),Z7846,Z291⟩,⟨Z942,(R (R Z5114 u63 63) u127 127),Z942,Z942⟩,⟨(R u36 Z1839 36),(R (R Z5831 u63 63) u127 127),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u36 Z2685 36),Z7157,(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨Z436,Z4636,Z436,Z436⟩,⟨(R Z1102 u18 18),Z5272,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u36 Z2042 36),Z6715,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2963 121),Z7336,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u28 Z560 28),Z4807,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1346 28),(R Z5412 u120 120),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2242,Z6848,Z2242,Z2242⟩,⟨Z3454,Z7584,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,Z7789,(R u65 Z63 65)⟩,⟨Z773,Z5015,Z773,Z773⟩,⟨(R u36 Z1724 36),(R (R Z5746 u63 63) u127 127),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2556,Z7009,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4250 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z975 28),(R (R Z5164 u63 63) u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1914,(R (R Z5859 u63 63) u127 127),Z1914,Z1914⟩,⟨(R (R Z2767 u118 118) u125 125),Z7220,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z480,(R (R Z4706 u63 63) u127 127),Z480,Z480⟩,⟨(R u7 Z1149 7),Z5299,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z6751,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u128 (R u124 Z3103 124) 128),Z7382,(R u128 (R u124 Z3103 124) 128),(R u128 (R u124 Z3103 124) 128)⟩⟩,⟨⟨(R Z593 u92 92),Z4864,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5476,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2295,Z6866,Z2295,Z2295⟩,⟨Z3524,Z7616,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3828,Z7809,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u82 (R u65 Z845 65) 82),Z5043,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1765,(R (R Z5771 u112 112) u120 120),Z1765,Z1765⟩,⟨Z2623,Z7059,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z337 7),Z4330,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u82 Z1008 82),(R (R (R Z5191 u63 63) u120 120) u127 127),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1957,Z6333,Z1957,Z1957⟩,⟨Z2848,Z7263,Z2848,Z2848⟩⟩,⟨⟨Z500,Z4745,Z500,Z500⟩,⟨Z1198,(R Z5366 u112 112),Z1198,Z1198⟩,⟨(R (R Z2183 u110 110) u122 122),Z6775,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3326,Z7441,Z3326,Z3326⟩⟩,⟨⟨Z635,(R (R Z4893 u63 63) u127 127),Z635,Z635⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5505 u63 63) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 Z2351 62),Z6885,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3611,Z7653,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3668,Z7713,(R u1 Z13 1)⟩,⟨(R (R Z701 u94 94) u110 110),Z4938,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5580 u63 63) u127 127),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2440,Z6923,Z2440,Z2440⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4008,Z7831,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u82 Z908 82),(R (R Z5072 u63 63) u127 127),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R u36 Z1827 36),(R (R Z5806 u63 63) u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2661,Z7117,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4552 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1070,(R (R Z5234 u63 63) u127 127),Z1070,Z1070⟩,⟨(R u71 Z2010 71),Z6637,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2942 57),Z7296,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z545,Z4789,Z545,Z545⟩,⟨(R u121 Z1274 121),(R Z5394 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2226,Z6816,Z2226,Z2226⟩,⟨Z3424,Z7479,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3738,Z7773,(R u65 Z30 65)⟩,⟨(R u71 Z736 71),Z4971,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),(R (R Z5731 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z6964,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z296,(R (R Z4120 u63 63) u127 127),Z7851,Z296⟩,⟨Z947,Z5144,Z947,Z947⟩,⟨Z1885,(R (R Z5840 u112 112) u120 120),Z1885,Z1885⟩,⟨(R u124 Z2707 124),Z7179,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z456,(R Z4652 u112 112),Z456,Z456⟩,⟨(R u82 Z1114 82),Z5281,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6726,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7364,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4825 u63 63) u127 127),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1358,(R Z5457 u112 112),Z1358,Z1358⟩,⟨(R u36 Z2247 36),Z6853,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3469,Z7598,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3783,Z7793,(R u82 (R u65 Z67 65) 82)⟩,⟨Z785,(R (R Z5020 u63 63) u127 127),Z785,Z785⟩,⟨Z1744,Z5753,Z1744,Z1744⟩,⟨(R Z2582 u18 18),Z7021,(R Z2582 u18 18),(R Z2582 u18 18)⟩⟩,⟨⟨(R u71 Z325 71),Z4272,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 Z979 28),(R (R Z5171 u63 63) u127 127),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1922,(R (R (R Z5867 u63 63) u120 120) u127 127),Z1922,Z1922⟩,⟨(R u62 Z2774 62),Z7227,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z484,(R (R Z4718 u63 63) u127 127),Z484,Z484⟩,⟨(R u71 Z1165 71),(R Z5304 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),Z6757,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7393,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z4875 u63 63) u127 127),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5481 u112 112),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2310,Z6871,Z2310,Z2310⟩,⟨Z3530,Z7625,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z162,Z3833,Z7813,Z162⟩,⟨(R u65 Z853 65),(R Z5048 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1803,(R (R Z5778 u63 63) u127 127),Z1803,Z1803⟩,⟨Z2642,Z7063,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z341 7),Z4350,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1021 u92 92),Z5199,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R Z1973 u118 118),Z6341,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2863,Z7270,Z2863,Z2863⟩⟩,⟨⟨Z517,Z4753,Z517,Z517⟩,⟨Z1209,(R (R Z5372 u63 63) u127 127),Z1209,Z1209⟩,⟨(R (R Z2188 u110 110) u122 122),Z6784,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3352,Z7454,Z3352,Z3352⟩⟩,⟨⟨Z647,(R Z4898 u120 120),Z647,Z647⟩,⟨(R u62 Z1507 62),(R Z5539 u120 120),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u62 Z2360 62),Z6890,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3616,Z7672,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3707,Z7719,(R u1 Z17 1)⟩,⟨Z705,Z4944,Z705,Z705⟩,⟨(R u32 (R u28 Z1607 28) 32),(R Z5710 u112 112),(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6927,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩⟩,⟨⟨Z265,Z4028,Z7835,Z265⟩,⟨(R u82 Z912 82),Z5082,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R u36 Z1831 36),(R (R (R Z5815 u63 63) u120 120) u127 127),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2665,Z7124,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z418 65),(R Z4580 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1075,Z5262,Z1075,Z1075⟩,⟨(R u71 Z2018 71),Z6677,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),Z7301,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z551,Z4793,Z551,Z551⟩,⟨(R u121 Z1280 121),(R (R Z5400 u112 112) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2234,Z6823,Z2234,Z2234⟩,⟨Z3430,Z7483,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,Z7777,(R u65 Z34 65)⟩,⟨(R u71 Z745 71),(R Z5005 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R (R Z5735 u112 112) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2538 121),Z6983,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4172,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z958,Z5149,Z958,Z958⟩,⟨Z1897,(R (R (R Z5846 u63 63) u112 112) u127 127),Z1897,Z1897⟩,⟨Z2740,Z7194,Z2740,Z2740⟩⟩,⟨⟨Z469,(R (R (R Z4670 u63 63) u112 112) u127 127),Z469,Z469⟩,⟨(R u7 Z1135 7),Z5286,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6732,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z3034 57),Z7369,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z576,Z4854,Z576,Z576⟩,⟨Z1384,Z5464,Z1384,Z1384⟩,⟨Z2255,Z6857,Z2255,Z2255⟩,⟨Z3501,Z7604,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3805,Z7799,(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z807 u96 96) u112 112),(R Z5029 u112 112),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1757,(R Z5761 u112 112),Z1757,Z1757⟩,⟨Z2589,Z7032,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z329 71),(R Z4288 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z989,(R (R (R Z5177 u63 63) u112 112) u127 127),Z989,Z989⟩,⟨Z1928,Z6067,Z1928,Z1928⟩,⟨(R u62 Z2783 62),Z7241,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z488,Z4733,Z488,Z488⟩,⟨(R u71 Z1172 71),(R (R (R Z5311 u63 63) u120 120) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2157,Z6761,Z2157,Z2157⟩,⟨(R u62 Z3183 62),Z7421,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z615,(R (R Z4882 u63 63) u127 127),Z615,Z615⟩,⟨Z1461,(R Z5490 u112 112),Z1461,Z1461⟩,⟨Z2334,Z6876,Z2334,Z2334⟩,⟨Z3566,Z7630,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z188,Z3866,Z7818,Z188⟩,⟨(R u82 Z892 82),(R (R (R Z5055 u63 63) u120 120) u127 127),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨(R Z1814 u100 100),(R (R Z5785 u63 63) u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2646,Z7070,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z361 71),Z4384,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1041,Z5204,Z1041,Z1041⟩,⟨Z1977,Z6457,Z1977,Z1977⟩,⟨(R Z2874 u120 120),Z7276,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z522,Z4763,Z522,Z522⟩,⟨(R Z1231 u120 120),Z5376,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2198,Z6789,Z2198,Z2198⟩,⟨Z3372,Z7458,Z3372,Z3372⟩⟩,⟨⟨Z652,Z4906,Z652,Z652⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5545,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R u62 Z2367 62),Z6895,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3644,Z7684,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,Z7727,(R u65 Z22 65)⟩,⟨(R u7 Z714 7),(R (R Z4951 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u32 (R u28 Z1617 28) 32),(R Z5714 u120 120),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2461,Z6935,Z2461,Z2461⟩⟩,⟨⟨Z270,(R (R Z4048 u63 63) u127 127),Z7841,Z270⟩,⟨(R u82 Z916 82),Z5092,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u36 Z1835 36),(R (R Z5820 u112 112) u120 120),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u36 Z2672 36),Z7146,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4612 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1090,(R (R Z5267 u63 63) u127 127),Z1090,Z1090⟩,⟨(R u71 Z2023 71),Z6689,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),Z7328,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z555,Z4802,Z555,Z555⟩,⟨(R Z1313 u18 18),(R Z5405 u120 120),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2238,Z6832,Z2238,Z2238⟩,⟨Z3446,Z7488,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,Z7781,(R u1 Z39 1)⟩,⟨(R u71 Z751 71),(R (R Z5011 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R Z5740 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z6991,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4188 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z967,(R (R Z5156 u63 63) u127 127),Z967,Z967⟩,⟨Z1902,Z5853,Z1902,Z1902⟩,⟨Z2758,Z7199,Z2758,Z2758⟩⟩,⟨⟨Z476,(R (R Z4690 u63 63) u127 127),Z476,Z476⟩,⟨(R u7 Z1143 7),(R Z5293 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),Z6743,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3058 121),Z7377,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z583,Z4860,Z583,Z583⟩,⟨(R Z1389 u92 92),(R Z5470 u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2272,Z6861,Z2272,Z2272⟩,⟨Z3517,Z7612,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,Z7803,(R u7 (R u1 Z101 1) 7)⟩,⟨Z811,(R Z5038 u112 112),Z811,Z811⟩,⟨(R Z1761 u100 100),(R (R Z5767 u63 63) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7048,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4310 u63 63) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u82 Z1000 82),(R (R Z5182 u63 63) u127 127),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1948,Z6313,Z1948,Z1948⟩,⟨(R u62 Z2790 62),Z7258,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z492,Z4741,Z492,Z492⟩,⟨(R u32 Z1193 32),Z5330,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2164,Z6767,Z2164,Z2164⟩,⟨(R (R u62 Z3194 62) u64 64),Z7436,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z628,(R (R Z4886 u112 112) u120 120),Z628,Z628⟩,⟨Z1487,(R Z5496 u120 120),Z1487,Z1487⟩,⟨(R (R Z2344 u110 110) u125 125),Z6881,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3589,Z7636,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3875,Z7823,(R Z192 u100 100)⟩,⟨(R u82 Z899 82),Z5063,(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R u36 Z1819 36),(R Z5793 u120 120),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2651,Z7075,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z365 71),Z4516,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1049,(R Z5215 u112 112),Z1049,Z1049⟩,⟨(R u7 Z1987 7),Z6521,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2884,Z7284,Z2884,Z2884⟩⟩,⟨⟨Z529,Z4769,Z529,Z529⟩,⟨Z1235,Z5382,Z1235,Z1235⟩,⟨Z2213,Z6807,Z2213,Z2213⟩,⟨Z3382,Z7463,Z3382,Z3382⟩⟩,⟨⟨Z657,(R Z4914 u112 112),Z657,Z657⟩,⟨(R u62 Z1520 62),(R Z5552 u112 112),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2406,Z6899,Z2406,Z2406⟩,⟨Z3651,Z7700,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3663,Z7705,(R u1 Z7 1)⟩,⟨Z679,Z4927,Z679,Z679⟩,⟨Z1591,(R (R (R Z5571 u63 63) u112 112) u127 127),Z1591,Z1591⟩,⟨(R Z2426 u63 63),Z6912,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,Z7828,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u82 Z905 82),Z5068,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R u36 Z1824 36),(R (R Z5799 u112 112) u120 120),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2658,Z7080,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z370 71),Z4540,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1060,Z5230,Z1060,Z1060⟩,⟨(R u7 Z1996 7),Z6611,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2900 u64 64),Z7289,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z541,Z4780,Z541,Z541⟩,⟨(R u121 Z1268 121),(R (R Z5389 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2223,Z6813,Z2223,Z2223⟩,⟨Z3390,Z7470,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3722,Z7770,(R u65 Z27 65)⟩,⟨(R u7 Z723 7),Z4962,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R Z5725 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2478 u64 64),Z6941,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨Z293,Z4100,Z7847,Z293⟩,⟨Z943,Z5138,Z943,Z943⟩,⟨(R u36 Z1844 36),(R (R Z5834 u63 63) u127 127),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u124 Z2694 124),Z7158,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z440,(R Z4640 u120 120),Z440,Z440⟩,⟨(R u82 Z1103 82),(R (R Z5276 u63 63) u127 127),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2044,Z6716,Z2044,Z2044⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7344,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u28 Z562 28),Z4808,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1347 28),(R (R Z5414 u63 63) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2243,Z6849,Z2243,Z2243⟩,⟨Z3455,Z7586,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3778,Z7790,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u32 Z774 32),Z5016,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u36 Z1726 36),(R Z5747 u120 120),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2560,Z7012,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4252 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z976,(R Z5165 u112 112),Z976,Z976⟩,⟨Z1919,(R (R (R Z5861 u63 63) u120 120) u127 127),Z1919,Z1919⟩,⟨(R (R Z2769 u118 118) u125 125),Z7223,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z481,(R (R Z4707 u63 63) u127 127),Z481,Z481⟩,⟨(R u71 Z1158 71),(R Z5300 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2121 121),Z6752,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 Z3105 124),Z7387,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z594,(R Z4865 u120 120),Z594,Z594⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5477,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2297,Z6867,Z2297,Z2297⟩,⟨Z3525,Z7617,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,Z3829,Z7810,Z141⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z5044 u120 120),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u36 Z1773 36),(R (R (R Z5773 u63 63) u112 112) u127 127),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2632,Z7060,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z338 7),Z4334,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u82 Z1009 82),Z5194,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1963,Z6335,Z1963,Z1963⟩,⟨(R Z2849 u63 63),Z7265,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z503,Z4746,Z503,Z503⟩,⟨(R u32 Z1200 32),Z5368,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6777,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3335,Z7442,Z3335,Z3335⟩⟩,⟨⟨Z641,Z4894,Z641,Z641⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5507 u63 63) u120 120) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 Z2354 62),Z6886,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3613,Z7658,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3670,Z7714,(R u1 Z14 1)⟩,⟨(R (R Z702 u94 94) u110 110),Z4941,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5583 u63 63) u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6924,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4012,Z7832,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u82 Z909 82),Z5074,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u36 Z1828 36),(R Z5808 u120 120),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2662,Z7119,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z392 1),(R Z4564 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1072,Z5259,Z1072,Z1072⟩,⟨(R u71 Z2012 71),Z6639,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2943 57),Z7298,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z546,Z4790,Z546,Z546⟩,⟨(R u121 Z1276 121),(R (R Z5396 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2230,Z6817,Z2230,Z2230⟩,⟨Z3425,Z7480,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,Z7774,(R u65 Z31 65)⟩,⟨(R u71 Z739 71),(R (R Z4978 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),(R Z5732 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6970,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z298,Z4130,Z7852,Z298⟩,⟨Z948,(R Z5145 u120 120),Z948,Z948⟩,⟨Z1893,(R (R (R Z5842 u63 63) u112 112) u127 127),Z1893,Z1893⟩,⟨(R (R Z2715 u100 100) u120 120),Z7185,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨Z459,(R Z4656 u112 112),Z459,Z459⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5282 u120 120),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6727,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3018,Z7366,Z3018,Z3018⟩⟩,⟨⟨(R u28 Z566 28),Z4849,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1378,Z5458,Z1378,Z1378⟩,⟨Z2249,Z6854,Z2249,Z2249⟩,⟨Z3470,Z7601,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,Z7794,(R u65 Z68 65)⟩,⟨Z795,Z5021,Z795,Z795⟩,⟨Z1746,Z5755,Z1746,Z1746⟩,⟨(R Z2584 u18 18),Z7028,(R Z2584 u18 18),(R Z2584 u18 18)⟩⟩,⟨⟨(R u71 Z326 71),Z4276,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z980,(R Z5172 u112 112),Z980,Z980⟩,⟨Z1923,(R (R (R Z5870 u63 63) u120 120) u127 127),Z1923,Z1923⟩,⟨(R u62 Z2777 62),Z7237,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z485,(R (R Z4720 u63 63) u127 127),Z485,Z485⟩,⟨(R u71 Z1167 71),(R (R Z5306 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),Z6758,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7396,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z598 u92 92),(R Z4876 u112 112),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1408 28),(R (R Z5487 u63 63) u127 127),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2316,Z6872,Z2316,Z2316⟩,⟨Z3531,Z7626,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z178,Z3840,Z7814,Z178⟩,⟨(R u65 Z854 65),(R (R Z5050 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,Z5779,Z1805,Z1805⟩,⟨Z2643,Z7064,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4366 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1023,Z5200,Z1023,Z1023⟩,⟨(R (R Z1974 u110 110) u118 118),Z6343,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2864,Z7273,Z2864,Z2864⟩⟩,⟨⟨Z518,Z4758,Z518,Z518⟩,⟨Z1220,Z5373,Z1220,Z1220⟩,⟨Z2189,Z6785,Z2189,Z2189⟩,⟨Z3353,Z7455,Z3353,Z3353⟩⟩,⟨⟨Z649,(R (R Z4900 u63 63) u127 127),Z649,Z649⟩,⟨(R u62 Z1509 62),(R (R Z5541 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2362 62),Z6892,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3618,Z7673,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,Z7723,(R u1 Z18 1)⟩,⟨(R u7 Z707 7),(R Z4945 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5711,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6928,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩⟩,⟨⟨Z267,Z4036,Z7836,Z267⟩,⟨(R u82 Z913 82),Z5083,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u36 Z1832 36),(R Z5817 u112 112),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2666,Z7127,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z421 65),(R Z4595 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1076,Z5263,Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z6683,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),Z7302,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u28 Z552 28),Z4794,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1282,(R (R (R Z5402 u63 63) u112 112) u127 127),Z1282,Z1282⟩,⟨Z2235,Z6826,Z2235,Z2235⟩,⟨Z3441,Z7484,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z35,Z3757,Z7778,Z35⟩,⟨(R u71 Z746 71),Z5006,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R (R (R Z5737 u63 63) u112 112) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),Z6985,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4176,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z961,(R Z5150 u112 112),Z961,Z961⟩,⟨Z1898,(R (R Z5847 u112 112) u120 120),Z1898,Z1898⟩,⟨Z2741,Z7195,Z2741,Z2741⟩⟩,⟨⟨Z470,Z4676,Z470,Z470⟩,⟨(R u7 Z1137 7),Z5288,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,Z6733,Z2083,Z2083⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7372,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨Z577,(R Z4856 u120 120),Z577,Z577⟩,⟨Z1385,(R Z5466 u112 112),Z1385,Z1385⟩,⟨(R u36 Z2257 36),Z6858,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3503,Z7605,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3806,Z7800,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R Z5035 u63 63) u127 127),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1758,Z5762,Z1758,Z1758⟩,⟨(R u82 Z2590 82),Z7038,(R u82 Z2590 82),(R u82 Z2590 82)⟩⟩,⟨⟨(R u71 Z330 71),Z4292,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 Z990 28),Z5178,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1931,Z6083,Z1931,Z1931⟩,⟨(R u62 Z2786 62),Z7243,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z489,Z4734,Z489,Z489⟩,⟨(R u71 Z1174 71),(R Z5320 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2159,Z6762,Z2159,Z2159⟩,⟨(R u62 Z3191 62),Z7423,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z620,(R Z4883 u112 112),Z620,Z620⟩,⟨Z1469,(R (R Z5491 u112 112) u120 120),Z1469,Z1469⟩,⟨Z2336,Z6878,Z2336,Z2336⟩,⟨Z3568,Z7631,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3868,Z7819,(R Z189 u100 100)⟩,⟨(R u82 Z894 82),Z5057,(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R Z1815 u100 100),(R (R (R Z5787 u63 63) u120 120) u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2647,Z7071,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z362 71),Z4392,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1044,(R Z5205 u120 120),Z1044,Z1044⟩,⟨(R u7 Z1981 7),Z6507,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2875 u120 120) u127 127),Z7277,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z523,(R Z4765 u120 120),Z523,Z523⟩,⟨(R (R Z1232 u96 96) u120 120),Z5377,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2207,Z6790,Z2207,Z2207⟩,⟨Z3373,Z7459,Z3373,Z3373⟩⟩,⟨⟨Z653,Z4911,Z653,Z653⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5546,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R u62 Z2368 62),Z6896,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3645,Z7697,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,Z7728,(R u65 Z23 65)⟩,⟨(R u7 Z716 7),Z4952,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 (R u28 Z1618 28) 32),(R (R Z5716 u63 63) u127 127),(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2463,Z6937,Z2463,Z2463⟩⟩,⟨⟨Z287,Z4060,Z7843,Z287⟩,⟨Z917,Z5093,Z917,Z917⟩,⟨(R u36 Z1836 36),(R (R (R Z5822 u63 63) u112 112) u127 127),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u36 Z2678 36),Z7147,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4618 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1098 u18 18),Z5269,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2030,Z6701,Z2030,Z2030⟩,⟨(R u121 Z2957 121),Z7331,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u28 Z556 28),Z4803,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u82 Z1322 82),(R (R Z5407 u63 63) u127 127),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2239,Z6834,Z2239,Z2239⟩,⟨Z3447,Z7571,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,Z7785,(R u1 Z40 1)⟩,⟨Z758,Z5012,Z758,Z758⟩,⟨Z1706,(R (R Z5742 u63 63) u127 127),Z1706,Z1706⟩,⟨(R u121 Z2548 121),Z7004,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4192,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z968,Z5157,Z968,Z968⟩,⟨Z1903,(R Z5854 u120 120),Z1903,Z1903⟩,⟨Z2761,Z7200,Z2761,Z2761⟩⟩,⟨⟨Z477,(R (R Z4692 u63 63) u127 127),Z477,Z477⟩,⟨(R u7 Z1145 7),(R Z5294 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),Z6744,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3059 121),Z7378,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z585,(R Z4861 u112 112),Z585,Z585⟩,⟨(R Z1390 u92 92),(R (R Z5472 u63 63) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u124 Z2278 124),Z6863,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3519,Z7613,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3825,Z7804,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z823 1),(R (R Z5039 u112 112) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1762 u100 100),(R Z5768 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2613,Z7053,Z2613,Z2613⟩⟩,⟨⟨Z334,(R (R Z4311 u63 63) u127 127),Z334,Z334⟩,⟨Z1002,(R (R Z5186 u63 63) u127 127),Z1002,Z1002⟩,⟨Z1950,Z6321,Z1950,Z1950⟩,⟨(R u62 Z2792 62),Z7260,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z493,Z4742,Z493,Z493⟩,⟨Z1194,(R Z5337 u120 120),Z1194,Z1194⟩,⟨Z2166,Z6771,Z2166,Z2166⟩,⟨Z3318,Z7437,Z3318,Z3318⟩⟩,⟨⟨Z629,(R (R (R Z4888 u63 63) u112 112) u127 127),Z629,Z629⟩,⟨Z1490,(R (R Z5498 u63 63) u127 127),Z1490,Z1490⟩,⟨(R (R Z2345 u110 110) u125 125),Z6882,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3596,Z7638,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z194,Z3876,Z7824,Z194⟩,⟨(R u82 Z901 82),Z5064,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R u36 Z1820 36),(R (R Z5795 u63 63) u127 127),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2652,Z7076,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z366 71),Z4524,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1051,(R (R Z5221 u63 63) u127 127),Z1051,Z1051⟩,⟨(R u7 Z1990 7),Z6525,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2885,Z7285,Z2885,Z2885⟩⟩,⟨⟨Z531,Z4773,Z531,Z531⟩,⟨(R u57 Z1239 57),(R Z5383 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,Z6809,Z2217,Z2217⟩,⟨Z3384,Z7464,Z3384,Z3384⟩⟩,⟨⟨Z663,Z4915,Z663,Z663⟩,⟨Z1553,(R (R Z5558 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2408,Z6900,Z2408,Z2408⟩,⟨Z3653,Z7701,Z3653,Z3653⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40385 ok40385)
