import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s31290 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375473) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 9371954888128416448552) (lf 12013887651) (lf 12013887651)) (node (lf 129206375243971) (lf 6051252706886319079432) (lf 129206375243971) (lf 129206375243971)) (lf 7315497005)) (node (node (lf 756683911430455428) (lf 116557561364524) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 32438747504683) (lf 15301640250) (lf 32438747504683) (lf 32438747504683)) (node (lf 132506252353681) (lf 7010483400919983849484) (lf 132506252353681) (lf 132506252353681)) (lf 7986798647)) (node (node (lf 1204243) (lf 92364748423192) (lf 1204243) (lf 1204243)) (node (lf 7986405415) (lf 1035927976699150390) (lf 7986405415) (lf 7986405415)) (node (lf 12765696388194831515674) (lf 693636812966674454) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227927)) (node (node (lf 84628054144109948558278664) (lf 360476) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 14161633475) (lf 9371972930014716657754) (lf 14161633475) (lf 14161633475)) (node (lf 15772442787) (lf 7674593222366639472676) (lf 15772442787) (lf 15772442787)) (lf 3227973))) (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 15704342572) (lf 56628003282983) (lf 56628003282983)) (node (lf 12249124497688531386380) (lf 7453250292487068925960) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 17114652847)) (node (node (lf 79174300680324) (lf 15301640203) (lf 79174300680324) (lf 79174300680324)) (node (lf 26941055082509) (lf 123159530176596) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308436063486623812) (lf 7453367388276404027404) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16712122584)) (node (node (lf 14161240211) (lf 14630469656) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220062870) (lf 1035953265466703930) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 69825364451407) (lf 7969786155846221561878) (lf 69825364451407) (lf 69825364451407)) (lf 3244321)) (node (node (lf 18143888236557) (lf 1117009263874179100) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369609413) (lf 9372063007504822370404) (lf 15369609413) (lf 15369609413)) (node (lf 15369535652) (lf 972867686445547556) (lf 15369535652) (lf 15369535652)) (lf 3260753))) (node (node (node (lf 2483134469) (lf 100064886702087) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707362447494) (lf 1080980466318344236) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 12322848423588720623686) (lf 5682263784414951669772) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 974965)) (node (node (lf 1433745) (lf 1053942377691824182) (lf 1433745) (lf 1433745)) (node (lf 1450159) (lf 125358956118106) (lf 1450159) (lf 1450159)) (node (lf 47834326425623) (lf 6272586620770541846548) (lf 47834326425623) (lf 47834326425623)) (lf 3162371)) (node (node (lf 30238650343447) (lf 1008922871206674456) (lf 30238650343447) (lf 30238650343447)) (node (lf 11585104749883086422042) (lf 1026937269984608340) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843297) (lf 7010483408616565243930) (lf 1843297) (lf 1843297)) (lf 3260715)) (node (node (lf 6375858207) (lf 100066832859176) (lf 6375858207) (lf 6375858207)) (node (lf 12027736550504384708614) (lf 82471627325462) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129454243941) (lf 972868785957175334) (lf 62129454243941) (lf 62129454243941)) (lf 3473755))) (node (node (node (lf 73735) (lf 92361661317127) (lf 73735) (lf 73735)) (node (lf 2751766537) (lf 112162400469046) (lf 2751766537) (lf 2751766537)) (node (lf 12396716465226540220432) (lf 6124994649384040972300) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1859795)) (node (node (lf 3288473609) (lf 1026940571136852058) (lf 3288473609) (lf 3288473609)) (node (lf 16174686377) (lf 128658296356966) (lf 16174686377) (lf 16174686377)) (node (lf 53332287332377) (lf 7453250299084138692628) (lf 53332287332377) (lf 53332287332377)) (lf 3293449)) (node (node (lf 13745439023113) (lf 1144034160575987736) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819243169) (lf 1117015860944044118) (lf 12819243169) (lf 12819243169)) (node (lf 1859683) (lf 909811794104107034) (lf 1859683) (lf 1859683)) (lf 3309881)) (node (node (lf 10625756950164884619280) (lf 1008898681950650408) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14564335753) (lf 5460866824533992112136) (lf 14564335753) (lf 14564335753)) (node (lf 13355992207901063725098) (lf 7453376415266868084784) (lf 13355992207901063725098) (lf 13355992207901063725098)) (lf 3539301)))) (node (node (node (node (lf 286727) (lf 3482023) (lf 286727) (lf 286727)) (node (lf 55528357437477) (lf 9150611973642008690728) (lf 55528357437477) (lf 55528357437477)) (node (lf 8634004080183119200394) (lf 6125057697579801018376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16175161519)) (node (node (lf 352267) (lf 128652189450284) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 16643981370) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 7969732107153134878732) (lf 6107603027) (lf 6107603027)) (lf 16712130743)) (node (node (lf 1812127763) (lf 1080956277062172696) (lf 1812127763) (lf 1812127763)) (node (lf 65425170161703) (lf 8634103147273783115830) (lf 65425170161703) (lf 65425170161703)) (node (lf 122060489244826) (lf 720658410730946582) (lf 122060489244826) (lf 122060489244826)) (lf 3375385)) (node (node (lf 50031738724379) (lf 14227767324) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042021443) (lf 9371972933313251541088) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731139264581) (lf 7969759141945038684196) (lf 57731139264581) (lf 57731139264581)) (lf 3227975))) (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 918834384642424876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114362968260804) (lf 7453340364479616499720) (lf 114362968260804) (lf 114362968260804)) (lf 1144046262452601006)) (node (node (lf 253969) (lf 15704612970) (lf 253969) (lf 253969)) (node (lf 11068532857727317475340) (lf 131955623329876) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311307530437) (lf 8191264172823892541452) (lf 119311307530437) (lf 119311307530437)) (lf 1007723)) (node (node (lf 46731190542357) (lf 15704342552) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120623129) (lf 1117021358502264890) (lf 8120623129) (lf 8120623129)) (node (lf 140202833862875) (lf 882787997316579350) (lf 140202833862875) (lf 140202833862875)) (lf 3195173)) (node (node (lf 1279038238836817932) (lf 1026940568519524380) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15369543813) (lf 9372026982006338224234) (lf 15369543813) (lf 15369543813)) (node (lf 57731273252903) (lf 7453277330577507614758) (lf 57731273252903) (lf 57731273252903)) (lf 3391829))) (node (node (node (lf 4630814725) (lf 196615) (lf 4630814725) (lf 4630814725)) (node (lf 2751782949) (lf 1080987063388209196) (lf 2751782949) (lf 2751782949)) (node (lf 1712335) (lf 6272559594774731063308) (lf 1712335) (lf 1712335)) (lf 974947)) (node (node (lf 1695883) (lf 981896878281670732) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 139652607492186) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151174) (lf 6051252713483388846100) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227907)) (node (node (lf 84022336846697872777953286) (lf 1080980466318344216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11732696719070564040734) (lf 1117009263874195540) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332287299617) (lf 6272640667264605274138) (lf 53332287299617) (lf 53332287299617)) (lf 3457325)) (node (node (lf 14966595743) (lf 11274993704) (lf 14966595743) (lf 14966595743)) (node (lf 15503777987) (lf 999883787524096026) (lf 15503777987) (lf 15503777987)) (node (lf 66527500754985) (lf 792726999885283370) (lf 66527500754985) (lf 66527500754985)) (lf 3318163))) (node (node (node (lf 1122439) (lf 100064886702108) (lf 1122439) (lf 1122439)) (node (lf 7046832169) (lf 123157516910646) (lf 7046832169) (lf 7046832169)) (node (lf 123709085573325) (lf 7969669056758351577100) (lf 123709085573325) (lf 123709085573325)) (lf 991349)) (node (node (lf 5436219409) (lf 1144037459983581280) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 131957099724906) (lf 1466419) (lf 1466419)) (node (lf 12691900407449987498008) (lf 7453340371076686266388) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3244301)) (node (node (lf 48930482233367) (lf 1117018059967332376) (lf 48930482233367) (lf 48930482233367)) (node (lf 4765294659) (lf 1144039658134208598) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 7453232291282698944544) (lf 7181492323) (lf 7181492323)) (lf 3473723)) (node (node (lf 1335331) (lf 8412634124301227360296) (lf 1335331) (lf 1335331)) (node (lf 118761216065672) (lf 5534689829625983565832) (lf 118761216065672) (lf 118761216065672)) (node (lf 15772246187) (lf 909823888732012592) (lf 15772246187) (lf 15772246187)) (lf 3457383)))) (node (node (node (node (lf 286739) (lf 3473779) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 475180) (lf 125905424130211) (lf 125905424130211)) (node (lf 1679437) (lf 7969732104954111623176) (lf 1679437) (lf 1679437)) (lf 17114734799)) (node (node (lf 1400971) (lf 12214951990) (lf 1400971) (lf 1400971)) (node (lf 95668988559498) (lf 123158993305676) (lf 95668988559498) (lf 95668988559498)) (node (lf 14698586323) (lf 7453250294686092181516) (lf 14698586323) (lf 14698586323)) (lf 1144050661371723958)) (node (node (lf 10134659219) (lf 125351036813336) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 116554004594746) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 7453232285785140805654) (lf 1826911) (lf 1826911)) (lf 3244315)) (node (node (lf 85232590831888008332066826) (lf 15301640220) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11953940561512599404548) (lf 9150666047623862812768) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 107598678076773038304280644) (lf 792723701350400036) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195211))) (node (node (node (lf 1597603) (lf 3506557) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 954875276826345516) (lf 100616656707747) (lf 100616656707747)) (node (lf 114362968211596) (lf 7969903241739952013320) (lf 114362968211596) (lf 114362968211596)) (lf 62129722695761)) (node (node (lf 647179) (lf 16644137080) (lf 647179) (lf 647179)) (node (lf 3288719399) (lf 15033172054) (lf 3288719399) (lf 3288719399)) (node (lf 118761551708356) (lf 5682272796012252938260) (lf 118761551708356) (lf 118761551708356)) (lf 2089087)) (node (node (lf 10182981044251920580612) (lf 1116992771199516696) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 171531867439128) (lf 8634103159368411021388) (lf 171531867439128) (lf 171531867439128)) (node (lf 140202699612367) (lf 7969903249436533407766) (lf 140202699612367) (lf 140202699612367)) (lf 3211559)) (node (node (lf 2214846487) (lf 1117018059967332380) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182341) (lf 909801899774525448) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007367) (lf 855775195645329446) (lf 15504007367) (lf 15504007367)) (lf 3359063))) (node (node (node (lf 13221568645) (lf 100064618266648) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663433) (lf 1080989262411497516) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972615) (lf 7305577262904345001996) (lf 14966972615) (lf 14966972615)) (lf 1007699)) (node (node (lf 1695919) (lf 1026937272601968724) (lf 1695919) (lf 1695919)) (node (lf 62125695672361) (lf 131956428636256) (lf 62125695672361) (lf 62125695672361)) (node (lf 1777753) (lf 7969714097152671875092) (lf 1777753) (lf 1777753)) (lf 3318163)) (node (node (lf 84023517546408279781031942) (lf 125351037157400) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 17114325175) (lf 9150621005030519259220) (lf 17114325175) (lf 17114325175)) (node (lf 123710025179345) (lf 7453250302382673575962) (lf 123710025179345) (lf 123710025179345)) (lf 3244337)) (node (node (lf 12819095703) (lf 126455112319016) (lf 12819095703) (lf 12819095703)) (node (lf 14564253893) (lf 765703203970170918) (lf 14564253893) (lf 14564253893)) (node (lf 66528037642281) (lf 7674755355251759988778) (lf 66528037642281) (lf 66528037642281)) (lf 3440993))) (node (node (node (lf 1122313) (lf 92368305225768) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 131953610063926) (lf 92919941079177) (lf 92919941079177)) (node (lf 16174948557) (lf 6272586616372495335436) (lf 16174948557) (lf 16174948557)) (lf 8523817079)) (node (node (lf 14026940557) (lf 92361661317144) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 139654083887216) (lf 12282388643) (lf 12282388643)) (node (lf 16711950553) (lf 8191327227616722354196) (lf 16711950553) (lf 16711950553)) (lf 3211535)) (node (node (lf 18143619751945) (lf 1117024657037197336) (lf 18143619751945) (lf 18143619751945)) (node (lf 97322144410151951708749891) (lf 1080992560946430038) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15504023779) (lf 7453340377673756033056) (lf 15504023779) (lf 15504023779)) (lf 3244351)) (node (node (lf 3422904355) (lf 1008898681950879784) (lf 3422904355) (lf 3422904355)) (node (lf 58829040083011) (lf 7674512142180183867400) (lf 58829040083011) (lf 58829040083011)) (node (lf 7315742821) (lf 7969903271426765963326) (lf 7315742821) (lf 7315742821)) (lf 3309929)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 1026913085091496068) (lf 14630469676) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 42336231399437) (lf 7453232278088559411208) (lf 42336231399437) (lf 42336231399437)) (lf 15772475567)) (node (node (lf 80999653353768227677749252) (lf 1138774) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 136353133035596) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 7453277316283856453644) (lf 14698569875) (lf 14698569875)) (lf 8121032793)) (node (node (lf 10403111059) (lf 475160) (lf 10403111059) (lf 10403111059)) (node (lf 855784546461073558) (lf 131948912230458) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332690001999) (lf 7969759134248457289750) (lf 53332690001999) (lf 53332690001999)) (lf 3490077)) (node (node (lf 86871821664394) (lf 16643981340) (lf 86871821664394) (lf 86871821664394)) (node (lf 15369543875) (lf 9371981942711529554020) (lf 15369543875) (lf 15369543875)) (node (lf 15369781444) (lf 8191264186018032074788) (lf 15369781444) (lf 15369781444)) (lf 3408207))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298467) (lf 1117004865827602476) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 8191327221019652587528) (lf 6376005711) (lf 6376005711)) (lf 1657386792527724592)) (node (node (lf 81605370723245044590002182) (lf 100064886964278) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 16107044950) (lf 4228243495) (lf 4228243495)) (node (lf 52232775721031) (lf 7969669061156398088212) (lf 52232775721031) (lf 52232775721031)) (lf 17114783967)) (node (node (lf 116558232961156) (lf 125351036928024) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576050203) (lf 8855491109851092566092) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144037465621479582) (lf 972859989864153110) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3326247)) (node (node (lf 4228112411) (lf 1144050653250650140) (lf 4228112411) (lf 4228112411)) (node (lf 56630687883331) (lf 972854493581082636) (lf 56630687883331) (lf 56630687883331)) (node (lf 16577781927) (lf 7969903258232626429990) (lf 16577781927) (lf 16577781927)) (lf 3342681))) (node (node (node (lf 11074183301) (lf 126453166161944) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241161) (lf 1117021358502264876) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434573) (lf 8191020978444014092300) (lf 62127843434573) (lf 62127843434573)) (lf 111830139851395718072385586)) (node (node (lf 2214731789) (lf 123154631229526) (lf 2214731789) (lf 2214731789)) (node (lf 11879702697) (lf 128658162139236) (lf 11879702697) (lf 11879702697)) (node (lf 66526963769431) (lf 7453223277486374420500) (lf 66526963769431) (lf 66526963769431)) (lf 3178761)) (node (node (lf 100065692762246) (lf 136347495612440) (lf 100065692762246) (lf 100065692762246)) (node (lf 140200551833759) (lf 1026940568519524438) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709958062240) (lf 7453376403172240179226) (lf 123709958062240) (lf 123709958062240)) (lf 3277107)) (node (node (lf 53328528793629) (lf 139649252048936) (lf 53328528793629) (lf 53328528793629)) (node (lf 14564253833) (lf 909823890007081008) (lf 14564253833) (lf 14564253833)) (node (lf 59930564976683) (lf 8191327239711350259754) (lf 59930564976683) (lf 59930564976683)) (lf 3391845))) (node (node (node (lf 9740061028098481635332) (lf 360455) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 92919873962120) (lf 14227767354) (lf 92919873962120) (lf 92919873962120)) (node (lf 132505178579089) (lf 8191048000041778364428) (lf 132505178579089) (lf 132505178579089)) (lf 8523800679)) (node (node (lf 11879587985) (lf 125351036682264) (lf 11879587985) (lf 11879587985)) (node (lf 3691405351) (lf 918834385313693750) (lf 3691405351) (lf 3691405351)) (node (lf 50033349713947) (lf 6125012669280108625942) (lf 50033349713947) (lf 50033349713947)) (lf 3326223)) (node (node (lf 2214797321) (lf 92362869375004) (lf 2214797321) (lf 2214797321)) (node (lf 15235326147) (lf 1144050653250650198) (lf 15235326147) (lf 15235326147)) (node (lf 15772475619) (lf 8191264183819008819232) (lf 15772475619) (lf 15772475619)) (lf 3547567)) (node (node (lf 15235063971) (lf 8412697174696010661928) (lf 15235063971) (lf 15235063971)) (node (lf 113813212455107) (lf 7674521149379438624776) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584194637) (lf 8191327255104513048646) (lf 7584194637) (lf 7584194637)) (lf 3441003))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 8486529186987256873000) (lf 15235113123) (lf 15235113123)) (node (lf 129207314784459) (lf 6125039683181291503624) (lf 129207314784459) (lf 129207314784459)) (lf 16175161575)) (node (node (lf 1138699) (lf 9328836652) (lf 1138699) (lf 1138699)) (node (lf 32438613270563) (lf 15435874362) (lf 32438613270563) (lf 32438613270563)) (node (lf 8855446076609906966672) (lf 7453205258689818394636) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 7986667575)) (node (node (lf 1543675923) (lf 981877083783626776) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680295) (lf 1080963973643943990) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610245066955) (lf 6272613643467817746454) (lf 122610245066955) (lf 122610245066955)) (lf 3277079)) (node (node (lf 1269787) (lf 12214255644) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 9371999951612480929882) (lf 15235375299) (lf 15235375299)) (node (lf 8634112179769926238370) (lf 8191102056431446442020) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3342661))) (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 16107044908) (lf 56628540153895) (lf 56628540153895)) (node (lf 12249124496039062568972) (lf 8191120055436793167880) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1144046262452797646)) (node (node (lf 918813498284261508) (lf 15301959780) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 59926672416781) (lf 125358553464916) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544308436063486623764) (lf 7453376395475658784780) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16712122584)) (node (node (lf 7748434236364146507923) (lf 15033171992) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 1053967664244621370) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105784551419033653416149022) (lf 7453340372176197894166) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277089)) (node (node (lf 15944730714125) (lf 125351037157404) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758931077) (lf 9372026979807314968678) (lf 13758931077) (lf 13758931077)) (node (lf 1892455) (lf 999889284209819684) (lf 1892455) (lf 1892455)) (lf 3293521))) (node (node (node (lf 4630618117) (lf 9328361496) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 1117009263874179116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027448523) (lf 5903624713299868942348) (lf 14027448523) (lf 14027448523)) (lf 958563)) (node (node (lf 1695889) (lf 1116992772475125814) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 128657491050586) (lf 11745452199) (lf 11745452199)) (node (lf 65427317907527) (lf 7010456383720266088468) (lf 65427317907527) (lf 65427317907527)) (lf 3187075)) (node (node (lf 47830836387863) (lf 1026937269984591896) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564735) (lf 1035944469373567060) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 7453205266386399789082) (lf 53332690018385) (lf 53332690018385)) (lf 3309867)) (node (node (lf 10805829787) (lf 11274764328) (lf 10805829787) (lf 10805829787)) (node (lf 12027736550504854511622) (lf 765696606900404250) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 66527500755045) (lf 999890383721447462) (lf 66527500755045) (lf 66527500755045)) (lf 3490139))) (node (node (node (lf 188423) (lf 92368305192988) (lf 188423) (lf 188423)) (node (lf 7046766629) (lf 116560447045686) (lf 7046766629) (lf 7046766629)) (node (lf 12396716473473078771728) (lf 6272568601973985820684) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1859763)) (node (node (lf 5435957257) (lf 1053962168901124186) (lf 5435957257) (lf 5435957257)) (node (lf 132503030800529) (lf 131956831289446) (lf 132503030800529) (lf 132503030800529)) (node (lf 66526426865689) (lf 7969759133148945661972) (lf 66526426865689) (lf 66526426865689)) (lf 3326217)) (node (node (lf 1677910037) (lf 1117015860944044056) (lf 1677910037) (lf 1677910037)) (node (lf 1450145) (lf 1035953265466703958) (lf 1450145) (lf 1450145)) (node (lf 6913040483) (lf 6125057710773940551712) (lf 6913040483) (lf 6913040483)) (lf 3359035)) (node (node (lf 15100813471) (lf 1026913080728567848) (lf 15100813471) (lf 15100813471)) (node (lf 118761216065732) (lf 5534653800828964536328) (lf 118761216065732) (lf 118761216065732)) (node (lf 109412288167125515646877738) (lf 7674755358550294872112) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3359079)))) (node (node (node (node (lf 155659) (lf 3359091) (lf 155659) (lf 155659)) (node (lf 10773096719422698307588) (lf 9371972902526925963304) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8634058124478226456714) (lf 6493992579054663139336) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 17114734823)) (node (node (lf 614411) (lf 131950724382764) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 17046683706) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704933443) (lf 738667311682322444) (lf 5704933443) (lf 5704933443)) (lf 17114783975)) (node (node (lf 3422740499) (lf 360472) (lf 3422740499) (lf 3422740499)) (node (lf 105015642841255) (lf 9150620988537844842550) (lf 105015642841255) (lf 105015642841255)) (node (lf 122060489179290) (lf 6493992586751244533782) (lf 122060489179290) (lf 122060489179290)) (lf 3522841)) (node (node (lf 32437673615379) (lf 704540) (lf 32437673615379) (lf 32437673615379)) (node (lf 55531042086981) (lf 9150621011627589025888) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139264549) (lf 765702103586127908) (lf 57731139264549) (lf 57731139264549)) (lf 3260743))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 1026920777309929516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 936861435992506508) (lf 7453367386077380771848) (lf 936861435992506508) (lf 936861435992506508)) (lf 1144046262184165550)) (node (node (lf 385041) (lf 16107044871) (lf 385041) (lf 385041)) (node (lf 11068532859376786243596) (lf 136353669906516) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 119311307530389) (lf 909804097522712588) (lf 119311307530389) (lf 119311307530389)) (lf 1007707)) (node (node (lf 46731190509573) (lf 16107044888) (lf 46731190509573) (lf 46731190509573)) (node (lf 8120508441) (lf 1144050653250650170) (lf 8120508441) (lf 8120508441)) (node (lf 123710025195679) (lf 7453376400973216923670) (lf 123710025195679) (lf 123710025195679)) (lf 3227941)) (node (node (lf 1279039888305586188) (lf 1026943867054456860) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125908377247941) (lf 9372063010803357253738) (lf 125908377247941) (lf 125908377247941)) (node (lf 56631493189671) (lf 792724800862027814) (lf 56631493189671) (lf 56631493189671)) (lf 3424597))) (node (node (node (lf 9463472261) (lf 1105944) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 1117015860944044076) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893198023) (lf 6493920523659648335884) (lf 13893198023) (lf 13893198023)) (lf 974931)) (node (node (lf 1302663) (lf 1026932874555457612) (lf 1302663) (lf 1302663)) (node (lf 1433767) (lf 125359358771296) (lf 1433767) (lf 1433767)) (node (lf 103367511432038939215151126) (lf 6272613642368306118676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3252619)) (node (node (lf 84023517438318590189256710) (lf 1117009263874179096) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 96114251522628260181950494) (lf 8486511196778003169364) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1585320401457315920) (lf 7453232287984164061210) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522861)) (node (node (lf 10671579287) (lf 119858042454056) (lf 10671579287) (lf 10671579287)) (node (lf 15503843527) (lf 765699905435287584) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642341) (lf 7453340383171314171946) (lf 66528037642341) (lf 66528037642341)) (lf 3342687))) (node (node (node (lf 1237127) (lf 9328836636) (lf 1237127) (lf 1237127)) (node (lf 57727649128457) (lf 125356540198966) (lf 57727649128457) (lf 57727649128457)) (node (lf 15101206735) (lf 675616916899020812) (lf 15101206735) (lf 15101206735)) (lf 958565)) (node (node (lf 9731940489) (lf 1053967666459263076) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 136355146301546) (lf 3959873587) (lf 3959873587)) (node (lf 15101272277) (lf 7969849205141493235732) (lf 15101272277) (lf 15101272277)) (lf 3260685)) (node (node (lf 1677910025) (lf 1117019159478976536) (lf 1677910025) (lf 1677910025)) (node (lf 5033730115) (lf 1080990361923141718) (lf 5033730115) (lf 5033730115)) (node (lf 6913024067) (lf 747685506053357600) (lf 6913024067) (lf 6913024067)) (lf 3522875)) (node (node (lf 2617548835) (lf 8633995053186144632872) (lf 2617548835) (lf 2617548835)) (node (lf 118761216049288) (lf 5903624711100845686792) (lf 118761216049288) (lf 118761216049288)) (node (lf 129207851638955) (lf 7453367415764194721854) (lf 129207851638955) (lf 129207851638955)) (lf 3178857)))) (node (node (node (node (lf 548883) (lf 3506547) (lf 548883) (lf 548883)) (node (lf 125905424130181) (lf 13690830892) (lf 125905424130181) (lf 125905424130181)) (node (lf 44535388921925) (lf 8191093033839028895752) (lf 44535388921925) (lf 44535388921925)) (lf 17114734767)) (node (node (lf 1663115) (lf 1138746) (lf 1663115) (lf 1663115)) (node (lf 1053937981793255562) (lf 125358016593996) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14295916739) (lf 7674611223571009454092) (lf 14295916739) (lf 14295916739)) (lf 2039929)) (node (node (lf 10403094675) (lf 131948911886360) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322663) (lf 1117009263874179130) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690034775) (lf 747680008495218710) (lf 53332690034775) (lf 53332690034775)) (lf 3277083)) (node (node (lf 85232590957989897477251082) (lf 15435874332) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11953940565910645915652) (lf 9372063005305799114848) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 107598678076773038304280612) (lf 7453340379872779288612) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342667))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127004935774371) (lf 1026932871938015276) (lf 127004935774371) (lf 127004935774371)) (node (lf 1695823) (lf 8191264170624869285896) (lf 1695823) (lf 1695823)) (lf 62129454063665)) (node (node (lf 385055) (lf 17046790270) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 15301640278) (lf 4228259887) (lf 4228259887)) (node (lf 118761551708308) (lf 5903633724897170210836) (lf 118761551708308) (lf 118761551708308)) (lf 1720444884832141406)) (node (node (lf 10000416900) (lf 116553870163992) (lf 10000416900) (lf 10000416900)) (node (lf 1405189058061467672) (lf 8855464088253328293964) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 140202699612319) (lf 8191264178321450680342) (lf 140202699612319) (lf 140202699612319)) (lf 3227943)) (node (node (lf 4228128799) (lf 1144039658134208540) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172895966150788) (lf 666609718516678668) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007335) (lf 7453367402570055188518) (lf 15504007335) (lf 15504007335)) (lf 3408215))) (node (node (node (lf 10000375941) (lf 116557561364504) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128487) (lf 1117018059967332396) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695943) (lf 7453151215494289850380) (lf 1695943) (lf 1695943)) (lf 811091)) (node (node (lf 7600842271574581133446) (lf 1053958870366240852) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11215841098488869093392) (lf 136354475212896) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287348821) (lf 720657311219318804) (lf 53332287348821) (lf 53332287348821)) (lf 3350935)) (node (node (lf 100615985488019) (lf 126450683002904) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325167) (lf 9150639019429028773972) (lf 17114325167) (lf 17114325167)) (node (lf 123710025179297) (lf 7453277323980437848090) (lf 123710025179297) (lf 123710025179297)) (lf 3260721)) (node (node (lf 14966579351) (lf 128654135607336) (lf 14966579351) (lf 14966579351)) (node (lf 13356277897) (lf 909820591069544490) (lf 13356277897) (lf 13356277897)) (node (lf 13282160193960349040680) (lf 7969903260431649685546) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3490145))) (node (node (node (lf 79790579942186610048679940) (lf 11274616839) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121824393) (lf 136351656640566) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027432081) (lf 7010456379322219577356) (lf 14027432081) (lf 14027432081)) (lf 8121147495)) (node (node (lf 10805715081) (lf 229400) (lf 10805715081) (lf 10805715081)) (node (lf 12282388627) (lf 139654620758136) (lf 12282388627) (lf 12282388627)) (node (lf 136354476007636) (lf 972858890352525332) (lf 136354476007636) (lf 136354476007636)) (lf 3244303)) (node (node (lf 2214797333) (lf 1144050653250650136) (lf 2214797333) (lf 2214797333)) (node (lf 13356277955) (lf 1117021358502264918) (lf 13356277955) (lf 13356277955)) (node (lf 15772459235) (lf 7453376406470775062560) (lf 15772459235) (lf 15772459235)) (lf 3277119)) (node (node (lf 11208532131) (lf 1026913080728797224) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 7969660047360073564168) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742797) (lf 8191264200311683235902) (lf 7315742797) (lf 7315742797)) (lf 3342697)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 125355399856260) (lf 15033172012) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928820162629) (lf 7674593206973476683784) (lf 59928820162629) (lf 59928820162629)) (lf 17114685647)) (node (node (lf 81000833945388945089052676) (lf 14630871130) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 139651667968076) (lf 26941055131661) (lf 26941055131661)) (node (lf 981901281160872082) (lf 7969786150348663422988) (lf 981901281160872082) (lf 981901281160872082)) (lf 13872496543863466164312)) (node (node (lf 12013723795) (lf 13690830872) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161190) (lf 136347495612474) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 69825498701911) (lf 765694407004733462) (lf 69825498701911) (lf 69825498701911)) (lf 3522845)) (node (node (lf 119857371897994) (lf 17046683676) (lf 119857371897994) (lf 119857371897994)) (node (lf 117111747289283) (lf 9150639028225121796196) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369781412) (lf 909817291662245924) (lf 15369781412) (lf 15369781412)) (lf 3178833))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 1144026463994478636) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214727) (lf 972852293282758664) (lf 5302214727) (lf 5302214727)) (lf 13577312604388730732592)) (node (node (lf 1187979) (lf 981884783653765174) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 16643981398) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 675621314945531924) (lf 52232775720983) (lf 52232775720983)) (lf 17114783935)) (node (node (lf 116558232961156) (lf 1026932871938015256) (lf 116558232961156) (lf 116558232961156)) (node (lf 32439015923739) (lf 9150666036628746534988) (lf 32439015923739) (lf 32439015923739)) (node (lf 9371954918371161129118) (lf 6051252716781923729434) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162411)) (node (node (lf 6375596059) (lf 11274649640) (lf 6375596059) (lf 6375596059)) (node (lf 56630687948871) (lf 76974069186572) (lf 56630687948871) (lf 56630687948871)) (node (lf 15503777959) (lf 8191264187117543702566) (lf 15503777959) (lf 15503777959)) (lf 3359067))) (node (node (node (lf 13221666949) (lf 128652189450264) (lf 13221666949) (lf 13221666949)) (node (lf 3288670245) (lf 1117024657037197356) (lf 3288670245) (lf 3288670245)) (node (lf 62128917192783) (lf 666609717644263436) (lf 62128917192783) (lf 62128917192783)) (lf 2023651)) (node (node (lf 3288473613) (lf 128652189450326) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849705) (lf 131956697071716) (lf 132503030849705) (lf 132503030849705)) (node (lf 53332287348761) (lf 7969732111551181389844) (lf 53332287348761) (lf 53332287348761)) (lf 3211529)) (node (node (lf 100066162565254) (lf 139646433148952) (lf 100066162565254) (lf 100066162565254)) (node (lf 1144019320927797406) (lf 1080983764853276758) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123709957996704) (lf 7674755346455666966554) (lf 123709957996704) (lf 123709957996704)) (lf 3178809)) (node (node (lf 53328528777241) (lf 819747496929968168) (lf 53328528777241) (lf 53328528777241)) (node (lf 14564335813) (lf 909831586185822270) (lf 14564335813) (lf 14564335813)) (node (lf 58830516477995) (lf 972870984980430890) (lf 58830516477995) (lf 58830516477995)) (lf 3424613))) (node (node (node (lf 9740061028098951421958) (lf 360459) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 96768366002312) (lf 704570) (lf 96768366002312) (lf 96768366002312)) (node (lf 16175079633) (lf 693631315408535564) (lf 16175079633) (lf 16175079633)) (lf 8523800663)) (node (node (lf 14027071633) (lf 11274616856) (lf 14027071633) (lf 14027071633)) (node (lf 4228309031) (lf 8633995060882726027318) (lf 4228309031) (lf 4228309031)) (node (lf 12765696389844703002698) (lf 6493947550754970746902) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3195157)) (node (node (lf 48930482233353) (lf 1008898681950502940) (lf 48930482233353) (lf 48930482233353)) (node (lf 13624729795) (lf 9150593986731289870426) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 909815092638990368) (lf 15504007363) (lf 15504007363)) (lf 3457347)) (node (node (lf 11476983971) (lf 8412724196293774934056) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 7969669054559328321544) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584194605) (lf 972886378143219782) (lf 7584194605) (lf 7584194605)) (lf 3457387))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 8634103139577201721384) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314768067) (lf 7453205256490795139080) (lf 129207314768067) (lf 129207314768067)) (lf 17114734827)) (node (node (lf 106507) (lf 119856096297004) (lf 106507) (lf 106507)) (node (lf 58827831877675) (lf 15704342586) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 7969714092754625363980) (lf 1728595) (lf 1728595)) (lf 17114800375)) (node (node (lf 1812111379) (lf 1008898681950502936) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 1116992771199778870) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245001371) (lf 6493974572352735019030) (lf 122610245001371) (lf 122610245001371)) (lf 3293463)) (node (node (lf 32437673631771) (lf 475164) (lf 32437673631771) (lf 32437673631771)) (node (lf 1613893) (lf 9372063002007264231514) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 747687705076613156) (lf 1876069) (lf 1876069)) (lf 3162439))) (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 16643981356) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124497688531337228) (lf 7453277314084833198088) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1144046262452797614)) (node (node (lf 112159850864778) (lf 15436177510) (lf 112159850864778) (lf 112159850864778)) (node (lf 11068532859376786292772) (lf 126458065109076) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974708232082422267924) (lf 7674755338759085572108) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2040024)) (node (node (lf 1220629) (lf 15301640216) (lf 1220629) (lf 1220629)) (node (lf 3691323417) (lf 1117018059967332410) (lf 3691323417) (lf 3691323417)) (node (lf 105785658228184424395685918) (lf 8191210135125922136086) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3293473)) (node (node (lf 18143888187405) (lf 131948912230428) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369674949) (lf 9372063008604333998182) (lf 15369674949) (lf 15369674949)) (node (lf 57731273482311) (lf 7010528451209908797478) (lf 57731273482311) (lf 57731273482311)) (lf 3342673))) (node (node (node (lf 2483200005) (lf 92368305192984) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 131948912230444) (lf 1384489) (lf 1384489)) (node (lf 14027448519) (lf 6051198665889813790732) (lf 14027448519) (lf 14027448519)) (lf 958547)) (node (node (lf 1302667) (lf 1144014370239397942) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 131956025983066) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 7453178241490100633620) (lf 52232641372183) (lf 52232641372183)) (lf 3195139)) (node (node (lf 47832447000599) (lf 1035944469373550616) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823216705591) (lf 1053958868151484500) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018337) (lf 7969714100451206758426) (lf 53332690018337) (lf 53332690018337)) (lf 3375405)) (node (node (lf 10805829783) (lf 112161460944936) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768159698950) (lf 909811794976522266) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273498665) (lf 7453277332776530870314) (lf 57731273498665) (lf 57731273498665)) (lf 3539291))) (node (node (node (lf 319495) (lf 9328492572) (lf 319495) (lf 319495)) (node (lf 57727112224777) (lf 12214517814) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396716473473078755344) (lf 7010438364923710062604) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 1728691)) (node (node (lf 3288604689) (lf 1080983766665396314) (lf 3288604689) (lf 3288604689)) (node (lf 16174686353) (lf 136354877866086) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769369) (lf 7453277320681902964756) (lf 66526963769369) (lf 66526963769369)) (lf 3178765)) (node (node (lf 18143619768329) (lf 1144037459110920216) (lf 18143619768329) (lf 18143619768329)) (node (lf 12752126112) (lf 1080989262411497558) (lf 12752126112) (lf 12752126112)) (node (lf 7181475939) (lf 7453223284083444187168) (lf 7181475939) (lf 7181475939)) (lf 3391803)) (node (node (lf 15100813457) (lf 1053934678895444008) (lf 15100813457) (lf 15100813457)) (node (lf 972891882010476680) (lf 7453115184498247565320) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15772442827) (lf 7969903263730184568880) (lf 15772442827) (lf 15772442827)) (lf 3408231)))) (node (node (node (node (lf 286731) (lf 3391859) (lf 286731) (lf 286731)) (node (lf 88255274378863047984037892) (lf 8855473075661373751336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8634058123378647646346) (lf 7453223270889304653832) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16175128783)) (node (node (lf 1155211) (lf 12214255623) (lf 1155211) (lf 1155211)) (node (lf 90068884532267570048622602) (lf 116561923440716) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107619411) (lf 7453232280287582666764) (lf 6107619411) (lf 6107619411)) (lf 17114783927)) (node (node (lf 5570224147) (lf 116553870049304) (lf 5570224147) (lf 5570224147)) (node (lf 105015642841239) (lf 9371981917422762115126) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410617757850) (lf 7453223278585886048278) (lf 120410617757850) (lf 120410617757850)) (lf 3162395)) (node (node (lf 50031738740763) (lf 14630469660) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042021381) (lf 9371981940512506298464) (lf 55531042021381) (lf 55531042021381)) (node (lf 59930430971973) (lf 7453277329477995986980) (lf 59930430971973) (lf 59930430971973)) (lf 3293511))) (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952419553286) (lf 1053942375476805676) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114362968260748) (lf 7453376393276635529224) (lf 114362968260748) (lf 114362968260748)) (lf 1144042963649282222)) (node (node (lf 647185) (lf 16107044875) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 139652204838996) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 8191327223218675843084) (lf 117112149942421) (lf 117112149942421)) (lf 1007675)) (node (node (lf 10182728842672787832836) (lf 16643981336) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 171527438139416) (lf 8634031101774372962380) (lf 171527438139416) (lf 171527438139416)) (node (lf 140202833862863) (lf 891795196571336726) (lf 140202833862863) (lf 140202833862863)) (lf 3309861)) (node (node (lf 1302559) (lf 1035953265466703900) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 9372063014101892137072) (lf 117111747289221) (lf 117111747289221)) (node (lf 65427854647335) (lf 7453340380972290916390) (lf 65427854647335) (lf 65427854647335)) (lf 3490133))) (node (node (node (lf 10000343173) (lf 196619) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 1035953265466703916) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966972619) (lf 7010429357724455305228) (lf 14966972619) (lf 14966972619)) (lf 974899)) (node (node (lf 1433759) (lf 1053954472319729740) (lf 1433759) (lf 1433759)) (node (lf 1564847) (lf 126458870415456) (lf 1564847) (lf 1564847)) (node (lf 103367511405016791359471638) (lf 7010483405318030360596) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3260675)) (node (node (lf 84023517546404981246148614) (lf 119852807929880) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819292335) (lf 9150593983432754987092) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457315872) (lf 8191102050933888303130) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178801)) (node (node (lf 12819095707) (lf 123156577386536) (lf 12819095707) (lf 12819095707)) (node (lf 1035941177349128326) (lf 87968782811168) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454227497) (lf 7453367404769078444074) (lf 62129454227497) (lf 62129454227497)) (lf 3375457))) (node (node (node (lf 1368199) (lf 128652189450268) (lf 1368199) (lf 1368199)) (node (lf 7046766601) (lf 126456051843126) (lf 7046766601) (lf 7046766601)) (node (lf 16174948559) (lf 6051225687487578062860) (lf 16174948559) (lf 16174948559)) (lf 958549)) (node (node (lf 10805715085) (lf 1080992562758418538) (lf 10805715085) (lf 10805715085)) (node (lf 3691405347) (lf 139653681234026) (lf 3691405347) (lf 3691405347)) (node (lf 136904298930389) (lf 7674755343157132083220) (lf 136904298930389) (lf 136904298930389)) (lf 3293453)) (node (node (lf 48929945346057) (lf 1080992560946429976) (lf 48929945346057) (lf 48929945346057)) (node (lf 6644342851) (lf 1117019159478976598) (lf 6644342851) (lf 6644342851)) (node (lf 7181459523) (lf 7453250305681208459296) (lf 7181459523) (lf 7181459523)) (lf 3162431)) (node (node (lf 2885984291) (lf 8265096200508301541416) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 6272559592575707807752) (lf 1663051) (lf 1663051)) (node (lf 129207784521898) (lf 7453376422963449479230) (lf 129207784521898) (lf 129207784521898)) (lf 3211625)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 92370051022980) (lf 14227767340) (lf 92370051022980) (lf 92370051022980)) (node (lf 59928820162635) (lf 738665112659066888) (lf 59928820162635) (lf 59928820162635)) (lf 17114685671)) (node (node (lf 1155085) (lf 13691347020) (lf 1155085) (lf 1155085)) (node (lf 128654538793098) (lf 128656551526476) (lf 128654538793098) (lf 128654538793098)) (node (lf 14295916691) (lf 7969759128750899150860) (lf 14295916691) (lf 14295916691)) (lf 8121147497)) (node (node (lf 12013707411) (lf 136347495268376) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 119852807929914) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034767) (lf 7010528442413815775254) (lf 53332690034767) (lf 53332690034767)) (lf 3293467)) (node (node (lf 85232590957989897410068490) (lf 15704342556) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11953940565911115702276) (lf 8634112179761805312100) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 107598678076771388835266596) (lf 7674755351953225105444) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457357))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 1053954470104891436) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436465227) (lf 909801898499457032) (lf 5436465227) (lf 5436465227)) (lf 1657386792527921232)) (node (node (lf 647199) (lf 918834388870463542) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 15435874390) (lf 3154468903) (lf 3154468903)) (node (lf 117112082825364) (lf 6272568606372032331796) (lf 117112082825364) (lf 117112082825364)) (lf 1720444884832141374)) (node (node (lf 116558232961156) (lf 5771837464) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576115755) (lf 9371972922318135263308) (lf 34638576115755) (lf 34638576115755)) (node (lf 1144037465621479630) (lf 909809595080851478) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3260711)) (node (node (lf 6375612447) (lf 1117021358502264860) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 666609718919331852) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 7453376409769309945894) (lf 127008828350631) (lf 127008828350631)) (lf 3424599))) (node (node (node (lf 11074117765) (lf 119856096296984) (lf 11074117765) (lf 11074117765)) (node (lf 2751782921) (lf 1144039658134208556) (lf 2751782921) (lf 2751782921)) (node (lf 1827023) (lf 7674512144379207122956) (lf 1827023) (lf 1827023)) (lf 811059)) (node (node (lf 1187857) (lf 1144030862913814612) (lf 1187857) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 139653010145376) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426882133) (lf 6125057704176870785044) (lf 66526426882133) (lf 66526426882133)) (lf 3482023)) (node (node (lf 819742003734659206) (lf 128649974693912) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114325151) (lf 9371999948313946046548) (lf 17114325151) (lf 17114325151)) (node (lf 123710025113761) (lf 7453340374375221149722) (lf 123710025113761) (lf 123710025113761)) (lf 3309873)) (node (node (lf 14966841503) (lf 131952670539816) (lf 14966841503) (lf 14966841503)) (node (lf 14564335815) (lf 909820591472197674) (lf 14564335815) (lf 14564335815)) (node (lf 13282196222757368004648) (lf 8191264189316566958122) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3514795))) (node (node (node (lf 9739988966106397196292) (lf 11275395112) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318121808009) (lf 139650191573046) (lf 97318121808009) (lf 97318121808009)) (node (lf 132506252353741) (lf 7453178237092054122508) (lf 132506252353741) (lf 132506252353741)) (lf 8121147479)) (node (node (lf 11879456905) (lf 116553869918232) (lf 11879456905) (lf 11879456905)) (node (lf 100067571941522) (lf 981884780365168694) (lf 100067571941522) (lf 100067571941522)) (node (lf 1794139) (lf 5903651740395191353366) (lf 1794139) (lf 1794139)) (lf 3260687)) (node (node (lf 1677893641) (lf 92361929850908) (lf 1677893641) (lf 1677893641)) (node (lf 13624713411) (lf 1117024657037197398) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 7674755349754201849888) (lf 15369789635) (lf 15369789635)) (lf 3309887)) (node (node (lf 11476967587) (lf 1144006672785260584) (lf 11476967587) (lf 11476967587)) (node (lf 99740291179273090748661770) (lf 5903633718300100444168) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742765) (lf 909831585313407038) (lf 7315742765) (lf 7315742765)) (lf 3359083)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 125355601207428) (lf 15301640236) (lf 125355601207428) (lf 125355601207428)) (node (lf 44535388872717) (lf 8191102041038283653128) (lf 44535388872717) (lf 44535388872717)) (lf 17114685615)) (node (node (lf 81000834017446539126980612) (lf 15033524320) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 14227783764) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 792710507210866700) (lf 1744981) (lf 1744981)) (lf 16712122584)) (node (node (lf 14161207443) (lf 14227767320) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220161174) (lf 1117012562409111610) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 52232909938767) (lf 7231916392896497319958) (lf 52232909938767) (lf 52232909938767)) (lf 3178785)) (node (node (lf 981871590588432522) (lf 954863182198259740) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907840311491) (lf 9150666049822886068324) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909249589412) (lf 936838889426518052) (lf 125909249589412) (lf 125909249589412)) (lf 3211601))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 116554004594732) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6375989323) (lf 999873891047030792) (lf 6375989323) (lf 6375989323)) (lf 16174948529)) (node (node (lf 1187975) (lf 1008906381418037302) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 17046683734) (lf 11879702695) (lf 11879702695)) (node (lf 48934106488855) (lf 6051225691885624573972) (lf 48934106488855) (lf 48934106488855)) (lf 17114587327)) (node (node (lf 14228299908) (lf 116554004594712) (lf 14228299908) (lf 14228299908)) (node (lf 11585104751532957909034) (lf 9372062994310682837068) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1144037465621381278) (lf 6125039693076896153626) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3195179)) (node (node (lf 4228112407) (lf 1026913080728453160) (lf 4228112407) (lf 4228112407)) (node (lf 12027664488512300269574) (lf 972858891627593748) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 135805189808295) (lf 909818391173873702) (lf 135805189808295) (lf 135805189808295)) (lf 3391835))) (node (node (node (lf 13221798021) (lf 136348770959384) (lf 13221798021) (lf 13221798021)) (node (lf 26940786647049) (lf 1144050653250650156) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192781) (lf 5682272791614206427148) (lf 62128917192781) (lf 62128917192781)) (lf 2023635)) (node (node (lf 5435957261) (lf 139647305891926) (lf 5435957261) (lf 5435957261)) (node (lf 16174686383) (lf 136354743648356) (lf 16174686383) (lf 16174686383)) (node (lf 66526426882073) (lf 7453232284685629177876) (lf 66526426882073) (lf 66526426882073)) (lf 3227913)) (node (node (lf 819742003734659206) (lf 1008926169741606936) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564849) (lf 1117012562409111638) (lf 1564849) (lf 1564849)) (node (lf 1013431976446263456) (lf 7969903251635556663322) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3227961)) (node (node (lf 10625473221738958618640) (lf 8486322021404397453352) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14027366537) (lf 909831586588475454) (lf 14027366537) (lf 14027366537)) (node (lf 13355992207901063921738) (lf 7453340386469849055280) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 3457381))) (node (node (node (lf 11342520453) (lf 1138732) (lf 11342520453) (lf 11342520453)) (node (lf 96768365985928) (lf 14630469690) (lf 96768365985928) (lf 96768365985928)) (node (lf 15101206673) (lf 6051252709085342334988) (lf 15101206673) (lf 15101206673)) (lf 8523800631)) (node (node (lf 14027202705) (lf 92362869375000) (lf 14027202705) (lf 14027202705)) (node (lf 4228309015) (lf 8855355989767643299894) (lf 4228309015) (lf 4228309015)) (node (lf 12765696389844703002650) (lf 7453178242589612261398) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3162391)) (node (node (lf 5972959257) (lf 1026913080728420380) (lf 5972959257) (lf 5972959257)) (node (lf 14161600707) (lf 8486529214475047567450) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 6494001601647080685604) (lf 15504007331) (lf 15504007331)) (lf 3178821)) (node (node (lf 12013854883) (lf 8634085125178692206632) (lf 12013854883) (lf 12013854883)) (node (lf 129206509478091) (lf 675614717875765256) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315693645) (lf 8191327257303536304202) (lf 7315693645) (lf 7315693645)) (lf 3506539))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 8855464068462118993960) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 720650714149552136) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16175161551)) (node (node (lf 221195) (lf 125353654517804) (lf 221195) (lf 221195)) (node (lf 58827831894059) (lf 16107044922) (lf 58827831894059) (lf 58827831894059)) (node (lf 5839167571) (lf 7453223273088327909388) (lf 5839167571) (lf 5839167571)) (lf 16712130791)) (node (node (lf 3422724115) (lf 1026913080728420376) (lf 3422724115) (lf 3422724115)) (node (lf 34638307581975) (lf 9150593966940080570422) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489244874) (lf 7453205264187376533526) (lf 122060489244874) (lf 122060489244874)) (lf 3326231)) (node (node (lf 32437539397651) (lf 13690830876) (lf 32437539397651) (lf 32437539397651)) (node (lf 46734412128323) (lf 8486529217773582450784) (lf 46734412128323) (lf 46734412128323)) (node (lf 59930430972003) (lf 7453250307880231714852) (lf 59930430972003) (lf 59930430972003)) (lf 3211591))) (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 17046683692) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724082885) (lf 792708308187611144) (lf 114912724082885) (lf 114912724082885)) (lf 1080992568866095278)) (node (node (lf 112159649513604) (lf 15704580202) (lf 112159649513604) (lf 112159649513604)) (node (lf 11068532859376786292748) (lf 128657088397396) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12544308436063486509076) (lf 7969903243938975268876) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 1040507)) (node (node (lf 46731190509587) (lf 15435874328) (lf 46731190509587) (lf 46731190509587)) (node (lf 8120623145) (lf 1144039658134208570) (lf 8120623145) (lf 8120623145)) (node (lf 123710025195727) (lf 855766399552307222) (lf 123710025195727) (lf 123710025195727)) (lf 3326241)) (node (node (lf 1279039888305635348) (lf 136347495612444) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14295801989) (lf 9150666053121420951658) (lf 14295801989) (lf 14295801989)) (node (lf 65427989127239) (lf 7453250308979743342630) (lf 65427989127239) (lf 65427989127239)) (lf 3375445))) (node (node (node (lf 4630683653) (lf 9328492568) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 136347495612460) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966989007) (lf 6124985642184786214924) (lf 14966989007) (lf 14966989007)) (lf 1007735)) (node (node (lf 1433739) (lf 954875280517398604) (lf 1433739) (lf 1433739)) (node (lf 1433771) (lf 136354072559706) (lf 1433771) (lf 1433771)) (node (lf 65426780905495) (lf 7969687075554907602964) (lf 65426780905495) (lf 65426780905495)) (lf 3219847)) (node (node (lf 47832446984211) (lf 1053958868151468056) (lf 47832446984211) (lf 47832446984211)) (node (lf 11732412989545260630046) (lf 1080980466318360660) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332689952801) (lf 7453223280784909303834) (lf 53332689952801) (lf 53332689952801)) (lf 3440941)) (node (node (lf 12819112095) (lf 116559507521576) (lf 12819112095) (lf 12819112095)) (node (lf 13893165251) (lf 909811795379175450) (lf 13893165251) (lf 13893165251)) (node (lf 66528037642343) (lf 7969786166841337839658) (lf 66528037642343) (lf 66528037642343)) (lf 3277151))) (node (node (node (lf 581639) (lf 1138716) (lf 581639) (lf 581639)) (node (lf 3288670217) (lf 119858981978166) (lf 3288670217) (lf 3288670217)) (node (lf 14027448525) (lf 7453160222693544607756) (lf 14027448525) (lf 14027448525)) (lf 135255098540210)) (node (node (lf 5436088337) (lf 1144034161448697946) (lf 5436088337) (lf 5436088337)) (node (lf 1080961229026295952) (lf 139653412798566) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12691792317210438565912) (lf 7969786154746709934100) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3195149)) (node (node (lf 2214797335) (lf 1080989262411497496) (lf 2214797335) (lf 2214797335)) (node (lf 1597507) (lf 1117018059967332438) (lf 1597507) (lf 1597507)) (node (lf 6778806307) (lf 738678306798600224) (lf 6778806307) (lf 6778806307)) (lf 3440955)) (node (node (lf 123156108132496) (lf 8265060171711282511912) (lf 123156108132496) (lf 123156108132496)) (node (lf 114362498449544) (lf 8190984947447971807240) (lf 114362498449544) (lf 114362498449544)) (node (lf 15772442795) (lf 8191264192615101841456) (lf 15772442795) (lf 15772442795)) (lf 3424615)))) (node (node (node (node (lf 548875) (lf 3424627) (lf 548875) (lf 548875)) (node (lf 10773348921001831055364) (lf 12214255660) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634058124478159274122) (lf 7674584199774221926408) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175128751)) (node (node (lf 1269899) (lf 12214255627) (lf 1269899) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 13690912844) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839151171) (lf 747674510937079820) (lf 5839151171) (lf 5839151171)) (lf 16577781943)) (node (node (lf 5570256915) (lf 5771722776) (lf 5570256915) (lf 5570256915)) (node (lf 100617327796375) (lf 1080976068271767610) (lf 100617327796375) (lf 100617327796375)) (node (lf 999919527894007962) (lf 7969732112650693017622) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195163)) (node (node (lf 85231410240267290920763402) (lf 15033171996) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11953868503918561476612) (lf 9150639026026098540640) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 57731139018789) (lf 7969786163542802956324) (lf 57731139018789) (lf 57731139018789)) (lf 3342663))) (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 1080963973643681836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713499443340) (lf 7674755336560062316552) (lf 112713499443340) (lf 112713499443340)) (lf 1974385)) (node (node (lf 385035) (lf 16107266160) (lf 385035) (lf 385035)) (node (lf 3288719403) (lf 14630469718) (lf 3288719403) (lf 3288719403)) (node (lf 119311307415701) (lf 972854492306014220) (lf 119311307415701) (lf 119311307415701)) (lf 208915397509228)) (node (node (lf 83418980732527781374738436) (lf 17046683672) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 171531867439144) (lf 9371900864724097204300) (lf 171531867439144) (lf 171531867439144)) (node (lf 140202833862815) (lf 7674755344256643710998) (lf 140202833862815) (lf 140202833862815)) (lf 3162407)) (node (node (lf 2214846491) (lf 1080989262411497500) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311429) (lf 909801899371872264) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400238713586335782) (lf 8191210143922015158310) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3539285))) (node (node (node (lf 11074084997) (lf 1138712) (lf 11074084997) (lf 11074084997)) (node (lf 3288670247) (lf 1053967664244621356) (lf 3288670247) (lf 3288670247)) (node (lf 1695947) (lf 7231790286609372577804) (lf 1695947) (lf 1695947)) (lf 1007715)) (node (node (lf 1695903) (lf 981901276328181844) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 128657893703776) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215052822) (lf 7453205263087864905748) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3293443)) (node (node (lf 84023517546408279848181766) (lf 123151745466392) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819292319) (lf 9371972926716181774420) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401054597152) (lf 7010528444612839030810) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3211569)) (node (node (lf 14966579355) (lf 125355600674856) (lf 14966579355) (lf 14966579355)) (node (lf 14027382981) (lf 87969185464352) (lf 14027382981) (lf 14027382981)) (node (lf 66527500738601) (lf 7453376411968333201450) (lf 66527500738601) (lf 66527500738601)) (lf 3408225))) (node (node (node (lf 1630343) (lf 139647305891868) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 128655075131446) (lf 97318121824421) (lf 97318121824421)) (node (lf 15101206733) (lf 6125012663782550487052) (lf 15101206733) (lf 15101206733)) (lf 2023543)) (node (node (lf 11879456909) (lf 1144042957541720170) (lf 11879456909) (lf 11879456909)) (node (lf 11289668611578869858322) (lf 136355548954736) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16711885013) (lf 7969930269934786052116) (lf 16711885013) (lf 16711885013)) (lf 3162383)) (node (node (lf 5972893719) (lf 1117021358502264856) (lf 5972893719) (lf 5972893719)) (node (lf 5033746499) (lf 1144040757645852758) (lf 5033746499) (lf 5033746499)) (node (lf 7181459491) (lf 7453277327278972731424) (lf 7181459491) (lf 7181459491)) (lf 3211583)) (node (node (lf 2886000675) (lf 981877083784003624) (lf 2886000675) (lf 2886000675)) (node (lf 58829174317131) (lf 7453151213295266594824) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584194667) (lf 7674755366246876266558) (lf 7584194667) (lf 7584194667)) (lf 3228009)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355601207458) (lf 704556) (lf 125355601207458) (lf 125355601207458)) (node (lf 44535388921869) (lf 6494001586253917896712) (lf 44535388921869) (lf 44535388921869)) (lf 15772475599)) (node (node (lf 42334217805837) (lf 14228217940) (lf 42334217805837) (lf 42334217805837)) (node (lf 128654337392778) (lf 131955086458956) (lf 128654337392778) (lf 128654337392778)) (node (lf 14698569923) (lf 765688909446594572) (lf 14698569923) (lf 14698569923)) (lf 8121147481)) (node (node (lf 14161191059) (lf 12214255640) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 125351037157434) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701915) (lf 7453250300183650320406) (lf 69825498701915) (lf 69825498701915)) (lf 3440925)) (node (node (lf 120407194820755) (lf 16107044892) (lf 120407194820755) (lf 120407194820755)) (node (lf 14295802051) (lf 8855473108646722584676) (lf 14295802051) (lf 14295802051)) (node (lf 107598678076773038304034852) (lf 7969903257133114802212) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3490125))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 127005875314855) (lf 1080976068271767596) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436465223) (lf 936823496263729160) (lf 5436465223) (lf 5436465223)) (lf 1657386792527921200)) (node (node (lf 647215) (lf 954863185889493046) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 15704342614) (lf 4228243499) (lf 4228243499)) (node (lf 118761551593620) (lf 7453160227091591118868) (lf 118761551593620) (lf 118761551593620)) (lf 14093884496544902398014)) (node (node (lf 14228299922) (lf 119852807700504) (lf 14228299922) (lf 14228299922)) (node (lf 34638576115739) (lf 9371981929517390020684) (lf 34638576115739) (lf 34638576115739)) (node (lf 1008928926708908190) (lf 936831192845123606) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3309863)) (node (node (lf 2080595991) (lf 1117024657037197340) (lf 2080595991) (lf 2080595991)) (node (lf 56630151012419) (lf 675616917771436044) (lf 56630151012419) (lf 56630151012419)) (node (lf 16577781959) (lf 7674755353052736733222) (lf 16577781959) (lf 16577781959)) (lf 3490135))) (node (node (node (lf 13221601413) (lf 126452897726488) (lf 13221601413) (lf 13221601413)) (node (lf 7046766631) (lf 1080992560946429996) (lf 7046766631) (lf 7046766631)) (node (lf 1712209) (lf 7969660049559096819724) (lf 1712209) (lf 1712209)) (lf 679987)) (node (node (lf 1140957193) (lf 119856096297046) (lf 1140957193) (lf 1140957193)) (node (lf 11216124826914795094032) (lf 126459138850916) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48934106603545) (lf 6272631656766815633428) (lf 48934106603545) (lf 48934106603545)) (lf 3514795)) (node (node (lf 86871553228934) (lf 131948912230424) (lf 86871553228934) (lf 86871553228934)) (node (lf 140200551833775) (lf 9150666041026793046100) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709958062288) (lf 7453367395972985421850) (lf 123709958062288) (lf 123709958062288)) (lf 3326257)) (node (node (lf 1318945) (lf 136350717116456) (lf 1318945) (lf 1318945)) (node (lf 14027382921) (lf 909823889604427824) (lf 14027382921) (lf 14027382921)) (node (lf 1925227) (lf 909820590197129258) (lf 1925227) (lf 1925227)) (lf 3375461))) (node (node (node (lf 9740061023700435124228) (lf 11275427880) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96768366002340) (lf 13690830906) (lf 96768366002340) (lf 96768366002340)) (node (lf 123709085556881) (lf 7969687071156861091852) (lf 123709085556881) (lf 123709085556881)) (lf 8121147447)) (node (node (lf 14026940553) (lf 5771591704) (lf 14026940553) (lf 14026940553)) (node (lf 1499191) (lf 1053942375476838454) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 6051225692985136201750) (lf 52232909840411) (lf 52232909840411)) (lf 3293455)) (node (node (lf 5972893717) (lf 11274616860) (lf 5972893717) (lf 5972893717)) (node (lf 14161584323) (lf 1144046255204073558) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 7969903254934091546656) (lf 15369789603) (lf 15369789603)) (lf 3350935)) (node (node (lf 12013838499) (lf 8265123222106065813544) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 7453160220494521352200) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584194661) (lf 8191327254005001420868) (lf 7584194661) (lf 7584194661)) (lf 3391851)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 15435874348) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386436) (lf 747672311913824264) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 17114652879)) (node (node (lf 112709673787525) (lf 15301640199) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926403964941) (lf 119860995244116) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933972254741) (lf 7453340366678639755276) (lf 48933972254741) (lf 48933972254741)) (lf 2040054)) (node (node (lf 12013756563) (lf 704536) (lf 12013756563) (lf 12013756563)) (node (lf 1107986125593821334) (lf 1144034160575987770) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825364451415) (lf 7453277321781414592534) (lf 69825364451415) (lf 69825364451415)) (lf 3211553)) (node (node (lf 18143888236565) (lf 1026932871938015260) (lf 18143888236565) (lf 18143888236565)) (node (lf 14295867589) (lf 9372026978707803340900) (lf 14295867589) (lf 14295867589)) (node (lf 125909249589412) (lf 8191327236412815376420) (lf 125909249589412) (lf 125909249589412)) (lf 3244369))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 1053958868151468076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6375989319) (lf 5534689831825006821388) (lf 6375989319) (lf 6375989319)) (lf 16174940336)) (node (node (lf 1302673) (lf 1026920779927552054) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 123159932829786) (lf 12819243183) (lf 12819243183)) (node (lf 52232641470535) (lf 6125012668180596998164) (lf 52232641470535) (lf 52232641470535)) (lf 140204243140798)) (node (node (lf 1237015) (lf 981901273039798296) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909018) (lf 1008922871206690900) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1144036915530023070) (lf 6272613645666841002010) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3244331)) (node (node (lf 6375596055) (lf 1144006672784916520) (lf 6375596055) (lf 6375596055)) (node (lf 12027736546106338197510) (lf 81372115697684) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1108012517094375590) (lf 936839988938145830) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3440987))) (node (node (node (lf 7231862348606289805445) (lf 139647305891864) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128485) (lf 12214288438) (lf 57727649128485) (lf 57727649128485)) (node (lf 12396644407632502292496) (lf 5903633720499123699724) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2023603)) (node (node (lf 2214731785) (lf 1008926172627337306) (lf 2214731785) (lf 2214731785)) (node (lf 11879653521) (lf 139653278580836) (lf 11879653521) (lf 11879653521)) (node (lf 66526963769429) (lf 7969741118750436147220) (lf 66526963769429) (lf 66526963769429)) (lf 3260681)) (node (node (lf 18143619768341) (lf 1026940568519524376) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564833) (lf 1026943867054456918) (lf 1564833) (lf 1564833)) (node (lf 123709555343520) (lf 8191264180520473935898) (lf 123709555343520) (lf 123709555343520)) (lf 3277113)) (node (node (lf 87046200935750735069642768) (lf 9150404808059149271080) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14564237449) (lf 104461457227838) (lf 14564237449) (lf 14564237449)) (node (lf 13355992207901063921706) (lf 7453367408067613327408) (lf 13355992207901063921706) (lf 13355992207901063921706)) (lf 3506533))) (node (node (node (lf 11342585993) (lf 100064886702124) (lf 11342585993) (lf 11342585993)) (node (lf 1400875) (lf 15033172026) (lf 1400875) (lf 1400875)) (node (lf 16174948497) (lf 6272613637970259607564) (lf 16174948497) (lf 16174948497)) (lf 7986798679)) (node (node (lf 7674638256168252833928) (lf 954855485616750616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3691307031) (lf 9150539923744552026166) (lf 3691307031) (lf 3691307031)) (node (lf 12765696389844702937114) (lf 8191048005539336503318) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3211543)) (node (node (lf 5972893705) (lf 1053934678895296540) (lf 5972893705) (lf 5972893705)) (node (lf 15235342531) (lf 9150612001129799385178) (lf 15235342531) (lf 15235342531)) (node (lf 15772442819) (lf 7453232293481722200100) (lf 15772442819) (lf 15772442819)) (lf 3195205)) (node (node (lf 15235080355) (lf 8855446054063609479208) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 7453178234893030866952) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315693613) (lf 8191327260602071187536) (lf 7315693613) (lf 7315693613)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p31290 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e1c3c8c8250f213dde04882bb01a5102e049840a9d97018405c86ef10461b6403b80051d151e2605c8ecb029501d605c86ef0de6208c40a86d90f1201d400383bc9eeb0c441ad440f8126103a7b9c06d057a034a77bc07b1dee07827b5c1b9010e3daa7b8c54108bd3dbe2a084629edb0c1c74d4f6b82120c1c75b4f69851e00440c7409d806e02727b3cef50e7d1b2e070843b0d953b7e21a80611dbd3d9603083be9ec702e437788230f361182748ce9101713d86030800700e91be637c80b89ebf15040f04f5d80c205940a54f5b8a8e388a365c26b00c21b2a369c4c5087e1b4c1e14f598dde02e27abc06100f53a0e05c8e8305ad3d5605c86ef10461b6403b4e8b9d1608a27a9c7711e953d460b58e9a9e7b3cf405c4f4f9c860b5a406c82b101a19627a6c061049600ec0394f4b86720d1a7a4cef50ea13d1e740807a9e8b059406f825105623a6a7a1c06100e93d06030803d00e93cfe2a384629d37018476b87c90e6e089c00880051d353b5e03086e10e0a3b5a764cec904593cf637a87738ffe1dca751c54701723a8c0f04f3b821206dc0448339060e063c7938f399d9a1c4279bc7c90e853cd6160862c9e6701ac0e981568f0320543c0478f8eee1e3a798c7c90e293cbe21b86f69e5b07d410a46f18de202e2711c0b908c6388c3774f2b9dee0772794c1f304291ba677a86e89e4f04240a4428986720a22792c48d0a2613f273dc06d1cf53c8e04482888ecb20ac3b24f219d9a1c8278fc7ff0e813c763a187c90dd93c6e04680ef1dd53c663e486ce9e2f0af411e4f158d5e206441588289e2702fc0658ed28daf1b5c3d64e7b857a39ea788ce4b0a993c3e41c87bd90561ef240dc81d10351bde37b80b89e1b1edc3ea883e8f5320ac3d44f0b846a0c6a784c1cd06b53c1e1758345067d3c160768ec29e0703cc0404f018892034a77fc0eb0e5d39fe05f80c51cfd3abe05c8eaf0e793bf6411873a9df702e47648e889df320543994ef78e423bd640a86dc9de701941288ef29d6f018c05c8ecb02a11d8e41b87628d870a2c39d86c31d6d3bce01c80728dcf20943734e859d0a0b52778c74d05ad387632c86af1c3a202a35bc8350d6d39a63348e69106b1abc70e88349ddf38243eb4eed81e23bae02a80a09dc3022403281ef1dc20a2c3988ee9904a1cf2764cec90e653b160328ee08e5f023402580a08da71e3c05c86d30df11b4639787370d861b4436c878d1d893b9e37980b88d9702e437786f30d861b2c36c87891d8b3b1403b4ee5902a1e22771c7370f921e32770c1ef04513b7e1b783be9dbb0dbc26283c49db705ac75e4ed980c60384133816b01721bbc37986c30d961b643808ed780e6000c0a44ed581320b4c37388250e9d3b4e02680809da3024c22180d29d9f3b2c05c4ec79d8e02e2766c8150e013b2e3808ec9902a1bca763c6f51c7605223aac6d10ea93b1600383be9d87023473f4ec190461bf2363c0630d8d3afe031803b01be059475ec0731d0302e474086d89d771ffc3894e979d2e1cba75cc1b702913ade3a682d29d6b208c3974eb380d20202758c8250e1d1e1641187849d5f20943784ead81120abc0728ea49d233a4437b4eab80ca093c1138ea983ba1cbc411871c9d4f034c2198ea583ba02e4751ce810e39066e047819a8d8f042405c86ef0de21bcc36186c70d961c74387870103be0644289814a9d4304440aa4e9f8d961b7403d4e9d8e061ffc39a4e9b829201cc74cc6fd1d2f208c36c46fb904a1bea74ac0e51d0d0876048821c9d2716a44004e33812638ca748c2271d1f1b4439b4e8d90721fde41587f69d171cdc05c86d10ded08761628294842f085c00f821c9d1307bc1134e8785a63a1605c8e838e9a3a0641186ee9cff014c0504e7d80da0b2473dc1f3047939e603682c903e608fa403c6370dab1b544034e778ce21ad4705ce0b0d3539d60108031042939ce12785ae9ce3115c214419d811e0672737c4510a7d39b61cf84b083fb07f40ff86668d3b13bc34e46d78dae2082735c1db0a99069e0c481a69cd319c47304e678d121a82732c1f90065398e33e86b69cc31a9c35b480f901e19623d5c81d0f55397e343869e8f7720dc3dd4e5d8992396e3d387b1906e1ec22c1c5830ccd0b7617282dd01a5160e016802f0b05396634184db028a132a72bc2c50521395616182929ca70eac2144e51880610a2400c6a70d6618d441a88371001393e34d8e4d8a96392e40d881d0fa139260fa82909c8f01a407a8275010138861bd8e209c8b04440994e438e5e208c3a64e4188a2074c29b476d90461db271fc0c3019e079a71ec78b1c771ffc3814e398bee38de33585971c6b1abc3ed881d105907e60fb81f90ccd38ce226840e9c6318fc1608e2f88aa034a716c1c90a6d38ae07981c503cd38a627886a49c4f1a143504e258f0a388e411879a9c43024c22584068a73024c1ba8e208a6b14e406785349c43109c22184069c3f13ec35787bb1c3b20dc4134e1b858e0a5270cc1fb0521178635585f307e6178270bc8190fb320ac3ec4e158d56180415287498d5e1d24404882e9c27199432e81cb039a0c72708c6ab07e61402707c5bb1c053836235847d01a5382e40b8e09906e20d2703c493092a00ca702ca230bea2ba2701c1fb0586090a700c6ab0a26123427d441f8bf2107a34dc6690d35) (ReplayFast.packedGroup 6 0x1fee0358ed28feb207440747e7903a1f9a3dac81d0f691f6e40e87da8fdf20ac40846c9902a1b223eac8150fdd1d7640a875c8e572054395477990463d62360c8230d811dae3bc876a8e971de43a5471b8ef21c6a385c7790e151f4e3ea87d28f871f543e147b78faa1eda3d6c7d50f591e5e3ea87968e331f5438c437190120dc23f9c8090ff51fa640487e88f2b20243ca47dd90121f72367c8370d9d1fc641b87f48fc720dc3f147778eee1fca3e5c7770f951ee63bb87b88f4b1ddc3d247838eee1e0a3e4c7c90fe11d863e487608e5b1f2439642ef8ffe0bba3e3c7ff0f8d1d7e3ff875e8e471ffc39146c5904a1b123bfc8250efd1ca641287288d5f20cc357481390621aba408c8290d5d202e41386ae8f3320bc357477b905a1aba32cc8130cb11d6640886588d9f202c32c44418f3211021b8c77b06e10bbe3ac82ee802f1b3c00b46cd8d9a005a364c6c9002d1b1636280168d831b0400b4ef781be018477b4fb5867206e415b83469ef701947bd4eb98212018c75c4fb381d6012c7594f1780da3c5a792c6ab1e493c0e0348f029f631a1c34e4e558122395272bc0911cad39260488e48880f024c20340a7811a029a707c06d1c1d08f6036823c8813024c204440d81261032121c06d048508fe036823e848301b4120429181220a42149c09105250a5604882949c33024470c429781220a5a0aec06b02b9028e04680a2814b0234052415980d605620abc06b02ad066604781989c0701b47014faf859a3c027d6c0691f5710cc7d3c2cd01a53cae15780890d8505c60d781709def3cac039415b80d6056a779c1eb1b0e3bb613d82149d432fbc0d18be49d3f071439dc06b1d411bbe6e2808706720ae40f786ee8e67152477b417181c205c40cf8f2b1de51bbe147873f102a1cca36ec0611d3e1cfa05cc1b304a203840f7806501120acc04681711de61b6436e8823102a1bbc39d87210ea202e414581e105ae0a6422d8d471dda356a7c4c171033e3a2638081dc8e671ccc03282fb1f3e3a227b4c0e11de50556035815501da3da27c3c0ed01413da600e80a1811a02827a9c06b038a055239ec2b9010e07bc19c828f0e7a20943b781b91f1102060408f2706c93cc621c843f1e613c9e03581c502b53bae08081110e063aae75581a1033e314a755cc830346333a3a1c08906720a3c3a187c90dda1c0c00180988e5f0acc389c0e505a51c3e17d87708e0702240dc83390e26063a380c0890e461c7c3ff88250e821c3c7b446fd81e61cba040c701010236b46ee8d551b96348c15881b703de1bf46b880e51dfe327c0d082ff02ce3aaa37ec1ef021206dc04382b100ca1bf464f829b05161cfc40a873305fe3baa37ec2b100ca0bfc1278e890e6a1ffc381814902c63c1467440818102354c6d48dc51a3e021c0dc8339057207bc1838f8681033bfc0408f271aa2345c64880db060e06e404380650566093c37e816f1ba60f841ec8dd71ba2373c21b85a91d911bf618386fc9e63373c1eb8dd09e4f0acc04481ef1e623c9c67e4f3183de022403282b3060e3d4c18381ef0112019415983391e620a3a7a9cc7505360a2c798cf310e7d020615980691b4e352c6888c8d011206e419c810901b60a6c146873d0e8620943e4874f0e2a063c0d081a31ad23374079804d010209141694f4b887e36dc1eb8db48dfb1c4437e870310461ffc3a6875b0e6a0194159824f066608b479e80e91ba20f846e986991bad3cf616b85c71bad3cc640a87331dd53c9e19c828f0e7e2054399806505663e74775c24f1d111c460dc8065060e3c9a380c7011f4e355203dc0e100f504ee018802f0436394c09d47019e963cc46d48da71832352c6888f9d02c11476044808d051e07b47758d7e82c304240dc80e100c20ce404482b302c2065428e8dbb0e0205946b480ed0e211c060dc806105663c9c7a987008e2305b47cd8db88a3b147475b81510a421c143ba834a8a3b147c28e8f3d069505860308711102a1c04793816502c235a47d4cf0519b93cc67a58f9d05723cc45ff8d5319fa038412881bd1e8a3a6c6a181611e0a3312798c2b9010e06e4798833903de3e1e147873d104a3e1a798cf311b893e6e0e4855303cd0f3603783cc9ea3072429f4f31857206e468b8c211e3f09447984713851e3c7c3894f4b9f363e9c0dc8f9d1ea236a46d38c191a220acc13380e102d63d2c76b87758f921dd27a8c1b905723e7c7a88c251a3e32640b580d71d353d4615c81b90ee2345c6108f3181c23d423b8c2b900ca06e47a587711d111cde79887369f3f093c7cf4fa79b5a37746148d2305620384128816b1f4b06dc7d1c2ff1d353e8615c81b906723a241a587718e6620543b84f9f84aa30927cec2fb05fa34427cdcd4b1aaa2ffc6a98cfd0572094418380e102d606f474d47938eee1e4a723c04f1c8d3e6623884288e1b208c3864f19802e3c6439b4f978206057c0a44f95805e0eca7c9c08f039e3e127c8c1c501a53e3e22a8f729d5f3abc1474e1b8122386a7c6c17d03c13e2e27c8e1c8deb1bd405c4f8985f63d2a7c3c76f1e953cee0328f3a9ea720547a94f8581fa3e0e22380d29f0311ec2af46f380c202e403086ef0de6208c40a86d90e0201cc0a4824505ee08f27bfc0891d6d3df63c286d89e433c840f04ec99d9202e27bdc2b51d113dde07e8f769ef3)) (q (ReplayFast.packedGroup 6 0x3cfc66743bb83de0194157808908d62f9414d88110516168c39f8f371d9a3be4376822705ee3ea474f8bf7036e04240a586f7077610cc61683cd06ce0dcc00b804318553ea65f28ea11e7e2fba235c46b009a07bc04486c3053639147c44fa18e6a1d7c1964f9788f618fa7b5c0f300d2071c0f78f6a9f133c1c633446b81e601a40e381ef055e02240f386c3053632ac7838c6708d60b5c3a88ef91ed7089c76282f70b523d4c651802710a70b3424fc45301a511ae62980f300d2071c3198ca507c20f7423582cd194e12dc65080d3093e214a7b3c089051a1b0c14d8c869e7f00fc04c446780120abc03d808d1e7e014c7828c0500d203ac0518d7b1e0e341c0e8811102ba0bdc7bd8eb50e9a119c16b4f659e0e2fda79fcf3f1ebb3bfc6024f5988e218fa7a5c1d11e8b3c1c68344678c66119c6ba4f3f81da3bfc5f7820b181a3cae02a80a09e3b3be43cf4f0785fe3dec74e8eb888cf119c7d34e6983de3caa004c00904d236f2375c6eb0e4607726ddc7bb0a2a13ea004c0091ad203947348c191b76018407281af055e02240bc828d1afe015405080f11b6e3d5c776c6d90dbe1b843bc87230eaa078422d82d69dab06bc0cf80391ded3a4e0f6803b05163d9c0394e69801235a40728eff1b7732340d0829b055e022473480050d8520de21b87788e9f01040f680991e3a0a2a372cfad03aa36ec21c8f4a851b022414c8ed480130abc03d8837191a0a6c06d80091d26091407986ef19ba068c01f80990dca3bf414581ed1afe013c7594009991a036c14d82af001233740d1803f1cd100266468009183200dc06d829b055e0b4c745875080133bb46bf80f300b2036c14d81c7055e022416986c30e9e00240028ee91cd20a340c28e871f5a009c0994eed81b60a6c0448ed583da1b0a749c26718310de61bc83770ccd3a060398e991d7120de77f8c1904ce20dc76e8d7e906f3ea4105c2af0532011409dc1ed0516082c040c72b0e7d01ee04082f7027601ec76a46ef81e60134759444183460c8203dc07b06c902e640987d30a9501ee09d824f010204ec3778d5100f6324418c80db05ee20dc61080370172372c648831918420ac417b8227045a07a400881eb1b0e14842208ce100b23bb2220c0db0372021c158806502ea11047408f688a4307140d18f0688b31e5c4094441806e036c1588e69054606e45e98bd500ee1b6436d86e10e1a1db4373875503220d2404d82d70cf2148422084591d2520de0e280db1aa2372c0dc8087056201946eb8f3f1b9e16a411688370e6a10cc79884370ee637546e883490aaa1ac429e4f3f87ae374473b8f0799c23b86088815688830b5c1a484590a421fbc22046ef82760ac403d808105ee07bc3778c7505363b8414546ef83de0ac43778ee18e7e3be412782269bbb3be47bd46ef851e0a2c19c829b193d01ee09d8eff00f637743778d528edf059475c407b9dfe04ec040807b1aa230843b78d6d02e23b846704ee381e20282770c2f7103a3b8468b476f85ee1dbc0f58d871dbb01547c3476f9e0a338401c80e104a20ac411380b99d1e1b8403b407b82763bfc04082f71dba02e46148d7104a23dec74786e102f201ea05cc1ef05620bdc05c825117fe0ce47da828f1dd21dba05cc1ef05620bdc7bd87311dd20a3c19c8bff1a8602e440e8cc519fa3b860888e7f02ad3b7617b8ee1185209447bd8e8f0dc23c1476e8ce89dc30bdc7cf81ef05623dec3988e8f1dd21b84147833917fe3c146628edd82ea3da276acddd1aa6371415b8339037207bc75fcebf051d0c86082870286330c6432f83209da708b4764cee3077d39de31982d70ea21d343ae8779068e10dc6e983d91b9d0d1e0bb81618d320cca09dc08105ee352c6d68da71b520ce415b813b191a0a6c14687410ee63ed209dcd4b1b5a06e46d382b7067236a404082f7011a3bfc60c80e102c234440358ec91ad20d1c73b876f19ba3ba40298111051e07a40f680331afe147405380f102753b266a581b9067203b415b851d1d7f1d043b983469d173bd403b407b80c201ea379c06d0de539de0d78f888d8f06ec363473380c21cca361c2af0d851d0e15b87428277008409d4e69810a3b52731c0651d1520de0328ec88d6f1a9c35b46cb81161b2a368c0670da120ce0d88ebe8e070adc381483180ca3e82144c089051120be21c8f3e905b0acc16b482b85723daa414c43d1db9209e3538e68904b06c47cb482383623d7240ec1b11e89205621b8f64813b021404e4811856a3b82407c6ad1e0d20263538e768fff1a9c731407780c201da039c06100e501e603080788bc71aa42f145df8d52177a2eec6a90bb913fe35584fe89f71aac27d45958cd616520c7c087031d089e0328226851702241454191810e06420cac08703290f0603383c0877f019c1df4099810a02621fac08b07e90ef603383bc878b019c1e243c380ce0f0a0c9c087032508ae032822a845f0194117422980ca08a2116c0650459054603181508297018c0a5414d80c605320a7c063029d052603181488137021404d441f88ba107a252c66d0949129e33684a6894719b4251428f81120a3a1fbc08b07ed1ace35386b2867b1ab419e45018d56140227ec6ab09f90d063568340867f1ab419f44a18cda128235ac6a70d690a36044828c8b2f19ac2cb45918cd616422c9c66b0b25) (ReplayFast.packedGroup 6 0x338442e8dd102623b8a42ec1111e66375421c8ea2854735b46a881af01ca093c158834310ba3efc68b81d108b606840ee87210e4a3be43ae8755054608b479e8332854735446b680e50562093c42e8fbf1a2e06bc0d081dd0e3e3ac4392875505a60a8c17b82f91aa235b40d081af17a62f540ae8101031e3a4e7de833c90bb06bc0728ec10e3a07740d0845b9dfe3242015c1550056036c0708c910dfa3082015c07b038e00240aa8d510056116c42e8c909d0708a473bc015077d38be22a8fc290bb093c61082b11f4a345c651824f184200dc03986d91d6a0ac47d28d1710ba089c0f48ef2994700740ab485d984200dc03986db0df60bdc0ae8e9f020233840d1812c88b705540048d510056116a361c315061a199a22dc24f184204c47c34347859a38ba146c5730bd904c60438065006a014c02a805700e633846c38dcd0db604140f586fb0e521b140988389041d00ae03d81c7001205546a8802b036e345c77080f3038e093c1588ce11bae082c17b8315051a08b439a8eb50ebe1d3416b8633068e37441ddc3e11ba5082e0e3815a8057055403d81c70012093c6a882b100560f841eb8dd31b9e375c34c85a90416345c0ad83150d4625bc4b585790b7d082e17f8eb91d3a08b2015c0f302aa1bf403d81c7001235446e8820b1dc200aa146cdd700d216a46e782cd08a60f640698dd30d461a6442e402b849e021c15880651a2e0bfc75c87051c763a3c37a822d08663a4c21b85a300560f346e7420b9ba232441278d51010e0ac40328ce10416345c6eb86331cee03cc17b8f53004e3a4c741420b807e068c08282ff1d721bfc37d812c82ab00240f781550536036c044824f0d8505560048089056201941dd8c75049e082c146815501ca05e40be816702e62ffc6ae8cfd198a03ac02583d90222028c1f08d611ab23ccc2088d5b0c6610dc6af81b51ec50a3612782b11e0a33140ba817717fe35741ef83e107b2355c6ad8d611ab210dc7b2420b80120eec63a807b0416116c0d881b519fa357c77f8bff051a1bb60888f32851b116c0da8d5f035a093c072828d1a8e33147b486d91d6a3dec17b8f2b01823daa22dc0e5049e0a346a3805501123bfc5ff845b198a3b0c0788eed1ab5116e07282b100ca3da436c86df0dc21de439187550142078416b80f108b6356a105c3bb18ea350c0048f05049e33141058edd1a8d0eee004807b07761bb4651816702e6319c7a78c529947093c0f780e51ece3e246518be502e2314c02c8e449947093c7c481ef01ca3d9c0d781d7009e328c7228eaa9947093c0f780e51ece0ac40328ead03ba10cc39087251df21d5476282d70b4618bc16685810c4d1bb61dd800900f63bfc651817904a206bc07286ed00a63eec76180f11f923bb67768f569f9339146974fbb84a23c1a776c0e501120ac40328eec8ddb094437681af01ca0224158806502e2336402a80a101e233b47768fba9947328c0b3817317ee3d3c5f74ca381ca093c1468c0d00aa06bc7838bf700d60744651819f1c8a2fba7e3cfa11ef53f163af87349947093c04680e50562019475681dd08661c843928ef90eaa3b1416b85a30c5e0b3465180d30d7a03c46198439185d3f0e35e8ca29f833b347dfc2ff1d711d3e14e874e8013352c0048da69f5b3eb421b806f1bc13a4e749843700de373a7dec76310153eee06a8f569f731de437c86d90f1e3ee20aac1551a853ee603b800707790e4e11487310e721dfc3c7877707260f0426a85d49f6f16a44084fad88723eac0ea8de69f5313140a84f398b52214c6f04e9388723eac0ea8dd499470b3431545198e3a077228ac5190a2a052c79c81908b0317b42b9858104350eee004824f02ab00240f782af00f60eec07081551d26320c14d803705161cfc77a8f5d00e50ede2d1836708660edc1e68ca29d270d7c03d4155877601ec0aa8f5d1d253dae35e835a9ebb05d4667816b1a0e3d3e0e88ee09d2705541dd80e1055e3a4c0788d751eae1b843aa82d70c6635ea749c6ed1e563592734c5a30799119e6ba84390d7a35e20aac3bb001201ec0aa8f0502ea119a650c1f90435119e070828d1dba33620aacedd0dda071c0f782af1e0a119c66c8f690db23ad411382f702a91bb607082af05323a4a1ddc00903de022403d83bb0dda3284641829b01b61b0a650c2af1cd202b407480db17ca32941ee8ca119560f5c7b58ca30e7216a41b4878f077d39a60f780891cd23d745f24e69838e3d3c7d483e11cd20a6c653817702de314c7708c669e9f0abc734829b195618cc7a78f6b83de089c7b582ff18cd3ea60f78089194a3d7614d86c28ddb1bb47ae4f6586d216a47648ec49aef019404481b705fe05bc7bd8d771d1e0f6437b84371ae537766ee873e8ddb1bb47828bef04163b7460646ed9dba1bb27a5cf191d893cfe2d484371cc51bb613b8fb287770024157807b077602b407480db0dda32946418be51f1232ac7b583dd0e7232841eb878f194630b62d48c2b86d20efa376c3bb01d20354004807b011a1bb46028d7500d20b342248f4b01a51bb60048eff1dba07bc1578c0d05320a2c39f8ef9044e0bdc3768bef1d3e3d92376c20b181911ae7838d2e88cf3c1c686820b196d0eee00481ef055e01ec23383bb19060a6c145873f1e6e3be4376822705ee11ac7838d0703a21cea235cc831d56))) (q (q (ReplayFast.packedGroup 6 0x77c6ddcfc10e4136661248f1b1b31354e78d8d33849235925d8c2b50112019406984331f823b9a5d7c2491a191d0e046813b00d20afc15a808900ca1bac7838d070e0211ae75281d508d51c0615a808900ca3a9a235cd33087e10e469583d708d504ee0d781b71a0d043e03d8009021e355409d8bfe8dfb013472245818b02391c6a34581856a07bc14e828b0e7e3be47bd824d1ac104ee15a81ef1dfe31d47238d47053a04ea0c9c2571ac104ee124828b05f63772087c07b056a07bc0448065001204ec6a988611b5216045d78bb11852301419c87030e861c04147810f053e077c3a08ee91d761bc44058dbb0325160615a874f0dfa364c13a804f1a3e0ad43a78d930b0225fa37ec2b50e9e391c37e8d649b53025415a81ef03423aac6028d71009a0ce4147873f1d9a1c446838eeb0265354e15a81ef1b1a36a461483390882354c1474da9856a1d3c6d482a31b2536a615a81ef06721c0c2208f3b051e040439f8ef91ade3d4c72382f719b23dec12286ee9b1b025415a81ef03461cf46148ea10a3b0ce4147851d0e811cf639e8ce9009a1bbc1228f071c8a348a6b7ccb70dde09147ce8f7a9aa71d045f7851d8ee6147268fc2571be933960f782b50516326639f8ef9048a25e617d8f7a92eb01ac7c8413b827601ea430c1b9035e35c2375ceff01423014029819f17dd04ee00482b503de04ec372cc9f031f0ce40dc82fb1d7d04ee78d8eff181a30a4124870e80f700246a5813b183201ec646818f0dd635a40d786e501ae00dc0ee87211dea3d0a375c00906c2063a372c1a106c235a20c7c13b183201ec64680d7006e369c6a58dad0dca063c36c8f428dcb352c6d3813b183201ec64680d7006e3d0c0d08d69034633746d686d90eda14767da82f71d3e3e7203dc13b183201ec0048f1b04c235fa03dc009027630646a5851d1ad21b94375803b00f51bae0d78ef6831f0ce415b870d1dfa063c008828e8dcb03bc0cf8ec319b9063e19c81b9031d1476004813b1b4e352c3bb8c191e3635fc01d80ef056e0ce428e873f1dea01e209dcda71a96002409d8eff191a1b946b481af03421bac7238d7e8dd7036437546fd856e0ce437e46e5991a09146d386ef19ba1b943bbc3611b591b9622081e903da35fc140c04f042904ee0048da71a9604ec6b48eff191a068464c8d7f0dca09d44ba828112f11b966a58da7027635a477f8c8d001232646bf82750eee36b46b48c8d01b2352c0d081af01ea021c43188610dca3a9264cc0d9034206bc375c041053a1bac04c4c25857e07547c24bd983aa0d1a040c1ed051602041064777856e0ce477f8c8d0342036437e472b9f3a3ed237ec1af1d110c061b483bc827700241b08300807f00fc09d43678c0e034a180cda71a9600246d68eff191a05546bf82a384ea082e0278f0282ab06e419c82b7010e07b4020829d051e1cfc774872b041a36f42c78db307a60f746da8db700ce037421b86f080f73c6c6bf400980f600246a98155041630940bc816b02ea35bc68f8ce5038e3b82105cda90dfa37146d482a3015a0c041058d6e860302b46e2830106cd0a8e6e282a31ade05cc0b38ce51e9e347a39dc43f1cc50a8e6d481c701e61ddc68f82a317b236a403480870e7606ec1a38de68e7701a40f782b50e750a8e03482a297b3009c0ab4777810e0ad403281b702de0bfc6f28f7b07c20f647478de31e5e378239dc7771bd10c061808d1f03a203ac04680691b8a07bc04382b500ca3c14672810502ee37941ef83d91bbe37a46f08369008e3ce47a5430182ce058c6b78f0519c905560048d531b8a36a403d8155184a3e7c7838d1f06021cec6b74bd78db23d5a39dc0df03a23d5c36c8eb51ef60bdc76a873b19c90c066e28f071a3e0c0406a80e301ae378c64c808d0e3f07440358fae86033c1c68f81d100d607bc04382b500ca2f645eb8f570db21b6c75a86e70df63dec76282f706020be474f8ce5020a00e4360856b0e3e32640d1812f0136122c1c3875906e216a46f4471f811a03b479c8de882ab00246d486fd001205546b78da91b8a01ec38f80ad0417039c10547779e72398a38fcda91aa635bc0d787771932068415a8de90e3e37842d48ea91d891c7e1eb83d907a6378c6f28ddf0a92107402181df01361b9c38f47779b523c1c68f81d1035e01a40f78087056a02340758de91e723eac7314155801236a40aa86fd84ae37a20aac0091b8a36a40aa80ad0dfa0d9e64c80dd0417378c1ee820b1bbd04ee14e813a84170ad41eb8de91eca37820aac0091b8a36a46a98f071a3e01ec0e381ef010e0ad437e8c991b1a05546f4820b05ee3dec39887391d1e1b9c37d8ee90eee0a3c0c2818b06ce3b84672436780ca00fc00b812f01360d9c24e8411070e377c1ef83d3076637946f085850d3216a42ea4d8d809a013c6728d8d17ab068c3a7415581e6071c0348087056a01940aa82f71ef63a3c37b82a38866055c0138fa682ab03cc0e3806903de021c15a80651ea63a7c013810119ca068c01f8de91e723b1473187311f5a1b9c37d86c51bc6026c09783dd070e377a096c0450259002603d815500120d7c6b6817302ce33847a78d1682e307440ab402b8aaa079a004c00902aa093c6a8807b005635b40d782a3184205c4648885d806e068477b417180ca0ac4043824f01ca06bc7d28d1702e2) (ReplayFast.packedGroup 6 0x2404d8bff0326355477f8c7501b211aa151c58f0101064e0c98eff18ea03646a186ef1c8e351c14e8ce4832702ac662832118ea03646a18193007e0a8c6a343219e36351c17d82491f8d026e004835d0135062e5d880d90a2906160c280d901ce32920c2cc8301ba35d204dc185013601ec0f780990156063c05680ab031635c40738def1a3e0f746fa83d71bd63d946f6418b83de02ac06a8339051e1cfc3a08ef90ee625e412287fb0e5506160c5809b001201ec0f7809901560614190818f831e30a2190c0ab0dde391c1228321193e364c6fa80dd00820a740408def0b1e0f746f543218dde091409281ef06723cec147873f1df235bc7bd82f71d3d0616092873d0309062e04d812500f607bc04c80ab0012062c6d486e5001201ec04c809b0156035409286eb0317363439e8be5030b062c0c24191999e0364629409b80f607bc00480990156026c0c88eff1c8e0a7c10c81050e0609246c9429f826233a464f803f1b2504c60f78130832330a41908bee8137026c0c88eab1e3608640cf8d328433092466c4191813609140f78d8d03162f9464f8f030492013c097418b848a3c6c0c582491819062e0258f028137062c0f781310135062e0c28d8d1dfe1c3c64f418583de30a4098c33905f6043e6ee828e813733a40cf8d708133043c004807b030a02646a88255013632441b08d6d035e217204dc2551aa203bc09880a0813306140878d5117a601ec00482cf1b960ae40dc825505f63e940c58d170432324401b80730db21b6c3868eb50dce089c008829f0132064470a809a853f06842908d6c84330ae412a82fb025a062e0f58f4d1d2e089a0c2c00906ba043c03d8185030f095c6eb4185821e3084004810f00f6372c0c28e471b0d061617d82b903d63e84113412d9e36361a087c07b0012043c0968185030e31d412a8037178e2f141a182b503de01cc36c8eb51dfa3dec147828b05d60cfc14f8fbc830f09540c28187031603bc04682bf1d6a3dec1b082ff1a8633f40da81df08aa357a0c3c0ef011a0afc5eb82b50112019475a87791ef610cc17f81df19f9061612a8185037606bc0d682bf030e0d846418d79006e01cc36c8eb51ef60bdc7b54187830a0d84077808d037606bc0d6813b1af201ac1a3418584aa061415f82b5011201941b0848b017e03f410c8187006e00e46528c5302223ccc7ab8ca90db210e43bc418783de0ad436e828f0112019403986d90dbe3ad43bc87231ef63b1417b835b08ce21740ee8187076e1b02245c2bf056a3d5c36c8eb51ef60bdc10c81d100ca02243bc843303be0dc6013815c84330ad47c4885d043106161b08255057e023407782b500ca02240c286d90ef210cc0ef8ec104320dc476a8bae86e303bc76142199f4a341a0efc06b03a2034a0c2c2551ead04b6087812d001201ec0c28d5504aa31d401b80730db23ad44bc418b8db23d3478d8d46830b355412a80ef05f63dec74786e100e600d4050412d821e01ec15a808900ca002409680ef01f203f44308185193e35c46f7803704aa3c1c76a80731a4633a436c81111e661de421c8df2830b0ad40f78339051e095436e412d821e01ec12a812c825f321c2208cd8825b043c03d82b503de0224032800903be08640dc886117b62f740968c9f006e01cc36c86db1d6a3bf437386fb1ef63b1414782f70d020cec0c2818b1d3e026c3608ce90ad604bc24583870eb20dc42d48df4825b06e443082b503de3c146748105007201cc36c86db1dfa1bec1478185025a3c6c6c94219801201ec087836304321c3c64f885d1ae1086610c8d711daa3b0c6744219856a07bc19c86dd051d077e15a81ef0432348c19c828f0e7e3bd47a680731a1a00dc0ef4219856a3e920efcf1b18cd043e03d8009021e077c5ff8193043233f42c081d101ea01a41b08d43036a357c28c87fb0dfa0d1a28cc0f503a201a413a8d470a320d1a2c0c1d101ea01a415f83611a8616043fd8cc50dfa1c040d287219dfe31d237eccc51a86023463a81a510c5160607a81d100d20afc15a81ef0112019413a8d470a32034c21986f11dfe3ba463a829d051514660468c75053a211a235c3611a85086677f8c7505fe16020efc2bf03be02fc07a80ef01f203f45f28c05185e068423580f5043111ae0d782b5011201940ee87210e3a3be43bc8f7b08720bdc7b58c3283bf077c10c81df06c230140d7846b17ee074403582bf0a322f940d08701004e06bc37e46c785ee057228cc1af011a1bac380446b9e0e086612b8c3483bf0afc15a81df06c211ac0e886c70e9e1d0c10c81af1761086612282b50e9e01a4032897f009e2ec428c80890ef210cc069802910da0a3410c497f84ae366a3a1c1d1057e25fc6b281af0e8525fe034827510c6034c4bf860705cd1d0e0e88069057e1d0c6b246c7812a1b1a235c361056a04ec655874f08d6366412b8d349b332ec46dd81dc9aa715cc2cc446b82760afc15a808900ca354c13a88631e0e36642358d069b3304ec03487011e89354e7838d0c995706846838f071763095c6bd4baf9f7e32da0efc36103be3bfc28a83611dfe320c0d781d100d20afc36387438e02009c37ec1d102ba0bdc7548f7a8d8f1bf475541df83be3e2428ac2571955077e09d87430dd6077c78d8bae83bf354c0468069057e0ad40448bb103aa366436381090a2a)) (q (ReplayFast.packedGroup 6 0x62e205840f06ea10c20c3c36f030b0efc09dcf7d00ed04c60e480fb1f0504be03184c5105238f40a8412d807a03841358076821f00f41df81059efa3d0a025c04b01450376160863d0892189a04cc1cb010304640cc407b85fa0522020c1bd060e052201fc1c3033100e60cc819b0242141a004c009007200fc6d3804118420d8c0bc8d6c8083391c6c381eb008235b40be816702e609246e98d1719c204447998dd51bae0f7c1ec8f311b9a373c024858f0b520da41df80458f0e1ca410740419c8e361c0f58d51010e01940408dd100820374648807b1e0a011467040819c8e361c0f5818707ba373404083e107ae374c6eb8dcf02de1a642c785a91a2e175474f87eb05ee3ad4115408199c205dc1dd40419c8e361c0f580651aa23744124808119c23c1464880411bae02640828d171d3e0bdc08783611b95043e0438065057206e47484105810e019408482ff02de374c1ef83d91b9a373c2d483691e3208aa04cc0f500d210cc79884371baa373c0e482c107b2034c6e9802702de055c68b40819c8e361c0438045820a05dc0228dd307be37347238d871bae0f642c780991b9d00fe01c8009025a020401f80df06c6350c09d816b0262341c7a78d7081b30ad40f78339060e043a01fc081007200fc06c8bff1a86039c28a8d5a81b300fc040812d00720024097818501b2148460240d98102035409680390012391c0268eb3048a0f5c1f08eff0ad603640be8ca6830b11ac72383d71dfe06440c581730ad504be01f8081025e30140738c2e825f3bfc0c2403f810200fc0978bff1e0a0a8c63a80dd1ab504be28c803f825a0ad4004812f17fe3314723803e825f04b401c800908ce0d8437382b5031e391c77f829f025e122c10c46e786c20f840c7446780120d840408009025a119c06e82b5031e391c3738c8704920a7a373c12d1dfe063a28cc12d00120d8428c818e832712ec0a84081807202040c986e702f2350a373c193010200e43738039025a02040c98179026235c2373c1791eb91b960178115022e1b761e685818b6216dc333413b82ea05e4667413184aa04c2040c12d0072020409d8bff180a11ac290c18f02ce3d3c5fb451d860e3ed2235cc0502e62fba09dc12d0072002409d846b1a8614561f0817d1ab911ae72380f5056a11ac0268eb3048a0f5c1f085150a3a02342b5817d0a420684653456b990635946bd8d73053a3eda28ec2bf01ea01341f083d71d66091403482b503de0224612851d035e05f40b386dd1a6114766bd8d731af216a40dd873a8a2b04c46f8817d1ae104ee00480f5025a0ad40f78089007214740268eb3048a04ec6a18d5b1ac205f40b38d5d19fa0f640888d591e6616a421b8d5f036a398a09dc009007204b428e813b06ba1452290cca70e9e365a09dc009007204b407a851d011a160415f8521035e06ec09d86ed1af114860268eb3048a0ad40f780890dba14842b5816707b234d46978f3f1a551b7615a8065011204440e881df02ba10cc17b8efa8b03147407a804d1d66091415a81ef011221840988d711bde37d40be8df107b23cfc6f64131856a04c22b5c52102ce05f46984521856a35d46bb8d068a2b03d40268eb3048a391c15a81ef0a2a0ce464c828e8a3b11ac6a18173198911ae72382b51dfe3aac235874f19b205cc6b2446b98a605cc6414081825a0ad40f7803900120204235851d054704b400483dd0dde091472382b51e0a146463a8d471aae3584020829d054511ae2358bff06c2063a235c46b198a0f840bb8d5c891705dc6f84081801204b415a81ef0916020428ec51d17fd063e15a81ef031d14761b0851d1851020609682b50012391c37782450a42351c6b08f0518ea010414e80811022163c2d48d5707a63562290c009025a146637782451c8e3c1438783610a2b0ad464f8d931bea010414e80811022163c2d48deb07a637b2245c009025a07bc032803908ce122c5ff8bef02ee30c407c8f9b18660d840dd8439088230a2245c009025a0ad4723848b198a00fe6a38249007e1c82245c009025a11ae7238eff06c20ad414f8219025e327c5ea8d92825f07bc124812e88cf0ad46178ced1c8e3654124803f1dfe3292096c039025a306423381791ad10df61bf837d0ccd119e01c812d183205ac688817519ba116e0888155838a055a096c039025a05546b480e71b6e0f840be8db8825b002401c8e471afe07b46a5812d02aa35a40d7817d02ce36e468883d907c204446da8db700ce10dc22081711b59110604482b706723aba0aac00901ea04b40268eb3048a391c6bf8d4b1e0a32340aa8776825b00e466e812d02e635a2096c0090072391c6bf8cdd1a9604140f68089025a32342208776825b391c6bf80451f6609140bb8dbd1b720f7c1ec8db31b6a163c033809986d2083c39680168073002404c8039025a308406f83631ad90ede74b8228868f0c1c3888e9d044d04b601c8099032635b406c845a81373b24114407b849204b201cc0990012026c06f803906c6350a01cc0990136035c06f80ab00f6002401c8c83068e0d8464f434784aa04c201cc09901aa3b0c04c809b00f6002401c8255011a038c06f80d506c235d438f8f44864300ec03c40398132026c06f807b03de02ac00481931ae2333c19c8039051e1cfc77a8f1b1aca092c03c419386c6002204dc09900f6) (ReplayFast.packedGroup 6 0x10bc1d58d32813b09bc11e400990fa0dc44338009050a17d41758669011a009c00d809104062f0c17e8c63034604d465a40098682227443e837110ce19a43568093011a0244047800911a60a3427c88d1118e17fc04b86af0ed623240c488cf1a2e142c04e88d4801321f41b888670cd21ab4049808d011e002444588cd0c02025c357876b1192333468b850b11de2304367488b8cee19a469188ed11161fbc40c88e10d36172c69788ea91c3138c42d400990fa0dc443384f9001123261758c5d05fa0cfa004c2eb0cee19a435680c7012602340488029011e17b433085610af2143446482430012180404b8c6f0c0a202c0c48cd911ce22fe70486b489f3024c0468cbe80130bac33486ad011a023c00488cd199a222c04b8c5d0d5e0bf445f40098cee19a40638093011a0244014808f051a17b42b08579048600244648601012e1dec70e8c6f0fb613e446788e511c2172c1c585909193232c4638e1d09122322637cc5d05fe31ba69fc65919031eb425043418682219a44bc2e10c7d209e30088ca868321f433486ad19020d0437488b7101633d43dd88bb03123c9445c434199020d0444b46cf8a22209a1a0c37110fa19a435683410bfe1abc3b582eb19ea1b3c19f818911351b3e67a837110fa320436786690d5a0d042ff87ef103219dc69f81891a8134fe67a837110fa320436786690d5a0d042ff87ef103219dc69f8d4199b2235c26c86050d36172c4724d3f868a0d0c67a837110fa320436786690d5a0d042ff880b0f76150406480c50126024479288dd0a6e1afc69ec65b0bd91b3e33486ad068217fc40587bb05d619dc3678cf51a7a238c6668f2511b534f635685ff10161fc41428d358aca177a367c6ad0bfe202c049808f11a60a142b28bc30d9e0624242850d119d0d0669888a90a8219a406280bb011a02441a04d3391a223ac67a85f5050a23840c48bc29a63024c048828d1145320643e84df06e2320469843418d5a17d47de83409a63150433486ad018a02ec04680911122228c33b85ff0d5e1fbc3b5881906821a6c45485cb0b8622bc681c6031149320633486ad19021abc3b588910126024414685410cd2031405d808d11520d06175828504060d0417e8c630342079c6814d2f8126024414688a89903024c048828d190132fe237842c910f024c04885fd0be6221c146888898e731c46398339197d34ae66481a1188932fe046808f197e31ca691c093011a347e23a842c98ff31c41428c7e9a2f024c04785290a1531fe06380c50126023c471850b0a520d6c4608c7298e302446388c7f0342068c6654c7f98e202340488c49033e31fa666cccd10d9232e04980910bea17fc4654cf58126023c67a4d1190ce213c09488969a1b121c26b84a29a0f1a0c0a284d70252132c72d84a299eb12442864cbf997e0c1c6588cf5034a317265fc08d011e34f465f81a518dd33f63cc86d50c692f0e3568091011e0d045e18fbc998317d414283410bbe1da63f98768900f201c3cc47dd8f321f742c84c71811a02440478c711a7e06946604ce98fe6177a460c8c1068a23ba66cc8e7068a22ea0c3c43b030d15ae2b585de906b20d435a48cb919a0a344654ccd8312238a640c87d0bea22a2445c88b11da17ec444488b8bde17d444542038d5a080a639c08d011e31cc66c8ccd03463202639cc731a8133962fc8812917f1dac19f46e9812602442fa85ff117e230204ec511068a209a01bc0371e861ba404e48bf851a22fa36bc6d70945338639084a099bb19a434d881919871f643f7864f0b250dc6062837098e7330c0d28c7299b3067c0d08c4c990b068c6424ccf858607ec11f4cab857a07cc137823e99531a9c2fa87ef107230d2101c5f5050a3a4a100c2010406199a653c089055e1bda652c43b06de0f147bc83f6993f154c29e4c9981fa120a646c1090f11321e045843d0ef1320e15c81c11dcd319e2a18524986b19e435a4c3381f230c60e380d2985f03e40e480d2985317dc5e345958aca1652612c4170826313a610c6d5103d041608283bc82db315c0b68c3e98333c3c27e4c0d81f603b462a413b886e04ec1e14c0580b204e25ffc5bb04852fde3e98812858b024416280d297df040c0848c408f13018c3c44be580ba00ca5eec68f0ccd0a2e15781ed05320a2a5edc1cb023205725ebc1b11d9e053a5eac2bd04e60b9a2e6cbd517ae275c2e68adc97af17442e589ce97ab2bbc4ea85cf15b52f4e70486b2978f158c2c94bc5890e134c2514bb18b5e1f8c3eb4baf8fa620fa344c6890d3d04f60898198826f04f400e813692ff0e842cc4863873e12da430c6610b3121762488e6c9053124425848118b221fee3ed87f88fd303c40514777892212ca211c45908451d661cf84b48e9f1ea43ec85910ca612823a1c4eb09651d0624884b48e7f09dc2b982cb0c591cf61d284b68e770b847ac472d89d612c2395c4a30e431eb4409471f8806141a388c3a50b311c0e3bf879c884317e421047018aee15d401946fd8922141a37dc1cd03311bb6240855a8dd7184c06946e7839a00e22b5c7f30f31148622b851989d6155a28ac11f0331122e2b9859a88d73c5434d446783ea0a4a1ddc81b0ff10d2e1628f08854701943c68ee51d1e3b9c0068228853f023407680d28433007410a420f8b5e1fa43ac419180ae028a0c7c3390695)))) (q (q (q (ReplayFast.packedGroup 6 0x17bc56d4d498bee17c4574444183721102399c0e30e652ec62e08bb09173038c45c48b7856622da445c255111522061598880990701946414c678872319a09dc0e3027504be0df812e831f0adc0c7434785720d1a372c4530dc932161588f1e986717c464248bb857a22ea437c1bb10dd064e0df8192857f0afc6194d07890e341a64fc1c9193d01ee0de807a85130adc144482f81ce20ba416c0e5105933fe1388cfe98e7073c639419d839e06722cac5f10b2922160e888849a8f17bc1a04bd581ea2f52614c5c118512ffe1658bfe904b018c41248878c02221a6a2c2c31c31102e2058409092235061ba84b49a7b11742a54d33900618da698c5c5041217fc5e34d2f857a090203ac0750002003c0824185830a08aa692c6630b7d348e0b288e89a2b3a647a14cff809e3ca267dc26f1cf533e61b483c081e303c40524cf785321cba66cc44f058e17a431346d1830a1b42666c1eb0492089a29dc45503aa1af429d4b218b96171c5904b958b96171c5ca4c85871616525e1cbc3190a35125f9c8d317f6058c5f94cc18cfe19d433d8ba497d305dc5f44cbf8a92118a65bc0b7016a089c74e814e81d707ac15c8226809703ac0254cb389221422658c1cf0279329e2be8032991b19c470586b298ff07ec72a4c7982f2037c0394c778092163c1c84c73889a141429d4c6f92ee260410489908c4b07cc12146238c4603443124bb18ac62ec46144c63856603a462ec6331c4530de02b80a0984f2fcc0b58cb8981f135c26d84dd16992fde2fe859097eb12242504beb97ee153a0cec50503392f4e0d880e50f112f267918f37194d2f0e0d2819f18ed2dc60df8b6b898a052a5adc5991633198425a4a45860e20724d2c1ef1cc523be15a8ec491db15942f8859291d715c42cd48cb9196307a474c2b91ed9239e0d88c3e91cb3b040a448e38ce21aca470c1b71919061600a80050309237e01e8f4307221dfc36d48d780d601a446b48dd8bee1f0a46dc4870941043e1b4810e91af234c46b817311b3059c5f448d780d6234c03488d597ea058c5f548d382f205d40b58cb291a308bc74e8150919f168c31548cd97a61f32465c247184d22f645e8e589193360412c8c0e918f1a1434f48c5849630da461c06f00da23062b885be917b1ec43e6404583d6011245dc2731d66007c11e48b98dbe1e2c7b083bc916f093c16b48b58562398a445c16b1f451b46368822891133a2c3cf488585923dd2441c375080d220613482d690df13dc0ca4109836e04240a8486d8706199a435c5051c4121a608e815c88ef079423b855a90cb113c2f283830811193633a8677160619345ad885b8a521a1a326c6730cea1934324885a90bf1e643f985dc8f831fcc3e0485b96d618545b88b19134a29140c48cc090ab060c19f4847924a26440948aa2908301ac0ab802701a51e5640c87d90b211d9e339869a8d9f13bc73646a18aca1642343c68d06a21afa162c1c7058913b6338869a88b3100c21744258ae2166220fc601012e0ede3cc879508490dc622c841e868315a42ee433187320ea40194283803a3e52041c057014d005e1db80768013224c1b8801701060024141888306821a8442d833111110d064328093004e006c04784ed026a22044238487025205146838cb1196e144427b850b11090cc62eb80c9018e1a1c342862c850721041b880c7018a024414186cf10da0a1427886a10d0a0d6c437834506610a0e42083710192031c062808f068213d40c484f10d421a1442d835b0a7e0a0c3b3828511b6147c47747678122023c6a482fb1a9d0d061b883410ece0a1442a86cf8d9e216e04980911a792156049808f11c6236c67a850b0a1a234c28884851a0e216a1a0c34510aa0d04049808f1a2e142c28688dd11aa14442428d0710bd215667a84ed1c4e33621a0c3431082336434283410d42154c35f476790820bac1b880c7018a024419e87670f560cc41ad86851a2e1a8446b84ed119e2154374c1291a190cc66d282ff1a29020e0418009801222c2041c6e910d621a43748841002e0dc404180c9018a023c46b8537066121a604186e910d21a7a43fc5630cd63872434c68511ae236428b88dc9083031c0148e5f04851ba600b83710192031c0628029011e020c29b869f0d0e1a14121835b0dd20a0c420834519b2062443748419a4a0bfc6d746e98dd2237c28d88e68dd3144c28f88e88683009c00d813318e50cc60c4828399fe0bfc6a6408381061a7a04ec45d0171020e06480c50126023c32e86850a7a143a00bc0090126023c43f809d117a0d0445d8cf5116e22e400b85110a15005e35686e90cda204c3d6884101260234041808f09a6121c3e181d70942128c023812510d2076c09381a5033e31c463a833105060dac3b0801686830d0443447c397ee15321a0c189117a13d443f86e90d5a0324062808f0a6e22e479285130f862f24409409d8012230c43f809d10d221fc1a086850d9f13c43504341918a062427a80c9018a023404788b90a7e147c63c809709f222d204ec8690192031404980270036024404788bb19ea345c285850d0cba19843508c9f026a17b463f400991220dc443e800919ea219c44d82eb0cd21ab4063808d0052023c0c483410d5e2f0c3b588c9067e0a6c14e82fb05fa33e467b809d19f50d0624e8093011a18042ff88cb1a62) (ReplayFast.packedGroup 6 0x326e3568a8a963f1aac3568b1e992b024c7e04c899912371c64d829d1b1d3226644829905423252644cc89053636227e1c53d0a15364e6c9840885770aec1484f9b8ae6166c7cd805d0b313ca60fa829683ef198c0fb8f28984f0c945394bfb984e05d40b18bfa843300b410c4fc186ea00ca7decfa114493eee0f98171863e05c418d459f8cc2167a366c0bf0d993e266608f889f6f0b2411f4eeb9dd614327d7c2cd0c593eb60ab83189f573a8c2864fa78d1e3e643334fa5863e3e8e08e86669f432a241428aea9f3f17b47cec60905213e6e2b985ed1e5a166a7ccc2f105e600ca79dc2cb047d2d7628d8b5c92c3199418d495d9242147c48f494f9e76257428f894e92b72584289895a80eb019c03a4ca589ee329229dc53b16ad045608a81170ccd3dd63388f749f2b0bcc18d4b6f94ea0c9c4ec4b5783a60c625a2c1ef088128f62fc846a92ab19cc5b74949892e10224a3c94709aa138c4aa490f89ba25220c5c18b08590fe65ab897109ae2dd20c5c18b07f238ca486c90d09aa138c487490d947a13744864947968a13744a349159486291c26b891496ef19c433a8b769f23170c2e58ae29f1319e45b64f878aca1772708c6711c212d5635386a916a93c5678a880a9ef319ec7b386b29e733ce41554f758cf619f45824c198cf6147c2468c190d651b36061853e85df0bbc3664e1190721ad26d7c5c11b5d1f063e08e109be737cc5354f1183ae3c4227fc5dd0f8213fa653c6331d0915ee2bd8ca69ed70e7c7cc4f698afa08cc2df4f679e1a132a7b2c65709f93d8e0eb87c28e4f1e943934d979b2e27627b0c329123d3d761c284b68f7f12343df4f4f8d1e08dc2bd83c90b7d29662ff85f114b13d362e58daf8bfe19ac3f7880b1b5e200c3f88637053234d2350c6a11a692f261578bc89e97051469c4c338cd61aa46194f4589c613544a747bf8d06051428987be9e7f12343dfc7bf09f93cf622e8bea919b23342a64f3b8a2e146c4a64f398e961f8279ac20911f533a63cc856519d13cc611185ae8f7f1efc265486d889e21b42074dd180de127a619cc330ef5293e6e88a4e9e5f18fc72383e686fb0df41e64f2b8cd636ba794c5991e47017410a4f1f818614f278dc11d02b122f645e854a9ce30fb4738415f82be153278cc8391e1d3c563dd84fc9e1f19ec6f34f098a3635fa783c3a108513bee41c86b29d4711342044b2d88ae14442a546c18d821df41c84a3f8ae21672518ca310c0217cc51f4a31965a17d45184dd59baa3a8c5104bdd8ae22f725c1c6a917053bde10985a09de717ec2354eed8ce62b9a1fdc44707f610a2775c44d0a792c3633886770ce62c3276eca690652248a76ac5690bbd3b3e35586a915853b2633b867514c93b162fd8a209d873b0c564851315793b0e28d8517155d3ab6756892a9d7f0d0c1b24eaf924e0ca45364ead865229c2754cea9124613745584ea989ca136448f4ea7864e29c2752c1d7059e0d92751c6011529369e6d3842e9d43084c2ce4e9f86ea102251aca351d2717cc2fa85ef146d3a4628d84d9175e238a746cd5917d53a2e2e386349d130e942124e7b83f208525c1c6a70d562e0a6f8c6ab1be12ce677f83e694af146c7354a35946a2ce43008a569cb7076c3e1440d86ea103251ac5f90bf628d23dfc7b50f7d395627786a48d9f12443674e4d8d1e15f433348118a3e145c5b043418aca0d042e188109c2f385c34d446b8cd211aa725c5770422166a59bc6710ce62cda71ac49100ba388e02c84b49c330d047468c349c2b39342764e0b86823a346bf4df58bfe1fba640cc810fbd1226244848716b937ce19489248b13162470e455d83ae15726f8c48908e537be04b81aa9bdb04a44974deb898a316245dc0f5117537a63e4878c9b7b36f43ef4de78a361aca6f2c5f10bea28726f1c4df15993786160863e9bbf3cd431f4ce18d1e0c7a239c66d19c10b6e17182db01a5027e04f84729bbb0154053486d870221b26ebc1830a112d7e26a84df16bd37462f88dd09bab17d42f98a1298671f6c6194dd388ae18fa598c44f01a5293e52785ff0bfa28d2527ca4f0c022cc26e8c5f50be628ca6e7c6af012e1c6c0d54dcd8e920aa2211c0970845028e02a80a29b97110c2ab4dc59c2e13b26dec7ad094d36ee19885989b73110c20447218e42129a6dbc51b0f8536d61bd844b081136ce1f1805107d136be35485650be2351e71a859290bf1aa42b285f110bd0eee6a383bb0ecd2ebe5d7854a9b5b24bc1948a749b532ebc7354da7881e110c2184d41812600cc0998d409b4b15343fcce4b0d351a863fc87db0d41366e334866b15b936661cf81330969365e195892e9b2b0e0c20745018f8214026c9c38306ea16623b3c5c70ecd36361d084249b0f0e142cc4d81870a1092669c1db19a535fe33c86b29af70ae44454d79864e29a26bbc32b13a535d6276869b0cea2af26b9c13f099535c623883a107cd35be237855a9adb19a43368aaa9ad3070c0694bd780c62f5a6b2c5a91919355e26c8d569ac31a9c3f7881909d9357e2f78b9c9abb0c9c48b4d5b90321a6a6acc1d706c91a1634286be927b136449e447388e60e8c2184cef99a233bc2a38cf0974f2e9c2fb8b9a9aaf146c6464d55858e18a26a8c6710cee29d26a7c6ad0d522a126a6c6a70d522bb26a5c4df09c224b26a4cd4915b2)) (q (ReplayFast.packedGroup 6 0x232e4658c171afa30644658c171afa302a60bc8cb04be09941268c169833094c60448d98312306246ac66b0fdd234e46988d911a931c61e7859897870e842d0489b874a168244ac6690f85224e22e854e90cf14dc3434827890e13542514135904e31d414688951126226c454813510ce31c4142887c912b13d4662882718ea0a345e18d1111293316013801b026531d65e19073115e172c4514bc3904e41cc5e1813510ce31c443e8893050a22a414686031146170c4524bc398ea2f0c4139073004e006c09988a3112a170c6814c759786209c013801b051a04cc44ac89b10ce225445483f318e92f0e5e188a308e233225e1d0730b9e1cec43b4a079786281a63ac093011a023c7558cc51a86069463a507789d63e02662c093011a023c7558cc49f870e94430872c904f41dc4138d11a0e622bc2e585c7114636344524827a0ee3f0c8398093011a009c00d8827115e226c44a85cb11460a3445483f310fa04cc433873d012e3444629473d89d61cf2413c8271f8641dc83981d70cd2227442788af1136225427286ab1e7941de06280bb03ce221e1b18f96904f209c4438a129f87031404780930a1a199432e802702ae00241af831c9a770d4418e413599ea009c00d81349a5714443434ccb8a2602e2664c093011a0e842154bed81920314049808f1f85210e048884317d9217e335885e997b0b847cb4cb5846e09ea421c09118e2332c65a8165108531f66958cbc834731f469d81a3199135f612c826b04ca35f2217c3a1085d41d61ef85a0a0e741bc0044d258cbe3492838cc450b1e313a837c689116141b677283be8b7f08dc2df866306350bd6018802f05e941ae0178497204314348108506851b0244049828ca0d3151c0da81e0a0c3418455550678a223232832c45312e9418e7c88ad70b8e2b6a830c38b1531417e0ba826111f541764e68acb0412286a82dc5630fb9259e2e38966a0b32d2c2728944a0af0574016824292cb138c4a8495b88fe18fa4a7c60f1f9d17864a7895b12c91406347832289ff13fc1f985e10ca6140227fc5f307e613fa41ac67d0d4e0d1441a4f318d023cc282ac20911d90e061c08503081d414e08a8032a0a30c6c18f81d11f4a055a827c4910966356e2868cb10a0d1d3e3a78d5a814f014c053504d8d5a11aa825c8c30635412607981e69b570eac2584c2f88aa30ba465cdab119630526d5cdab04a2092c6c84dab9b0a09746d5504789d60eca541ca1f15060a14570504581c209ac319901685a73a7c12e82d2a087145c4714e4f8cea144c7274f678cf63d9c73047e980aa1fa2820c05b0961397646d84871cb940fe1a282eb067940f622a9026a07719b448e50398226045c284503788ea10a25a8c2fb206925ae5b6896b09ae2d4281ac2b90459258632e8960a06716a41514ed38b520ae476950318c46189c22a86bea05f08dc13b4b978aae03ec2ac4a0d8cda1fba503cc57198e06846684a03972e283450385c7140540b65358209141d28362e185cb14192e5e2e485cf0ba22e5a73dc04f1cf53a7e01d8e9ea05709ac7ab502980763d0a813c2cd0c5140960168e569e930b047c2420184020a42169cf4905a53a7e12e80728887110c74f502385d60cfa810c1cf0331407e0e9815a91b305cc46c501d8eaa20b246cc1d711a6236280dc31106c903666268c3f1882311c06c8c48a03306c479081489d0f022415782991d0d405e15782d698c30bec63050159246247c28d892e9ea73d4c00e8f02a02707ec161823ca023013409c500f88960dec1e640458b5201141df42a385460efc00780151cc54036201850ca01714a4284500982220562803c2cb048140160e8815a9b97149c6e58506a0070c6c18f827b069a0b7c0ef50018a2615327ffc2cb0c493ff621a84609ff7017410d4ff988f614627fbc5cb0bee3f163358cdd0c92191c6a343838cc2142428683831d452456486891498530bec0758fc5065d2ec65d882fb18513fd611b83189fe71a9c41a4eef869e0d9239fc2e111d618fc2cd84490e7d30a661a8eef18513fc602e8c9499d319ac6744beb8d5a076c5f549eb8bf227aa7aac0611ea93fbe13881f3047931de2098c769fdb10fc1804f8381ee01a40ea8f829fd710ec1b783bc9fd304640ce4fe7836e052a7d4c1bf1f5135562f48d549fcb01b4034827a9fc7038403b4fe18dbe3d0a1b8c5f906e121561758854821b06247924103821a040c2514fdf890e13227eec2fd05f6344a36bc6d70d353f6e3d488da91bf0da446f4fd983aa0d6a7ebc2c704020a4a7c5c5bb1e752ec633c8bb0831f06e40c74c8585fe32127c3c5f11f0d34d62f88d34963f1a9c58f4ec78d563e2a46ec66b11b9011613180449173018c76340eb85f603aa440c2b30dee1d54440410582ca22e471d88230026000c08248e1810e23827eac04f1cc937d63358df4998719ac6614fd39d421afa7e8c5991c960cc27e7c0fb1e013f360f28ea08dd718443754a3d8b8e28f2617c2c1185d3a861aa835301a5230e17982f10d1e230c2b88f4f06623a847cc4fcb923a0cac4e34fc98a2e1ffa217c08d012610ba7e3c65d0cbe048a1d7c3af1ded3f0618c826f0b363e26331865b0639371e3388f889b1f16e43334b7b8d1e16fa5aec05b027120464088b5d16f533062bb859a92ab33044aa4d8984062dca152c2850549) (ReplayFast.packedGroup 6 0xacc3bc4f7d84da0efc7be8f56a0f341e4624507b833231027bbc5e9052537ae04482b71dcd37a616580d2861b02b405a8437086a10e46288c5318b2024c8078c2f061a312a65bc2b1056a312c7bb8c48982f112435e85510a792f961368c5a86f30de45f24bd780da3a7c0398c45006a07cc01e803306f2313a04dc06901e60f7c0e48c4f07b20f846288c5506d210dc62d8135008a312c22a80d3055a0b1c1658c49188e07bc2d48253013502060d681b1035e30fc0408c4097ab06fc0dd8c3f17b631024dec2650076061a2cec15d187d090601481f3188a26f40fd8c5b03fe0f4c2ce907110d63dcc0f981fb18b607fc1e9859d20e221ac1208bd490d731246228c4b053221aa4dec1ff03f6312410380f518960a641e98c5b0b3a41c4435c25f13791c0e61f806318920b240a6870318ae21ac06a80f301ea310c62581b104b63a1a435c069040e0f7c627859d18b6163c13189f30e5f2f646f54703987e12f40548c4b01ea3aca15fc1f304e208fa054c25b0151053621f886b18b102a615f8c4702de02a438182af18923fac83c8c52815301b43c5878f1c761b8c0848cbf029a053c6208c43000602a40de81bf011e01cc6268c5917c203cc5ec4703857e311c0b7870317c2038474f86d91d8205340a78013016a0ef2381c16f0e0610dc07483bd001e2f5c621801518b51c0e036816f18aa1c0c05a843b087e053c6298c590e0a0b2c049886b0eea1d543b08131189a310c1a4882d0e5e0ccc0b086710bf62002381c30107ba313a15fc16f05620bfc0f58ccd196e1cd439c8e3b0f1e305c0a6404986d210dc09a80450b1e312c074863301d616a462382cb00920ef415f844f18a6307c3818c76857f03cc034897501a630fc0e48dea8093163c02483690f0e1dfc63b8c530f1e1b8c3c687c918c62f84022844f189618cc15f85d298c7038c03b42bf8b52311c165806d0f1e1b8c7728135086e019c074812d20f62f8407980d3035a071c77382b3189903ae6f483be808b005462b83df189e0da407984371c8e3114838804904c6011462382731d66007c79d8a3f139d005600a83b509a2115c1f14015826a03cc034843700ce014483f800f002a0dbc62980eb089e42142d483b9188e0b2c4ba80d3187e06b40e481c718b231342a18c6318960afc383869902de1ee4274508581e601a421b83c3097a12e461f8c59038a3c0c04c8841185e2f641228c410596312c62681b9188e03a445a507f81e610dc07583bf077a16a425e84b9188e30fc62c82cb038a115442040eb826a03cc03484370f161e347728e3b1d1e1e7c07582bf189641fc84042bf81e601a41608c2f057e034c4ba8c59189a070c61f8bef05fa3ea2075cee50f3e1e3474780f3086e115462c85432102312c7238eb3188a09141398c4701d6420e1b08c4ca10303a43198462a0ff150c62c81c901a60ab416382cb1892311c0f785a904a608a283ecc5707be313a83dc08b18a6022462485a9188e41e62f48c7e9bd337a42e94381889a0e0281ac1671d713e0e03286f91cc61e4c00a83f6934b02244d24e97989e110e213844290d710ec21b8c5318aa024c7c1486987ae31422d8cc4301fe06cc2aacbd91899005e62a85a30562005c09a8071059e3b2c21b843918a23164037830d188603fc5ec8c4d148a30fc0e985b0802f00040068016861b168c0e4845100de16ec6238c5b0562094c09a85550262034c62a80f317c221a41868c5290d3022c21a8eca861b316c0798be10b76311c12985a303920c3462685b1187e21ac1838c4f206a3a5c09645b1879204d412985b10b4601bc43482f7206a3ad436c8077006a055c08e8fa6861b03cc0e484510d7a327c36683eb0a0621ac2c0830d02b532166428c3e8aab316c2dd8c4704a60ac42d182c70c421864624808903de23bc73187390f4a0724228853d0a82155462a8633086a119462984111b6941ce0de8099187d2c3e7ab8be090d70dcc2dd8c4718b601bc09a8c2f1896094c61f8b0f1d4621ac2eb85e906be0362587c5bb188e01bc62d8135185e312c1588411084e3154074863306be31340de809300de30bc6258c5b0b76311c12983d106ea07242268c4d161e3104282886b081e41cc30c8f6d01a603cc5f04b0f989a024c0378c2f1896316c2dd8c4704a60f441ba81c920f241cc75186030bd2312419c8b0ea0f33db41e98be0a0e716c4037837501260e8c1cf88691f4e0474281849a90d30574434811b0b013db661f816d1ed93fa61af8c4d037206f46208fe9187d3ff6626835f18853aae6a28c489bdb09746224d7d84ae316a6b1c3111c0631fc30a8884883b0b8c31f80f704f9090620e834f048128ee2ff85fd1475350e1758202848316ec16582410c7a0f5c68842418b760b2c44b82409a233444120441d8b76403c20e4d118c4a09f2676c90b130204a450a441d8b76114c1e6837f0bda16ec22982cb0c5a0f3401882430d1a1afc0e48cc9083a09bc1b2441d999234441708cc888331074676841918a9107620e841318a5344631f83d704f922260718889183d340e0b2814e9993114c7c585bb198b00c41e64cbf836212f40a74c75886e32fa01bc0d7006d307e2098ffc98331b7c03c4c1780260ef2604cc171b0a09b46044c1784c2098c60f4c0b9bda266a0fbc1f7042d30066b182591801300e132824d1805))) (q (q (ReplayFast.packedGroup 6 0x316a054c067002a310c0d88167086e039c0548c4705fa036408487050ec20cb2084c015188606c4033814f029213140058bef18b21bd404781cf0566312c07a8f8e81b3005462180e7086e059c0d88bb3176a38ec391814f02923ae40ee84c70982004c08581a90e2e1c6c3fa86af18b616942c5863101d502a617e81eb04920ae411387351df238ec773800b029101261398364802b316c02280d918a2042400a8271188a012462a80a90325082e17e8c3e8153011400a8271188a41f462780d918a2082c0848c5b0092315424f8c4d026a01a40548f27187d02a617e80a8841741f40228015046a0364628810918b609c4622804918aa04d4034820b187e07147e7420b808a00541388c45189e03646288c5b00d204240248c55026a127c62682f70152064e1f08c56802b036462881091946315c022849f189a00547a98c3f097a0bf44ed401598b604246518c570d320364628801518aa0f746278045093e313409a806905ee082c6229071015230fc7818317003e1a8c5048a3f1e7502a60de84bd1d3a02a43838c4b0f1e0af47f6813118b1036606c8109848a316c1058263188903660798c5b026a011406c82cb20c9036606c8c5908a2011403480f30392316c09a8de881b330fc022845301b21c143b0810904823e2a084c045093e313462d827318960bf477e8c5702de058206cc045093e313462d813501e601a4165845301a6070c5f782fd0325011606c8c57008a026e1ec8c50808b036462b809b18b20f7c6278393048a311c62d813501e601a42d48369087e0efc3c68ee51d1e1e7c4778c49058e042461f81c512ea3f3c2278c5518a6011462580e90c66307a084cc470726091462d85a901b2315c1ef8c4f06d2026c62c843f077e1e34747878b1c760bfc11580111f5103661c98245188e316c09a80f300d241f4627810918aa112445b8c5106d2036462482c5058e3134098897518b230fc21f83071da503666238c5b116e31442d4810918aa41f46278393048a04d4079806901b203341668c4d199a30fc0ad809905ee1dc46204ccd860e3dec39c878f097a33e245bc10910d5036662381ef056a09fc2248fcf026225d406c4109872609146238c5b026a03cc034801518a2114c6668c49056a07bc45b80d312ea072406cc1c7038630fc62c8c4d1882036425d8307021220c42eb85a30d6218b245bc393048a311c62d82cd0582313462580e90c660bec45b8e431ef542761608276a0fb0f7c62b8c5b07ba0f4c62a801518a1277e34c85d490d70f5c62a4393988e316c4ef8c4b07263144666820b07a641c42d0886a8727316c1298ca318ae005462a83dd189e0da42d482b101e63acc1058035188a41c40f583929947316c1f0820b18aa0f64622804918a1277e62d89df07c231541ec804518a1277e62389df06c2328a4efcc5718b61a941b08c4d05f6095c34c89de99470c640e28ca31e05127e84e80f31d660b240e380f300d209141388c4518b604d424f80d318a2112462a80498092005483e509d8592071c034801b009e01446228c4f213a091462d849f18a201247e78c54a13b316c164801f047a0c4461f82f7047e168c03480f3038e006c069843300a2313c0278c45093e098c628804906d231541df81310f160f8462c8e3b18ae06fc74e449f80d203cc0e381350592127a84cc3d518a93bf60de82b307b22f84070888b02d6099c6238ed70eea1d541a482d70d6218bc6a28c4901123b6421982cb0b7618aa74ec4bd02de053a666c45301e601a404882c5058e31340698975057207240e18c3f18b20c1c5f781930e0a3a3c6668e491889064e0c988d187b2315a429c1350b52214c62847298672065216ac1bd00c60c1c16a8ee71d6e3be4008822e85ab002c00688d0821308bc74e8108841b06c40d981ed987e04ee1888c4c810302242dd8c5100ce316c06a80c3017e030405d813b17c203dc079908518aa310c62584370c660abc14c825f01023a1209dc1ed040e16ec6288c5b0b460354061803b04ca01dc0c386d90db61b846298efd02761ca43aa8c4b055e0a64145820d05aa175c838863306ea31542138408827703f462a813b212f10dc7afc5bb18a104ee07c8c4301fa315406a80c3017e00ec2d18089212e314409d8c630dbe1c8c84c80b3056e31342d985b9213630fc0b284c518b21af47af853ca1370c440ae8fa382363e8a84cc06110661de461f81af03663104626831117b5425e07e8c550076318c2d186d91d6a425c2dd8c46a12f07b415a824b04513dbe07e8c552132035407a8be101f2310c84b8c470112030c0608f6f18a2426c11f8243048a20cc15b8c4d20530c2c189837c9edf03e462180f517c205940d8806101fa315406a80c3017e0414262902918b21b8c77a87a51bd6313471786bd0c5e3dbc29e509b8062030c1e65099886a10dc629900f18a1425e0d882b5111516760b2859ca12b13142ce50938f0a3b0484982f7062230fc0b5814ea127383c7018c510b460f0a484cc5b0c660b3c22b81d701fe01fc1ec8c5702fa09a44844f5b88723d6a848c0d518aa303407b83d518862f8462b8c5b02f640aa847c88b188d42360798c4301ee315407a8c4b00fe0f6462d8c570c6605a4484c63f1211422e2eb8292a11304d462d50878b52316a842c06901ea034a81ac2f7062240d461f507f8366) (ReplayFast.packedGroup 6 0x42c2a0854518aa315c31e80cf017e120c1ea83db08223144627907111bd162e0e2820b183d042608480e181ca0384169cc43002a2f8203cc1611d8201e40d681d1039a1c0c61f8bef18a2052c2c58bfe8213058476081ad02121d443a98ef50e4603ac5f080151886078431282d318a1189600a8c430e0631343128c590a8a151c62b83e118a918960e981cf187e2fbc03d42d380f216ec06780cd198a090a084c2cf00f2032c08482d318a209f4190c1f317fd0b4e0848be101d63bd403081611d8201e40d680cd0e06313415982d30c4a316c2d18ca318b210fc773800f1ef90b4e5f082d3188904260b08ec100f2032c08480cd002a09c46218c45064231240fd8e0f18a2019c3818c4d052617a4629808b087641fa381c1ad03a207340ea8c3f17de2dac62c416180f2032c08486d90e9a1fac0758be1002a09cc1388c43189631140b08e0318920c8615782990e25058608480cb18b609cc62580151886039413880cd0b4608cc2dd8c5102c220b480b8c4d189207440e681d5052617a461f8c4118b2175c62984c5194905863198c5507c20f7462b907113bd03ae62d80cb021203ac625826f06423112075c0e1205501e606580eb17c201e41378c4b18b603840b086d920550586065807904de0bdc7608c1f1ddd01e60758be105ee0424622803b00f21b647608717189a03ac0658c451202312c62d8ca318b22f8401d823704620bdc08480cf019a1db47608c1f18861c0c63c8c3f0dbe072c18783170e461d7c620837d021605841998fb518a2315462b8c4905260f6c681848b0c7a41c44b34c1f838a070c61f8eb9188124060758be100760bdc08480e100e61b64760871705a6313238bc1c703a207346218717187d0b4e07082b3029f0b4c14c8eaa81d7032c00a82731ddd03666228eb90e0a1d840b08c5707b20f841ef8c5118aa313c838836901b203aa065c109017e03340658be11d66007c11f80bf1d6601440278c5b147e41c44e740cb829e071462181790196053c0e28c4301be01840e98c5903a2313408481ad017e033403986df0dc23bd4391875f0eaa240411e901303e631246228cf71bd6312c21c82e70c7a3152480c14f038a310c0e98c59021206b417b89010666078428d86871b2d032e0a780cd0196031401d803d188a313c0f9823f047a1a3c187815306f11cbe71d86df1ead053e61f81090e5e053c60f8d6382d62f8260fcc3f002a23f60b38c4281d718cc21b80ea8e5f02fc00f8eb3187e2f8447e872f187d23f60b58109029e310c0e38c4d0386310408481fb18920ce447e472f97c2042406f8165029e07cc622803b00e61b64760872f035a07342c58bef029504261228907017e3acc02781091889241e62d826d17c1053e066823f18b63e2c628823d05ee168c0d680bf183e241c5f08ca318b210fc6818c3f098a053a681c43f038a310c06f810f1eae313c36f83db0e46042c62a4ca383a607540e48c3f0e06310a483cc5b1d660f7c0278a3f20e2241a60fcf8b18a2033411f8c5b18ae08f417b85a3017e307c6518c5903a6072461f8c430e0612f465f8eb30e0e01443c78cf9189d328e7c58c510972240260fcc5703a2075461f8c59097624020a7c14f14131c1c3c787a093b707140be8c42937b315c0b6817b038a310a4bac1791886071445bc16b187d1e8626283c28ee31b64760807a8e5f1c0c62d470d85fa3132381cbe104da313417e8be101be06b43818c4500763a040398c410db21b6c0e78ec10efe31646818149098a12ec0098c5118ae16ec1e8900f07aa313c6298c7718a91c0e5f080df189a1c3462887031eae316436c81cf1d821c5e3b78c408b4f2f841358c4d0566037c2d38c4500760b4c14c8c4903f6383c701829318a2168c2f4818718a51c360eb85bb19560d92381c0df035a02fc06684c5087e01d408282b318aa312c31e826f05cd1a8e1e78c4e8b4f075c67d83648b4b0f44627458b83f631240f98c45005200942c585bb01021cbc628458b83f631240f98c45006200a4012849f18a2131425e8c5918ae11545ec86bd03aa3dbc64f8c1701fd131e0fd8c4903e631140188029004a10545ec8c59098a3144260c5bb093f114c1e64415855e312c0408f6e872702dc05582ad00da04d41b783930b46401c70182430c4a0914624802d188a0abc01d8c4b00ee1b643c283bd082a30fc2628f6f17b2316220ac1d102b90e4e0558393189633ec4de8c4487270dbc05b83bf0f1e1b8c05582af205631240b58d63187d0b1609a82c4866f0c4461f816b1ef90b1607e84491ee5061612c85a90309090607a8273057a08fc7598c5b009e014451f8051009e41c46228c3f002a310c139816704c6241a0ffc261188906a607c89748327033c21b803b18c61b8c3d286d90e1a1e1407182bd089e11546298c591dbe3fac26284bf0b46169c2d28c3f0352118420a81928353168c067803b18c61b6438682bd0c62064e5d98bb502ae415c04c8101062231044378c4d066e3872085c0e302f241a206cc10b189a168c0c98c47027e0364625827321123cec667801f03fe1c0a06cc4370352005462180e70362019c0348e8701b231243d0809117b2077662c8c5b0a8e42020d4c5a30326311c00a8c4301ce06c403380f518963a1c624807f199d064e84381eb0456036439a410b87c23154054810984c6)) (q (ReplayFast.packedGroup 6 0x31220d6c0e31e8505ee0de8007000600ec0a48c450e0e32ac3c781618b4620547af40e584a23f8a06fd08507cd03763c78c4f0a92038c06e8c5100ce10dc63a8369060218bc1df84b90b46316466c8e2f1892313404481b320fe1c747c640dd8a92026c62c84392102316a04dc37b089601bc2a484d101c6115c0088c5b07d618cc23284111b6a388404d8503188a127c2db861903f2034c03f8280815f038c22b8c53083210d422f409b83ae115c03782cf18b604d405785b1013502be62d825f026a081c03783d3189e41c40578c4d12122f62057c6330a92038c22b882d0ea21d5c3ea87a50ba611942d1900f0831026e5f0825d02f61cca03cc45300220b048449084808b0b04780404181120a64742401181ba31540718079188e004421c8c5900822f841a381608083037c62888d100f2311c06e8c55002210e462c81d5189a074c61f83070392310c0e78bef01c615240b490188023037462a80e3035a2ed40228c43002231340e881cd03aa30fc5f78c590a8e059c0208c570976052c38387a50f721f2c417845f09d2139c63385f9141a3842020c04117c2037c04d401181ba315407180e500822f8405780451886037c6288079188e01940d682b90dea1c8c0088c3f03a631642a381e107b2276c62b401180f2311c03280dd18aa038c05781ad05723b9c77c80df18a20c1c117801107b222e40e5c16918ad02be06e8c5501c6037c6288079188e021c0578c41039607340e78c3f189a316416a84bb11a101060228c4301ba31540718079188e08840438001001631040e581cd187e31340b28d150081088606e8c5501c6039403c8c47035a316c12c8ecb057231340e881cd0b4a30fc62081c79eae1b647608fbe808b037462a80e300f2311c0d68045038a071c5f08c3f1af63132071c0e301ce0b4a072c5a301be314406e8c5504422f8400a8c4307a60f6462d8c4f18ae152407280df18a2403c06e8c5500f2311c03281ad019a314c20c836b08be1e7c3ce879b0f021e443bc8c7707ea0ad462285d708ce3122110c39500f2311c15c8225044231342d2872f0e2d0e562d18079188e118c62b89bd18b609641ca80010ba9118e06f8c5100f2311c0d683d118b6313c12c803d1eaa039604580ca81bf037462a8079188e10dc06f8c3f03a207146268c430572039c0728be1210e1b441a3c25918b5039606e8c55086e037c61f81cb1882021c0d68079188e01940e28c4301ce074462682b90dea1f1c7738ee503a6316406780cd1eb618bc1e08c570972319c1e186b1119d037e06e8c55086e01e46238065035a037c62b80e51886039c1a384c518b207540e78c4d18822fbc15c8307010e3b9c45c8ee502ca2f841e0c3df18b630b4627434781ba31540728c4301ce10dc1a38c4d039a31041e0816711c10f061e080dd18aa03946218347189a075462c8547086e039c0828be101be315c03c8c47035a033c15a8c4907be0f0c627878b1dca1f1c3cf852508be118c35884190c5e35521e0c079210e311a1a3c0dd18aa0394621843701ce01e462382b9210e0b52072c0dd18aa10dc03c8c47008a070c0e481c717c2310462c8c4d01c6131441540df81ba315421b8079188e12f406f8c43008a070c0e38be118823134071882a81bf037462a81ad01ce15240b48f2101bd037603c8c4718b6095c06e40df82d201e46238cbf0e06120a06ec0df18b603745f08079188e039461f81d1189a0d1c5a840e581ba2f8406f80e51896316c03c8c4705fe391c62281eb068e08aa06fc7390f1e316c06e8be100f2311c1f083d707ba315c6288c4f0b5233e425c84bd01be3162072cc5b01ba2f8400a8c4300f2311c0d68253056203941f083d707ba315c6288c4f0b520da4151858b087e1ce462c878f03a60f0425e8c3e868f16a443440eb859e09da06fc1d3187d037662d8079188e096406e80df188607140e181c7187e3104626830712ea307c1a38e3b000a306206ec0eb00f2311c12c81ad01ba31442d482a3057231342d2872f0e0503764ba80dc8b4b071c0e88c4302ca30fa06ec0dd18a6022c03c8c4704b2058462c80eb072a315c3128f410b4918960458079188e1b6477a8ec1190631340e881cd187e3efc620439580f2311c12c816118b23d5c36c8ef51d82320c62681d1039a30fc62084bb17de3f9a06ec079188e096407583d5079e26f46278f57007a1b6c370877f0f92175415a82b11892312c2f4839501b917564de8079188e01940d68ebd010e31040e581cd0c490e562d183cf189e0f5462b8db5082211bc6c6871303ea41c42ea8b5f07291c4e066829281d701e46238259015a058462c843f18a203ac36c8f5707aa26f20b0c079188e06b40e981d5039230fc0b08c4c8c4b3db4626458b816e01e462385a9087e08b462c81d303aa30fc241c307189903ae75a8ec1016e01e462380eb0b4623bc114822d189207a40088483187e0c1c62681c703aa310c62c882309760f5462b4483819a074c62c843d02133ddc62940eb815a01e462381ad021231340758c5903a6072461f81619a46310a084c1d518b203ae21e80cba01e314a03cc0790196310c00a81c5116e2f82065c0790196075c0758be104e6059c61f81d106c903ae0bc8079819606b40b08ec10212312c139826f18b62f8403c8ca301d6313462c86df0e46162c62180df03c2) (ReplayFast.packedGroup 6 0xcec24180270046004418180d301aa0a2462682c5188e047408d8119010200bc7d786290b4616043178c51035e314c2608409082211e47ec8c5505ee10dc2308f1d045906be24180270046004418180d301aa0b1462381191882020421d82a3035e310c00a86d117c1139e17b835a8677120c013802300220c0c06980d5051231341628c4700ca04646208087023a046c040802f005a1aec35e866718b206ec19d8c53087a321c27b86f90e9a1e4c25c8293189226942d186270c5e0b7416b8c4a8973175c2bc84e88907009c18182c5188e118e1848c5a8677179426043158d760c541ad4303858a311c6be830308a63142181c2c5188e0c5c1818c4903de10cc03281191882021c040810117662ed422a844f18b2314c0dd84f706de1bd477386f91cc63aec77287930b5616b44378feb07ee0cec25f85d91c3910661b08c428607046462083030376115462c430388660b1462380650232310404380810df21e4c055c433005a114c22a844f18a2316462984f706de02aa144c2c5188e019408c8c41010e0204080802d03720c5c2318ebb051210cc2298455089e1be46288c5918a61e4c27b886f06de0ce420c83f68513118c75d8317023231040dc82c5188e021c08e811b0102009c01680110512168c2c08c5118b60c242208c4905260c0c2eb85e918b2314c21f84f71f0511060dc8081020200bc0f78339134a23bc0ca843b0e6213d46298ee9081e175c14743098022094c12c8c4b210a2f82181c2930bce17a4333850d0a050a2601380230022034c2318ebb062e046462081b9058a311c08e811b020200bc016846509ce0a2462984b9052638cc62484f50e510a2601784e7093e314418b81191882021c04081b9058a311c032811b023a009c011801101a6119437c87930dee3cdc23187731d7604040168bb306de120c149862d18921ac435c81ef0672063c14486670882065418483030ac217d4763448380ca00442eb83f709ea140c33385e70905140e35c853e89cf0c5c08c8c41010e02040dc82c5188e0194017811b023a009c011801101a6119437c879308c63aec080802d18b2139c62984f710de0ce462482930bae13a61fb836f08cd139e62084b90983142420744b980ca175c2f48483968a3122232c46518b210fc233c49f18a11196008849f18a210dc62a84650876314a232c46508f2120475186050a79118e18b8119188206e41628c4700ca021c08e811b01021bd42318437086a31446298581201d118e08d811d0dbe046462081b9010e02041628c4700ca0c5c37a80270046004421980d308c631643a98735005a31547c280f718962f8412882d70c5e4244628843b18a611942d188ef1eee3122232c6270c56179435c866688c710e421f8c5518a203f48488c4a862f008c0138011062d10662eb8293189108be73b822e87eb1bdc3ba8fb4858b008c0138011058a0c5e06a80e301a6112462a42c587ea3144033811918820b141888c4d0372046c08e83170cce0bdc04380810832315421b86f70eea00b47da8c490bce0a5a20cc2c50046009c0088fcf0892034c07e901a87eb0b1408d811d062e199c01785b5093d0c062da85bd0ccd0b1608e811b005a03661ca82428157422c1fb4081805a0ab418080d90486020461f811b023a0e52040c027055a008c0088081005a0c0406c82430c2e034c30a823d07ea31440598101015601fc5f0816b029700445b8814b18b212f429e8c570aa6154416f80fe82a300447d4814902a2316425e853d18ae154c47e40ab855a0044040802d060203641218617047a091430a85a307ea314405b80ab005e00743838e3b0f1e1b7c1df87a10786001c1b7836918b212f403b8c53189e14fc29e8c5717c2140c282900d208e3fbc475424198aa303407e80f71886312c5f08165205503661fa8c5101020c0405b810100220bdc17980d90b46185430b8395023a126461f853f18b228247d440d985e60bdc0408301016602ac1568101005a08fc12282c518960abc1598c49189a179c18883130cce30fc0908c4104822f8400a82711886316c0b380d8848305ac12042c5802232ac1398c4517c2316c0fc82c518a90fd618082b7805e1302136cc7f1891058615b815081030c041568101005a02042298455089e314462c8c5304da090c17b8161187e13147d482b79c7a3faa0b0c02d06020ab41368243023a0c5c1888c4d1fae0582136c0810c3e168c2278c5308aa31642298c5106020ab4080802d00220a4c62482b7189a0d6c44282f7025f04bc61f4081860202dc05582ad005e00740118027005a0044069829318920abc15b8c4b189a421407c8be118860fd42d185b30b76020462d8c51188a33ec17b8fa706220cdc0bc826d024230fc0038e8118810fd631382e3047d0e562d98d8e8603311c15c8c4d056a409462442d58022112465b428198860354625816503620bdc0088267044a09063978148844b04040cc8bee83f309140088c5b026a089416f8f7282c30adc6244013837a3bd403180e31bd6312404886d90f0a04fc008800b00261de415c82b3188e312c0fc8be102c2333c6558e03048a311462d822505ee3dcc11080f918850896229819318a1088636f875f02ca0cb20fcc1fb048107460de806301c605940bd81ad0db23bd43c28ec10292004c6648c51086e20546f585a3199e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ac6208121023e046461f8081020200b40038be1002a310c0d883950212090c17b88b8800f00146288119187e01d40228c59015e0204080802d01b2001c0d881bd1ff9037622a86bd193d03660228c59015631040178011011600046298f43089a141420386e30a6e10443d28f70800f018c45c86f90de60bdc3c780070486168c40a4075808a316405780ab188200146288119187e018c0408023004e004462a8131088e310c06981b101ee2f840b28075097a315c2a885370a0a314c04587790db2090462d4075800a31440408074815f008c013801101aa038c069844718a901160558c410242047c01680af188e011416480dd05ee036206ec0af188e01141648119187e06fc0028c51098a02ac6208121023e0204080802d1f521c1c3c783171d6e0224045800f1892314c1e285a318fe090c2f583130ccd0116011802700220114626800518a2040408c8c3f031a3ea476680af188e06fc262806301023adc6f58c4905860422057c0af1896046461f81bf000a3144262808102020b0418b81091d6e037418390831885042601680890116042462440dd815e312c1608317023230fc0df800518a213140408101029502be08c8c3f037e001462884c50102040407080af17c2005462180dd0297059c3c4411b8782315a06ec02d0112022c6248c530bd20a5a057c0e1023230fc04081bf111502ae0028c51023230fc0318081010e06dc0ca8c4b01ba03842d180ab0da63162055c0ab189a009c0ca8c4b0236008c00880e10296034c0578c47023200146288c3f0d7a06bc21b814d181a2f8462184e7103906be0558c4d0d7a0654625811b0022139c0ca8c4b01c206ea055c195189602bc6238119187e0c1c0554195815e311c08c8c3f036e0204013801105820c5c0a5908511162f820a5c119187e06dc043800518a2018c0408433089e115437c8c5318b21e3c1b784c50779037608c8c3f015e311c17f8c4b023602bc623800518a2046461f8023004e00440558c4d01ba10cc21b814d01a630345f0881d1885037662580ab189a038408c8c3f036e021c0028c51010204040088eb7098a12f462c8c571c5e305c31f40ab823603840578c47023230fc0db8087000a314403180810046009c016801102961bc437b882b01ba1e443ba84c518923164055829301a6175c2f48c5306de0fdc27a86cd0d620d220a5c00518a2046461f8023004e0044219843701a6315407b8c0d17c22914621411b81c202bc6238119187e06dc0028c51020200bc00880d1059a0b1c6268c49060e0ce408d80dd032a10fc21d84f518b2314c207861d0a7d02be0118027002202bc022c0d501c6038462a8045189502be0438119187e06dc0408063030602bc0a586f51c763f1c0028c51020200b4165824305ee0bcc7d48c5908aa054435e831c829700146288119187e008c013802d002210cc21f843718b231541658fcf1f0a090c06980f705022f82057c183000a314408c8023004e00b400880af05920c5c0d78c4b029608f417b82f3024612640dd8433087e034c62c86bd0d9906ee08c8c3f036e021c040810111723b640b382d2829706ec62a80af05920c5c08c8c3f036e021c0028c5100c602040808023004e00442248fcf18b6034c621824101ee1b645f08ec10ef2059421f814b0d7a31620ddc245035e312c05782c9062e046461f81b7010e00146288063010210dc37b875518b618cc16b41af805a06bc62a81bb1e2e33ec1398c4503f22f820ddc087023230fc0db8081015e0b2418b8063000a31440d78c55086e1bd471d9035083106be01180270022063e07e8044815f02bc62d40dd823230fc04381b70102018c1fa40af989a00146288119187e008c013801105960c5c0578433086e034c62a8c0d048203f407b8c430db2312c5f08ec10ede059417b85a6815f046400282cb062e168c61f81b7010e3144031808102021bdc37c86f50eea1e3c71d818d1f52316422a83bf06de314c05786b102a102be0c79078800b001408c8c3f056e0bfc623400588a6001415b8c46800b02bc5f081bb1c761b7c3828e8f010203940028c4b015a06ba057c1bb0e0e1e94013801507ae0f4c1ec8c4318aa313c62b8549015e037403c8c4a800b02041a3800500ed039612880e5000b001411341bb823230fc01781bb036e310408f81210db906ee08c8c3f020205246b1801507b2072c62141af8582046461f80810202008c013801101a6421406a80f917c2310c0b281b1029222e471d80011fc1063608c820a82371c543ba851c823300bc08d8467031a0b0462582cb188e093c1668c4d058e31244bc818d0596311c032811918820b3462682c718920ce40f782c1189603840d780d1010e0204080802f0e623be47748eb11dce0a3c0ca843b0bae06ea08dc18d0596311c1638c4903de0b0462580e1059a313406881191882047408d80810b4616046288c5b04a6110439b8228837713d42078c52835f063406081191882008c01381bb0372155462c418d8906009c01180110606034c06a8289189a0b14623806502323104043811d02360204017833b045a175c23c8c53035e0c5423286670bce0d6c62482f703de3dec3988ef91dd21e44773828f031a12e218ac01105120c5462641af8022046c08e8289189a08b423c8c530b4616040d78c5088f3179418a8666845b) (ReplayFast.packedGroup 6 0x5462180690022034c15682cb058e0b346238c49189a094c0f780650b4608a477c8751105a18cc4354065802a310c1668c4d03660b1c624808900f2312c62d82cb188e094c03282ad01c20f5c62a8633105a1d343bc8435019500360068c4b0022316c09a80690152038c06c40a9801a312c13a8c4504e6311c0f580f5048a316c09a8015188601a4002801101524214219811f01660b5415c82b518aa31346248079032a11544298c5118a631641b78547077e1e2c3c687c71d1e08ac17b90950a4a148c35884f70696310208fcc5b026a00440068c4b015242142198273188e091400a8c4300f211546288c590b5206d415140a9828600360068c5507ae003462a80f701c2091462d8135002a310c034800500223144054844901a60b2c16382cd188e3124626808903de06cc45a843b087e314c62c819d0e1e3102054c0f718b604d403480110b52311c1658f00801b091400a8c43001a311c0808c3f0362059c08f80a918a1047e62d863301c2005462181af03c21c943aa9017105a047c62441af802a310c2a488d08153003462380151886040461f8167036209c462280e1048a316c09a8069015231340d7854718b201fc5ec41af886e07843939080801b0014008800d0163055c61f409b856210dc2d490810f3e3b9477c8e82801b0ac4070824518b6005462181b1001a314421b9032801b06bc12288d1001a005462181b10562019462d863301c204d40348f5b18b242341e980b1086a314c5ec809b189a40743d140b18562019462e400d8562316c04580b1001a314c1bd844b21021e7c77c8e69045106be00a8c43002215042a38c59035e022c0438c53188211342828536835f0054621854918ae06c4158806518b618cc070824507b20b5c62888370e99065622782c12109050600a8c43000a151c0a0418d886e30aa0b6c015188610dc22a81dc8277314462382b101c610cc22a8c590276421c151413b837e040461f4041889e314c22a8c5906de022c0f4806701c610cc002801117662ed410f81f303f6311462482af053205b402086f71dce2f243198f371dca0a2c1de83bf0bb6425426184bf098a083c61f8335027505b65ea8169837e07040f6415d88a605720a8c45102a20576844814c82a3114462583cd006205441228f3a82a30dcc627803d06f6314c444863318b50536008810b1ee504866258d5902f20834070800506220c4c1858121187e05345eb8845046e21620a6c2f700221b647608225029104861338179041a075c17b80e100e200141888313061630fc76b87550ec20ccc090884317ae052e36c8ec11d7202aa090c0e1202e171c62d410b81f2310c0bc8cab188a03f462a810b03f234ba085cc5b01fa315407c8c431956311406a800504ca3d5c36f8723024230fc08581419e663162090c0d5195631141328f5701f2310c17b8220823f07ec72b8c4c8237001400884bd187e0c440ae411984a20ac4070800500223bd477c8f5701ca1b1c0b6401788ae0944070801718b5042661f81bd1ed904166428be0820300140088156815f0af411e8f8b18a208fc1b485a300da004462d80af026a03660c78c54815f038c21b833681571bec620406398b604d40378011031e09ea022c00718b210fc62883d518862f840b28c570a8a2412003cbe1015a02d405b8045211200447a48006808b01b4847400798862f846258007086600440698045188e018c1408be1000e05942d38c5a80c7310c5f0800700c6004421980818d7a14f2031c0111c19011605680b5016e222a003c2cb059a311c5228c4c800b00bc0028c510156310408f8121000e10cc21f843b086e31646298c550a0a103c20385e50cce1ae42378c72800f02ac6208119187e02040808023004e00440228c5901b20534084845501a6001c62a8c0d1f2603dc6218c4b17c205945e94007829a011462c8109015e036408c8c3f010204040038c430362052a003c105029a04240228c59015e03640038c47000a314408c8c3f00c602040118027002a30bc5f08c4b1f72046c3c6878f1d1e1b8c07281411ead046e0028c51008a3164082801517c2046461f808100c603640a680af02123ee47f58fe918a504160038c47008a31640118027020a310c00a8c2f17c209446254105829a04240228c59015e03640038c47000a314408c8c3f00c6020408081b1020a1e247738be102d23b9408d414d829a03640038c47023230fc0408101059a0b1c6268c49037a0c1c7bf414d81c2050a06cc04518b2036407080af02870b0462540d9800a314408c8c3f097a315c0228c5901b206c40de8c4301ba313206cc119187e001c62382ff028631340028c51023230fc25e8c57008a3164040810101b2042406e88fd1171050e0028c51023230fc0038c47060e03640849087023230fc04080631dce3be47728007188e00141178c5081b3036404482c7189103661608c4b0182001c6238119187e018c040801d1dce3be41638c491ef609141288eb317c1001e165804518b202ac6208121023e046461f80810202008c013802d002202bc00383950212115412180d305ee3adc0d881bd1886313435e81e50a7901d60b58f56800f046461f8007028605140228c59015e02ac6208121023e001462880630102040401683950212115412186f51c76054435e868d0639001e0228c59015e)) (q (ReplayFast.packedGroup 6 0x2f8467d8c450076003c0808c3f01f2310c0b280fd18aa06f406a8061048a404c6248deb1dea06b2000c017001a2f84000825d04a2005462281f3188d000600780d5001a2f840308101187e31340de80011dce3be43bc86d90022311c18380e48023005c0808c3f189a06f40068be100c2003c06a80010ef21b640088c4f008200d401d8c4500df07cc00780c1017a02ec0068be1000a090c2d18033192a0dcc6298c510d96316a020c101187e31340de800d17c2018400780d500023b6a008c00d17c200f40084001802e31340808c3f001e02f40068be1000a02240458001001631246298041188a07d47f88c4f002a004436c8ec102d601ea00ac00f018200345f0824504a208f46234011801e03540068be1000a004404d8073181a0052020cc4d001a2f840808c3f02d600345f0800b020230fc0de800f01aa0bf40374017989a005c0208c4680df052474c8e9e808301040438c41000a00440cc404185ee040461f81bd001e03540068be100c23b9c7668041020230fc007800d17c200140088c0d18861dbc83d4041820230fc0de800d17c20bdc0208ed9189501ae0f983788083003c0068be1020230fc17b80f90216310c11b81d0802f040410f8318801f01ac6288453001e01ac628806f0101003e0548c490122005c0358c5100de003c0208c47056200345f080e100c2004403c8ee70116314c22582c701a502a600b800f0082311c158800d17c2038403080891dce01e60068be1001e0104623825100f2315477a809b189e01ac62883d10231026e01e8c6280f3005c0358c5100de003c0208c47056200345f080e100c200442228c5b026a034c1638c490112026c7738ef500f1026e0358c5100de1114040c01118b604d406982cd189a06e48398c40802f020462c800f0082311c15880e1001a2f841288101002e0424626806b18a201bc8448bd88103003c0208c47056203840068be104a2040400b8109189a01ac628806f002210e421e8c5518a60b34768401780d6314484c800d17c202d40358c51001e0104623843518a6005c8074079825a1a8a035c005002201e405a815700d501e60208c47210e003c158800d17c2094407086d080d7003c0208c47001a0412020c2cb008101960a88c588083010462a806d18b6004409a8f00808301b400780e1001a2f84030801118b604d4135863301a610cc032845318a2010422a844f0486316462982f702d2022c0358c3f06222204626406b898a05847f5800300f1019662d806507963142032c5a3001a2f84007844f0c2e314c76f878d0eaa4114136400f9896003c62d40158b3a310a007c00d17c2004409a800f0b4601940358c4700da05346558c45010231440c78014810300340ae8be080d7003c09a80110b5231441608dd0801f003c0068be1010201ac61f816b10ad0206007806f00da01ac6928ce1001e01b40068be1188e01ac61f816b05fe214203cc78f0dc6318a033c1fd047d00560c98c54801f04d40068be10022063c1608c5501a6038c2198453089e11546288c5318b23b7c045878d1dca1e3c74786e3002a01940c3803b188a32ac0078c4680cb00345f0825904ca311c6558c44802b004409a818f18aa00345f0844f18a6114c6288edf0f1e1b8c3c68e8f1dca022c22a8c590866038c0078c470b7200545f28076802b00345f08005000600f401d8c4f188a33ec0f9837905ee0c3c097400f801a2f84002801104b2320c0c28f57189a0bdc2ce8418801b01e42d1800f002a00346254015801e01e42d1806518a2316c09a8069000a004400a8c5508920f740698c4f05960b1c1668c47189231341f0825318ae33340584015801e01e42d1806518a2316c09a8069002210dc31980cb0596034c227816d18a61e7c1b7906c801f316c07a8c4b04d201e404d8c470b7216cc62d80f5189603dc62a863300ca314421b8015188600440078c3f028242043d18755105a426c626400f8136311c62d80f5189603dc62a863300ca314421b80d500f2168c0338015188601a400281b1010242043cf87a30f363b943aa83bf031a0f0c416800f06de313c626877918a601442638c94810301e407b8c5501ea312c06a80c30b4601946288c5b002a310c00885410a8e316405482b301023132054c1b1086e019c05487850ef2003c1df40a98c663bc204dc06518a2316c07b8c55086e03d462580d50186030403c85a3026a005462183090562036404d407980ca314462d8135002a310c03c8c470b5202a406080c301aa03d407b83091896315404d82b1086e03660a088e7054502a60328c5118b601e462385a9026a00546218069002202a40658c4b031e0b040ca8c5501a6314c21b845506de31641df8e25105d032e623806518b604d4034801104a6032c069844902763152065cc5b04a6019462885a9002a310c16382cd189231344778e43105902a60328c5118b601e462385a9026a00540348011001a312c3198c550892034c1668364801b0194628800d18b604d400a8c4300d200440c782c1032a31540698c5301c610dc22a836f18b20efc2a38ee50f3e117c61280511d6501e6006801518860b2c8038ccf1e760afc1068c49003e3114759808900ca31440338c5b01aa03d407b8c4b18aa0abc14c825f086e329a032c0791896019407b8c55002a2424621406580f2312c2298c5b026a) (ReplayFast.packedGroup 6 0x134433681ad15d200346a68487132a04a425187ab144206e62fd877a836b2654243866d1a9a02f2006c00d036a13c457541b5836a06de3438a6e836b0ca4494400d914e22a45cb85590aae1a1c4948a6f001a1a141948aea836706b40d8cec515d10036224800c835f0d8c2ad41ad925238a45758f9705c235da0cec4dd156d06560f1855a83271a3c2df418f8a5e14b416e86bd0dd607941b2418592fe11c45e183a10aee085402a8430807300e4285417b8c36034c2998fd282db025c3a482aa82d311ec27941658c021fba0b0c5ed058e18aa0aec219180903ae10f80ea80cf0c7418f82c900cd05461f987c10bb9053e35682eb1019042e2a18d7e802f005c330900c8213042c084414d8cc60bcc1788dba829712442018d5b0969052641c87650f7a3d9419f41438cda1c820a0c993154a04a449340ed81da029209dc6ad0fdd04be34586be825b0a1403141218ef6193c2c8404980920c6208fc5df0ed20cf208dc7b50fa2400208cc5171199043e4088b928217095c6044109981209541248c14820b00c4080c2c7052103f626f846a81f33ce42c940f588ba18d2072c5f119d1038e07180e5180203d42a388c881eb360c12c8c1281cb300c132824d183a151c60d40e381c6359c6d185471b39038e07180e5049635ac2a38dc281cb301c2a38c3c81c723146df40e19fa2392c38083311ded0376304836681b30e2c5fb40d5875a12d2065c64b0c8e1caa05ec1290e5502de0178021026502d6094898e81672aa40948996816304a44c64087981e021c27184e5167d02be049806d05962cc2055cde320b1002e0058c9d19160a6464b4087981e021c5b040a988de10c2043cc0f09c22d22040c08112c6252c2698958810302047a289408103137c49e407b9c7e14f203cc65d0cca0c7203acae10b8e2ba2035c06d00d501ce228803480df180421140658c02025c6e640638bde3b52030c65b0e210116142903e80831354243838b094100d60ea853c802f100c2f6401590221aca009c6630cb60c6a008cbfb02de05fc5f4400f887207043bc400d859a30c2005c00b1b920a746c8400b85420a6c6c5400783e632ac13782171e461092002c6230c56113c2f640038d1e0c72000c101187e0014386800505ee00446238101187e0004007800319f6311420a8c4905be404a001c00505ee00446238101187e00345f080031886059400080b7001e035462580ff055e001c6248c5118b6380c1c985a318a6043c2f48e96800b040461f800d17c2000c62181650002003c06a80050016312c1598c4d18b6052c815400b8022311c0008101187e003c05e80bb001a2f84002810b002631340058c49082a311467d81f304de16e418580148017004c6268011188e002c0808c3f001a2f840018c4302ca003c06a800503f61bec6208e81006a00ec622826f0429004e00780fd18aa0044623800b020230fc0068be10006310c0b28001016e02cc06a817b00e61b6400988e48023000400282b9189a02ac0808c3f001e002c0068be10006310c0b280d5038d002e006890680070004007800d17c203e462582b10566311c6268011001609740018c448023000400780f918960acc62682af18920ac462380b70166040461f800d17c2001c62880110db2424c08d84c518ae037462c4011801e00345f08101187e035403a400780020acc62682af18920ac4623800f018616ec8148e0e8003040461f800f01aa00345f08001016a00440038041181900460308c4b001a2f841288011188d001e000800d00c2003c07f8c43000e31440808c3f002e018c23e8044802f005c000800718a201941908c4480cb040461f800d17c205940308c4b001e03540a7401180c2312c000800d17c200446f64061800202d40808c3f001e03540068be101fa3154020c041211d005e00080b5020230fc00780d50186030405d800d17c20bdc00b8c4700c203e4621816508c63a6a030c00105ee005c623806108ae003c05e800d061a03fa030c101187e003c0068be118aa303407e8c43103a312a00bc00f001a2f8400b8c450082315460680fd1886312c12e81208083001c628800d17c210e462c85bb02a1005e0038c51001e00345f08011002e09bc11b80411886303421c8064808300340908be0802f003c060800718a207cc2dd823e800f040461f800f001a10dc21f8c55181a001c62c401183e6003c060800d17c2091411f8011189609ac62d4011801e03f484b8c548007003c06081f3048a08fc34780bd017600345f0800506160de41338c4f015e312a000c00f017a02ec0068be1000a00040088c4700060914005830b0626099c1308c4b188a07cc00ac06b015e313a005c245001a2f8473e81fe8007040461f800d17c205ac0018101187e06dc6208001000a1bea001c0010022311c00a800b1896040461f800f01aa00345f080611d7a00d4001803d007622e46278c4505ee01ba00ac005010e02aa008c00d17c2040461f816b0002004400a86d8802335f400840159d82040461f80051f7e02aa008c00f01aa0034587400b820230fc00780f9188606c406a800d17c201847a34001820230fc00780d5001a2f8462681bd0002312c07c8c4302ca002c623834711d1002e0808c3f001a2f840078001189603e46218165002e313406a8cfb188a00ec008883300e6002c3b84011801a))) (q (q (ReplayFast.packedGroup 6 0x17f40d9433b8b1211ca15fc2bf1b610cde2f786348667135446d43218ac617042c842c789221d62100c5ed058e080218bc3ab16b50c560948826862715dc0f9859a86231fec7c341a3834631f2186c08f1ad1068e0d181a5033e31b2164cec305922afa185c74b0479022e04b800081131bfc3bf8390810b0224042808b19210c2627584b6810f381c25a4081810e0202183c6670607126424b803285ff135426f89f085eb157c0e4855685ab11ec1f142d38d4e1ab459542cd89aa243a164cad50a3e2ac2162c41b08261772161ce51165a1c7a15fc2ff1a4d0ae6034804d20a50ade4ec8209144d0ad602883b285370004671829b19cd0ac65d28bad0b822e82156cc2f0d7d0aae23a863f085a03bc15240d9871636f406c42a5885a30dc21442a394b2294c2fa8b9a854317fc2fe8a12853302dc2054151891a06240a84293892a04ca147c39f02950a2e1188278851317dc43f42818d561ab453e42758376192c235427388ba18ea136cabf09be2a7a135c5691e61099e6058aac84cb24b44cc81291555098628a85830331097e33182f31b7509765c58d7f17250966165824284af21942834255839a145201bcdfd1bfe32b461c8417006d094e246851f099109461a287fe849b20445c2424b87fe41aa120c5ef0bbd08f62fa82a4845f1ac46e341dd8d260772116c673147908a60348fd4844b19b469f422185e63e92107c6a71e9907ee2fe8c3283f319a46b041f58d5236ba0f0c5f1068107763388954839717c435041c185e239320dfc0591cc906de099813700b620a20dac46f1e0d06ce1c584df0e9d06c624286611b0e128203ac6d501e900360068acf156e06fc0e5807515da06c4575800d159e2adc28d81dd152a07ec64641b1841e01d45768ab703962ba40068acf0a3606c454a845d0a961f347048f0915c21f443da89291cb2121c7d88aa6836324a40d88ac3156e12340068acf00ea2bb433d851b1ef2059c08c41b1841e2adc0d98487036106ce55b8145001a2b3c03a8aed0a363d9c1a28a8483631b3c5534075844a2adc0e5800d159e136433a8d4f00ea2a540d881b480eb06cc03a849903962ba445388a9036e17442e589d301c22b620dac1fb08d506c60e581b083672adc33a800d159e13640e58ae91d9e2b0c24681b5152a07ec0f08e4f1032208422b87bd0fa63804792900107da06cc7298aa7132a067c36b41b5801a2b3c0e58ae90bf211741104075801a2b3c55b84d90cd2072c57488a9036a07d403a81c10ba2172c34581f913a62b642b88667118608a4288854b0f9e353c3f7422994de04bc1a1861f1a9e2a1417a880b08121d8c42a850e83eb06d455b8675001a2b3c26c81cb15d21a6c40f86d51d8a18d20dbc00d159e072c5748ab709b219d434d88190cd217e40fa41b59252072c574800d159e117454a81b503962ba40068acf156e136433a81e110421f4c2a683290a2206da110c00d159e2adc26c86691d9e332c56141f983f22ba20fdc1c100e9072e1108aed03f629bc33e800d159e265455b89290396146c6d48de683f707ec54a822115da1a2457586710cd200345678d4d1442059441c8de7156d07ee0fd8ad9030b1cec0c24227847e32ac6604221841a0884112c8c715d5088655b81cb1152229c0fd8ad90c162b8433f800d159e08844e985c90d3620643348995144206140528a95012e2eec0b242218cd21844170863f0e76256c22b8ea11baa353c746420d85ca256a0fdc1fb03962ada0fdc00d159e2adc0fd8d4d15da28846fa8f1883f7353c510820d15d62adc33a81fb0c162b82106ce5f15c20834340820e841b0834107c68914dd083655b8a850cd600345678a210bfe082c4638aec8417146c1a286b683ff19cc0fd41fd9e221a6a0fdc5c30bfe11aa0fccd490bf2363454a41f582762a120f7c46b0d36193c3ca41ed890a35cc03c41c183822ba20f0c7670d36070457041dd8cd22ba40068acf1a9a07462fc809c8397003456781bf89b624a20dec1c900f506d60ed899481eb17e407a41b395b2352446a400d801a38a457541ad8cda1caa0cec5610b21003600685110cd207446a68aed0ce206f42a981c9036606740d6813f156e077422d84cb03961ddc0da87b2833b067449441bd925206f40d6869902de05f468441bd801a06f40d981d11a9a19a4288813f03a607840e58ab702ae06fc0888777154d072e4ca81cb1585078600681d3037a077655b8157090e12340888aa70eee2b0a0decab709a206b409f81bf037906b6494832b13a60ca453781d1001a06b40ee8075207a3fd20eec1d115da419c00641bf89aa121c0e88aed0ce2003428884cb037e1eca0eac235046e189a0e8c00d0a522b0c55b848d1d9e19a428881b3132a072e54281bb83123c52006c1ad15d23b1400641b5837e2a9a006c00d0376134449484eb156e06d455341bd89d62a9a05ec66d017906ee0e88aeb1cce2654494855903c606ec5538137025229bc4948ab702b6051426b8cb8837706cc2ab800d15da07445758e6714de19f40dd8995039606b457481bd15862adc28f880083a3265400681bb039635340d68ae9144217ec3348cfc839706b45748d4d0d4a2bac33480750b962b646c68a951442071e6c0841e8383172c6c68ad8837f35340d98a0c837b20a422186fc837706ec2908aa68377115c2ab8929156e) (ReplayFast.packedGroup 6 0xf3c2198b7b047213da219c135072e0e9c1ff84a900e6148423f846d08661456347851480bf04d403984a908e2013c1ea83e107b614945bd8239096a017c1e1452589520f6c58c4521869e0d3427a451586360c7411d8153108112a603985210a2a013c03982170952180c25b84c3826a0e5c1d383ff09ee081611c8e1b040912a628a80730d1e12a43a084c31ed612d4332860310d9130e039851509521d0402782170a32182c3478603149e2e0c25a8665092a365c18e8099004a055405f80a5034619a43f788391e32410c2614119939604644e64523924a0cac4e744a98d1e04d41cb83a709520ffc333451580e61454290c34f0a3b04d4306851785ba18fa28ac6630cc21a3c1cac395063514161ac835709e9140e2488666834741740d1897b0b9e26aa27bc3c3084501361d383eb009a12da27ac46d08fe034a278cfdb107113a6353866909cf202c7048f0e899f0e1446d44c396b2173c4f7405f81e2085c02f44c187d63ecc2184499892e1264204803f0a1512fe1f48db31d65120e338867516d2173c4fa44639bca0032187c68f061e16d4333422ba08212ca027c04f00e5089609f891d09ba2a7209fc4d509c6247a027c2e1205e32d402782370d1e04fc10d41eb8922118a09fc02d05e205c2059c1eb045501ce0398f91098601cc2e58ab900e6172c34782371256137424184cf0cd202cc2338ac5027e2bc41a884bf12c21d0a059c1350d1e08dc54386ad155202cc24382250e560ba46a4831b063e185c1a681df00fe400a1c9c487072512fe7a782370d1e04d41a884bf12c23e540df413f891a1a3c09f851f0cc61302267c64d16ed120e03984831f21132e22a8686898b0d4434383650972115416080d289071a4c2e680730b962b4403985cb157201cc2e5866909062a1c57884c5098f17fc51144c582763c62261c6930b9913063388b7b076a132478688e2844b121c11244bf846e04d404ec09d04f1120e30a8482897b18040b6407395b6171c0398ad6862b121c05e407380e61a4c09a83150c3e18841a886870a5e034c0f285cd09730b7c1b2431595661a4c18a85cc88f30d341608364862b01cc18a899115be2b0446c8a80862b1a3c33a846715be264423c8343124a2a8c18a88bf0f4d11f626e84d5128511e611b868f1fea004c4b08099004a14ac284413f8a3e123418d831f068604fc7b3446789d621743bb81b7022604542bc838288c738d465042538a3619a4129445f8bf23cf2129cefb08ce1fba04ec61f1e9e08dc347807d00fe0ffc18d831f06ae077a039c07315b6174423e8a0308be118c4fd86690ba2278c356880b0f761dec3da868f0d2a1a6409a8479047627cc129810d141627e41a886870a6214cc28885b301a602740f689e90cce092c04f83fe88f31a3c2e886950d3211e450583510d0e0c6c18c85111a4a04fc4f983b5099d11e62e8847889471aa4591447d88fa2b6c039848315962a0456f82531565120e7a782370d1e04d41a886870c4216fc7fa831b12c23e5422a81d31c820ffc0699021013e36d223ecadb0b8e01cc5c38b950d5219a42f7869908fa1a341a886872062144416c8d590f8501ce5658adb0ba201cc4f1817b141611e64f982538d2a19a423c417b8c2a280a039cadb0b8e2b2c34a869902f6120c4d689b30af208dc5bd89a3076a146c787883b107e1ed43e982530992133c69e89a9090a04fc4cf871f00e60c62241cacb15b605ec34c8ab315be249428d8da91e1d11f62e386950cd22c845cc8b6308f3146c77d813b08cf18c4748417b8b8e1a6409a8615135a2c84356868d0cd20d4434385110c3a29342fd880b0f861eec0eb8b6306ca043416f817b16f9119611a8d450009118e2e885ef1409117e4d785d112f905261a28fc90a2e06240a44451868a38243b187ff0a221144811445b8a2e1ada228c1831965112e0c4880b0ec6203a223c6170c32034a14cc2991d45111633587dc80db0e14036444383b62372220c1890f7d10fe16f82d901a510f63eb87f11a6910ee3bb8529207206da21cc02506310ab61b082ac886b0d44004841482d730ec0b58d3881df0b94205408781de029200cc019010d0c3600c830c860f0064183430380320c0a0dfc019037d0ab600c82ac84bf006412f418f8032063a0bdc01902f50b6e00c82da829b00640a64433803215ea06ec01901b910b600c8ff0884700647d3441b80321c0220cc0191fa5105e00c894e882b0064750440f80323f32205c0190dd5038600c80e087ff00647cc43f780323502198c01906610a7e00c829e8263006409843f580322f6216ec01905b90f5e00c8e3081a7006406943c580323832019c01900650f0e00c8e06878314a438f433b8a52402c4a4850a844b0cec2c3858d04490efe00c868b0c3e3f4a0d9c38b036619243258c8117ed0ef605080211c650e4e27180bc861723b418587e087230bac33b87f486f703c42ad437988061b9c285436f984203d219ec4030e3e142c24c8198815b04bc1a1833d0caa177a03bc6ab1c3d00967d1815680470efc0568076803300640118133109600941b188d686cf0da41c7435b8c8e194436b4109890e06b2036ce170b2d00960128fe510e901a6176880c804b091403680690032009410a81088697138c09480d8869313c4733434798c231921a0c5111cd50cfe355877a8367)) (q (ReplayFast.packedGroup 6 0x1c4432d83a50b4204d403380e11d1200bc0a68187063e33fc0efc49f07cd061e0b48003026a0534388865b0a420c720b4c00300ce04d4070814d05c2083431f852106ca04dc0f381c5038601e409140ab893e12fa051c6071105019e0338003074a08e40c3406784721a4c03380c308da13cc25f83c7093d019e11c86930006019c10681df014605a404c869309e602ac09b821902ae071450389770b92264a0b4c2390d2613cc0ef8003041a04d473a83cd02d212fc32d85210b320ea40c5831883bf000c2cd865b1982122c11c8135029a377c29081a2815702ac2e482ff03be139447f4169826a05340b4423b8aee08fc00941df969617244f64187841a04d40a685990b42198432d8577030e39ec0d18521069a077c22983e68473000c3068135029a0834008834f084a0ea4475868f042a0c4c18d40678e7625fc32d8661074211c45e18d8d026a0534033823909e639ec1f54239840a0c5a10ec97f0cb619841d08d5308e22f0c6c68ddf1cf6114c6b840559ae20154807842a840b044409980590409061e3318186840b04d42d0859b0762106a0d1cf3b063506461d588611b55062e1898214830f196c0b4c31f063a0c4c7db411987f614f207fc68d06b203ce29786be81c72c5c26e893881af11f44b28b4080e723e449d80971221017e041804b07d5016e02d8b4309ba251202dc4e309aa254a02bd00f167210c2027c4e509b2254a01dc1b70eed000e0018073197a00ea001c073000600ec170863f026a1482001c073000600ec17083650c7e38fc07d81e7019a070c0e481c50d0e0c647c480790c5a08c42848f9f0a72013c25a80b70e76101a027c693026e05a4040804f0282170c423404f859233c2026c6ad094500fe09883648077000c29180378b86173c4e8403580ae32ca001c035026e000a01ac073006a11ec0398035006e04d483b82390a3100de0278073000600d405b813509d641dc02681e51c8a04cc1ff84bf0a0212541804035806a01cc2388073006a000c09b860d0c7e0b94008834f026a00dc73f8430806f1a3c02d84ad07360ffc1ca4035800604dc0398603009e00d402f80031e26182c2d180b71b7200fc03d869901e2085c29a8523059200dc2e78c391b3e32b46fe83cf0076035c0c38df880f712446ad405f809e000c01a8f130d2601ec279805f05060faa03dc073009e085c01a8603000600fc1a780b71e2604d41f5805b098604cc1ff85b30222140201fc073009e182c6cb8003006a033c0398603016e10242558d5b0c16293c6a682c9007d00d603980e30069017e5ae901107d5015e22684911962143201ac51d00e5004609a8056800701cc008847100e6004409a86031bc218fc172860d01a6000c0f1855b0a56062c1de82aa800701cc0088de10c7e0b9409a860d01a60d3c02782170c06000c349868f026a13cc25f83c9199213041d183ff00be0c8c0a9803280230044039847b00e6180c00880030c16013c09a80e3019a01ec28881cf0262293c10b86930102353401a407b80e6180c027801101c6033414a82170d26000c04082050c1603cc0788523059200dc2e78cf11b3e0f7482f807a81e704d403980110a4203cc07f81c5038601e428440ff826a105a079c0730022038c03980110c7a3bba071c1350c1e13d201ac4570cd203c405c81a2802301cc301860b1a9a0044527804f1b2e00d4288803f8cd21fbc41c88e2806b183430780fe8023004403980030c16013c01a82170d26020427980378a6a148c1648df70b1e367a01ac037040a004403986030c16013c1c183e307d60f2c6da8eb30a7a00d400e81d300f2408201bc0730c0600dc6da860b1a9a08140088a4f009e19a409a83eb079600fc6cb84790fde038c1a18e1081c70d941849084807f03cc759801d01e600fc71581e70a1e0d3c03c4037840a0f8c008c0730c16013c008803701c6155c36684bf07963d447c040e3826a155c17a855f0a4e079402bc60f01a500de02780730006004414183850c06293c26883df00ae038c2a98f33006d038e039801107a21a3c30681191a4a183c071834f0635046611d80ff832a038e09a80d303ca156a02bc13500ae14ac293851680af180c2ad803f0a12183424c401180e6182c0c88535002100de7e5852311a6173c6f88902802301cc00181910c0618342068283009e085c30586930906020427982b507920f4c1d9849b00ae004401b83190132055c0e28a07034631bc67780e3182205d44784037826a0d3c1a6821d05ba034c4658c8901fe26fc0eb8118802331fc18780110bc200dc6cf8cad053a376215ac4bf05ca18fa0c8c00300e6182c0278205056a14441c28693090602041c18191097e0ed41e583d30a7a074c0e481cf17e6281c47a8e5d11ed0e0e05f8f1e856b08140018073026a0ad41e58383069e145a1c1c0730006081415a83830c0636d418c809912c2143a1c1c04f19910c262858e130a0d0ad61f482b5092e0dd428342058d26000c279407b98462f9c609829d1375017e2be8204800701cc305805f00060c243a085348007017c039860b009e085c001860300f508e60f283f480f71ddc29a84c30cc21d0a001c05f00e6182c2758535009e0f7c2758135072e0e9c1ff839f00be1a3c28185790706073c04c800306a201ec46985230b9e23ea02fc05f096e04d42548397074e) (ReplayFast.packedGroup 6 0x41e007800303e601144e040e985c2003c106863f089218b47d780cd010b0b840f3836480cf0b8413e8fff04f5011600185c914d900460088a2b0be228b2008c5f50bfe2c22007c0450c1635346c68dd5001a18346c980850cd23a2409a860b00063634212838511d6081c2d1862f048a16142e987eb001e0b84306820d0022038440987ad1f2e1a640b480670362041a007c66914c2260c447888d141e29d404b8671076e1fbc0b6806501d220e415788e3001e1ad2022c215010a0114006815d149e0aac0f4818b04ad07a6194890a83170aac354818b0cd2202c3f8877b0fb61abc3b585650d320ca410e81e90b2a019414282c510be0fb41f98a7f0172144437e8a7c83d3163c0f4421d8c160872155c00314d61aa4305818b0006283c6fa883914d229d47878a6484af000c6f9418b826a11ec275907705ea183c0f28256808b05740c5860b142a00340018a630cd22ab416d876b008a29e20c5c18b042b000c0fdc983065223ca0c5c60b001a1aa40ae8669042a062c50e8a9300ca28741428a8083170854001815d149e00340c5800d0d5219a440581fb0ec6284c10eca9b008a29da10ac003010a0574527800d03161aa40018df30b1e19a419481e985c2374c10e418b8d5219a45308a6b10261eb40208a6482bb1cec042c5a305563a246c6860d0c1610944758d93070a0ea4041815d042a3cb40f480850006062c4dd82b5864e283a0c5c5850c5e0ad4193818a85b728c45aa86ae8317000c5318a651baa353426a818a856b174c3f68669001a25dc43989c51a9a271c04b806f00020fc4093812b0d890aae0f982aa80bf03c402f42ab800627042e78a6a83e70c9c0f942718cea19dc580425f8652249a12bc60d01a508fe29482550d7d0876485841f123508064e081f3865223ea0c5c473090e29920b4c669155a052641a8a78820f065c286406780ce17d4513806b9436286450881491301019e334806b00ce37c450c406b9be229f2033c28508e6194c2b5400783e608fa001c0070d1a000c09a806700d615cc2458d531c96041c1798667023a34ea083c573040101ae0338007000605a407f810700d6084434684cb06a2062c0ea821c84a71984294825680d7001c0338169020e01ac1a8868d0d7e40c429681d5213905a6035806702d2001a11dc6750ce62ad210ec0130049062e34681350439054e0a9831c82d31a3409a83510d0e05a481882e1030f00fc31f4169818203340f384c4820f03fc09a86130c22041c06940df873a1662035c187000e019c001868d046e15c409a82211e9e084a033c00706a2019c0c5806b000e1a3409a8e75042a0ffc0f9831a80d7017406f80070006354c3469031059605a2033c135000e062c033805d00060e641ff868d043201aa0c5c00706a2000c06f8187000e16841d4813507320ffc245868d20620b2c18d40df800e000c12f80df00ba062a035c06b0635062e09a814d0c22062c12940df800e000c3088613026a182c34685990cc60df411d83590a0a037c31f423b8476166212fc007026a000c305859b0cc615dc79d861104a7184c346820d06a21a1c06981d30645087612f831c820f0b6c240863e800f000c003821d020e0e946a98d4d0556077413885c715ce2ad4141825315990a0e1d284eb03e109c6001821d020e0e940038d5305560e946a982b483e304d42d081f1096108e639685a103e3124c24a8212820f08740038271020e2aa42e382831549041e00182711aa60e1408384e303e2171c11c8ab515ce287c24386a70bf611ca11cc21d000608e413841f1820e138c00182711aa60e140038a2315e22ae435381f0850708e40014271843a001c00182710b8e0a0c1558aa4850709c42e38309020e138c6a68ab5001a17bc18a899284e3001c5548007020e2ae400684e30506288c2fa8315132d041e10e8003020e09c42e382e704722a92173c107061e09c42e38003020e354c1c28a1f156a2b9c2fd84d5090e1a9c23942718006041c6a98385000e2aa45118af115721a9c26a81f1890e0e8454b860108e5041e0038309020e0b9c55441078612041c2e38926820f001c5788007157213540068007144617d455c84870612000c10e8ae30506077417b8669020e09c42748ad0820f00342b48a23115622b451a8a97035a38742b584731952011c19a81f1020e0e1c177430f8006087411cc5731aa61a3c11b88c106e6088411c42ff88ba3cf4752863885571a3c11b88c108a6409c17f4271978606d41d0846f07da403c2cc83e704e225b4155801306863862184c21d000e000c34782371182114c813821d00061a3c11b82ff826a412a173c5c715490ad6702800d15c615a45118d4d0cd215ac1428a86855725b42fa891285071a9c3548ba88403084c2168377040108e609a88eb0427392c1098032843b001c10e85d10b9208e4571421d800e087411cc1870006109402e8215026a10941cc805d07fe15c4347831320a102fe06680bf05cd08764ea85c713a1081619589c4830f23ac0014067884a000a003c067197a000c033847b1f2e083410e8007030e06be22a81ae830f378409a80d31bbe078c2458f9b1cea061c2034007841a3e5c09a814d0d1e23ac3068011069e001c18d41878a56156a0b4c0130b31019e001816900ce0e9409a80e1003a392c1e18187040a12d20c3c00302d2)))) (q (q (q (ReplayFast.packedGroup 6 0x19dc530841d14d1090e475873f05c2184c7258242854f122c007425b84b60a9a219c4db14ad04d6268808108f602aa048c18918f502360488135011a10ca20cc285083110ce00588cb10e110b634680cd06b240c2215c0ed01e2157a210c43d11d9107e30e861b01a5107640180f48833062427f4253945e180457e41958922094c0ca44178cd2201a20ac3c50abd0a262468288881b1034582867f16151036340868316d90cce4a68333127d10166a9800e87a30f4451c85f914b50d6e35586ad126d0c865d385f11abd06b60d681090cae0d6a0b0c3211f3d034600280d102c110062f6861d1c910fee346831d1e661afa1fcc4db1cd50fc632e874287df1ab43548b2887c7407c35f41cd833607340e786be87a318042fd8b3a8143369c0298ee3014210a40618d94879f03fc20543b794760eda1abc68d06ae3c2a1e3c6750ce62d8a1ddc56102010cde19b8e7107750f062b185ae84bf097c21443bd8bfe28ba1d4c5f7075217fc26f8a4086f31aac356893709ba2c5213fc6ab03fd089e29483c106f2089a0c1c2eb0cfa19ac35786b710fe1dac28884851bae408a00bc27f0306005a1dbcb350c0229521d9c05301510ec61e5853e824f049c1fc424d849a296c2fb8a528247065c09143ab9bba107405243a98bfe17dc524437d87ce326413e430386061422121c24304ed0bbe5a982ef162504162bf810506f90ac6158846a874717dc2fe8b3a820304042f6435b9636362452342b18d4e33741ad415d82ba0ac21adc35b169d0e761ad80ca8737158c1ccc66b1a8d0e56017840520410e4e24481ac870f1aac3568b1c87072e3c28d8b728497092c5f68032802b08bc00a415d82ba171c2e58b98800b0a4400243819eea1ada1bec4010bd90dde1ef827a86e73bac284433b867617ec2fc85f714650cee19d8a510c022cca19dc5fd0bfe28da0d3c71b034d09362fd85ff1739043e408810f049a144c5bc43358cee03f20b0c88302c105be10484bc82d705ac0bf816f17f90c863038406863f0c3c1b2431383ca102a188c16d08d50c3e06080cd03cd0c3618888ec86130a140e342ff92b22d840ed89a685df0a1452142e78582189a06cc1290b82158c06c4239874a08e216ac47b1ff20b5417a8e6e85c703fc2948039089e102419d802f033108561cf82148493124412483750a190b6e12583fe8197032c235409d846e0272166c67509b211aa037c38500dd048640c881b0fb2048215ec5110ab90a0e26f854e832b1a2c0ca866684bf403c1f241fb8d5207ea124c4911f5632ca11fc285052e325a113c65d0d7d087627a863e842b11bc3968429070214620fdc5f50fdd06ce26f81b2832b197c0ca41d98bee0c8206fc57501bd071e354856a824319ac09040f98bfe03e2065c641019506ee15e822681cb1aa4072405b80b625aa0d0c2491851067e0cf84d509c624d20cfc93309ba2c4203dc07b0812033c09e8034832b199411f900a82bb2e7c2e18ba28257056480484950965041e246851f0375003e007800305b5003e0078107000607a42e88200820f041c0ca800d001e36347498283000607ec6c686a902563d84354812b0cd21dec3d58329123a242c48d8333070a28fc1038065050a2462095ca63122e0e4c5324127859a2d1c2718956820f05742e380031d5e041c7448194820f05742e380031d5e057400685ef0d52172c00186690ef61eac08384111b1a2a8c5658a6b1322227c45084df1566121c41388db0256049c54082e30721041e334815d001a17bc35487ef0f9e171c00181070d32067c4c48983130e263c33b845d1a7a260428881d90429067e00686a90cd217bc3bd87ab033e2a8410e8ab0833f00340e386690bde1aa43bd87ab0342067c5478425099e2a320d0c6690bde1744509845d0342097a0e3c00314d2283c530819f88ba071a083c66902ba00342f786a910161d8c3bd87ab0fde1f3c2e5800315462b2c53589911526137c22e8f3d1a7a14445598107104e04bc0cf834320462a02171c56f0ada1b0216dc15d0b8e3aba162cab309b22b2a157c2af04af095c55042af89be136454e428794d2137c53141d9825e26141a18d42838f00343548669038d068635488130f2e202c3f887630fde200c3e7868b1426286c43c887b112602e40ec851114221afc0568343050e18e48118e9503420fbc21042ab870a1682138c6ad0d522bda12fca1714363a445134215842a266a12bc4df1e89085633488130f5a202c70486b5068608545588acd043b360446d42158cd21e6436a8e9105fe2a3a0f9c5ef13d507a675389d4835f3e4456d4195800605740c5c5cb1be5057600780031d59041e2e58acb15663a4456f40e9826a19747b483c280b30e9c02c84b6810b04cc0198397003100fe688827a801f003c08380e9026a0b84308815d0e22083431f86130cb6105401f8418801f03a4308818b001d0116171895a801f03a40ae8611030a04d41068415001e04dc02280e105c2184c0428365039207141868fc70831063e35686a913c901160018669008a17244e08dd51392353c00689c713861dec243856907210116022832713a10116001804513b90576007815c831711ec09a863f05ba063c0ca416d8ce609c2074c00f01d211ec31f81af1bbd05a631f83e100cd03a6074810682bb000c6f985c304be000c6f985c314d9) (ReplayFast.packedGroup 6 0x73414082352062107c4278899114a21f426e81fe8243079425c40b3820e257a041c02f04a60484041808d0676000c059892f144e2af4153867509ba11ac2758bb881670234017800304a60cec13581210106091417b86690d4e0ccc485832d123623cc3ad80971bea3ad40fc883909a206742d18237191e02cc645419d8d4e06744938829070a416a199c08d005e000c129833b0d4e19a440981f90e3213740be8177151e262c6f78a168243094c046802f0006048217ec0d703f1048619d82251aea09ac0fc8121155a0e2c54d4253805e000c04682530d0e14a43028cbd02a2148a129c02f011a32f400185230542094c6cb847b20ee13ac17a81e505fa13ac7fc847b0d1e119c1d884be85fb1a9c0fc82b9121623ec493820907350ae619584dd1391094e112825284d724945598adf09ba07e211ac3510d1a1a1c0e6861d046a09ac21c41cd846e3fd47ca8f3280a30ae40288740832b0b84817402f805e0ccc046818b83163ab206cc9c9064e2992020c479138900be0468df3066600bc02080919d5a17dc17e868b032a3b24140846b09a20364215891b11e6242c4908919039a025c04842fd9d5a17dc33480831aa236b435381f909a2036448d891711e6242c04b812b123e31ac17e84bb0d6d01061998ead011a37cc3348041044a3b2434d433f812e322a16ac6a71935010640c85f7024211fc1c582ca805f0ccc046802f00820456268833b1be6045421d827f0cd2249c48f8921122e158c19f848d05aa246213fc32909ba299208acdf309a20cec3498dad0d4e036434886a70cd21fbc3bd88390fb604540cec95d1afe249a08ac777105206dc1c2819d02290366334832902fa05dc4c18a0f1b9e2982020c02f06660234275833b1be607e46d6843b02da01041ad846a80830ca45078a6d04fe299a017c225005d00c619484e314c500be199808d1be600bc0b6869b10321ea448f891d0082246a017c329130629c45308a6d01b2298a010c031005e00841fb432385c20024189832306c90cce65e820184020cac6ae43238c221af40048435081e1bb218fc4db08810c56248839485ab19a416a406180c21a72186c2f30a290c26356844a8533113414c420b8cf6082a173c4d706290b5635683908387070c659417b801e18140bd40759032207c03a82ca836719a440c82cb03662a441c58120859704ec53b4151949e00342b282cb05aa31bc10489c51392272c0a889c285ab1084186828514ee0fcc53e42cb9426260450b8a1902a22842078c4d108760892053ca1d152626440068a8108322b02052c1db0355020e04180f101da029c0528741066509ce1688272854f266c04b8a9a853b20a416a4135810e03c431f40a38ae6028c2f640ef89d61052046c8eb011903060068a27025a2a2a046c0c106ba03bc060834f06a20d3424586230b42330439f863f1e7613d41ee808c8183226c09a80c1055d091e81882e7063d04d647580c1091603bc153813509960b2c12382e105390b2e173831f0c4d091e26586870d1a166c1068cc10c26198c79d832303a6210209ac0c109160a9c123873f026a0a76165829c848f122c1538452826b0b3c6a68669146a04d423581f910060d5a09aca350fdd030622788eb0182122c3498135146a091a171c2d1082d091e3498669128e243402d819f034715a418441358b363e5c10682e10aea04d2060c44f01820d74060848b01de068c12384cb058223ac313424789160a9c4758a3503ba11ca0d1c0c101de23ac2cd8cc105c2198c32d81a281830304077824706a21a1c2a98364848f3e5c24580c1054e091c165d07504f9091e51a82528183122c07784811f2e23ac1a8813705c61a3435882f72062386c0e680c1059602946448ced19c6339c66d8ceb198e337c123883089033e5c153848b09020a7613b805f18fe0a72240c48b146a0a9c129407ba09e1ddc414837500f50d5e3398357166d11ce6a6846a8027004c2cd44539baa094a009c1bb0025102629e84090df90a7609b8ddb1b4232bc679829d19d90d5e5c6827317450cce366855a855702dc3a042a99f2a3ccc18c426b8cb6198c1a883572061096e0e98cb284a707e46cb40b19f96365c27688190f522fd425380b10665090e240825283e71aac3568af481e711cc5118601152d03be44d80f314c603bc24580f3048607a415381f309aa29920f9c4831a9e1122077c0f30486270424580f3048629844c18a0f001a17cc35488eb14da19cc153809701fa11f407785f314ca297c142814f0e8e1eac15588da829f096c15440f39136090c1538327138e03cc24581e903e6353c193867708d613544e440f391360c9c12189c7138a122c00685f30d520c9c33b82a701fa11f407980ef89a203ba079c8eb13a200342b486a90cee0a9c33489c91386121c175814f0cb21f943d6800d11d616841c288db156a09ac4e440ef91d611ec7cb859b041a378432d80f30c5a10d400480ee81e711ec22984be81df03cc07744838bde17e457d44818bf617e4514447f827629e223ecd79139911e61938a6088e717e42fd8a128627078c189446d8abe0bd406ec1e501b9113e1d2859f0e5902de05b807a8487090c2274455801a2aa45688a710d520cd2227c44f1136115409fc13f14c51156194813f1239113e24582a71a9e28d4224cec908d510f6334846b0fde)) (q (ReplayFast.packedGroup 6 0x83c48540dd827e042c09a80f90cd60ea414380dd02f60c24136417b94fe137c53c4135821604d209fc00901f2017c3358091026a00c409f8149820224644798309124104fe09f81358ce21a9c07ec10108d50246170847508da02442688ebf101103e608a805f026a05ec08080f901fa063c0fc40fd801a04043358455041e20d450840f9822a040402f840301f2045408086710d4e19ac0fc825701fa05220bdc05f02f6062c0c7c4d110b9062e08a811903f105ee08a8119050e07e209ac11500be040409a8215044a07e209ac115020204d20b7c4d110ba089209ac05f080607e4268904f044904662fb83bc822b0804085c73b00bd03e682780f909a23712053c85d09d6029a080c5f7098d03e62488403029640841c2802d07761642072c47508d9007e1618ee30cc2007c08040dd930226144c18989131e17fc356833481b319ac14087ee814f100c248839f0dfa40340e7811880bf161402f409183c60372041c4eb0539017e02f8a610652246a02fc05f0b86172c00785fd005e19a410b808301223e445388ad11572029c30a8af0814f082c54340918c063aba041ccbd0315017e02f85fd005e081c7548fc480bf00bc10b85fd197a017c01782071f8a024408a405f805e081c2fe82251f890136795800c808315e4211403789b22992017c02f011a010401b8a93143a1804565800315021ab41668ab28083029c01bc02f006e010400182a102160364026802f00820a84041805f006e042c04680030cd203e4072410b8d4e1ab4354800d0c2a2a2a083c6ad123103e600186690fde0b344018a1704e62ae2072c98f15a2417450d82d1012e03e432784bc80bf0a840178041000600dc30582d500be036654882cd151d017e0208003009a020c01b860b05aa0a8406c82cd0262134402f8a171316082419f40d9809a010401780370006023482e8f2b0c060032041c04d138a0234017804d006e0104150808301ca000c33480d913b2275422e8615031e33f206cc00301b10396001866920ba279c4ff897b1fee3cac26889fd01ca185450040e58d4e38dc1c2838b13da20a44f089f7020e27c2041c04d006e182c4ec804100060234017804d006e020c15080d98d4e0b344e44083a0ba3cac30189fc80830134017808d01b207a42e580410bfa11f40418327205a0ad4661880304e5020e04186ad1385020e0f4847d0b9617f404140d9806e182c01b80d90c06003a06cc04d16de1a9c02085fd005e11f4041c2cd01b101d641c880302163a2a01bc04d005e023401b817b010601d4268805f02de1ab45dd8a11130a025c53b4075854203943028075047611aa072c00d1a9e039423586731505020e150905d010627345668a1b1522263c3eb86730ac6025c3f18e7301f104c60fc82b71f8900de026802f011a00dc00182a1026a000c16a813102df136415086690ef61f6c4e48a171a622ad209acad520ba2b34353839a82630a8409881f91dd900de026802f054211f458680370262136406c413183f2326c2354083a0ba2f1c566404d80160134345809d02610136017808d01060b1400581310d0e1444001802f011a020c026833b15962a4c03a81b2809b002c343851106a200bc046808305c218141b28a4f009a075c44a8aca8263020c053c08d1be5020e0b7800b011a020c00786050c2a172c0d7409d86a207343434083801600bc15080830262029c04e86ad0c8e1a6c41087d3026a29da04ec02f0016029c334846b0fde19dc3e7809d1236261c5308d2b1cd5027620e88af013a29c2053c89d15a2029c04e843c82630a843348131032a1a1c288819d00ea1f0c0d981db123501d633486ad0c8e2a1c03a869a836719a423581d10ce62b8a0cec669132e264c03a8766832b19a40b6869b08d6206441086ad0fa60b2c09ac9851232076c4498a8682632a445688acd045a029e3568a7e8107002c30582a1005e002c3348083014e04c4323867302da1fbc49389930d0e1f3c1a04131854211ac35486050019029e170800b005e2a444c7889d1436025c05383510d0e184c3028a7f06ca386c14c800d01da04c41428c931922104c0e540a7805e3b72041c2e10cd2029c04183510d0e18141b285111a9e3d8a041c16d01061a6a053ca91131e2a8456689230ac60d2a005c00b000602340538df2801700bc053800b011a0edc0468b89164e1ab41668b688017002c04680a71525002e33886a7005e0234053800b06760b14235400b8016023405381951be5002e00586710d4e00bc04680a70cd20cec3f7846b10062b2c26c8b6508ba3a2c5b1400b85c20234053813504ee35140058a1c814f029c0b7c02f1d5105460be81770355029e05385c3001e000c046818b05c2180c31f827704fa0eac50f8e0307c23222053c02f014e2b5454d899b0bfa0544578816f03b624ba0b7c66908be224c32387f882a3326c23586731aa2065457340a7854207e2041c669103206cc23f402f805e023412980830006029c34385290676148c0a882810c2a05bc495890b05c623ea0b7c32b057227544e2822d13a1029e6cb86a70a46000c33480a71256242c47d891b11e60b440b740a78cd20cac15c89d5137635d440d81b88107094c017808d01060d4434380ff0a521444090819d014d07fe11a80d2814f029c451841e833b0d4409086870a5203fc34683510d0e) (ReplayFast.packedGroup 6 0xe1c087802680731a3c2bc80251fe9008601c8041069e01241708eef038a01e418c8f8904623e7c010816080930d3c06780cd00fe04843468687006214ec0e981c905223e2477780490bda09bc710840706ea0df2090c0cf019a18aa03fc34f0d1e08dc2bc89610636070401b82bb1a4a38842f64041803600e41c3804101fa043c03f8343069a0484170821c824319ac1d187ef107203ec5c989b912e62de426d8e5a81f708bc730407f81fa03ec03f40fd8996219a03fc10f008201fa013c02708ca258418c8ee1096901fe1d18387004e11944b0831902ae3b8401680d10969009e33587ef107216143308f891dc212d41c2802702ba35fc5724041888e01fc16f8cb4807300e4020831500d701441a780cf09220f3407e831902423bbc02482e1193209bc1be83e9074e12bc1ff812300d504860de81c280a314cc343403980a20d442c28039027a06643bb8741005a0f7c1ae81159ff609f2028c05101f70b841b2863f01f6079a028c5850082014434684cb03d6107c21f807f04f9014607e811506310106248868f046e15e40e08315008238d40288278822b3e242324111846e338412a8ff4821708dc3478ff5039a258404c8508820f40c421682348187030c1fe84690549007e275801e81fb026412d8038812302440ec40f98fca0f02072c66b0bee023a06cc2370d1e007403e83a702e209e43328e2281970bcc08880a6815f2bbc2e08ae4812302443ef409389e23c3a048c7ad0949023e35384e680ef2b4c6a58aaa80db32d416c836103520f2c0c9406b872e0a2c019403989220dca014c3831755009e335905b15c9006e03580270b0a006c014821b09f200ba013c06b10fa17fc01382af0071009e035887d0bfe161400d8029043603240628027000633d4099802f00da07e443388b280db13444314039811e03140498027003600a444c8585043600bc00186750d36206440b87b101b2143401c824b0a220d440f6406b80d617fc08c806b0bfe01b400185850152289c08082a10122118a035c0af044a01b400180af09a2032c03582b909a2161410b802f02321a5c3358f351e56003407280f106f238e41cc80fd10260e1432981250e3223cc03b892080d701b42c28217005e12446e588290eee413c0358385084e06dc1f6800d0abe07840f2835f061a03e2065c06d015e161426880cb003f0e7c00f83b310c5032e268802f00b2086c016803102660fc205ac4910eee08ac08a40af80da000c05a832b019625dc0fc8d970d0e216c4e48511015e270c33a8189091a3cfc27e816302ce069c3e240cb80da000c05481f9157a042c54540b5800602d409881191e6a01b41a884cb01fe3fdc07882dd06260d9205ac003016a13b440c86a711a902d6036892f01530d4426580ff02420f3c0ff406d80da17fc054811880db01b4157806d027e000c083832b02922a8453f80b50d5a032a0a4c6870a221a3426583510cd605242998153138625dc3568e5a82a7144400181cd087e08ec0fe8364820f000c4918107059a247a09fc06d055e01b400181f904ce0e74556406d9d5204fc343851100da000c33582810292263c55f827514fd052614086870a22000c33580b9059a3f14235877b1016115c10386490c961f6c3dd802f0b220e1421483ed09f62aba09fcea9000604fc0fc8ad4827f000c0fc800300da04fc335899b1592076c35582c90f8504fe0fc892e826b248c19589cc815f272c195892080db1614248806d0d1a0d44343853303d600bc1638ee11ab60c7418c82db013e02ba08cc90b065626ea036c49100da134411587770b0a04560db802d0436217401740a7846e3382036c00303f201b40018a271aea206433581fb014e0032036c0030b0a00bc10381eb1c6a19bc10d802d026601b43a0410b8cea4132054c1010e760a8203bc46f085202a41f6809500ee0af40d540fd88d638dc2688f5c81f32744195892681e324ac19589d481bb081448d4037846e1a3c1b28ff51f2a0552018c02d05e208c40b8401f9cda0a4c431401181a60d640a940098012172c08a8eac8013007c0088009006e36b40188ea880bf1cec100403180be03c401880dd0c2a085206ec281065219dc75689211232247c49382eb051100de112801f8022007c00685f11a9e19dc23540318646080200fc0110cee00dc018869b10421f4c40c805f0cd6040406c81ef0276100c1c28a7f1ca2007c22c40318c0a00c201bc05f006218140088227050219dc07e4031801236b2008c03700620042035c403209d004606e801100d6185418886ad14bd00462c280110bee181453840dd801229d2035c271089100de02f806b006e0854112403780d629bc2f8803703e61122035c10b006e07cc0048dad0c0a185408c8310806f017c0b78009006e29bc2f8827100be36b42948d1708ee0efc188403780be089c6d64031806e29a2004c06b01f2002401886b10cd60b24353869307020d1453f82cd14f501ae018800901f217fc0354031801200c43538a69059a2992018c5ff141d0026018805f042a0374268805f01f219ac00480e5026a0ca40a4413581ba042e13f891681bb00c402f821502160ca419384ed1032017c07c86a70012037433580910291042e018805f042a080402f80090ce21a9c048811908d503766fa89ba8063080409a803101ba017c39d800d1d5a))) (q (q (ReplayFast.packedGroup 6 0x2f0c4bf80df0432198432d841b0452015201cc689002a2b7201bc0110d12005456e8abb15a605340138af30a36001c78c87a909e6020409b826519e22f140de803919a1001e744889b0e22086432d8006804f1a341a8868700320aa479d842511d60864198401d95de17ec51240118022009c00a806b003a2b2a008c027006e013400880450d12000c3348ad5159a1a9c028880b03f238242688081074a35fc41482c880a32b442fd8a1a806f009c00a8aca804f009c0358027009a009c3468011002a0d443438037039a0f1a01bc0110006005456d8a1d15662a042fd84d92099009e013801d004e00440018045006e07745788abd15ce136434d88190fee030440c87a91aa60e141d083a511b60dbc597404f8d36207c36a8336806f004401380450006013c55c8037142d013e0018d56808b1a3c7a78d8d118608dc2b8808f011900de35386690bf607e43f78075009d009e00a801100062b7c6ab8ab2802300443448ad280230144344801515ba053407080270d1a184c30880450021009e344801515ba014400ec0e1003a392c10682e10e7601b401b8365004e079c0de8d530146065c181403785c200da028c07f00a20136346835109960384026814d1c9600747ca83070ae60752028c07f0d1200546cd8b67049a00541a886870996144459289b10d5a04ec40587cf0f7604345bf8051087e0d940eb854d09b625a2047c0a70636084c08e86c2800b001423282c104f5021634788c3046e15c4828407f80fe1a245778af315763c3c55d892d09b6146c5128839107e1fdc3e98d3d15320e842cc8d530ac2020e0068fa1048101fe3448d9b049a00545b3808f174100ce72583af01be00ca03dc1190bea0032036cf9d1c3501ae30982e106a2061c343404d89961a1c1a8804d01f9014e3f9812c809b38b40e98fc11ddd01263368aa880831a9c3558b808037086c7fd8e22802b1a2400d88b10d12005400d804113ae012402685c504c609a45128ae50bfe182c301800d1f422a242b2823d0e8e1d143ed87f10b2a178c1c283ed010640dc830404d8082013400d8689002a275c51282090b0a085c5448053001a3e84185824f026e099466b8d4519a9014e344801b15560054512892d1332180c4eb8ae51a621f7c3d686e915750136344801b1332012451285ff002a275c020804d001a3e842b290550fae1f843f8874b0bc6053c1f68095012e347c54c404d80a6012600d8689002a275c49680410cd601342e28a2515ca17fc3058af315a6266435387ef00910136020801b0d1200544eb8a2504120134344801b15121ab44cc8a2515a624b43028af31bea01263e7804880a7010423d84eb08d901262198aba8083006c3448aef002a275c2fb85850b9a19ac51282d1151204ec69940318d4e36dc0b98108800f05c473c8007063a03340ab40299e6a242a00cc02d05e20fea00ac01b20de006465e801480331a2400d801501520064169801b0b0a0934010caab125a26641738aba8033161402080150d1202a400d8585049a19ac169877b0fde1f6c3f3883915ca02bc5798bc7186a08bc0d083c0802b005400d80190d12008439d826507de2b4c5558d4b0b0a0a8c83081428033008400a801b00521a3c04e868904ca04dc3358585010213cc1f7868f064200c400c829719c6042c17783430359006629a80188053014c3114021804200a417083651dde0d3410e403992962d340ed89a080530054344801b09e6099409b80810042334417f8bbd0d1202042c2824d02122aaa010c01500420c3c01c82e10c0a06f402480290d1213cc00d8265026e02041708ce70c5e091417b8ceb01da0acc00080db05ae1d443ae832e80931c7c19e835f038a01e201cce3f061e075c00a8689010213cc09b801b04ca2ef401080390d1a1a1c02882ad0062144414f829115de0a6c46e8a4a807338fc187862b0d1e08dc2bc8f4f20a20ffc03e8cb500da0d847fa4021802a006c34484f30102161409b8265177a006429a8605049a0e4c55540198d0e043c67840158d12008400a873b05c2161400c803906a2132c3438e2d06c900e61708027006f0d34014c34f0439009e170803706ca0c3c71f862c80330b8403d82ab06ee0f7c1188114802b008400d80270032006c00a868d06a2041a00ac58506420fbc33588130fde1f4c41c801509220b1c6ad83ed10be2e3c4b78b7300520fe44da4019804e1a3c018839f01b202140658018804f0fbc01380490072014e34683510996091a01cc585064219ac3f78839007101262c280419e9e1a3c018823701b20f0c019821b019609e425983df0969009e2c284910556092404c8111004e1a340288260804f0aac1248099022202dc03d858506420fbc33587ef072e0f7c41c806b081238fc469802712c63c3c4ac4015802a2bca01cc10f04ba00544b98bad16f22cf426d81d0804f29745d58bad03ea2e92010c01b00421cec013834f051e0e1c2c280390d1a1a1c082824d0a22074c03c831d07fe0eb406a822b00a6134421884570cd602e4569403982420d3c347823712c23e5406c8d98804f1cec1478387004e0d0c1a880390cd6010441c883f0fde1f4c2fb8b9112e22eb45ba8433136d010608780fb172626e44b98bad16f2136c22140398af21a3c11b90510cca08846cc809f088d009e14780fd00720a3c1cf8585049a) (ReplayFast.packedGroup 6 0x1a7c03a801f006600ec0028079001e3ab40b6800d009e29b201dc1db074216646a98d8d01be0c5c0c8811301421344659851114e605b40078da4806f00bc036873b003d00be0018916802338a400880011259004600180090076004400088f30006002401d802f1bba246448d869300b6242c04b82110006245c35680371b5a0114007823f00190116485891b0cd215cc6a9805f080100de30086691069007e0018201184e000c10089d68003014c7148a2500de014c7148abb064a275c0008075003e2aac13281370dd2341c3d58037008a2a6201bc5111ada22c423b83bf15e61a9c39d81b915dd007e00f806f00a638a455d814500ea000c54c8097006e021c025800309a205f40bf812b17c6317c45d8361068d00de714806f00a601d419289d71576051454486ad1532180404b8003006e01ec268815102561c6c5db86ae80f700dc54c80970006012e275812b18d100de025803680df014c03d405f87da01ba029c0011c5201d400180090652014c535813700be23ac6c68a0f14c2377404540538652000c004820114d6224411c400180060004029807f001229ac44880810472298a040c0530002000c03f8a6514da09fc71480750dd21eb44108767197a3ab203fc00100f738a403cc00314e5014e0008e290006080453940019c520ca419289d71c52000c194840d00ea2aec0a280531556099409b84870dd2135c68387a70f5e14443d8870b0e3613341da807900ce2b945778a2500f62a6404b81ab0002075c1bd407b9576121c237801107ce2b741c2809080f30ca403a80710302075c5128eff0002025c6b78a9880a70ca47148abb028a22c4572800309d608e465e812b15ba009c5778bc10bee158c69c816b02ee01f465d8053070a111203ac0750652266203ac003130501ce0018a0e80bf04a4531405b8006080449640299256000c48b805f1cbe01b449389251eb20b84014821711f61714111805a80bf000c02f892c80db1a7c32d897e80d718fc72385991e5e0dfc0ef4027a0c6009a02dd0071b09016617081690d49015e5ed901f1e36142200ac5f5050a0bac00a40558dca16dc0df4053826e04cc08b84b080a319ac2fb880a802f19f41a286b510721d9481f8017101d01062f781c68077000c6f940398a362ebc7874035924a249c2e0892a8057135c2698922804f02bc56e402583b6153a010cfdd057d006633e8e090fc630d417d83c0802b0d1408f4005800a0a1c57f84e1160d004e00180088017121c33c851b09a63c3c0498f79107220ec41f87a90f6a1f4c5e284c90a9a011c41283b90111001e269851b090e3c3c7bc8839107e1ea43e9815f1a19001614389308007000c00386890016000c00282370d1e23042b8828d0192031c06280bb10823fd41a8862905c231c431f40078006001c344800b90ee22c4195884e800f001c0018005051a032406380c501760d44343862705c218fc0158364800f000c002828d0192031c3164005802a228c001c007000603fc009801501520d4434380190a45000e0128013000a002c01782191b2e04640018021004d00960098005004a001a013c6710d4e11ac30080dc804b365c33886a7002a148c0018fc3044a02c423583851aa601ea005c01500260014291818500150086268803b0449002e0028013004200bc10c811901e217ec6cb86710d4e00542918003000e11ac268802f044a1cf402c8132800b001c65e8013004200d40038027004a000c3498669010a07740028d4d008100160058211000615cc6a98465000a0f7c1ee83d30aae1444112813719e637ec6e082671aca050201ac007002600840138239004b002c6ee82070006005456f833b0ce200945518137108e000415884e300e5009e00980210016009c10880030d2619a458f8035010a077401c8041946a11ac3cc8127122a067c02d8053128d00e62b980d11aa500d60038013004208e4013c003002a2b7c020833b03f219a400a8ab301c6137405988f88043001c008801500262b7c3538adb143a17ec55980211546211c06b848700a202f44c8402180260084003802589d602d2010c0210022001a010c013000e005456d8015143a17ec56f800305fa11bc2758519042a0bd4061853e8027001c01c8027002603fc1a8868700331a3400c82a91e7616cc012859b03ee0c72009c0130d1e00e401388eb084a08640a68fbb0661004e0138055000e00e40098021006a3e5c172847b0376156c1fa8b5707ad00d602a80070026221c010c01d15e61a9c0104013800e00d483b8035000e009c01c8013069a0d3c077401386ca02fc1b28013037608647d64035800e07940f18039004e015c1a680d3074a1cf427583c50dde04f401a85191cde0f9202bc1e3074a1cf43968ee100f101561a4800680a304244a84039800e00541a48adc804f009c1708f97000d00466c68010804f001c01c823901520214344801107a21a2413281370022009c52e89b9167a011604b80011dfe021c01bcddd04f9009e35386890041004623781b50742015a003c0370006004434480150a4604d475480271b2e13b440c88210f521f4c02880f1029a08340228007011a3f2c2798e750432301467981b117ba02ac22b87e91c2a0a0c657851b02e6069447b40519d52000c6cb86710d4e3bcc08c404d925a26641328097014901162388d8d0742)) (q (ReplayFast.packedGroup 6 0x2b7400b8a990c022a241a28ff30c8635b400a87110ae6003200bcd8d0e7600bc572400180022bbc03a801d0c062b940018a7300362bcc5448345144a17fc33586a70896060c5634001800629cc00d8af315120d1451285ff0cd619f4353801715320004569845b19ca2b1c028871908a2013200bc01d000629cc00d8af3144a2a241a285ff0cd619f40008ad308b6005c563401d800629cc00d8af315120d141758a250bfe00347de8565023d006e0018a730012008c0108ae5144a007430a8e1b1f42003400d8027038e016c5e540279512009c32186530d5e1e64409876b0fe61edc05685111cb22aea00dc023003600845728615001a000c5398a8905d628947d0801d004e15c4000800915de075c0168343025e1444475859900ea081c02986430f86019403b839f153100b61018643023d008e00488b1000629cc1708a250c0a3e84305806700462aec793814509b61814309863f052a0f8468c402385c20d9431f835501ee102a00dc02100362b943458003200a0f8a00dc00506522bbc56e80231b3600845728009003600b45798abb065217dc0a284db1512009c03a81db17d61f0c31985111a0a0d74097402d800a0ca40048abb09b6146c5448251107e1f4c7358074803700141948aef15ba17dc6cd801b1576002426d80050652012c54440278d5a2a2200dc00506522bbc011863315ba17dc6cd802115ca002445880111576051426d801b155613cc0188d2115e61a2c156401b801200141948abb09b60514577845d1532008c319845715ba0e7c013858f0036343c1f58e471a41009e1b18d1c80370014194800915de117454c8023073e2aec26d8683028a18cc22b81d700422b94458801b07ce0ed41e48027005a12d43a08485158e046c266402d89560152013c00304f208cc5ff401b873e136c0eb88b100e201f41ec80e9096a04940c087091c123c3c579868b055a3da400d8d0a8047366c002832900422b9419280090006009c54c802d093a00cc55d8f27028a136c69c839f1a52008c69b803707b234b40c683690f0e1dfc1c78043008e31ac7828cba806f051469b8d291a722f04341849d064a2ff41f38175013600f41da8cbb0db612ac3bf838f091e0db426687b3101a0ba417c83011a25008e1f083d517fa34b401e836906ce1df43c187850dc6008a019c027005a00141948abb028a2a640048003073e00cc02d8d088067402478d84b4805b00440028329000600b403b8abb1e4e13cc7a5402d800a0ca4004807504ca04dc6694027800a0ca40168aef15ba17dc6cd802700662f3c3f7403380b60022013c009000a0ca4577845d0f9e016c013854e805b0024002832915de075c01688930f9e00141948aef15ba17dc6cd813b151100b600283290012009e26d8aba804300141948aef0b4600bc579802d004e00141948a8900420014194800900062aec0a2807503b60c7c6848057158d0086002832915122b742fb8d9b0d0200cc1aa81c50042087c09d80f88067168c001801100660d4c1b09049007d00ce0eb80050652000c5128a890d5a366c004801100662aec793814509b6346c693845f1a723e8419c8a9909e634041cf814b033500ce00280031c06056c010402d800a0ca40178af315de00740048005065200dc0018a250b4622c454486ad05d600ec0068fa10ad204b408f87fd0fee0d0c17d87d31006014c0278041005a2a6422e8639059e0d940f881d709a2224a016c033178600b4794825917a1014e1d2804f9ada010201dc5730916354c4bf8401070a0e9454c83ed1ada0dc201bc03b059e18dc0028329001201d454481db0d5a00da01dc0050b460024194800315121ab4725807503b600dc07a86351532115c1d0843104b23bfc13d40378d02200c40287ef0fce190c5e685af06be0bec5ef402f800a0ca4577802f186a20ec41e87e70daa00ec027803715b9013e3408bb10bee0f0410380eb0c6d00de002832915de20f436a800901ea2a6441c87f712fe00dc2b08083144900ee002832915de168c0178c3510721fdc0138037001a3ef40314037907e1f4c41c87a9000a0ca400480110ae6354c4bf8385074a2a645558077112605cc253402f800a0ca41a28a8880130014008800912460ca45694009800a00440018923064a273472f86a5007600444918ab10d4a231c56a86a715a2286c2fd800905ce263a002c01100060014534400989de2a82002c005009e00242ff80728013000c532802f000a00dc004804f0cd61a9426886a70006146c02980311cb62672029ce550011013e0018a6a801300140048078806f0014001803714e6002600180091be5011672f805880770b840b44037918e0112002c03b000a1a7c352865b07b61662002c03b08ae001401780370006283c3008a7309ca19a4027403b805e001401d801f112e014a02dc1db00e9014e01b800314e629c433484e508ba17e4027ca5f00972fac03a403b805e000c34f86a500c2196c01d859b0b3218fc02e83df05c2086409c815906c6234a022c00314e900ee35284d100c200140178003007601140bc816702e6012c001803708ba29c2025cbf120122fe2022c8c7000629d4001804b04860112025c66d14c5011635387ef1b6e1f3c57c8893160500ee352869f0cb60f7c2cc403780062982002c037005e0044001842f074236346a985990cb6) (ReplayFast.packedGroup 5 0x2c0018005065200040098045000a0ca400086a5000e1a7c463865b12fe03cc00884ef000a0ca400086a509a200240068abd153a285c54786a70cda117400780251315003e0b287ce801b0024002832900021a942688015001a146c007400d944e2ab433680170fa60034545401780121174002832900021a942688025133500560048a9b151a19b40184011801200141948001118e2bc455c86a509a203cc277804900622aa2003c005065200044638005000e2b6c335832900021a94268800915e22ae42778aa9020200c2003c005065200043528011002a2b7c5598009000a0ca4000800709de2a8a00ac0050652231c0004011800a0ca400088c70bee001419480011cbe1a9400a84ef002e00640088ab4803303940044017826e2ab4605899b157a2efc17340158bee19ac00480050652000435284d11cbe17042778ab515ce00c45524013800a0ca400086a50012004c4bb84ef138e2724683851b118e2762009c32500090046353801900a10036356800c801f002426d845d001e19142fc86510171003e26d88bc801b17ec409400b801e2494005800d00c224b2006c00d001e249400a80288017002c00680290822004426880171c4e24b2008c00d1b1a40ec00588c7124e0034014892d0ece206448585fb003500360068925001f002c0098010801b003c495801d125a19a448d800b0c16249c48586010c0a00340d18918803b231c005400f8016003c008c8c71259003e008800b003a003c2e38615124d002e00f892f0022002a00fc92f1caa24b4009892500220e9480a8ea9080a3232005c91d2076248c358891f202a00ac243800b003e249401084a10f523c62010c62f090e19ec353884d10920e241c6838b1e321ea478780391ef22f1441d883f02061ed43e98fdf0a9a10dc07384610f3e3b3436488250ace01a200fc91f1e321ea446d8385084a168403584570071002e4958021123a247c01586b1202a40ec491800b0026007c496400b8822121c33d86a7109a21244928d8d074225fc4938d530ac23c24006809300163de441c85ef1c16051c3d4880d06d62f1417680470d81008648e891f0056248c48d845d0071007e2c2891d2076248c35886a7123e405433d802b090e397c3448927006a245c2b18f091ef220e441d880d0fce0c141e0401d9236248c22e88f3011a17e43348ddd1216025c5dd8cfc803704ec48c40179236005600a8d8d124e19cc00b869b103e1b541d08d53066e003200bc84f09a20e846c68ea9044a11bc21882391f66097a00ac5c70b96249c6c689248003007c0018a7300362bcc33e8a250002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31290 : (runProg 6 (evenMask 217) (s31290,get4 s31290 0) p31290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 20] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h46 h64 h76 h94 h96 h100 h107 h116 h119
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u55 := (R u119 Z2825 119)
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
  have good : Claims4 f s31290 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),Z5177,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1903,Z6779,Z1903,Z1903⟩,(R u62 Z2792 62)⟩,⟨⟨(R Z188 u76 76),(R Z4216 u86 86),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1025,(R (R (R Z5334 u26 26) u90 90) u93 93),Z1025,Z1025⟩,⟨Z2076,Z6937,Z2076,Z2076⟩,(R u57 Z3033 57)⟩,⟨⟨Z387,(R (R Z4759 u76 76) u107 107),Z387,Z387⟩,⟨(R u28 Z1350 28),(R Z5476 u107 107),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R Z2320 u46 46),(R Z7186 u116 116),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3425⟩,⟨⟨Z568,(R (R (R (R Z4921 u26 26) u78 78) u86 86) u90 90),Z568,Z568⟩,⟨(R u65 Z1703 65),Z5827,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2551 121),Z7496,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,(R (R (R Z5204 u26 26) u86 86) u90 90),Z924,Z924⟩,⟨(R Z1948 u46 46),Z6823,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u119 Z2869 119)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4291 u26 26) u90 90),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1088,(R (R Z5375 u26 26) u90 90),Z1088,Z1088⟩,⟨(R Z2157 u46 46),Z7010,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4791 u26 26) u76 76) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1392 u92 92),(R Z5572 u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2415,Z7244,Z2415,Z2415⟩,Z3471⟩,⟨⟨Z654,(R Z5019 u78 78),Z654,Z654⟩,⟨(R u100 Z1750 100),Z5862,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7562 u116 116),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3914,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z968,(R Z5274 u86 86),Z968,Z968⟩,⟨(R Z1998 u55 55),Z6885,(R Z1998 u55 55),(R Z1998 u55 55)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u71 Z321 71),Z4356,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R Z5391 u26 26) u90 90),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2204,Z7056,Z2204,Z2204⟩,Z3317⟩,⟨⟨Z499,(R Z4861 u76 76),Z499,Z499⟩,⟨(R Z1472 u30 30),(R Z5755 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2454,Z7298,Z2454,Z2454⟩,Z3522⟩,⟨⟨(R u7 Z725 7),(R (R Z5073 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1789 u36 36),(R Z6227 u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2667,(R Z7628 u116 116),Z2667,Z2667⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4049 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z984 28),(R (R Z5316 u26 26) u90 90),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z2053 u36 36),Z6904,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z340 7),Z4628,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1226 96),(R (R Z5408 u26 26) u90 90),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2255,Z7112,Z2255,Z2255⟩,Z3357⟩,⟨⟨Z548,(R Z4882 u76 76),Z548,Z548⟩,⟨(R u96 Z1640 96),(R Z5800 u107 107),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2507,(R Z7386 u116 116),Z2507,Z2507⟩,Z3586⟩,⟨⟨(R Z783 u32 32),(R Z5108 u93 93),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1862 100),Z6713,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2743 u55 55),Z7712,(R Z2743 u55 55),(R Z2743 u55 55)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3830,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z877,Z5181,Z877,Z877⟩,⟨Z1920,Z6793,Z1920,Z1920⟩,(R u119 Z2855 119)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4240 u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,(R (R (R Z5338 u26 26) u90 90) u93 93),Z1044,Z1044⟩,⟨(R u57 Z2089 57),Z6955,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u1 Z398 1),(R Z4765 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1359,Z5495,Z1359,Z1359⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7200 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3432⟩,⟨⟨Z609,(R (R (R Z4942 u26 26) u78 78) u90 90),Z609,Z609⟩,⟨Z1720,Z5842,Z1720,Z1720⟩,⟨Z2563,Z7508,Z2563,Z2563⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,(R Z5211 u86 86),Z940,Z940⟩,⟨(R (R Z1971 u110 110) u118 118),Z6850,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u119 Z2875 119)⟩,⟨⟨(R u7 Z304 7),(R (R Z4300 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1101 u30 30),(R (R Z5379 u26 26) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2164,Z7024,Z2164,Z2164⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z453,(R (R (R Z4795 u26 26) u76 76) u90 90),Z453,Z453⟩,⟨(R u28 Z1404 28),(R Z5582 u93 93),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2430,(R Z7270 u116 116),Z2430,Z2430⟩,Z3489⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5030 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u100 Z1754 100),Z5870,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2623,Z7582,Z2623,Z2623⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z3985 u26 26) u76 76) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z972 28),(R Z5295 u86 86),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u119 (R u71 Z2013 71) 119),Z6889,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z326 71),Z4524,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R (R Z5396 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2210,Z7068,Z2210,Z2210⟩,Z3321⟩,⟨⟨Z514,(R Z4865 u76 76),Z514,Z514⟩,⟨(R Z1578 u32 32),(R Z5759 u107 107),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2472,Z7320,Z2472,Z2472⟩,Z3531⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5079 u26 26) u90 90) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1794 100),Z6281,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2675,(R Z7641 u116 116),Z2675,Z2675⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4064 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z988 28),(R (R Z5320 u26 26) u90 90),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2058,Z6913,Z2058,Z2058⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z344 7),Z4672,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,(R (R Z5412 u26 26) u90 90),Z1235,Z1235⟩,⟨(R Z2267 u36 36),Z7139,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3375⟩,⟨⟨Z553,(R Z4892 u76 76),Z553,Z553⟩,⟨(R u1 Z1663 1),(R Z5806 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),Z7417,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3594⟩,⟨⟨Z811,Z5142,Z811,Z811⟩,⟨(R (R u100 Z1869 100) u116 116),Z6731,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R u119 Z2761 119),(R Z7721 u116 116),(R u119 Z2761 119),(R u119 Z2761 119)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3839,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z894,(R (R (R (R Z5194 u26 26) u86 86) u90 90) u93 93),Z894,Z894⟩,⟨Z1924,Z6802,Z1924,Z1924⟩,(R u119 Z2859 119)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4256 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5366 u26 26) u90 90),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2115 121),Z6976,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z3069 u107 107)⟩,⟨⟨(R u65 Z415 65),(R (R Z4778 u76 76) u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,(R (R Z5542 u93 93) u107 107),Z1384,Z1384⟩,⟨Z2401,Z7221,Z2401,Z2401⟩,Z3445⟩,⟨⟨Z621,(R (R (R Z4946 u26 26) u78 78) u90 90),Z621,Z621⟩,⟨(R Z1735 u36 36),Z5850,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2581,(R Z7520 u116 116),Z2581,Z2581⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3878,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z945,(R Z5258 u86 86),Z945,Z945⟩,⟨(R (R Z1976 u110 110) u118 118),Z6870,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2890⟩,⟨⟨(R u7 Z310 7),(R (R Z4308 u26 26) u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7037,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3211⟩,⟨⟨(R Z464 u26 26),(R Z4811 u76 76),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R u28 (R Z1417 u26 26) 28) u32 32),Z5739,(R (R u28 (R Z1417 u26 26) 28) u32 32),(R (R u28 (R Z1417 u26 26) 28) u32 32)⟩,⟨Z2441,Z7279,Z2441,Z2441⟩,Z3500⟩,⟨⟨(R u7 Z710 7),(R Z5045 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1758,Z6007,Z1758,Z1758⟩,⟨(R u119 Z2651 119),(R Z7603 u116 116),(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3990 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z976,(R Z5300 u86 86),Z976,Z976⟩,⟨(R u71 Z2021 71),Z6894,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z332 71),Z4568,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1195,(R (R Z5400 u26 26) u90 90),Z1195,Z1195⟩,⟨Z2242,Z7078,Z2242,Z2242⟩,Z3326⟩,⟨⟨Z519,(R (R Z4870 u76 76) u107 107),Z519,Z519⟩,⟨(R u96 Z1586 96),Z5781,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2485,Z7337,Z2485,Z2485⟩,Z3547⟩,⟨⟨(R u71 Z748 71),(R (R Z5083 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1846 100),Z6401,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2684,Z7673,Z2684,Z2684⟩,Z3760⟩⟩,⟨⟨⟨Z141,(R Z4124 u86 86),Z141,Z141⟩,⟨Z999,(R (R Z5324 u26 26) u90 90),Z999,Z999⟩,⟨(R u100 Z2068 100),Z6920,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z364 71),(R (R Z4733 u76 76) u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),(R (R Z5416 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u100 Z2285 100),Z7167,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3384⟩,⟨⟨Z557,(R Z4901 u76 76),Z557,Z557⟩,⟨Z1680,(R Z5811 u107 107),Z1680,Z1680⟩,⟨(R u121 Z2535 121),Z7455,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3609⟩,⟨⟨(R u1 Z828 1),(R Z5158 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1877,Z6743,Z1877,Z1877⟩,⟨(R u62 Z2777 62),Z7783,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z913 u86 86),(R (R (R Z5200 u26 26) u86 86) u90 90),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1931,Z6812,Z1931,Z1931⟩,(R u119 Z2864 119)⟩,⟨⟨Z268,(R (R (R Z4280 u26 26) u90 90) u107 107),Z268,Z268⟩,⟨Z1077,(R (R Z5371 u26 26) u90 90),Z1077,Z1077⟩,⟨(R u121 Z2128 121),Z6986,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u28 Z3091 28)⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4785 u26 26) u76 76) u90 90) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1388 u92 92),(R (R Z5556 u93 93) u107 107),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2406,Z7234,Z2406,Z2406⟩,Z3456⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R Z4950 u26 26) u78 78) u90 90),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u100 Z1741 100),Z5856,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7554,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,(R Z5266 u86 86),Z958,Z958⟩,⟨(R u7 Z1986 7),Z6878,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2902 u55 55) u64 64)⟩,⟨⟨(R u7 Z317 7),(R Z4336 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5387 u26 26) u90 90) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2194,Z7049,Z2194,Z2194⟩,(R u119 Z3254 119)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4820 u76 76) u93 93),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1461,Z5747,Z1461,Z1461⟩,⟨(R Z2450 u107 107),(R Z7288 u116 116),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3506⟩,⟨⟨(R u7 Z719 7),(R Z5056 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1779,Z6087,Z1779,Z1779⟩,⟨(R u119 Z2657 119),Z7619,(R u119 Z2657 119),(R u119 Z2657 119)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4032 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z980,(R Z5308 u86 86),Z980,Z980⟩,⟨Z2033,Z6898,Z2033,Z2033⟩,(R u57 Z2948 57)⟩,⟨⟨(R u7 Z336 7),(R Z4596 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u96 Z1213 96),(R (R Z5404 u26 26) u90 90),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2248,Z7089,Z2248,Z2248⟩,Z3351⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4874 u76 76) u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1598,(R Z5790 u107 107),Z1598,Z1598⟩,⟨(R (R Z2503 u110 110) u128 128),Z7377,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3559⟩,⟨⟨Z762,(R (R Z5087 u26 26) u90 90),Z762,Z762⟩,⟨(R u100 Z1853 100),Z6511,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2729,Z7682,Z2729,Z2729⟩,Z3776⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z4189 u26 26) u86 86) u90 90),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R (R Z5330 u26 26) u90 90) u93 93),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2072,Z6929,Z2072,Z2072⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z368 71),(R (R Z4745 u76 76) u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1343 28),(R Z5455 u107 107),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2313,Z7175,Z2313,Z2313⟩,Z3390⟩,⟨⟨(R u28 Z563 28),(R (R Z4907 u78 78) u93 93),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u65 Z1695 65),(R Z5816 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2544 121),Z7476,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3620⟩,⟨⟨(R u65 Z847 65),Z5166,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1898,Z6759,Z1898,Z1898⟩,⟨(R u62 Z2786 62),Z7827,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),Z5178,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1905,Z6780,Z1905,Z1905⟩,(R u119 Z2852 119)⟩,⟨⟨Z194,(R (R Z4220 u86 86) u107 107),Z194,Z194⟩,⟨Z1028,(R (R (R Z5335 u26 26) u90 90) u93 93),Z1028,Z1028⟩,⟨Z2080,Z6940,Z2080,Z2080⟩,(R u57 Z3034 57)⟩,⟨⟨(R u1 Z389 1),(R Z4760 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1352,(R Z5478 u107 107),Z1352,Z1352⟩,⟨Z2332,Z7190,Z2332,Z2332⟩,Z3427⟩,⟨⟨Z599,(R (R (R Z4937 u26 26) u78 78) u90 90),Z599,Z599⟩,⟨(R u65 Z1704 65),Z5834,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2556,Z7498,Z2556,Z2556⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,(R (R (R Z5205 u26 26) u86 86) u90 90),Z926,Z926⟩,⟨(R Z1949 u46 46),Z6826,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u119 Z2872 119)⟩,⟨⟨(R Z295 u78 78),(R (R Z4292 u26 26) u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1092,(R (R Z5376 u26 26) u90 90),Z1092,Z1092⟩,⟨(R Z2159 u46 46),Z7016,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R (R (R Z3121 u92 92) u116 116) u122 122)⟩,⟨⟨Z436,(R (R (R Z4792 u26 26) u76 76) u90 90),Z436,Z436⟩,⟨Z1393,(R Z5573 u93 93),Z1393,Z1393⟩,⟨Z2423,Z7259,Z2423,Z2423⟩,Z3472⟩,⟨⟨Z657,(R (R Z5023 u78 78) u107 107),Z657,Z657⟩,⟨(R u100 Z1751 100),Z5867,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2613,(R Z7564 u116 116),Z2613,Z2613⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3976 u76 76) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,(R Z5275 u86 86),Z969,Z969⟩,⟨(R u71 Z2007 71),Z6886,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u71 Z322 71),Z4364,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R (R Z5393 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2206,Z7059,Z2206,Z2206⟩,Z3318⟩,⟨⟨Z500,(R Z4862 u76 76),Z500,Z500⟩,⟨Z1553,(R Z5756 u107 107),Z1553,Z1553⟩,⟨Z2459,Z7301,Z2459,Z2459⟩,Z3524⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5074 u26 26) u90 90) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1790 u36 36),Z6245,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2668,(R Z7630 u116 116),Z2668,Z2668⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4052 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z985 28),(R (R Z5317 u26 26) u90 90),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z2055 u36 36),Z6905,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z341 7),Z4636,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1227,(R (R Z5409 u26 26) u90 90),Z1227,Z1227⟩,⟨Z2258,Z7114,Z2258,Z2258⟩,Z3359⟩,⟨⟨(R u28 Z549 28),(R Z4887 u76 76),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5802 u107 107),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u57 Z2509 57),Z7398,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3589⟩,⟨⟨(R u96 Z794 96),(R Z5109 u93 93),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R (R u100 Z1865 100) u116 116),Z6714,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2744,Z7718,Z2744,Z2744⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3833,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z885 u26 26),Z5182,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1921,Z6795,Z1921,Z1921⟩,(R u119 Z2856 119)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4244 u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,(R (R (R Z5339 u26 26) u90 90) u93 93),Z1046,Z1046⟩,⟨(R u57 Z2091 57),(R Z6957 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u1 Z401 1),(R (R (R (R Z4768 u26 26) u76 76) u86 86) u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1378,Z5501,Z1378,Z1378⟩,⟨(R (R Z2345 u110 110) u125 125),Z7204,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3439⟩,⟨⟨Z611,(R (R (R (R Z4943 u26 26) u78 78) u90 90) u107 107),Z611,Z611⟩,⟨Z1729,Z5845,Z1729,Z1729⟩,⟨Z2564,(R Z7510 u116 116),Z2564,Z2564⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z941,(R Z5216 u86 86),Z941,Z941⟩,⟨(R Z1973 u118 118),Z6857,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u119 Z2876 119)⟩,⟨⟨(R u7 Z305 7),(R (R Z4301 u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1102 u30 30),(R (R Z5380 u26 26) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2166,(R Z7025 u116 116),Z2166,Z2166⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z458,(R (R (R Z4796 u26 26) u76 76) u90 90),Z458,Z458⟩,⟨(R u28 Z1414 28),(R Z5586 u93 93),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2431,Z7272,Z2431,Z2431⟩,Z3491⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5036 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1755,Z5871,Z1755,Z1755⟩,⟨Z2629,(R Z7586 u116 116),Z2629,Z2629⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z973,(R Z5296 u86 86),Z973,Z973⟩,⟨(R u71 Z2016 71),Z6890,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z327 71),Z4532,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R (R Z5397 u26 26) u90 90),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2212,Z7070,Z2212,Z2212⟩,Z3322⟩,⟨⟨Z515,(R Z4866 u76 76),Z515,Z515⟩,⟨Z1579,Z5769,Z1579,Z1579⟩,⟨(R (R Z2475 u46 46) u64 64),Z7326,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3534⟩,⟨⟨(R u71 Z742 71),(R (R Z5080 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1797 100),Z6301,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2677,Z7654,Z2677,Z2677⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4088 u78 78) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z989,(R (R Z5321 u26 26) u90 90),Z989,Z989⟩,⟨(R u100 Z2061 100),(R Z6915 u116 116),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z361 71),Z4680,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),(R (R Z5413 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2279 100),Z7141,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3376⟩,⟨⟨(R u28 Z554 28),(R Z4896 u76 76),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u1 Z1666 1),(R Z5808 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2521 57),(R Z7421 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3596⟩,⟨⟨(R u1 Z814 1),Z5144,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u100 Z1870 100) u116 116),Z6733,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2764,Z7770,Z2764,Z2764⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3840,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z906,(R (R (R Z5197 u26 26) u86 86) u90 90),Z906,Z906⟩,⟨Z1925,Z6803,Z1925,Z1925⟩,(R u119 Z2860 119)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4260 u26 26) u90 90) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1072 u86 86),(R (R Z5367 u26 26) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2117 121),Z6977,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3071⟩,⟨⟨(R u65 Z418 65),(R (R Z4781 u76 76) u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1385,(R Z5549 u93 93),Z1385,Z1385⟩,⟨Z2402,(R Z7225 u116 116),Z2402,Z2402⟩,Z3446⟩,⟨⟨Z623,(R (R (R Z4947 u26 26) u78 78) u90 90),Z623,Z623⟩,⟨(R Z1736 u36 36),Z5852,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2582,Z7533,Z2582,Z2582⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z947,(R Z5262 u86 86),Z947,Z947⟩,⟨Z1977,Z6871,Z1977,Z1977⟩,Z2897⟩,⟨⟨(R u7 Z314 7),(R (R Z4312 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7038,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R (R Z3232 u55 55) u64 64)⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z4816 u76 76) u93 93),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R (R u28 Z1419 28) u32 32),Z5740,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2443,Z7280,Z2443,Z2443⟩,Z3501⟩,⟨⟨(R u7 Z713 7),(R Z5046 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1763,Z6029,Z1763,Z1763⟩,⟨(R u119 Z2652 119),Z7606,(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4012 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z977,(R Z5301 u86 86),Z977,Z977⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6895,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z333 71),Z4576,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1203 u32 32),(R (R Z5401 u26 26) u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2243,(R Z7080 u116 116),Z2243,Z2243⟩,Z3328⟩,⟨⟨Z531,(R (R Z4871 u76 76) u107 107),Z531,Z531⟩,⟨(R u96 Z1588 96),Z5784,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2487,Z7347,Z2487,Z2487⟩,Z3548⟩,⟨⟨(R u71 Z749 71),(R (R Z5084 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1848 100),Z6469,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2689 u36 36),Z7674,(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z3762⟩⟩,⟨⟨⟨Z162,(R (R Z4125 u26 26) u90 90),Z162,Z162⟩,⟨Z1002,(R (R Z5325 u26 26) u90 90),Z1002,Z1002⟩,⟨(R u100 Z2069 100),Z6923,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z365 71),(R (R (R (R Z4735 u26 26) u76 76) u78 78) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),(R (R Z5417 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z7168 u116 116),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3385⟩,⟨⟨(R u28 Z558 28),(R Z4903 u76 76),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u65 Z1689 65),(R Z5812 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2538 121),Z7468,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3610⟩,⟨⟨(R u65 Z840 65),(R Z5159 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,Z6744,Z1879,Z1879⟩,⟨(R u62 Z2780 62),Z7784,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R (R Z5201 u26 26) u86 86) u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1936,Z6813,Z1936,Z1936⟩,(R u119 Z2865 119)⟩,⟨⟨Z269,(R (R Z4284 u26 26) u90 90),Z269,Z269⟩,⟨Z1079,(R (R Z5372 u26 26) u90 90),Z1079,Z1079⟩,⟨(R Z2131 u107 107),Z6988,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4788 u26 26) u76 76) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1389 u92 92),(R (R Z5557 u93 93) u107 107),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2407,(R Z7236 u116 116),Z2407,Z2407⟩,Z3458⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R Z4951 u26 26) u78 78) u90 90),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1743,Z5858,Z1743,Z1743⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7555 u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z961,(R Z5267 u86 86),Z961,Z961⟩,⟨(R u7 Z1990 7),(R Z6879 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2904 u64 64)⟩,⟨⟨(R u71 Z318 71),Z4340,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,(R Z7051 u116 116),Z2196,Z2196⟩,(R u119 Z3255 119)⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4853 u76 76),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1464,Z5750,Z1464,Z1464⟩,⟨Z2451,Z7293,Z2451,Z2451⟩,Z3517⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5057 u26 26) u86 86) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1782,(R Z6095 u116 116),Z1782,Z1782⟩,⟨(R u119 Z2658 119),Z7620,(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4036 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z981 28),(R Z5310 u86 86),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2038,(R Z6899 u116 116),Z2038,Z2038⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z337 7),(R Z4608 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1215,(R (R Z5405 u26 26) u90 90),Z1215,Z1215⟩,⟨Z2249,Z7091,Z2249,Z2249⟩,Z3352⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4875 u76 76) u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1605 u93 93),(R Z5793 u107 107),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7383,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3581⟩,⟨⟨Z771,(R Z5093 u107 107),Z771,Z771⟩,⟨(R u100 Z1855 100),Z6577,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2738,(R Z7683 u116 116),Z2738,Z2738⟩,Z3778⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R (R Z4191 u26 26) u86 86) u90 90),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R (R (R Z5331 u26 26) u90 90) u93 93) u107 107),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u100 Z2073 100),(R Z6930 u116 116),(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4752 u26 26) u76 76) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1346 28),Z5460,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2316 u46 46),Z7177,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3413⟩,⟨⟨Z564,(R Z4914 u78 78),Z564,Z564⟩,⟨(R u65 Z1698 65),Z5821,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),(R Z7477 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3627⟩,⟨⟨(R u65 Z849 65),Z5172,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,Z6760,Z1899,Z1899⟩,⟨(R u62 Z2787 62),(R Z7828 u116 116),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,Z5179,Z859,Z859⟩,⟨Z1914,Z6787,Z1914,Z1914⟩,(R u119 Z2853 119)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4224 u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,(R (R (R Z5336 u26 26) u90 90) u93 93),Z1032,Z1032⟩,⟨Z2083,Z6942,Z2083,Z2083⟩,(R u121 Z3045 121)⟩,⟨⟨(R u1 Z392 1),(R Z4761 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1355,(R Z5479 u107 107),Z1355,Z1355⟩,⟨Z2336,Z7191,Z2336,Z2336⟩,Z3428⟩,⟨⟨Z602,(R (R (R (R Z4938 u26 26) u78 78) u90 90) u93 93),Z602,Z602⟩,⟨Z1712,Z5837,Z1712,Z1712⟩,⟨Z2560,(R Z7499 u116 116),Z2560,Z2560⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,(R (R (R Z5206 u26 26) u86 86) u90 90),Z935,Z935⟩,⟨(R Z1950 u46 46),Z6833,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u119 Z2873 119)⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4296 u26 26) u90 90),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1098 u30 30),(R (R Z5377 u26 26) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2160,Z7022,Z2160,Z2160⟩,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨Z440,(R (R (R Z4793 u26 26) u76 76) u90 90),Z440,Z440⟩,⟨(R u28 Z1402 28),(R Z5575 u93 93),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2426,Z7262,Z2426,Z2426⟩,Z3473⟩,⟨⟨Z663,(R (R Z5026 u78 78) u107 107),Z663,Z663⟩,⟨(R u100 Z1752 100),Z5868,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2616,Z7569,Z2616,Z2616⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3980 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z970,(R (R Z5282 u86 86) u107 107),Z970,Z970⟩,⟨(R u71 Z2010 71),Z6887,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u71 Z324 71),Z4368,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R (R Z5394 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,Z7062,Z2207,Z2207⟩,Z3319⟩,⟨⟨Z503,(R Z4863 u76 76),Z503,Z503⟩,⟨Z1566,(R Z5757 u107 107),Z1566,Z1566⟩,⟨Z2461,Z7303,Z2461,Z2461⟩,Z3527⟩,⟨⟨(R u71 Z736 71),(R (R Z5077 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1791,Z6269,Z1791,Z1791⟩,⟨Z2670,Z7637,Z2670,Z2670⟩,Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4056 u78 78) u86 86),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z986,(R (R (R Z5318 u26 26) u90 90) u107 107),Z986,Z986⟩,⟨(R Z2056 u36 36),Z6908,(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z342 7),Z4640,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 Z1228 96),(R (R Z5410 u26 26) u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2261,Z7122,Z2261,Z2261⟩,Z3372⟩,⟨⟨Z551,(R Z4888 u76 76),Z551,Z551⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5804 u107 107),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R u57 Z2512 57),Z7405,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3591⟩,⟨⟨(R u96 Z804 96),(R Z5111 u93 93),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1866 100),Z6725,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u119 Z2757 119),Z7719,(R u119 Z2757 119),(R u119 Z2757 119)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z887,Z5184,Z887,Z887⟩,⟨Z1922,Z6800,Z1922,Z1922⟩,(R u119 Z2857 119)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4253 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1047,(R (R Z5363 u26 26) u90 90),Z1047,Z1047⟩,⟨(R u57 Z2095 57),Z6965,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u1 Z402 1),(R (R Z4774 u76 76) u86 86),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1379,Z5502,Z1379,Z1379⟩,⟨(R (R Z2346 u110 110) u125 125),Z7209,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3441⟩,⟨⟨Z615,(R (R (R Z4944 u26 26) u78 78) u90 90),Z615,Z615⟩,⟨Z1732,Z5846,Z1732,Z1732⟩,⟨Z2572,Z7516,Z2572,Z2572⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,(R Z5218 u86 86),Z942,Z942⟩,⟨(R (R Z1974 u110 110) u118 118),Z6863,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u119 Z2877 119)⟩,⟨⟨(R u7 Z306 7),(R (R Z4303 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1129,(R (R Z5381 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2171,Z7031,Z2171,Z2171⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R Z461 u26 26),(R (R (R Z4797 u26 26) u76 76) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R u28 (R Z1415 u26 26) 28) u32 32),Z5713,(R (R u28 (R Z1415 u26 26) 28) u32 32),(R (R u28 (R Z1415 u26 26) 28) u32 32)⟩,⟨Z2435,(R Z7276 u116 116),Z2435,Z2435⟩,Z3495⟩,⟨⟨Z705,(R Z5042 u78 78),Z705,Z705⟩,⟨Z1756,Z5872,Z1756,Z1756⟩,⟨Z2633,Z7599,Z2633,Z2633⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z3987 u26 26) u76 76) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z974,(R Z5298 u86 86),Z974,Z974⟩,⟨(R u71 Z2018 71),Z6892,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z330 71),Z4540,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R (R Z5398 u26 26) u90 90),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2213,Z7073,Z2213,Z2213⟩,Z3323⟩,⟨⟨Z517,(R (R Z4868 u76 76) u107 107),Z517,Z517⟩,⟨(R u96 Z1584 96),Z5772,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7329,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3545⟩,⟨⟨(R u71 Z745 71),(R (R Z5081 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1817 u107 107),(R Z6341 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2679,Z7661,Z2679,Z2679⟩,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4108 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z990 28),(R (R Z5322 u26 26) u90 90),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u100 Z2062 100),Z6918,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z362 71),Z4712,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1250 57),(R (R Z5414 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2280,Z7158,Z2280,Z2280⟩,Z3378⟩,⟨⟨Z555,(R Z4898 u76 76),Z555,Z555⟩,⟨(R u1 Z1669 1),(R Z5809 u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2524 57),Z7428,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3606⟩,⟨⟨(R u1 Z817 1),Z5150,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z6736,Z1871,Z1871⟩,⟨(R (R Z2770 u118 118) u125 125),Z7776,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R (R Z5198 u26 26) u86 86) u90 90),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1927,(R Z6804 u116 116),Z1927,Z1927⟩,(R u119 Z2862 119)⟩,⟨⟨Z247,(R (R Z4272 u26 26) u90 90),Z247,Z247⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5369 u26 26) u90 90),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 Z2119 121),Z6978,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u28 Z3080 28)⟩,⟨⟨(R u65 Z421 65),(R (R Z4782 u76 76) u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1386,(R (R Z5551 u93 93) u107 107),Z1386,Z1386⟩,⟨Z2403,Z7229,Z2403,Z2403⟩,Z3447⟩,⟨⟨Z625,(R (R (R Z4948 u26 26) u78 78) u90 90),Z625,Z625⟩,⟨(R Z1738 u36 36),Z5853,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2585,Z7552,Z2585,Z2585⟩,Z3675⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z948,(R Z5264 u86 86),Z948,Z948⟩,⟨(R u7 Z1981 7),(R Z6872 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z2899 u55 55) u64 64)⟩,⟨⟨(R u7 Z315 7),Z4328,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7041,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R (R Z3233 u55 55) u64 64)⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R (R Z4817 u76 76) u93 93) u107 107),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1458,Z5742,Z1458,Z1458⟩,⟨(R Z2448 u107 107),(R Z7281 u116 116),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3503⟩,⟨⟨(R u7 Z714 7),(R Z5052 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,Z6031,Z1765,Z1765⟩,⟨Z2655,Z7612,Z2655,Z2655⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4020 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z978 28),(R Z5302 u86 86),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u119 (R u71 Z2023 71) 119),Z6896,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,(R u57 Z2946 57)⟩,⟨⟨Z334,Z4588,Z334,Z334⟩,⟨Z1205,(R (R Z5402 u26 26) u90 90),Z1205,Z1205⟩,⟨Z2245,Z7082,Z2245,Z2245⟩,Z3335⟩,⟨⟨(R Z540 u76 76),(R (R Z4872 u76 76) u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u96 Z1589 96),Z5785,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2489,Z7364,Z2489,Z2489⟩,Z3550⟩,⟨⟨(R u71 Z751 71),(R (R Z5085 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1849 100),Z6471,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2690 u36 36),Z7675,(R Z2690 u36 36),(R Z2690 u36 36)⟩,Z3763⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4126 u26 26) u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1008,(R (R Z5326 u26 26) u90 90),Z1008,Z1008⟩,⟨Z2070,Z6926,Z2070,Z2070⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z366 71),(R (R Z4741 u76 76) u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5423 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2295,Z7173,Z2295,Z2295⟩,Z3386⟩,⟨⟨(R u28 Z560 28),(R (R Z4904 u78 78) u86 86),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1692 65),(R Z5814 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z7474,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3611⟩,⟨⟨(R u65 Z843 65),(R Z5164 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1894,Z6749,Z1894,Z1894⟩,⟨(R u62 Z2781 62),(R Z7785 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z916 u86 86) u90 90),(R (R (R Z5202 u26 26) u86 86) u90 90),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1937,Z6815,Z1937,Z1937⟩,(R u119 Z2866 119)⟩,⟨⟨Z270,(R (R Z4288 u26 26) u90 90),Z270,Z270⟩,⟨Z1082,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1082,Z1082⟩,⟨Z2136,(R Z6990 u116 116),Z2136,Z2136⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1390 u92 92),(R Z5564 u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2412,Z7240,Z2412,Z2412⟩,Z3469⟩,⟨⟨(R Z651 u93 93),(R Z4956 u78 78),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1744,Z5860,Z1744,Z1744⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7559 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z964,(R (R Z5268 u86 86) u107 107),Z964,Z964⟩,⟨(R u7 Z1992 7),(R Z6881 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u119 Z2914 119)⟩,⟨⟨(R u71 Z319 71),Z4344,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2198,Z7054,Z2198,Z2198⟩,(R u119 Z3257 119)⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z4859 u76 76) u107 107),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R Z1469 u30 30),Z5752,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2452 u107 107),Z7294,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3519⟩,⟨⟨(R u7 Z722 7),(R Z5067 u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1787 u36 36),Z6155,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2659,(R Z7621 u116 116),Z2659,Z2659⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4044 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z982,(R Z5312 u86 86),Z982,Z982⟩,⟨Z2044,Z6901,Z2044,Z2044⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z338 7),(R Z4620 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u96 Z1217 96),(R (R Z5406 u26 26) u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2252,Z7101,Z2252,Z2252⟩,Z3353⟩,⟨⟨(R Z545 u107 107),(R Z4876 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5794 u107 107),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R Z2505 u128 128),Z7384,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3583⟩,⟨⟨(R Z779 u32 32),Z5097,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1857 100),Z6579,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2740 u55 55),Z7699,(R Z2740 u55 55),(R Z2740 u55 55)⟩,Z3780⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R (R Z4192 u26 26) u86 86) u90 90),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R (R Z5332 u26 26) u90 90) u93 93),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u100 Z2074 100),Z6932,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z370 71),(R (R Z4754 u76 76) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1347 28),Z5461,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2318 u46 46),Z7182,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3422⟩,⟨⟨(R u28 Z565 28),(R Z4915 u78 78),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u65 Z1700 65),Z5823,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z7490,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3632⟩,⟨⟨(R u65 Z851 65),Z5174,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1900,(R Z6762 u116 116),Z1900,Z1900⟩,⟨(R u62 Z2789 62),Z7837,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,Z5180,Z864,Z864⟩,⟨Z1919,(R Z6791 u116 116),Z1919,Z1919⟩,(R u119 Z2854 119)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4232 u86 86),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1038,(R (R (R Z5337 u26 26) u90 90) u93 93),Z1038,Z1038⟩,⟨(R u57 Z2086 57),Z6953,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u1 Z395 1),(R Z4762 u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1358,Z5492,Z1358,Z1358⟩,⟨(R (R Z2342 u110 110) u125 125),Z7196,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3430⟩,⟨⟨Z605,(R (R (R Z4941 u26 26) u78 78) u90 90),Z605,Z605⟩,⟨Z1717,Z5838,Z1717,Z1717⟩,⟨Z2561,Z7506,Z2561,Z2561⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z938,(R (R (R Z5207 u26 26) u86 86) u90 90),Z938,Z938⟩,⟨Z1951,(R Z6837 u116 116),Z1951,Z1951⟩,(R u119 Z2874 119)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4298 u26 26) u90 90),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1100 u30 30),(R (R Z5378 u26 26) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2162 u46 46),Z7023,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z447,(R (R (R Z4794 u26 26) u76 76) u90 90),Z447,Z447⟩,⟨(R u28 Z1403 28),(R Z5576 u93 93),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2429,(R Z7263 u116 116),Z2429,Z2429⟩,Z3475⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5027 u78 78) u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u100 Z1753 100),Z5869,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2621,Z7572,Z2621,Z2621⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3984 u76 76) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z971,(R (R Z5283 u86 86) u107 107),Z971,Z971⟩,⟨(R u71 Z2012 71),Z6888,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z325 71),Z4516,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R (R Z5395 u26 26) u90 90),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2209,Z7064,Z2209,Z2209⟩,Z3320⟩,⟨⟨Z509,(R Z4864 u76 76),Z509,Z509⟩,⟨(R Z1574 u32 32),(R Z5758 u107 107),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2463,Z7314,Z2463,Z2463⟩,Z3530⟩,⟨⟨(R u71 Z739 71),(R (R Z5078 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1792 100),Z6271,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2671,Z7639,Z2671,Z2671⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4060 u26 26) u78 78) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z987 28),(R (R Z5319 u26 26) u90 90),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u100 Z2057 100),Z6911,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z343 7),Z4648,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1231 u86 86),(R (R Z5411 u26 26) u90 90),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R Z2264 u36 36),Z7124,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3373⟩,⟨⟨(R u28 Z552 28),(R Z4891 u76 76),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1659,(R Z5805 u107 107),Z1659,Z1659⟩,⟨(R u57 Z2516 57),(R Z7409 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3593⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z5141,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6728,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u119 Z2758 119),Z7720,(R u119 Z2758 119),(R u119 Z2758 119)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3837,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z888 u26 26),(R (R (R Z5193 u26 26) u86 86) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1923,Z6801,Z1923,Z1923⟩,(R u119 Z2858 119)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4255 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,(R (R (R Z5364 u26 26) u90 90) u107 107),Z1049,Z1049⟩,⟨(R u57 Z2097 57),(R Z6969 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4775 u76 76) u86 86) u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1381,(R Z5539 u93 93),Z1381,Z1381⟩,⟨(R Z2347 u125 125),Z7211,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3443⟩,⟨⟨Z620,(R (R (R Z4945 u26 26) u78 78) u90 90),Z620,Z620⟩,⟨(R Z1734 u36 36),Z5848,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2576,Z7518,Z2576,Z2576⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,(R Z5219 u86 86),Z943,Z943⟩,⟨(R (R Z1975 u110 110) u118 118),Z6869,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2878⟩,⟨⟨(R u7 Z309 7),(R (R Z4304 u26 26) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2177,(R Z7032 u116 116),Z2177,Z2177⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨Z462,(R (R (R Z4798 u26 26) u76 76) u90 90),Z462,Z462⟩,⟨(R (R u28 (R Z1416 u26 26) 28) u32 32),Z5716,(R (R u28 (R Z1416 u26 26) 28) u32 32),(R (R u28 (R Z1416 u26 26) 28) u32 32)⟩,⟨Z2437,Z7278,Z2437,Z2437⟩,Z3498⟩,⟨⟨(R u7 Z707 7),(R Z5044 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1757,Z6005,Z1757,Z1757⟩,⟨(R Z2635 u55 55),Z7602,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z975 28),(R Z5299 u86 86),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6893,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u71 Z331 71),Z4560,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R (R Z5399 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2214,Z7076,Z2214,Z2214⟩,Z3325⟩,⟨⟨Z518,(R (R Z4869 u76 76) u107 107),Z518,Z518⟩,⟨(R u96 Z1585 96),Z5778,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7334,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3546⟩,⟨⟨(R u71 Z746 71),(R (R Z5082 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1845 100),(R Z6343 u116 116),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2681,Z7667,Z2681,Z2681⟩,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4120 u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z997,(R (R Z5323 u26 26) u90 90),Z997,Z997⟩,⟨(R u100 Z2067 100),Z6919,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3018⟩,⟨⟨(R u71 Z363 71),Z4720,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1256 u26 26),(R (R Z5415 u26 26) u90 90),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u100 Z2282 100),Z7163,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3382⟩,⟨⟨(R u28 Z556 28),(R Z4899 u76 76),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u1 Z1672 1),(R Z5810 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2525 57),Z7438,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3608⟩,⟨⟨(R u1 Z823 1),(R Z5157 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1874,Z6742,Z1874,Z1874⟩,⟨(R u62 Z2774 62),Z7782,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z912 u86 86) u90 90),(R (R (R (R Z5199 u26 26) u86 86) u90 90) u107 107),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1928,Z6807,Z1928,Z1928⟩,(R u119 Z2863 119)⟩,⟨⟨Z267,(R (R Z4276 u26 26) u90 90),Z267,Z267⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5370 u26 26) u90 90),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u121 Z2126 121),(R Z6980 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u28 Z3081 28)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1387,(R (R Z5553 u93 93) u107 107),Z1387,Z1387⟩,⟨Z2404,Z7232,Z2404,Z2404⟩,Z3454⟩,⟨⟨Z638,(R (R (R Z4949 u26 26) u78 78) u90 90),Z638,Z638⟩,⟨(R u100 Z1740 100),Z5854,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2586,Z7553,Z2586,Z2586⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z952,(R Z5265 u86 86),Z952,Z952⟩,⟨(R u7 Z1984 7),(R Z6876 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z2900 u55 55) u64 64)⟩,⟨⟨(R u7 Z316 7),Z4332,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5386 u26 26) u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7047,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z4818 u76 76) u93 93),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1459,Z5746,Z1459,Z1459⟩,⟨(R Z2449 u107 107),(R Z7285 u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3505⟩,⟨⟨(R u7 Z716 7),(R Z5054 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1777,Z6033,Z1777,Z1777⟩,⟨(R u119 Z2656 119),Z7618,(R u119 Z2656 119),(R u119 Z2656 119)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4030 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z979 28),(R Z5307 u86 86),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2030,Z6897,Z2030,Z2030⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z335 7),(R Z4592 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1207 u32 32),(R (R Z5403 u26 26) u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2246,Z7083,Z2246,Z2246⟩,Z3337⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4873 u76 76) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1597,Z5786,Z1597,Z1597⟩,⟨(R (R Z2501 u110 110) u128 128),Z7371,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3551⟩,⟨⟨Z758,(R (R Z5086 u26 26) u90 90),Z758,Z758⟩,⟨(R u100 Z1851 100),Z6509,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2719,(R Z7676 u116 116),Z2719,Z2719⟩,Z3775⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4128 u26 26) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R (R Z5329 u26 26) u90 90) u93 93),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2071,Z6928,Z2071,Z2071⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4742 u76 76) u78 78) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1341,(R Z5427 u93 93),Z1341,Z1341⟩,⟨Z2310,Z7174,Z2310,Z2310⟩,Z3388⟩,⟨⟨(R u28 Z562 28),(R (R (R Z4905 u26 26) u78 78) u90 90),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u65 Z1694 65),(R Z5815 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z7475,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3613⟩,⟨⟨(R u65 Z845 65),Z5165,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,Z6758,Z1897,Z1897⟩,⟨(R u62 Z2783 62),Z7812,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R (R (R Z5203 u26 26) u86 86) u90 90),Z917,Z917⟩,⟨(R Z1945 u46 46),(R Z6816 u116 116),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u119 Z2868 119)⟩,⟨⟨Z286,(R (R Z4289 u26 26) u90 90),Z286,Z286⟩,⟨Z1086,(R (R Z5374 u26 26) u90 90),Z1086,Z1086⟩,⟨Z2151,Z7003,Z2151,Z2151⟩,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1391 u92 92),(R Z5565 u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2413,Z7242,Z2413,Z2413⟩,Z3470⟩,⟨⟨Z653,(R Z5006 u78 78),Z653,Z653⟩,⟨(R u100 Z1749 100),Z5861,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7561,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z966,(R Z5273 u86 86),Z966,Z966⟩,⟨(R u7 Z1995 7),Z6884,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨(R u71 Z320 71),Z4348,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R (R Z5390 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2200,Z7055,Z2200,Z2200⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z493,(R Z4860 u76 76),Z493,Z493⟩,⟨(R Z1470 u30 30),(R Z5754 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2453 u107 107),Z7295,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3521⟩,⟨⟨(R u7 Z723 7),(R Z5072 u86 86),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1788 u36 36),(R Z6163 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2663 u116 116),(R Z7625 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3737⟩⟩,⟨⟨⟨Z87,(R Z4048 u76 76),Z87,Z87⟩,⟨Z983,(R (R (R Z5313 u26 26) u90 90) u93 93),Z983,Z983⟩,⟨(R Z2052 u36 36),Z6902,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z339 7),Z4624,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1225 96),(R (R Z5407 u26 26) u90 90),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2254,Z7103,Z2254,Z2254⟩,Z3355⟩,⟨⟨Z547,(R Z4877 u76 76),Z547,Z547⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5796 u107 107),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7385,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3585⟩,⟨⟨Z780,Z5100,Z780,Z780⟩,⟨(R u100 Z1859 100),(R Z6593 u116 116),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2741 u55 55),Z7706,(R Z2741 u55 55),(R Z2741 u55 55)⟩,Z3782⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4196 u86 86),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1023,(R (R (R Z5333 u26 26) u90 90) u93 93),Z1023,Z1023⟩,⟨(R u100 Z2075 100),Z6934,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u57 Z3032 57)⟩,⟨⟨Z386,(R Z4758 u76 76),Z386,Z386⟩,⟨(R u28 Z1349 28),Z5471,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2319 u46 46),Z7185,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3424⟩,⟨⟨(R u28 Z566 28),(R Z4917 u78 78),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u65 Z1701 65),Z5826,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2550 121),Z7495,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3633⟩,⟨⟨(R u65 Z853 65),Z5175,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,Z6773,Z1902,Z1902⟩,⟨(R u62 Z2790 62),Z7843,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31290 ok31290)
