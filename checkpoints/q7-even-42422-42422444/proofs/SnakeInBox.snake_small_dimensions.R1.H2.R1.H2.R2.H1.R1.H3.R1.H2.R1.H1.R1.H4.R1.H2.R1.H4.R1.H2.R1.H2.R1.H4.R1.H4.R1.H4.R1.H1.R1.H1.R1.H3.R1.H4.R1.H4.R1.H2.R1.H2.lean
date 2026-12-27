import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s14102 : Store4 := (node (node (node (node (node (lf 155659) (lf 129756332376204) (lf 981879285827190828) (lf 9150593972437638709312)) (node (lf 12684894349) (lf 1153045214564843680) (lf 123154362826848) (lf 7453205266386399789082)) (node (lf 1417261) (lf 132507192074449) (lf 1117024657037197336) (lf 1417261)) (node (lf 12953526455) (lf 3211569) (lf 131948912115764) (lf 12953526455))) (node (node (lf 1400971) (lf 15101206735) (lf 119852807651339) (lf 1117024657037197384)) (node (lf 10625756950164884619280) (lf 128108608643271) (lf 1080992560946429963) (lf 1044928583044513828)) (node (lf 7449600047) (lf 1851570) (lf 9150422824656682041388) (lf 7449600047)) (node (lf 12953559227) (lf 3522881) (lf 1080992560946430004) (lf 12953559227))) (node (node (lf 1695883) (lf 1794139) (lf 981884780365135883) (lf 1117015860944076896)) (node (lf 8338730055520019054755) (lf 131407546245323) (lf 123151745187864) (lf 8338730055520019054755)) (node (lf 11879702701) (lf 17248936159) (lf 1008900881242652716) (lf 11879702701)) (node (lf 12819325111) (lf 3457387) (lf 8634085132875273601078) (lf 12819325111))) (node (node (lf 10256524826167014998022) (lf 14967070927) (lf 1116998268757737479) (lf 6493947545257412608012)) (node (lf 1044931881714614408) (lf 62129856929871) (lf 1116994970222805016) (lf 1044931881714614408)) (node (lf 3959857203) (lf 17248821441) (lf 102261292744756) (lf 3959857203)) (node (lf 9445602264933595480224) (lf 3539321) (lf 8855419042361449857082) (lf 9445602264933595480224)))) (node (node (node (lf 1122439) (lf 14966989007) (lf 94567328940076) (lf 9150620994035402981440)) (node (lf 6375612447) (lf 7181475939) (lf 1117015860944044043) (lf 7453250302382673575962)) (node (lf 26941055082509) (lf 132506789224625) (lf 94564711301164) (lf 26941055082509)) (node (lf 136352328261814) (lf 3473717) (lf 1035947767908483124) (lf 136352328261814))) (node (node (lf 11611021453) (lf 16174948497) (lf 123154631229492) (lf 8855446081551400173658)) (node (lf 15100813457) (lf 1071984270166769830) (lf 94561490010136) (lf 6494019617145101828134)) (node (lf 16040468655) (lf 206716307161176) (lf 9150449846254446313516) (lf 16040468655)) (node (lf 1581245) (lf 3318163) (lf 837769592960401462) (lf 1581245))) (node (node (lf 7600842271574581133446) (lf 14899962058) (lf 1053942375476805643) (lf 1117019159478976612)) (node (lf 55528894341157) (lf 1071986469458690250) (lf 131948911951896) (lf 55528894341157)) (node (lf 132504104607919) (lf 17181687998) (lf 1080958476085919788) (lf 132504104607919)) (node (lf 12819292319) (lf 3441009) (lf 9150620988537844842550) (lf 12819292319))) (node (node (lf 48930482233367) (lf 14967070879) (lf 9328951368) (lf 6272640659568023879692)) (node (lf 58827831877675) (lf 16175194319) (lf 6711476248) (lf 58827831877675)) (node (lf 12550824099) (lf 3178765) (lf 105557948629044) (lf 12550824099)) (node (lf 14698537163) (lf 3383707) (lf 9150593969139103825978) (lf 14698537163)))) (node (node (node (lf 9664798854) (lf 16040714443) (lf 1116987274916986924) (lf 1117012562409111624)) (node (lf 10671579287) (lf 15772442787) (lf 131948912345099) (lf 909811793030365210)) (node (lf 1351106279510409228) (lf 9445818464107209818288) (lf 8264961094718503436332) (lf 1351106279510409228)) (node (lf 1414164371814629402) (lf 3440955) (lf 123152013983796) (lf 1414164371814629402))) (node (node (lf 139275) (lf 1818822) (lf 128649974415371) (lf 1080983764853358682)) (node (lf 11476967587) (lf 16712016103) (lf 1008900880973791256) (lf 104465953390654)) (node (lf 12819226791) (lf 141303956185273) (lf 1035922479140896812) (lf 12819226791)) (node (lf 35738356244527) (lf 3391845) (lf 981884780365283382) (lf 35738356244527))) (node (node (lf 9731940489) (lf 794715) (lf 1008908580441292858) (lf 9150639029324633423974)) (node (lf 12282290339) (lf 16175177963) (lf 1116992771199516696) (lf 12282290339)) (node (lf 106114751766673) (lf 2105585) (lf 9150666019036560490540) (lf 106114751766673)) (node (lf 175926223028272) (lf 3359091) (lf 9150449853951027707962) (lf 175926223028272))) (node (node (lf 14698143899) (lf 53332690018337) (lf 1008926172627337306) (lf 1044928581433901068)) (node (lf 129204227498147) (lf 16040943791) (lf 123152013983768) (lf 129204227498147)) (node (lf 20669964324) (lf 3244321) (lf 1053947873035026484) (lf 20669964324)) (node (lf 1712331) (lf 119856096296984) (lf 9150639005135377612858) (lf 1712331)))) (node (node (node (lf 352267) (lf 1712209) (lf 105557411659787) (lf 131948912345160)) (node (lf 14966579351) (lf 195719848542244) (lf 136348770959460) (lf 101165807894560)) (node (lf 8707709976289488486540) (lf 974899) (lf 837764093523214380) (lf 8707709976289488486540)) (node (lf 855787295844221098) (lf 3375425) (lf 1117015860944044084) (lf 855787295844221098))) (node (node (lf 1433745) (lf 66526963769417) (lf 136347495333899) (lf 9150666044325327929434)) (node (lf 12013854883) (lf 1630363545429098570) (lf 102258474123288) (lf 12013854883)) (node (lf 62126769446959) (lf 2105581) (lf 8486484153190006341676) (lf 62126769446959)) (node (lf 12953575611) (lf 3359079) (lf 981884781036519478) (lf 12953575611))) (node (node (lf 14026940553) (lf 1843423) (lf 1116994970222805003) (lf 127555697967112)) (node (lf 15637880999) (lf 16175177901) (lf 102261292744728) (lf 15637880999)) (node (lf 132504104607889) (lf 17249018081) (lf 1053942375476805684) (lf 132504104607889)) (node (lf 106115288670369) (lf 3424633) (lf 1035930175722291258) (lf 106115288670369))) (node (node (lf 12684894363) (lf 12986944728738332016672) (lf 1080983766665396314) (lf 7453178242589612261398)) (node (lf 8633859947400709554314) (lf 1974385) (lf 1117015860944044056) (lf 8633859947400709554314)) (node (lf 105015642841239) (lf 3440941) (lf 123151745351732) (lf 105015642841239)) (node (lf 1941713) (lf 819749693805658123) (lf 8265123235300205346880) (lf 1941713))))) (node (node (node (node (lf 1335435) (lf 7449747535) (lf 981879286095626284) (lf 1053947873035321408)) (node (lf 103364831690892) (lf 140752589553824) (lf 123154631262304) (lf 6272631660065350516762)) (node (lf 26941055131685) (lf 132507192074417) (lf 94562832252972) (lf 26941055131685)) (node (lf 136902151184567) (lf 3375413) (lf 136347495497780) (lf 136902151184567))) (node (node (lf 1663115) (lf 16174948559) (lf 119856096297012) (lf 1008926170010091610)) (node (lf 12953329823) (lf 131407277777095) (lf 1117021359509012586) (lf 7010555471708161441828)) (node (lf 11879702699) (lf 8121147495) (lf 864785691287486508) (lf 11879702699)) (node (lf 12685107373) (lf 3547567) (lf 1117021358502264884) (lf 12685107373))) (node (node (lf 1433759) (lf 6107586587) (lf 981884783653765174) (lf 9150621011627589025888)) (node (lf 1351717) (lf 131407546245291) (lf 6711312408) (lf 1351717)) (node (lf 106114751783085) (lf 16040845503) (lf 8634085127377715462188) (lf 106114751783085)) (node (lf 12819325103) (lf 3539307) (lf 9150593966940080570422) (lf 12819325103))) (node (node (lf 12282224791) (lf 1827035) (lf 1116998268757737483) (lf 7453178237092054122508)) (node (lf 1044936279761125512) (lf 132507192090855) (lf 1008911876090232856) (lf 1044936279761125512)) (node (lf 3959873587) (lf 3449251) (lf 1053944574500094004) (lf 3959873587)) (node (lf 126457663250566) (lf 3187075) (lf 9150566947541339553850) (lf 126457663250566)))) (node (node (node (lf 1237127) (lf 16040730831) (lf 1035922479140667403) (lf 9150639008433912496192)) (node (lf 10805829783) (lf 7181492323) (lf 1117015862219309152) (lf 7453277323980437848090)) (node (lf 1351106279510458404) (lf 141303419117745) (lf 1080958476085526572) (lf 1351106279510458404)) (node (lf 1531963) (lf 3522869) (lf 1053962166686400564) (lf 1531963))) (node (node (lf 1187981) (lf 132506252353681) (lf 6711312395) (lf 9150593986731289870426)) (node (lf 15101075617) (lf 1071983720075411622) (lf 837764092583575576) (lf 7010555475006696325162)) (node (lf 11745452199) (lf 25233924214) (lf 981879282807144492) (lf 11745452199)) (node (lf 1548461) (lf 3490145) (lf 9150422830154240180278) (lf 1548461))) (node (node (lf 2214731789) (lf 14899962010) (lf 1116992771199516683) (lf 1080992560946430052)) (node (lf 11611185315) (lf 1071986469458690218) (lf 136347495333912) (lf 11611185315)) (node (lf 12953460909) (lf 140753462083774) (lf 1116987273641754668) (lf 12953460909)) (node (lf 7084410014100092207262) (lf 3457393) (lf 9150639002936354357302) (lf 7084410014100092207262))) (node (node (lf 1269787) (lf 1827023) (lf 126450682888203) (lf 828755799320117260)) (node (lf 90067113590792198824411146) (lf 16175194287) (lf 128649974579224) (lf 90067113590792198824411146)) (node (lf 169328347856932) (lf 3162383) (lf 981890277923356724) (lf 169328347856932)) (node (lf 15772278987) (lf 9328558104) (lf 1080966172667314234) (lf 15772278987)))) (node (node (node (lf 1138699) (lf 14966972615) (lf 100059182432267) (lf 123152013983816)) (node (lf 12819095707) (lf 128658297348258) (lf 131950724382820) (lf 8191264180520473935898)) (node (lf 6936768500368374268044) (lf 9445818463007429755056) (lf 819749696892747820) (lf 6936768500368374268044)) (node (lf 1414164371814563866) (lf 3473723) (lf 1035951066443415604) (lf 1414164371814563866))) (node (node (lf 81605370723245044590002182) (lf 1818774) (lf 128652189450292) (lf 1117012562409193562)) (node (lf 12013838499) (lf 16712081641) (lf 94564711235608) (lf 127556637884486)) (node (lf 16040452263) (lf 17181909224) (lf 1116987273641525292) (lf 16040452263)) (node (lf 34638576148527) (lf 3424613) (lf 1008906378532159542) (lf 34638576148527))) (node (node (lf 11879456909) (lf 1826911) (lf 102261292744715) (lf 9150666050922397696102)) (node (lf 15503646887) (lf 1941739) (lf 864793387331960856) (lf 15503646887)) (node (lf 12953460881) (lf 2105569) (lf 100060390408244) (lf 12953460881)) (node (lf 175926223028256) (lf 3252619) (lf 981886979388538938) (lf 175926223028256))) (node (node (lf 14698373275) (lf 6510288977) (lf 119855827943514) (lf 7010555458514021908492)) (node (lf 129205167038635) (lf 16040911055) (lf 1035951066443415576) (lf 129205167038635)) (node (lf 1499191) (lf 3195179) (lf 1080969471201902644) (lf 1499191)) (node (lf 15906513099) (lf 123154631229464) (lf 9150666026733141884986) (lf 15906513099)))) (node (node (node (lf 614411) (lf 62127843434569) (lf 105562444922932) (lf 136347495727176)) (node (lf 14966841503) (lf 23891583012) (lf 1053968763756265483) (lf 6272640672762163413028)) (node (lf 8707709974640019669132) (lf 811059) (lf 8264979109117012951084) (lf 8707709974640019669132)) (node (lf 855787295844221082) (lf 3408193) (lf 131948912345140) (lf 855787295844221082))) (node (node (lf 1695889) (lf 53332287234073) (lf 136348770959412) (lf 1035951066443448416)) (node (lf 15235080355) (lf 1630363545429098538) (lf 105557411659800) (lf 15235080355)) (node (lf 62126769446957) (lf 2105533) (lf 8634058105779951190060) (lf 62126769446957)) (node (lf 12953575607) (lf 3359083) (lf 8634058111277509328950) (lf 12953575607))) (node (node (lf 11879587985) (lf 15101321375) (lf 1116994971498381370) (lf 6272568601973985820684)) (node (lf 15637880997) (lf 1941677) (lf 1035930175722176536) (lf 15637880997)) (node (lf 8855301943827497320592) (lf 17249018049) (lf 1116992771199516724) (lf 8855301943827497320592)) (node (lf 141300197630113) (lf 3449251) (lf 1116994970222919738) (lf 141300197630113))) (node (node (lf 1269901) (lf 141302345375905) (lf 1117012562409111563) (lf 6272631657866327261206)) (node (lf 8633913991695816810634) (lf 202317723713616) (lf 128649974808600) (lf 8633913991695816810634)) (node (lf 855785096552530086) (lf 3457325) (lf 6711476276) (lf 855785096552530086)) (node (lf 1712269) (lf 837764092583575563) (lf 981890278594658368) (lf 1712269))))) (node (node (node (node (lf 10872766598) (lf 7449731147) (lf 1008900883591462956) (lf 1080969471202197568)) (node (lf 2214846491) (lf 1859683) (lf 1035951066443415563) (lf 6493992588950267789338)) (node (lf 26941055131661) (lf 132507191877809) (lf 981879282806980652) (lf 26941055131661)) (node (lf 16711622839) (lf 3391797) (lf 1008926169741606964) (lf 16711622839))) (node (node (lf 1155085) (lf 16175079633) (lf 123154362794036) (lf 8486511200076538052698)) (node (lf 15100813471) (lf 131407143526599) (lf 1117021358502264843) (lf 1044931881579446308)) (node (lf 11879702695) (lf 8121147447) (lf 8043645201829859950636) (lf 11879702695)) (node (lf 1548475) (lf 3440987) (lf 1117024657037197364) (lf 1548475))) (node (node (lf 1695903) (lf 12765570287405265141786) (lf 1008906381418037302) (lf 9150639026026098540640)) (node (lf 55528894275619) (lf 131407411962027) (lf 126450682724376) (lf 55528894275619)) (node (lf 12953460911) (lf 17181819102) (lf 9150593961442522431532) (lf 12953460911)) (node (lf 12819325087) (lf 3375473) (lf 1053942375477182518) (lf 12819325087))) (node (node (lf 100066162565254) (lf 14967070879) (lf 119856096297032) (lf 7010501415318493364236)) (node (lf 1044936280432214152) (lf 16175194347) (lf 1116998268757737496) (lf 1044936280432214152)) (node (lf 12550856883) (lf 3482023) (lf 1080966172666970164) (lf 12550856883)) (node (lf 44535120453641) (lf 3219847) (lf 1008908577824047162) (lf 44535120453641)))) (node (node (node (lf 1368199) (lf 13893198023) (lf 1053936877918584843) (lf 1008926169741606984)) (node (lf 12819112095) (lf 15772475619) (lf 126450683117579) (lf 909828290133966874)) (node (lf 1351106279510458380) (lf 9445818464107210014928) (lf 1116987273641361452) (lf 1351106279510458380)) (node (lf 34638576050203) (lf 3359035) (lf 1080983764853276724) (lf 34638576050203))) (node (node (lf 11611021453) (lf 1080987069898670224) (lf 126450682724363) (lf 1035947767908565082)) (node (lf 123708011454609) (lf 136905372803303) (lf 94562832187416) (lf 1044931881982099498)) (node (lf 12819226795) (lf 206716307161176) (lf 1008900880974020652) (lf 12819226795)) (node (lf 1564735) (lf 3514795) (lf 8043645207327418089526) (lf 1564735))) (node (node (lf 3288473613) (lf 122060489179290) (lf 981886979388424203) (lf 1117021358502264932)) (node (lf 11544076450) (lf 1071986469458493610) (lf 1008906378532012056) (lf 11544076450)) (node (lf 11879686289) (lf 15973728446) (lf 9150620983040286703660) (lf 11879686289)) (node (lf 1581121) (lf 3482023) (lf 9150666024534118629430) (lf 1581121))) (node (node (lf 50031738740763) (lf 1826975) (lf 136348770959432) (lf 7010528436916257636364)) (node (lf 102816082665643) (lf 16040943847) (lf 136347495497752) (lf 102816082665643)) (node (lf 20669964338) (lf 3293455) (lf 1008911876090232884) (lf 20669964338)) (node (lf 15772377291) (lf 102263909990424) (lf 1116994970223149114) (lf 15772377291)))) (node (node (node (lf 106507) (lf 16040714439) (lf 102258474123275) (lf 1053965465221333064)) (node (lf 14966579355) (lf 23891583074) (lf 136348502524004) (lf 828752502127362080)) (node (lf 8707709976289488486564) (lf 974947) (lf 8633895976193365557292) (lf 8707709976289488486564)) (node (lf 1414162721943142426) (lf 3522875) (lf 1053965465221333044) (lf 1414162721943142426))) (node (node (lf 1187979) (lf 1622166) (lf 131948911951883) (lf 9150621008329054142554)) (node (lf 15235063971) (lf 136355549880550) (lf 1116987273641295896) (lf 127557308973136)) (node (lf 16040583343) (lf 140754200363192) (lf 8265123224305089069100) (lf 16040583343)) (node (lf 11732412989545260630046) (lf 3457381) (lf 1116992771199664182) (lf 11732412989545260630046))) (node (node (lf 10805715081) (lf 15101321435) (lf 1035930175722176523) (lf 9150666053121420951658)) (node (lf 127005875298467) (lf 15906726061) (lf 981886979388424216) (lf 127005875298467)) (node (lf 16174817457) (lf 2105537) (lf 981884780365135924) (lf 16174817457)) (node (lf 175926222913568) (lf 3375481) (lf 1008908577555415098) (lf 175926222913568))) (node (node (lf 981886983952621706) (lf 6510288929) (lf 119856096378970) (lf 1044931879968833548)) (node (lf 129205167022243) (lf 16040911023) (lf 1053965465221333016) (lf 129205167022243)) (node (lf 34638307581975) (lf 3375405) (lf 1116998268757737524) (lf 34638307581975)) (node (lf 1941707) (lf 136348770959384) (lf 105559827742784) (lf 1941707)))) (node (node (node (lf 1155211) (lf 62128917192777) (lf 4832264203) (lf 1117019159478976584)) (node (lf 1318945) (lf 1892455) (lf 1117019159478976523) (lf 7010528450110397169700)) (node (lf 8707709976289488437388) (lf 1666396739890462770) (lf 837764095402262572) (lf 8707709976289488437388)) (node (lf 855787295844155546) (lf 3440961) (lf 136347495727156) (lf 855787295844155546))) (node (node (lf 1302667) (lf 66526963769369) (lf 837769590141796363) (lf 1053965465221365856)) (node (lf 12013887651) (lf 1630363545428901930) (lf 4832264216) (lf 12013887651)) (node (lf 11215908654132681342992) (lf 1941693) (lf 8855419034664868462636) (lf 11215908654132681342992)) (node (lf 12953575599) (lf 3391851) (lf 8855419040162426601526) (lf 12953575599))) (node (node (lf 14027071633) (lf 15101321423) (lf 105559827677195) (lf 6051225687487578062860)) (node (lf 828759099600830600) (lf 1957999) (lf 1053944574500093976) (lf 828759099600830600)) (node (lf 1466419) (lf 17248952545) (lf 102259413696564) (lf 1466419)) (node (lf 9445602264933595545776) (lf 3473785) (lf 8265123232001670463546) (lf 9445602264933595545776))) (node (node (lf 1548443) (lf 140752589668560) (lf 1117012563684425818) (lf 828752501456273430)) (node (lf 8633913990596238000266) (lf 202317723713584) (lf 136347495727128) (lf 8633913990596238000266)) (node (lf 855785096552431766) (lf 3522861) (lf 126450682888244) (lf 855785096552431766)) (node (lf 15906513037) (lf 864785690750451723) (lf 9150566950839874437184) (lf 15906513037))))) (node (node (node (node (lf 188423) (lf 14027448519) (lf 1008900883859898412) (lf 1116998268758032448)) (node (lf 4228128799) (lf 6913040483) (lf 1053965465221333003) (lf 7453223280784909303834)) (node (lf 24741897609229) (lf 132507057660081) (lf 1008900880973856812) (lf 24741897609229)) (node (lf 16711688377) (lf 3424565) (lf 119853479051316) (lf 16711688377))) (node (node (lf 1206973497100812292) (lf 15101206673) (lf 123151745187851) (lf 8634085152666482901082)) (node (lf 12953329809) (lf 1071984270166999206) (lf 1117021359777448042) (lf 936849888569327652)) (node (lf 12819243183) (lf 2039929) (lf 864785693166534700) (lf 12819243183)) (node (lf 12953559213) (lf 3473755) (lf 8264979114614571089974) (lf 12953559213))) (node (node (lf 1695919) (lf 122610245001371) (lf 100062269456395) (lf 9150666047623862812768)) (node (lf 29140078338053) (lf 131407411765419) (lf 128649974415384) (lf 29140078338053)) (node (lf 16174686383) (lf 17181819070) (lf 1053936877919043628) (lf 16174686383)) (node (lf 12819292335) (lf 3408241) (lf 1080963973644058678) (lf 12819292335))) (node (node (lf 18143619768329) (lf 14967070927) (lf 123154631229512) (lf 1044925282898968588)) (node (lf 1400875) (lf 16175194343) (lf 119852807815192) (lf 1400875)) (node (lf 12282388643) (lf 3383707) (lf 1116994970222805044) (lf 12282388643)) (node (lf 1663051) (lf 3416479) (lf 8486511182484352008250) (lf 1663051)))) (node (node (node (lf 1630343) (lf 14966972619) (lf 1116987273641295883) (lf 119853479051336)) (node (lf 14966595743) (lf 15504007331) (lf 128649974808587) (lf 7453340374375221149722)) (node (lf 1351104630041640972) (lf 9445818464107210014896) (lf 8043600165833586163756) (lf 1351104630041640972)) (node (lf 1414164371814629418) (lf 3391803) (lf 1117012562409111604) (lf 1414164371814629418))) (node (node (lf 1417357) (lf 14966907031) (lf 128651921014836) (lf 1053962166686482522)) (node (lf 1008911880453079184) (lf 16175145191) (lf 981879282806915096) (lf 101166881636400)) (node (lf 16040452267) (lf 25233924184) (lf 94564711465004) (lf 16040452267)) (node (lf 35738356244535) (lf 3375461) (lf 864791190724673590) (lf 35738356244535))) (node (node (lf 5436219409) (lf 14698496154) (lf 981886982677020730) (lf 1117024657037197412)) (node (lf 1368103) (lf 1062978719843958954) (lf 100062269456408) (lf 1368103)) (node (lf 16174686381) (lf 2105593) (lf 9150638997438796218412) (lf 16174686381)) (node (lf 35738356162593) (lf 3539313) (lf 864793389747929146) (lf 35738356162593))) (node (node (lf 12550660251) (lf 1843297) (lf 1008926169741606919) (lf 7453250294686092181516)) (node (lf 102815948431523) (lf 16040943823) (lf 1117012562409111576) (lf 102815948431523)) (node (lf 169328347856932) (lf 3227927) (lf 105559827677236) (lf 169328347856932)) (node (lf 1053962173398212746) (lf 9328721944) (lf 9150620990736868098106) (lf 1053962173398212746)))) (node (node (node (lf 221195) (lf 16040845519) (lf 102263909990452) (lf 1117015860944044104)) (node (lf 12819095703) (lf 195719848542244) (lf 136347495727115) (lf 828755800662294560)) (node (lf 8707655931444491223180) (lf 974931) (lf 9150404810258172526636) (lf 8707655931444491223180)) (node (lf 105015911211163) (lf 3309887) (lf 1080987063388209204) (lf 105015911211163))) (node (node (lf 1302673) (lf 14899789974) (lf 131950724382772) (lf 9150639022727563657306)) (node (lf 11476983971) (lf 1925227) (lf 100059182432280) (lf 15570763864)) (node (lf 1450033) (lf 17181909176) (lf 981879283478380588) (lf 1450033)) (node (lf 106115691405495) (lf 3539301) (lf 8265123229802647207990) (lf 106115691405495))) (node (node (lf 11879456905) (lf 15101321435) (lf 1053944574500093963) (lf 828752500516749320)) (node (lf 8486322024707295297670) (lf 1974509) (lf 1008908577555300376) (lf 8486322024707295297670)) (node (lf 16174686353) (lf 17249018097) (lf 100062269456436) (lf 16174686353)) (node (lf 106115691389089) (lf 3408249) (lf 102261292859450) (lf 106115691389089))) (node (node (lf 1319067) (lf 6510223393) (lf 1035947767908483083) (lf 909828289194442764)) (node (lf 6862972516324592599178) (lf 8855513644349823500462) (lf 1080987063388209176) (lf 6862972516324592599178)) (node (lf 105015777091735) (lf 3391789) (lf 119852807815220) (lf 105015777091735)) (node (lf 1663117) (lf 94561490010123) (lf 1116998268757803072) (lf 1663117)))) (node (node (node (lf 1269899) (lf 62127843385361) (lf 9328721972) (lf 1117021358502264904)) (node (lf 53330676293657) (lf 13208400242012121219110) (lf 1117019160754192486) (lf 7674611236765148987428)) (node (lf 3288719403) (lf 1859763) (lf 8633913990591875072044) (lf 3288719403)) (node (lf 846779546229620890) (lf 3473729) (lf 1117019159478976564) (lf 846779546229620890))) (node (node (lf 1433739) (lf 66526426767385) (lf 837769595577647158) (lf 1080987063388242016)) (node (lf 15235113123) (lf 1630361895557480490) (lf 119852807651352) (lf 15235113123)) (node (lf 11216124835161333678096) (lf 17181802684) (lf 9150566939844758159404) (lf 11216124835161333678096)) (node (lf 12953575583) (lf 3441003) (lf 1008906378800791606) (lf 12953575583))) (node (node (lf 14027202705) (lf 15101321375) (lf 105562445217856) (lf 6272586616372495335436)) (node (lf 1044936280432230564) (lf 62129856929895) (lf 1080966172666970136) (lf 1044936280432230564)) (node (lf 3691421747) (lf 17248952513) (lf 1008908577555300404) (lf 3691421747)) (node (lf 9445602264933595545760) (lf 3506553) (lf 981886980059775034) (lf 9445602264933595545760))) (node (node (lf 12684845197) (lf 140752589668512) (lf 123152013983751) (lf 6494019608349008805910)) (node (lf 8633913991695749628042) (lf 202317723467824) (lf 1117021358502264856) (lf 8633913991695749628042)) (node (lf 855784546461073558) (lf 3178801) (lf 128649974579252) (lf 855784546461073558)) (node (lf 1941645) (lf 94567328710700) (lf 1008911876358930496) (lf 1941645))))))
set_option maxRecDepth 524288 in
private def p14102 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc940eb842907e302141c6413f827e1da412883f108461b34221c3d7087f0e141c640d981b21db43b4840303ae0944203441785ae1a6a0ecc297031b0ed41c440d9830e1a0c06c818d087d075e0d4801d003e1a120c6c41702be0fb40d487670156114437c86cc82eb0e140b640d98eca06a43b380ab01b2111409fc76904a2110a06cc1a90ece07640eb818d003a008409f866101b21974084865b02ea19a232ec67f02ea1aa206cc0d90cb9198600e80210d560424336465d8ce20424356413f83521d9c0ec81d7031a008432e867b01b21a82019c033027d1976080800301990636080801d000619740c68673019a199232ec10100061984066865c8d3b05641e94673820e040c3394661803a007c08381030cc1199633281050d451a6e011801d044a0802126c023003e095c12646858156020a33dc69d0cf605d434d42bd81d20af2341c1a90046007c3b380ab091609443bb465d803a008400f865d0d0604143424777849e11f23bac35506911db616d81a7003a00843b6477385b204623b8c3c107251dbe1da82948617008c010830a8edb052c08c476b845a08023b4c023003e093a3b3c01d003e020a3b2c03d00c91d8e12c827e8ec30b94188475f817a02fc190475d864202fc0cf475b811a012202dc05b011e01223acc6c106550a6614482988e9b1d34024801f033d1d5e17e875586ca0f723a9c0a90d791d4611982350427084c367474f842a0d123a6c021025a01221b9c2d3059504f61a98344823f05440d382db005a0462075c11f027a0dcc075420d841a1b3a0cbc093032e04b40e5474b835a039c0cc474982b20e723a3c1b702ca06623a2c287052d1d0e1ab83e68e830b4419f473f852a0e8c1df473d871605aa24ec31b052912361ae833e890b01cc0f6824e88ef0e440ac838c88d702ac0ef442d80e6092a205c42d07220e8c1ec840b069e12741a98485091a11ac11c8329062a0a52216c42d0e7a098c23b442d885a11dc39ec40b06a60944242445583da0922216c0170032092c0398455032a0584216473b85d60ba402480a504560a0239cc2eb009102a638181d2814b02a405280488e6f089413e473582760432399c2db0e63068c19f472f834a0cfa396c37d021d1cae11380a90501126e07982ca8817126c00b801500320cfc0d581a5085a102c22a8161032a0e4c1bd810f01921232394c0f303311c9e0b081948e4b006c00c82048937006c00a801905b60b4c205849b091a0a2415f83c306fa043c064842c8e47052c0ee4209841208ac024420585120afa019c01b040a00ca370c6e10352012400e80828e430a34164471f82520c1410582f684c30984124471d8122019238dc02f01051c6614880048e2f0a4c190471585d20d12389c35304b20d2204cc09900c91c4616982ce8e1f0b44185c2e505990c1e1858307067d1c361aa83468e17026c0e546e385ae0d4419f43e9824e026c38543e785ae0cfa1b7c28d059d09c60b0818e814305ac1c2839b03a1001e13880a106de001a1e8c3d103950f8e167829101990f6e05980cc87a304d41a24117812e0192089c117067a044a1e6c2d3067d0ece16a8118875b0d3c19b41e386a609641a24061801e078a003c00700c10e8e1ed83b286ef0f9c1bb403387c600ca1d0c3a307410e561d1839487170e8c1c5437d87460df21d5c3ad07550f061e683c0876b0f341da431d87d20c721ddc3e907750ee61f483b8863b0f4418e46df80421b8a161c0210dbd035e00680d681ff008407f40f7804203da07cc02101f103ee01080fa81fb008407e401180420b0a004c009002102de00680b68d8b0d4c19f408b81160196005806487030e241bdc3cd06f50a861b082a086e70e041b943a9834e1afa1cbc3a9072d012e01086c4804f012c013470b80be08240244709828a01220a3c14700910f3e1e783a307420752383c01d004608020f7c02303dd0dae0068125009100ce1b580328e0b02c408c438f82520c32075c01901d50dc61f3838e86df0dbc1b84703873a0f661ed83d886db0db4019438d82c205b21b3c1d106ce0e3237bc6f702d50f9605581e087a705840b5437f8016025c0bb8064827f0dfc09f436987d20e32042c6f70655009e0428033004e0dac1f1836887030f941c0436f87a60dba37fc0210dfd1c060558280877b0f9c1de46ff825a03ea1e5c18506690d961b283ca80eb007c03a46ef86a20b9c1a340bb8dde0e3205cc0b901760c82370c1a90dc11bae375838c8dfb058437dc32d0df305b437bc3d7070b0f9c1c2436387b20d8c1ce81d08deb04dc0e846f386ae0acc19a46e986ae1ba21ccc0b300090d9e1b383988de3027c0e94387870e074c1b1839c8ddf0fa41c146ed82be05b2375c3e907a91ba615683328dcf02ac14146e5833606740b480f882b30f6c1c3414982b2052402446e3817e04bc07c46e1814e00ac04146df825a03da36ec34f06691b6e011820d03dd1b660d1819e8daf0d54150c1a7067d015600480550021078e0f182a1064102ce05980b506411b56104822c8da70d8419f46d1840e1b3e00781e280b3002402c80108d9b0c9411e832c8d970b6c364c1ab067d1b1e0d4833e85870b0c362c12f01f51b0e19582970d830f5c1d8c3e707611afe16d833e8d7b0c9419646bb82760bfa095c163035e063a05bc0b70256035a35cc13b0215) (q (ReplayFast.packedGroup 6 0x1cfc19081a5103a1fdc05f8004818b031436087650b5a143c257832502be08f437d45ad8eca0c8414284e7889e16b427385bc889f03240af844e8d8303143b28505080315ac2aa84bf0d9a0f743ee83650aee201c2c6432d82761aec13b81d481f305640b840c584a20312075c1b910061c32062c061034a031407c80730a7e18dc06487cc818b01842c780730eb9013e16e8355039a14ec200850f104e0c9429e832d07ae0f7436083bd06ca031441182fb05fa013c075483d86a20b9c33f830f07d20c322dec7dd0b7920ee081882290731ef441146c186521b0414c482985ae1cba413c2eb02921fec024476b80e6209a030c2a90ed60694005880d066620a4404871d046608d4135806090430edc1d883a1078e074441082fc8fa703243e943a781920e9a330c2b30cc10cd60c38334906f04ec020482385120aea2c5c2510b151fd6128850489cf032409d84e7043a1aec1e383b1070a0a643fa44e789ce208c04f87a0906b057c228483382be20c60648450905f05a4416c00b00090f3e1e782fe905704ec35d839f873e0742414c00b104f20243ae47498de21d240b6475d834a03e63ae80f8904b0acc19948238b621f1429544b3813e12ca1d3c15f001d0e7e1b2839e874b0e941d383d907820cac18a82ba90430b740d686dc900304ec17e476b834a05940e087f710021b72372c1b90dc9010604f81d4806b0074011803500821daa40fc8090331207600f800301f1206e21484250009206611c84bc8ff300f43fc4817841e08443f5481585160b7c15d481384a21632408c2510aed203e00f80210339203601a803d015e1d9a405c2510a7d20260b480048dcb067401086e4900f087435d4805827607423fcc0950ff11b961aa81b90dca0674097834690070664400c2c506411ffe1aa81b906911ff611e84eb847213aa3fdc0a703c11fe6021809b0dc90cd61588334833705940e0819a8fef05940e081988feb1edc2dd47f382761fc610e879a8fdf0b7417e47ed800a05a43c947eb869e0d123f4c13b019202823bcc0c90cd10cde18c83368c2b150c31e80c90ef2185411f84f48fcf0b6439847798c8a1de42ca47e5851e0c823f1c63304a2190207cc19f033604b407c47e18b0e09442c847df8b7e09442dc47dd85ae0d4439747db82ca0c823ecc31f03311f5e1ae872e8d070b5c341416f82b205ba3eac6c106511f363e682988e6f0d7439b41d983b205c23e9c1590f6d1d663ac867a87ab1914128863682f7034c0bd43b987720f523e8c28706461b0a37ac1ad0de91f3e0aa81dc8f9b06340b8438f871e0c4a3e4c0c90def1bdc35e435786ae1f223e5c2250619051e0ab81468f930acc1e547c786460caa3e2c0c90f6d1bde0af86f68ef31de419647c38f7e1f06309823f09e11efe11c823d09d11ef61df83a30cf51eee0d787528f730d3c1a447b782be05ba1acc359067d1ed61dd83c48f670c9419547b183820d323d7c35506890c76145832306391eb610881ee888b0b7422247ab80ba08b23d4c6f7065d1e9e128858e8f4b08741de83c705f51e8e10e82fa8e071c0c0ea47798ef20f5a3d0c74903a91e7e39380bb07a51e761c5816c8ef71dec35e478d87161bb239ec3710255022611e873c800f0224003472d85aa1e3236fc3550f390cce1a783328cff0d4433f42c5858a1b7a36ec34f068d10c62298427802e0064393441d8192043a1cac72501921cb41e1417b82ca05ea0c9c2b10db9043621582d308621c941e18395021a0b5c21a82db07ee04ec20c841d084e1c4c00b80190325107620e82d7086a043419c80170032087416d82d308560fdc218813b0e4a10641e183bd072a0f1c17d82dd068e064e0d681b9032610521bec251084104361698431021a1c94215410d87860df400a8019021a0b6c1fb479d83760d1a3cdc2ff0eaa0cba3ccc26304611e5e131824a8f2b0d4c1a4479386421e4614780048f1f0a8c10a478386ba1e0a3c6c0f302291a6e19182870d360caa18ec31d06550d8e1b1832e8e071c0c197478b827607523c4c081067d1e1e3aa82fa8f0b03a4095429b831a0a6a390c2ed0e411e0e16c833e8f030c9404286ec8eff0bb41a3477d80e605940cd477b87ae0e14376431d863a0f52013c017004d1a0e1af86828ef30e140b8477785121dd634d832e8edb07b4164476584c610b23b1c2870529110e221832e8e8f032414d40a182be0282007c3370e89002e007800b04690aa60c383ac801b003c00682e705511cfe006800b038205940bf405180a2002210ac2150d9d1c561a8871484c307a4130473d813e02a6054832e8cb706ac152c075010505e612c81e30e260d4c3b1865b04fa022c0bc82310da20a9419046f983de0802355c3bb07051aa60d08746815b02b411382808d470d7411282828d370f5c342c3b105291a0e0d0833e8cff0b9c1a2467b85120a52339c1bb0ee919b6124820d046d19a633483b5052e0c5418d86f7065519a61c483dd0ccb05bc18c832a87cb0cf419c83e48cc3061c19a449d893a05b232ec2890e7e0ae21b7c1ab05b600bc08c435b804600841b7433586b60cd2228c289089f0a5c19bc73d076d04fe09f833703ae114219bc2510ed2113a09fc1d7027e0cdc245876904a211f2222c1ad068d0cde1ad80d9066d04fe09f84448cb70964119430b85a20c2a222c1d7088a) (ReplayFast.packedGroup 6 0xbf409b813b0a6a1fd4311471383761c4a37cc33d0df121260d281988ccf0c8c333467586460bb4333c1790c4918a60bc8628820b041433a8667020619c23adc09500e91b560b2807488d70d840d4846a8d5b017c36a4381870205aa352c2d501e60b3a350c1ed0e21144616982db00c1042616d8510820f04d43ad4105820a1ab408386a4820b042408286a0903704a4182815a90071d7c07f47e786a21f9a3eac4771005018e03182328f63097438a42e385c6206a375c6bd0dd604aa1f3c35f03520f9a001c0030f611f3e00e802107651ec60a780cc8f3b0cec406468383421a0a3b9c01d00421dca36cc1650d05007e010801f02ca1b6201fc79d037204fa01ec03f007a04fc0e5479d827e1b46010801f09ed0366010801f0302036427bc1a1033913ce10686d10401138e33d8759076e0c643ce44b18faa19ea24dc26306890fce0f582c8810b0c9404287b685370c6c0b54295809e13ca0cdc0ab04fd064e135871482ff132c06484fc82fb0584076c0e90329024614682ed0595013e02784f505da13c442784f9012212c424d84d7098203b41eb832b062a0a52076c04f09ea0bb4278884f09f20244258849b087e135a048c7790981013e27882890982013c14a84d6809f1304278817d109e13e427183550cd2030c14d84b10312034c19d804f07e6002c0e0816503361fdc0bf80ed09ee0cac18c80910f62064c39fc38902d90246048826b009205360a68029023913de39f84f089c713c442784f9009e130414d86c90961064e1b2884d09ee013c27882dd05da0bf427a81370fe905f60be819309f105f626087cf09ea0bb4146804f0596039c278817d099a21240af877907ae12c41b880f309ae063c09581ad0e1a138a0bec7cf09ea0bb4146804f0596039c2788779096203cc26b817d107306b4155c47704e105f606982ed051a0aac0be429590aa0a523e7c85709e220e43e784cc90af13c442b867a85570aac117834c8e470d540d381bb0e45215e26084d710ab0edc1c5838c907307040bd404f85b613c41698839009e135a41cc2db09620b4c27a833909e203a441c884f09f120e63ac867b10720c641d782dd06d20d1c0d6818e90a711140e8485181de1b62427c2b10665213616b800b07e60abc39d484b85da1b7a424c7b30999016e10b805a908f09b41a4484585da0a9a1f4c7eb07d21b72421c2f7042e0d22420c12f01fd0d9e09581af06cd20fe1aa86e506911d563aa82fe906b126420880c90875209e0d48082903b1d7c07b42c38ebe0b0a0c8c1630321197e00c80170cbd037602880dc90370a3415347f585120ed41e087f5052d03ee1318248817f03ec07b80bf05910c3e172830e901320241cd480b85ca0b2a36bc2d90dad06c60d881d089370a3424d480986e2200e0b081908eab1d5419547f986a20d1a3fac8230186039c08a472983461ca23e4c49b01e61f6224dc2d509351c061b087008f5b0b1c3d6472d83461cb23d0c34f0f9105463d0838c828705440a180488d870d4c36147c9868a04d41a447a7835207823d1c2f5068d1dae38f834a8e7720f4377473983560d4c35f428184be0a0237bc2e90e71016e094805a8dcb06fc0de80488d87095c14046c186760c4a1f7c6c1047208f41f746c187e608fc23346af81a20302085c0e902151aae35582ba8d330f4c08182708d07007c010819e8c2b008c00245c186760c3a2dec12302520b2a2ddc0e9031d16c604980748aef15dc2864387870e05aa038c0710495169e2a183208aef159c07485a28a87059c0024511805e0802057c6af039e1a6201dc03b008a02ba273c16102be169a257c2d505410a6e14480c90d860c6422841d9819207620f7c1ef040108d614d816a813308d404c823089470ad407044958a9a03242cf44818ed22022239c17900c1101614482b88803154406485a4866f06943fc41ef841e07ba075c3530e760d12062c22704420122030c061009e031432087c1009e031424084831012013c062859100c21904257877b0b7d031612880c5009e1d9423a8473101103160758765018a013c12887dd0bf614dc318860f0f7e1fca062c04f00c21f8c0278061092a12643b5404f80c203140ae8165009e0cdc2ca86450a861704064816b07160f843d94337809e03140b4815d066e20c4202840700090cde062804f02d2206a027c0c502d2018402783370ffa129c2518004866f013c0628165066e10043b282510b761f2429d4401809e018425184a71012031219bc0c5009e10bc2198808809f03140b2815d066e10043b284e7009e08e411e83c9906212b2027c1a503160d540dc86e50ffe0d1c00f806f04d60b741e48251009d0f26064816f0dee09441e485bd0f4616c2273c76508020cdc0628165084a06e438682dd04a21a0c2c685770f4615543aa86bc88030cdc062876508020594128828909ce1f3c28744018fea05941288400884b08e411e84bc866f03140ae80610eca0cdc22880c910150cde3b280610f4d031621280c500c20cdc3228615064a12bc2e043378d82031419b84af0a221f3e1928758866f1b04144842501921b0c19b82968d83031403084250a8a032425788350b85109636080c5034a207421287930d36164a3aec6bd0e7f0f5c366c3b10cf51b0606280610b31031612880c501d7069407545ad86be1f3a062c0c5095f))) (q (ReplayFast.packedGroup 6 0x144404c87ed09e514c604b852f86a61cca234c35310b1025e04b873f08d1123607482df102a1ed4400446d849a0b22234c097109e025c20fc34f0d7a026207cc0f907390ffe1a786ca84fb071c13e409782f2025c2368469101a107c0d583fe879307b4390409782f2025c2ed85f70b06188430b84ed013e054409b813b0a6605b61cc87f4812f025c29783990a8620b43c9875f0c3a0a8c34d8531019215f204bc179012e176c2fb85830c2e13b42da81610e45025e0bc80970a5e05b413580990d9e0e6441687930f221d7c0ae82a3020e123411e87fd079212f2246c5790ef214b20b6c179031214bc19783d707620e1435b87930cf620b40ae875f02da186424680a883a701ac0d681d2812f025c1188233105a0e6405680b9056a08541a6837f00ad14be0bc861b0c261efc0bc852e8c3320442bc452f8bae186c30c85f50c2613a42bd832f013e05841f087a90742030c3c581d50ff614ba30ec85d0cd2176c30e885b82c2003a3ecc85b0b050a8e0d587d8812f06241cc882d0172037c119809900ca025c1a682a300ad037e15a805781c6037c02b800890bb160c3e8857c87ff1de41ff485b819214ca005c00b06891d060a987088e57079c395405d86a21d02005c00b00b9001600580048733002c1cc405b8016016a333c00b0ccd189e0058626828f002c0a3479180161e4229ac00b0a69052600581488b4f002c2d3470980161c221f4c00b07d1207e005881e8287002c0a146e580161b9237bc00b0ded18560058614818b002c06245438016150a240c00b09011fb600587ec8f27002c3c9474d80161d32052c00b01491b8600586e08413002c104404980160122352c34f0b41096600582590d49216639988578e7611ca05dc0bb0f89161616b82e503da161405f8795825a1772075c00b0f2a0724075485585360f1a3ccc0c90f3117e607485f8909b0744073813706dd20fe005823b107d21261a886ca814306bc050472185a61c822acc00b037615623ecc2db005e046a352c05d03c516f607987d90d49014e2de805302b51cc616a80f30f1e1cc238cc321049b002c38c413d8016095c126805d04ae04f2187c2d1061d211616986c690830b5419f46e786c21b9a41ec3550d9520763a080608efb06943be46798036005c33c4279813e09e240dc2d50d89202e16f80a890130b7440047fb826e1fd60d5802f05b604723b7c353068d1b56143876e85c303d40cf42c985920b3c097881c84370b8410d82fa84ff091c13f4663802a006c331427f8daa212403a427d86a61e8a02ec3530f2a09fc02e827c87670b5414880f1059508b60d180f30765011601b804504591ade15a86b680b70d1c02d83488fcb017c116478786aa06e43d3430f86a20c3a357c0f105221aba3a7c06b03a5030614880c08e93094425f4723835e1d2235ec5a30d9d096e157800c800b150c00282910641074e40481d280c7096c0314667819600120c8c1af0321197e056820c87a3098c3cb834901260f422d1c26b0e9d041e176837280bb017408345a18e761af22cac1a90ff5003600686ee83370d840cd411384de044a2bfc05f103515c60c087228ac70a3442244c785a2202a11dc3530ccd082e00a865e801b003441e40ad82ce1f92034c3610159001e03480068153131c2b185a30416165411d85710b4206b42bf8239015116863fa85a106a21e1a263c23b0ae2082c2ca809f098d1fd626385630b46082c2ca823b0ae2027c11e832f07ba0f7c1b283ab0afe087413c825301120bec0d6877185ba0d32127c2d90d9101fe127807f04011af639980608b17098c3dc837f0cd9158e10585950b160d3c3b883328ab30604313423b8ab208ec2bf4559841616542c583550552168c3b282630496158c1a4867300d606b42ac86bd07ae0dc40c84787841616543c383488c4f0d54313478784c6162a38ac0b11081099e13387148477082c2ca823b098d1d5e1bd81108e5701ac12740d581aa0302105c259041510ce3ab832a84170d4c105442f8f0e0cba105c349086610bc395827f04fa0d14083c20b020d1eb6064800e8f330a5c0c683d28f1f07b419c82cd06820922132c26500e11dc63cc878f09351db607a80c08e7f06141d641318262035a313c62706911cee169872e8d53098c22a46a186ca0e2214dc0c907620e1414d82968ceb208c34e83be829305241af87a6846b058411a466784ba18a617983448c4f0d540ef81dd00b60d1a312c1310e150f2e15883ca8c1b0b9436f43d187a20d222fcc2bb0ee2063a2eec2e50ff116de169876c8b0b07b43874535855a1cea246c2910d4111c616a80f30346046a18ac2d709190bd619181130c4a18341cf81130c460c543ba41138226078a08fc2250625044e16e86750cce0bd417982e70c5205e4313860d0226047c19c833b06aa17e43fa83dd065e0e7e11f804e822711c419285b700160c6418a81c9037601242fc839f026e04ec29a8623005a161422880c30226039c15d83c10e7d0e7e19285b7037617e40d6839f05f9047e33382f50cea0b9c314817908e2002c17988470092189c16e83190b0a047c2fc85dd05f60bf410c8137027614d40168623109a0b6c08987ad0401177618c83650e7d047e2c28847064a16dc18c873f08e2002c024831507820aec07386a90bba03a408f8534909b030c22847f586ca) (q (ReplayFast.packedGroup 6 0x78438688470252210c179803e83870d5442c81a9079a06f40df811700aa07ac2da81c50dc20cbc1eb83bd0a6203ec24d81e705ba101405481c305360c9428a41eb8a4608a42d881a903fe020a0e1c0a905361bf428f406f80de08b2097c0f506e501a60eb80ab06c206a43808069107e0884097415b85a60bbc1f9402d85a6068c0798471005a0074417814d02b6070c17781eb059913de41784f6840b1cac102428f82d20a3a2bdc2e503c514ce168876089ef1ca437a872c828b0bb40f1403f82a6051401f804885030d4c140428f85221db206ac28f01a9041e1468106812f04a404b427f812a09fa108c2ed0edd01be079853309ee0f94108806e831b06343a34135826a07822bcc615049115a6068876c81ab059c06a456184c619ca279c0ab09e515760dd86268aa72064260452386aa1b1a07ac0f51059146613187fe8a071d5c1c444f583721772278c2390b0112b611184ac8947072425142f181661c5a177c2f105de0122276c355037a1e8a1e8c3d10e1d13ae12885408627088c189412585ae0d44172830b044604921e8c35100961e541e844e38f420bda1e8c35105ca0f442ee4115822a1932267c2dd0cb912c6281814687bf06bc290404b80961bfc1a343d18e160d121dcc2cb042b0084416420d8ed220b20ccc2d30d89056e0cc8093033d04562f680e90a95035e072811501c500e601c80d6808f1b3c10a820d008e02fa021c043006e056a1d5c2510c690ca636d8098825f1b9428c40f7825e03da165c2cb059a008c1264207840e1f920f2c6590d6a079435942d987720caa13cc22503de1cda136c7910b4d08f63fa82a30246200a08dc021003a046a0a7c351069104960a3831080a3053c092805102f213ac27a414f829e08f426784e3096d08f6028814f047e08f40bc85b2829f0494192805106560f5c1d8867b0f7e05e4278412580a2042611f805481bb1854084405180a20374054832f07ae0e141d8849d0b8903760bc814f024a0144030832f07c20e8406e877709da133c2df88370a25053e0bc812500c201443bb87df06a20f42092c179035620340288125065e0f841d08777099e16fc04f81d5026e05b2092c05101bb0cbc1eb83b10cf616ba028c32500a20ca41eb83850dda02a2028c05101ba0c9419483d706e20e143ae86ed0a121e14239856081bb0c9419483d7070a1d74376856e80a301440d5832506520f7c1d583d7070a1d7416d80dd024a0154362814f0dda130a0a7c6ed0b36164410e809f04f21eec12985230fc1049616d81ab029e0abc3b9800c81bb1d740d5832703121adc192832907ae0dc40a780dd06de030c073808502561f742b0407784da01da028c553064a0ca41eb83850762049416d81ab064e1fd4028813700aa12c43028755043a1b142ff4051829e0b6415780510239154e0d5832506520f5c1c283b1064e062435b80dd024b030c14c87b70add03760a782d901b9045609280d681bb045408e80b701b915260c486b68a67068c2de452d802e198a03fc33d00fd0536407881e82830b6c0a640ff823a046c0a080fe8a570f841d083dd06ca04ec4298800873f179412885de838b08e41cf41c3838a070c3a64523885a1582076c16301d914663b581e08a0709b41a244ed8c96171c2a485eb09da1812028c18900a20392233c13705ba119a276c0e90dd513a612e80488453098c33641c7838e0bac3fc42238452088c02440bf817e0b32256c33d0d81128e0e3804888cf0cf42e0446586ba0b5c3e5411f86ba047a10bc673042e1b7a005c353001506de0e0877c82f706dc0c0817a87cb068c3e4438781861fea08fc2d7023d0cde0a580fd86c202ac3d340798ebe03f202ac055104a01e2141c1af0bf1093e13487b90126092a03cc07907ce015203cc24f00f213b20bbc7e702ed09ae157825785ae0032127c07900aa093c42484ac849f12f43bc84e8844f0b9418641d384c60d2203cc17900aa0d4412781d300f205de0d2881c80f30d4412780790bee14cc3ec85830c2e176c1e98161013e09441c483870c220f040d68585068e187c16e814381d2208a03cc351049e050c03c817307a21de430c407986a2093c0a182270ef20d4412781430ad215e430c8553013e161424d82630f2e0b5c19f80a900960d2403c80e9046605dc34b422786a215742ea80c904a21f442e985d905ce126a0a1c5230a0614b428c809f04a2050c29541d380aa05e41a885f50c2615ec04f82510c1e16842eb814384c61e5c0e983488267079c070c0e90409025e01c81330012038202ac09700aa050c3c381b90da20d5441e85a10e76066c141833704ba089c384414386aa02ac2d0406f80de050a03bc26b0091015604b82a900a9016e0b0883080ab0f9404b8055104e0d5429882630ce61c741194055812e015403b80a3014e095c1aa883d07b61e5c30d826b0c3a016c232825108cd016e416804900b602e43d184a28c3b06ec01e86e48c3719cc045823287cb025c0d4835503fe0cfa12bc1a906aa0cfc05581fd104e07cc2d8807504be0d220f9c2570d8607cc12441fd83ae00ac0fe870104ba097c02486e5028a0f922dac26b0c5115f60d485588a6316c4423807489e701d44134097812e13cc0d2817900c22034126882f064113ce04b81a50a62203427987f70a2303bc41644f3812e14c40d2880d005e) (ReplayFast.packedGroup 6 0x60c1e4869b0989060e25f825102f2130208fc3eb04de011c0548251097e0ffc02f40478982047c0c182dd008d060e260834f0972060c25d81d510460f0c1de83a1078e0034365832d0951075607483ff0951060e1f58182823f13043b287488223011c0f184c081fb132c191822881c70524034408d84be071c1044089811a038c21b80890d96017c40940e381c6163409e859b0152165c278877681c70944046c1790b2d02261a9859709e20224004859a81130d542b9808d035a0224006408d86aa15cc046809f001902361aa8573065e0f841d083d7077a10dc12881d50b1a04dc0db808d0682038c12685b681c70ec4054867b0b3502362b2834d0492115416e811103ce02a415e850a80f30cec19e81a90d961cbc25d84a90972050c1de83c710020036264807906ae01e41f5800d016a0b9c26284cb0646023205ac1c706a20b5c18880e3068d0236265807906560f5c1f5800d038e026c05a4079811a12dc00682d707d614d426282b3023e0c3c054866109761a941ff87430972083c254400d801a0acc03c808d83de132a03cc00d060604dc1a8808d06ae1b7c1a384c1099612ec0d6881906c5003603c8357001a132a03cc1ef099601e407e41ef8012130a07ec4c105ae0fac1a881ef061a0ba40a3824f0e91003616b83eb001a1314191832b07ae0b5c1f580df016b02a436684c2811b0fac03187b1028d01e61ae822505ae0e3c23283eb0d8a0ba407e808d0501011e1f58251097e01e441e83ff0996011c0288543036e0c8411e80b50f220a4a03cc251097e01e426582630fd501e612884bf07d6017c03c86df03fe130a03cc251097e09bc0c783eb00be01e402884c307b608a419184c501aa0832114c7590151089e19182d9053d019e33e865700ce1a5201ec6ef007a096a107c16301d20a2c1b3846705050816085869d06f10726334838702a3054413b82730e0505463cd8275079d02761c6838306d205840d582a30fea039c09b819502a201ac04e871a838706bc05f419f8d52098413181e4831f121403041118fea1c541b740fd828e12b2050c0510c16172c0d785f0804b00942f780a101fa044403040fd8142190c01280fd0bdd04460508643004a17bc12884850c6903f60d2849f04a218d403984810a22067a050c0a106a6009442b85ee8143009429785ee804b009407e8609014217240d780bf0b3d0286012818b0142127c11e854305e102fe1c68383070a0da41cd884d04e1028601282d503561b143218047075500962cf80fd0c121534324849507a60e241c2837b06ca0e6c05f865302761ae43c5810b022202840e880e7013a194401285c9035a20241a3834d06720cec166827f010502fe2cf8649092a0f4c1c183690a9a0d4405f865101d2063c2228270817f070c0e3835103160b9416885dd017e0d140e4820f0249070e2cf8649092a0f4c1c1836907120ed42a680fd0c121724095878501ce19442638285052d03f641e859f040a1534113838306d2070c102854d0ca211cc07e85ee844f192411387c50b910816321849f04a218d402f864304a218d411385c90ca201842f786490a9a03a42cf815f092a05bc1c883bf040a03b2113c49f0af9063e2a680e90b3e125433a40fd82c203a40be818f00d606b407e80ab0352020c0128137066e153432480c90a0605c2111c56d0b2e04ec28341e185a602fa0a4c1a102ca1a0c2ac40a78292029c024418383060782110c0e90d560e32098c23b00c609f402440d3826207fc069828504d6105c1f7877481a70abc06982e7054d07fe0348050826304c400441fd81620332037c1b900dd03c625a80e909c1023e2cc8641011e170c078878d076d03c6245882d0b3203c43a3854481e3122c33382a301e219ec322408f8b321904245882d011e151433381f38ebe0a8a047c0c9091600143e68644811b023404787b883e31b7431287ea83df0c141f4403b80761eaa0f6c34f079507ae29384b30a8105fe0bf84b483cb138c3f541e1835215720d3c1a70ab904ce099807e8197059c06541c386c22112060c16701a202cc3af80c083270a1c3cc413181a604c20adc16503821ca2065c0cb0d5d053611582d7005607ba09fc1650ad104c615782e28233008400e811881bf071c2ee80df01c70724111409b86a20b9429985dd068a026c111400981c6212400440e380120d44414800901c601a402880e583e20f42071c06900a2035c00440df86a2089a06bc3510a660b940c9830b096100260bc80088173199c07882a2816f033405883e2808f07b416986c904921e3c1a080f1077100260048055047e08e42a9878109990026034800903562034028804705da0ecc4164047864e01a42a440398ed2017a004c06900a200240d2880d007201a419381a503120f6c06f80b7017204c40a6403981ea041a004c06900a20b4c01a8009020e1d7c416400980aa01a402882d3006a0c9c0c483db01be011c05c80390011017e169848503da11b2023c2b505a6039406b80e3008e010c02f829102b60daa04bc2d30a4501a641e8068808f0ad402381e480d306a41aa8523079a216404b80ab03fa01a40f9825f09e5025e1aa8859027e06a437183270386029c0f0870d06920f6c03b84ed056a025a0f0c1c3014e028c1aa8859027e06f437280770b46019411b41c383520d541e686e30386)))) (q (q (ReplayFast.packedGroup 6 0xc8414282bf091d0046000832f03421f0c000400780020044195800100fa001c00b801b00320c5c19283230816024c20984210dbe19cc42582dd04a602c4054409380020c8c2058325062e01f40038017003600640b68093088210f43ff81b904a61c3412282dd05da0e94224409382da0004191840b000e05ec003809300020c5c03e80170036006422684570dbe19cc16e825301630e94122409380020c8c425840a80fb01f428c800680fb001c03e810d0a4501f6000800700fa01a40b6845280fb1584003407b888e1edc2154031886210aa008c007002200c2029c0150032043a018c03107ae000403483850dda111a018c00100d210aa008c001000e00440188713011100c60038181000e0f5c1b880110062004c0d340318002038c1fd842707ed00461eb83710856109c0a48452800f106400383fd00021de422e4007800611740048001800200441ba836902ce1164234800680230004008840f002a006424b841d0871004639c8007800212240f28001000e112c00881b708b10046000816d0871001e0008439000212240098007081e004422c825108f601cc06e4011800205040e18462800f000400b8019000e11643cf80c9092d001e080800109120184128848508f500060a081a10d4a001c1ff8001002207dc1054011869e012c16382c30db9001e003834f00fa0cfa003c001000e091c3ad4007867a205c00987b90fd61e8404982c103961d0c13682f680030ffc0cb807b00a60ffc1a7801700360064344804b025a078400d801700321a241ff8053069e065c01880010686004434987890d021a34348800706fe19e2029c3ff032e0d3c00b801b00321b740f986890d1e012c07b8011058a1774058878900a61a1c340868b039e0ff420c80c908b907ce1ff807b032f0d3c00d8015003219bc02581970dba004416282c8832f005400d80190cde14b40cb81850ced06460c884128343004c12c41418552125c10081a1094a05040f982a1081d07ce0f9843884030684252814106c20cf421c86bf081e07cc24b41a18872081c207801500320b4c10081a108b2109c1c9837b083a125a103c4af02810806369814083e7005400c839482cf109c21c41418282059c15481e584a211ea0b6c477084d059e15484390a321164213839306f6005400c8497083a20f4207414185521222044c77902ce05b419783d707ba0f841d883650742050419680890012071c0ed830b03dd05060b382510282040420d856b00be076e33d80a882db10940b3414182ce1de40a08425065d050603486df05ba1de41eb83b1077a0c9c1f381ff07ba0d9417e8097015220ec0a041678ef20752053c35f0146029a0a5c00d071a01da08cc1e503a902e60d5817902320b54291880d017207c208ec11902370b540bc81ab005a017405980351059046608c8765047a02cc1064119823205b4424817902361ab410382308237000c16d802f0652080208cc179035620f440640ff8e0a047206ec82d105e2142001c0ff01ba000c0a582f081ff06ac35f82db00061e4c3838119060e00d413d876681bb0b6c0d5811b03e620b2001c16700060074416400381ba05940018063027a196a001c167029605940d582db105a03fc01a8003023103760d586bf02ce076c13d80dc83b70ce40d585430232076c406414b82960c7c0b382d50c2a085416741f1901a20b20a5c32105220b540d5814b105a1b14406414b829606ac3e7871882a70d540a985948147028c3d3418d831a1f120f6c00d055601da0f2c38d023d049e37b8049068e049c188419f87a6047a0a0c2990151048e14d839b078e0cb203bc07702f2047a03bc00b104a01dc005819f045103ee0d5884080ef01dc26e80fb03da002a07dc00b05da0ac419a81f080ef03ec03b84da81f7136400580fb09be0ffc255814107620f1c091805482830a64064800c8247002c403833509a503ee00583ed055a095a03bc229053a0adc00580fb04c6205c0f2858b0de5002e270800d09b21de42558669018606ac1f6800910921fd415181410afa137c09b812309a601dc116800b023e08e402a422d865e0d8c1ee81ad06ca1fbc1a6422b84a2047a114c25109a908960d586c4844713d4030420f825a07ba104c28d0ea104fe148813e83ff02242d241e385ae09e20eac1d503c6164a0f8c1f10ac507be2ee86f5013507562c88763076a0f740ea87c70b3107561ff818783de165c0f18593030e088c2b681d50b3220843b18590830f07542cc818703aa0eb42cc41ef83aa166415981d5066616620f1c1d5109e16620eac59100120754214800483ab1644084c0a9001a04243bb4143828611142dd411f89ae179408f85e90baa157c11f832f03070f5c1d883850939047e2f2873f109e179c2af84e706661eb428d83ad06621b2a088c51707be14a207ec54f05be154203cc80b0b49011e12884f8801b130c00680fd09960fac1548259008e03f4265834f079a01e40d284b880f303f426584c1023e12dc25d81af097a0ffc10e882b0951011e07e84cb097602a402384b700f2130425e83ff08e612a425c88070f0a0da41e24079815203f4265834f0976044426282df00f20d6416d84a9091a216425c411181fa213c2654047815203f42658179008d03f6193818301fa13140bc84c102220b7417384c9097a071410e842e8307) (q (ReplayFast.packedGroup 6 0xe141b883a103a21a642ef400f805e05cc0048001005e021c0b9805100ba0694192858707e2177a000c0b90002004c00d800f005314ec017803107ae0ec433d8536801f00bc043803107c20e841ee83650ef217ec402800f065a06b416e876f0c45006e009802f010e00c41f083a107ba0d942b5850501aa201440081ad05ba1dba009c013005d00060178001002600042c6802f003600c40ad83d7087e178200dc0010c6200240174001805200bc0438055000215ac00d850501aa044c1a9852b0655006e01781ab05aa1b140ea87fb0035000601780bf000102160b28718800300a401780870bf6161c02a80010bbe027429b813b003602c431140018b0e021c2fd802f0316046c29b87810b7202c40004029818600bc0438097005219a42fd4029805e021433485b9006200a41eb8379073a0e141e9816b0bbe05740d2815b0a6e1ae43a58804812f030c017858708461f442c4828d0b4e00bc00485b9010a161a043c069005f11f402a8087034a1f7442c863906720d4c315821d012e14fc01780cf078e0bfc09b80ff1059033e04380970a7e18cc1d8811b0cf618da04bc055010e1f7431c885906a618ac10e83550bfa163c09d863310aa0bfa043c58f0bc60584043863906a2212416b86330a7e148c06485fd07a60e241c18385076a0f041b4839b0e8a009406781430c6d021e04380b90a7d021e31981790c56163c2f18161024620c42fe80970c6d000602a803107c20e841ee836502e61aec400878b100a201c101821f0242021c0da846f0001035628280890b0d033e08382d306b6083c37740bf830600c2011c02100461c4205bc16905c1024e08d8092816301a409e811306560d4c3bc852b0bf5028e0248095838e018c09e8125029900460af8010812701a4028407d8c9e07fc2f9840110b501de320811f03260752034c09300d201ec03b87c30fbe1dec3f0407b8156075c0d4835500f600dc0df80a304be0a0441f834b03321c7a03dc0ab00ee0d5403e80950696097403d409583ae06f40dc80c509e61c0401584e880fb0d5405581a900fa075c062870104ba0d0c0a98048812700c41ee83650dbe0b740dd81a900ee0d542b881810ab216b40ee846b005a04dc17e825108f101f6094813480ef098c03b407b83521e9c0ef80d90e8101de1aa86c703ea0922037c19f03a9014e18483010169013e134814e808f06f4175870c806305e4197832b0646015411c823f052900061cb8000805b101c0448482805305641ec8664803708e43f8400180020db200cc2d70625005e1d68185109e107a009c58d0a7a1de4318401187021ae2007c13b0866054417a400d827a1902003c00d000e139441e84b506aa004400784ff09fa168402d80768023001c2728361075212d427e800709ca003c27f800d07ea15f441984d0801f13f400384e507ea06a42ac800709ca0d5400780fb0969003e268800d001e01dc0b0800709ca0d543e287ad070600941b482ed068e06b413880e7020d003e00384e506aa00341fa81b9029213440af801102fe003c3bf8024802306e40d4835500de03cc1a483e50052067404a82ee800f001c2778047002206ac00b87830a01004627e801108e612d4006801109fe0a2400b850100ee03c40f6822105ba004a00bc01109fe003400b84b502fe04ec10284730015005e00384ef05b6094411284f88023004403b800d005a005c061809c802f005c27e8011003206b403b800d02c2001c277800f003500b60088017003206b403b800d02c2001c27784b509fa1eb400dc02504a2084402740198a0201dc00680bf096a04ec0e8839b070a052a00bc01100ee0b4c00683f509fa21240bf83d30712096c00ac3b50e8a0092009c1ad0ff1004616981a5000e13bc12886c509f1001e27e800d0eca01dc1fa80070d9612d402f805b09fd001e006838d070a0e6c1c48365027a13e41fa83510a020e64196809d09690006000800707ae0cac191840b0022051402a8001000e0f5c197832b0646071420540078032030c00a8007005a0042003c371000e005c009801b0322105200dc01300360dc400084270f6610f2009c0130029006600c8031070a01ea018c01502b6004200cc01b000201f419540158062006c1b8837700220004029801507ee109c3e383fb0656102c192828d0fb60fe200ac007002a006439a843501921242029c37700a6006c1c280010cca0fda03ec371070a005c00c8319032a05ac20a403180360dc4008807d0062069402e407d80021f1c069840a80f70004004807a8037024c03e801b06ee001c00a8019021a0fdc39a84350fae0fdc00080890855024e03e801b0022024c0ea873106f9024e0d1881b002101f600d8371082a00c400b801906e2065418d868480370dc41bb80150032109c00d807d07f61074018407d80360dc401880010012004e00880cb002620b200dc01b0022005400c82d300fa02dc0fe81f70ce2036c335407d82ea004c00880f502be0c6c009882d00fa0004004844680fb00040088013051e0a4406a812f019e102c16e82268037001c1f083a1070a004400984f7018605c2008c01100361ef4392401b8022000400d84a103420224424840c8037006c0d084868037000400880a90ef2103400080110392001a008c01107ae0dc40008007039a0144018816500220f5c1de801b0032) (ReplayFast.packedGroup 6 0xcc00040378fba0084185804e80331f7401082670ed200b401b814706a21f740108769005a00dc0e38018805b099c0e3802c8073005400480390046009c03c4021904a0082023c2b30043008400a830b009a0554023809a809b008400a80d71092008407280148067003402e402187ce0082013c0c907a60e241c183c106d205840a140219092009c00480930066016c0104033804e024c424800d05f200cc01f800b807a023c0054033801202540388009012e00043e98095019203a40b0837907220efc20e810b01da16ec41180e1009a01b40d98032812f03240b0816f07220efc076872b01c1025605d878481270024013884900ee009415b80430116015c095839107461d8a013c84900ee0094024802b0012009c145844e810305840af802680ef0b5c12d876905ae096c00680010dd2094403b400d827a15ec18a86a30102078a004c00900190146004805080530024014407d801201f2003c009000d023e0048110804b0024012408d8012023a045c0090aed02260048400810f002441a4079801210ea03bc009091501c6004846080d700242e840698012180202bc0090ae901260048566808700242ad40418012154201fc0090a8900f600485288073002420840318012191a017c0090b8500ae0048520804f00242d540238012116a010c0090a2d007e00485cc803b002428640158012009c00f860b0152008400e80230b9600342a780c90f8a0b5c1c4803d0029009e004801f0c16008405486550046153c00e85cb01421fa400640238012007c30580210be202a400e81c30b95007e00483550042007c2f840218eca11a400483d4803b00242f880a9001a0074322802106a21954091854f047a030c11a40218012007e00680a90d96153c0648234803b00242f884a706a61b2c015803f0a9e00bc012400b8012094400080070f2e027c3a7400982f2002c004801384a2003e1318000801300c41eb8009003a04040308385023100260048013001e07543e085410886007c08f400f801e015411c80090172110c284400f803a002405c80488017002400e800b0002003c128863c801f007405c80610012002c000800f00620f5c1b8802104a201741cf863b02c205f4121831c804302e400580210001002e216803107c20e840348009064e008c013800b0b9e047c37881ad029d009e12481e90ed201c401181470026150c1908285085a00742bc80b3047a079c125806b00620f5c1de802700d2002400e803107c20e841eb8371070a180c054863d0a8e13ec1e9872702060102013c2b905ba02d2011c00f0cda004c3b4854306420a14216801d0af202cc11e80d10492079c01883d7077a0c9c15a805700860ae41bf8770801f004c00780ad0af1003e0348009003a00c41f083a107ba0d941eb837106ee015400080b900c2003c33f805d04a20e7c02185ff08fe18fc2a0821b0072031c0be80e90f16009c39a401d802601a4060801d0356008c0f8401d80260304066801d1059008600484ea803b0b4c01883dd06ca01a40048021003a117c2048707059608642bf86bb020a0c04249400f80620f5c1c28061001e01ba021c06900620f841d083dd06ca00242a380430c05013e16880de8093018428e402d8946013c024400980620f5c1d88385093a0424034802d0d9606ac00480cb06a607c202fc249000100b60168179011100e609c81b0805708ec13e8063027a04c405280c5005500b60bc802d00ee047c1288001007200b401883d70762017a03bc03107ae0ec403b8079000200e402a82390886076a03cc25100ef00c41eb8385005a046202fc67b0a3d00b6234800908e6017c01681870cd2030c09f882c80bf09440db8000801b05e4006402b80561be4152403f81d6018c0e387b1014500363f1803f0c0e16743b282630f2e00342f6806b0faa06b40a7864f0172152c0038077106d00fe02f883d007d017e137800c807f00fc0c785ec807f15840c5859d0932017c1aa826504c200fc08a80791072165203cc35509321b940e940778b3a0e6c1c2838d0bd9007e0d187f701de007c416405d84a20752028c5f3023e1744290813b019203e402040438c960cb431e402f805e02a424681fe805f058401787ad0c9900be0b0848d1062193a014c07d00f203f416f80770c16048c3264013801201a402a80130b5e15bc192815f02f217fc11c86fa80470d4c07d401382f2004c2ab80550b7e008c28980290b8e0d4401781770b5100be02a80130aae16fc11c8442805308e43f940238b7e08e404984430b51004e03481790026008c0d780b903d61f0c3a94023802605e405c85410a3a1d94007401b84a2017c000401380d20c9c0bc87c30312040402880130132045c032808b045e053c3588043015d004e04c82090466008c1908213105a02f4083400f84a2000600b802f001e000400d85b900620f841d083d7077a0dc40e380870bf6212429b84750b0e004c1a882d70e5e07bc2ef862f01d20a2c13884450575006e01780011092021c00d85250ef215aa00dc02f001e00044248351003603542aa842300c603ac046825d05ae0254093401b802600bc191832b07c20e84007800110921de4201850f0052071c0f74013800200bc424801301a614e43bc85888027003c000802f1092021c2c385fb0b7214dc31680310dde0f5c1f081ad0382))) (q (q (ReplayFast.packedGroup 4 0x9440188069002200ba01ec11d00c2013400d4037834a1b1408e80610a46006c02681a50d8a148c01b80330012009408e8061003609441d3802e80370694406801b007900de0d2811d0d8a0184291880d03aa00dc01ec0b7105900de128801a806704740d286c50db20214030402d843a0152013c24100e9000612a8000803701cc0004019803204040ea8079003500660248015004e0b7400c83550dbe0d1c02181ad02c616ec1c883a30cf6002200cc05703fe005401382df004a0404045804903aa015400c802d100d009e080808b002a009c0ff402d878e1cf4021402783aa002402a87a51045006605680791059003600c82b3001a00640138077004a1f74023884900121b8c0e3802d03aa012403c801d00a61d8c1d783b704a20eec1d0800103de04cc00a402d8fba21240048077004a00b4064802b071a1b541c4402d803201dc01287dd008e003401380090dc60b5c0e383510e8a0edc1d0838b07a601bc011825100a607bc0008015005a01fc0ab81e7099e0c42013c7dd06a21b2c412802700d6015c03b8025007a064c0044027803200341a886d70446011c0e381bb0dbe085c30680390606029a010c18d005d00663ee802106ae006400087dd001a08ac1a8800d006e00540048849006600640008027009b094401f40338032) (ReplayFast.packedGroup 3 0x5c00480b90017001400e803f001600aa002c00d01920062001c1d5004200fa000c73f02f200040088003001a003c16980350009003e006800700120054144802304da0094014807d001e0aec0458051071a1a8400d400f877e0ef40ac83c7001e0462011c79d0071006e0048015051200940ec802900fa00fc007c02d05f5000600180110036003c118882d00020234128865f00bd003e00780110002094404640018352018c0cd80ab0dce00040fd80270105006e0048023010e08d403c4011802204741698472802300cc08e81a50d8a01840068523006e024408e80610036017408e800901ce018400d803d0192)) (q (ReplayFast.packedGroup 2 0xb40ff4005800a001c0fc8522800f001402c8001002e062400280b9001a001c008800902f2011401d800b00ca019a002c00f002e000403d800901720044006852306aa0b4c0258015000a022400e803f005610fc1e382fb05ba004c3d74015802a1a7c045808108a1003e00b800103121a9c00881790002) (ReplayFast.packedGroup 1 0x1720f6c00b80090002001400681790172002c0038003031a00b400f400b808200b401f400783aa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14102 : (runProg 6 (evenMask 217) (s14102,get4 s14102 0) p14102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h78 h84 h102 h106 h107 h108 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u98 := (R (R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110) u122 122)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u34 := (R u98 Z1712 98)
  have u97 := (R u106 (R u102 (R u98 Z1743 98) 102) 106)
  have u100 := (R u106 (R u102 (R u98 Z1749 98) 102) 106)
  have u114 := (R u106 (R u102 (R u98 Z1755 98) 102) 106)
  have good : Claims4 f s14102 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R u102 Z1974 102) u110 110),Z4222,Z5636⟩,⟨(R u78 Z692 78),(R Z2504 u110 110),(R Z4650 u114 114),Z7301⟩,⟨Z1076,Z2910,(R Z4901 u76 76),Z1076⟩,⟨(R u84 Z1425 84),Z3546,(R (R Z5360 u90 90) u100 100),(R u84 Z1425 84)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u102 Z2058 102),(R Z4283 u90 90),(R Z5705 u100 100)⟩,⟨(R Z780 u14 14),Z2642,Z4711,(R Z7510 u52 52)⟩,⟨(R u7 Z1149 7),(R (R (R (R u121 (R Z2964 u105 105) 121) u122 122) u123 123) u125 125),Z5233,(R u7 Z1149 7)⟩,⟨(R u126 Z1530 126),Z3619,(R Z5412 u90 90),(R u126 Z1530 126)⟩⟩,⟨⟨(R u71 Z326 71),Z2295,Z4339,(R Z5841 u114 114)⟩,⟨Z859,Z2748,(R (R Z4792 u76 76) u90 90),Z859⟩,⟨(R u84 Z1209 84),(R u127 Z3245 127),(R Z5292 u114 114),(R u84 Z1209 84)⟩,⟨(R u127 Z1592 127),Z3806,Z5490,(R u127 Z1592 127)⟩⟩,⟨⟨(R Z515 u43 43),(R u107 Z2438 107),Z4461,Z6921⟩,⟨(R u84 Z1019 84),Z2828,(R Z4824 u76 76),(R u84 Z1019 84)⟩,⟨(R u57 Z1242 57),(R u126 Z3306 126),(R (R Z5334 u90 90) u114 114),(R u57 Z1242 57)⟩,⟨Z1656,Z3864,Z5563,Z1656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z2012 71),(R Z4232 u114 114),Z5645⟩,⟨(R u7 Z714 7),(R u57 Z2512 57),Z4667,Z7337⟩,⟨Z1088,Z2923,(R (R Z5202 u90 90) u114 114),Z1088⟩,⟨(R (R Z1443 u76 76) u90 90),Z3568,(R Z5392 u90 90),(R (R Z1443 u76 76) u90 90)⟩⟩,⟨⟨(R u78 Z287 78),(R u102 Z2072 102),(R Z4288 u90 90),Z5820⟩,⟨(R u78 Z799 78),(R Z2664 u123 123),(R (R Z4768 u76 76) u90 90),Z7567⟩,⟨(R u71 Z1165 71),(R (R (R Z3092 u52 52) u58 58) u64 64),Z5245,(R u71 Z1165 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z3756,(R Z5425 u114 114),(R u126 (R u78 Z1542 78) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z2342 u105 105) u110 110) u125 125),Z4355,(R Z5855 u114 114)⟩,⟨Z882,(R Z2766 u125 125),(R (R Z4796 u76 76) u90 90),Z882⟩,⟨Z1217,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R Z5300 u114 114),Z1217⟩,⟨(R u127 Z1598 127),Z3828,Z5501,(R u127 Z1598 127)⟩⟩,⟨⟨Z553,(R u127 Z2443 127),(R (R Z4492 u100 100) u114 114),Z6959⟩,⟨Z1032,(R u127 Z2859 127),(R (R (R Z4843 u76 76) u100 100) u114 114),Z1032⟩,⟨(R u121 Z1279 121),Z3372,(R (R Z5340 u90 90) u100 100),(R u121 Z1279 121)⟩,⟨(R u102 Z1899 102),Z3881,Z5570,(R u102 Z1899 102)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u76 76) u100 100),(R u71 Z2019 71),Z4248,(R Z5685 u100 100)⟩,⟨(R u71 Z742 71),(R u121 Z2551 121),(R Z4683 u114 114),(R Z7384 u108 108)⟩,⟨(R (R Z1102 u30 30) u54 54),Z2928,Z5215,(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1470 u30 30) u61 61),Z3593,(R (R Z5397 u90 90) u114 114),(R (R Z1470 u30 30) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R u107 (R Z2236 u105 105) 107) u108 108) u123 123),(R Z4299 u90 90),(R Z5825 u114 114)⟩,⟨(R u65 Z843 65),(R u84 Z2701 84),(R Z4777 u76 76),(R (R Z7737 u28 28) u108 108)⟩,⟨(R u71 Z1172 71),Z3115,(R Z5253 u100 100),(R u71 Z1172 71)⟩,⟨Z1555,Z3776,(R Z5446 u100 100),Z1555⟩⟩,⟨⟨(R u71 Z361 71),(R u62 (R u46 Z2351 46) 62),Z4396,Z5864⟩,⟨(R u84 Z945 84),(R u126 Z2800 126),(R Z4811 u76 76),(R u84 Z945 84)⟩,⟨Z1222,(R u127 (R u126 Z3292 126) 127),Z5310,Z1222⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3833,Z5519,(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z629 78),Z2461,Z4624,(R Z6980 u52 52)⟩,⟨Z1056,(R u127 Z2866 127),(R (R Z4883 u76 76) u114 114),Z1056⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z3471,(R Z5348 u90 90),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u102 (R u98 Z1951 98) 102),(R Z4020 u76 76),Z5582,(R u102 (R u98 Z1951 98) 102)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z2030,(R Z4263 u90 90),(R (R Z5695 u100 100) u114 114)⟩,⟨(R u71 Z749 71),(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z4688 u114 114),(R (R Z7449 u28 28) u108 108)⟩,⟨Z1126,(R u57 Z2941 57),(R Z5223 u100 100),Z1126⟩,⟨(R Z1495 u125 125),Z3614,(R Z5401 u90 90),(R Z1495 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z2259,(R Z4307 u90 90),Z5835⟩,⟨(R u65 Z851 65),(R (R Z2740 u54 54) u61 61),(R (R Z4785 u76 76) u90 90),(R u65 Z851 65)⟩,⟨Z1191,(R u126 Z3201 126),Z5287,Z1191⟩,⟨(R u127 Z1583 127),Z3784,(R Z5482 u114 114),(R u127 Z1583 127)⟩⟩,⟨⟨(R u71 Z367 71),(R u127 (R u107 Z2433 107) 127),Z4415,(R (R Z6846 u28 28) u52 52)⟩,⟨(R u84 Z1005 84),(R u126 Z2813 126),(R (R Z4820 u76 76) u114 114),(R u84 Z1005 84)⟩,⟨Z1228,(R u126 Z3302 126),(R Z5323 u90 90),Z1228⟩,⟨Z1649,Z3860,(R Z5527 u100 100),Z1649⟩⟩,⟨⟨(R u78 Z681 78),(R Z2479 u64 64),Z4640,Z7182⟩,⟨Z1072,Z2878,(R Z4887 u76 76),Z1072⟩,⟨Z1379,Z3530,(R (R Z5356 u90 90) u100 100),Z1379⟩,⟨(R u102 (R u98 Z1962 98) 102),Z4195,Z5625,(R u102 (R u98 Z1962 98) 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u7 Z1987 7),Z4224,(R Z5639 u114 114)⟩,⟨(R (R u78 Z702 78) u110 110),(R (R Z2506 u108 108) u110 110),(R Z4652 u114 114),Z7308⟩,⟨Z1077,Z2911,(R (R Z5196 u90 90) u100 100),Z1077⟩,⟨Z1427,Z3563,(R (R Z5361 u90 90) u100 100),Z1427⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u102 Z2059 102),(R Z4284 u90 90),(R Z5817 u114 114)⟩,⟨(R u78 Z787 78),Z2645,Z4714,Z7513⟩,⟨(R u71 Z1158 71),(R u57 Z3020 57),(R Z5235 u100 100),(R u71 Z1158 71)⟩,⟨(R u126 Z1535 126),Z3620,(R Z5413 u90 90),(R u126 Z1535 126)⟩⟩,⟨⟨(R u71 Z330 71),(R u46 Z2302 46),Z4340,Z5845⟩,⟨Z864,Z2749,(R (R (R Z4793 u76 76) u90 90) u114 114),Z864⟩,⟨Z1210,(R u127 Z3257 127),Z5294,Z1210⟩,⟨(R u127 Z1594 127),Z3809,Z5492,(R u127 Z1594 127)⟩⟩,⟨⟨(R u107 Z538 107),(R u127 (R u107 Z2439 107) 127),Z4463,Z6926⟩,⟨(R u84 Z1020 84),Z2852,(R Z4831 u76 76),(R u84 Z1020 84)⟩,⟨(R u57 Z1248 57),Z3333,(R Z5336 u90 90),(R u57 Z1248 57)⟩,⟨(R (R Z1814 u97 97) u100 100),Z3866,Z5564,(R (R Z1814 u97 97) u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z2013 71),Z4235,Z5648⟩,⟨(R u71 Z736 71),(R u57 Z2518 57),Z4668,Z7347⟩,⟨(R (R Z1098 u30 30) u54 54),Z2924,(R Z5205 u90 90),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1447,Z3570,(R Z5393 u90 90),Z1447⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z2076,(R (R Z4291 u90 90) u114 114),Z5821⟩,⟨(R u78 Z800 78),(R Z2665 u123 123),(R Z4770 u76 76),Z7634⟩,⟨(R u71 Z1167 71),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5250 u100 100),(R u71 Z1167 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z3762,Z5429,(R u126 (R u78 Z1546 78) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z2344 u105 105) u110 110) u125 125),Z4363,(R Z5857 u114 114)⟩,⟨(R u84 Z891 84),(R Z2767 u125 125),(R (R Z4797 u76 76) u90 90),(R u84 Z891 84)⟩,⟨(R u84 Z1219 84),(R u127 (R Z3261 u125 125) 127),(R Z5301 u114 114),(R u84 Z1219 84)⟩,⟨Z1600,Z3829,Z5504,Z1600⟩⟩,⟨⟨Z599,(R u127 (R u107 Z2444 107) 127),(R Z4495 u100 100),(R Z6972 u28 28)⟩,⟨Z1044,(R u127 Z2860 127),(R (R Z4845 u76 76) u100 100),Z1044⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3382,(R Z5344 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u102 Z1900 102),(R (R Z3988 u76 76) u90 90),(R Z5574 u114 114),(R u102 Z1900 102)⟩⟩⟩,⟨⟨⟨Z194,(R u71 Z2021 71),(R Z4255 u90 90),(R (R Z5687 u100 100) u114 114)⟩,⟨(R u71 Z745 71),(R (R Z2556 u97 97) u114 114),(R Z4684 u114 114),Z7385⟩,⟨Z1123,Z2930,(R Z5216 u114 114),Z1123⟩,⟨(R (R Z1471 u30 30) u61 61),Z3594,(R Z5398 u90 90),(R (R Z1471 u30 30) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R u107 (R Z2238 u105 105) 107) u108 108) u123 123),(R Z4300 u90 90),(R Z5826 u114 114)⟩,⟨(R u65 Z845 65),(R u84 Z2710 84),(R (R Z4778 u76 76) u114 114),(R (R Z7752 u28 28) u52 52)⟩,⟨(R u71 Z1174 71),(R (R (R Z3118 u108 108) u122 122) u123 123),(R Z5256 u100 100),(R u71 Z1174 71)⟩,⟨Z1564,Z3778,(R Z5447 u100 100),Z1564⟩⟩,⟨⟨(R u71 Z363 71),Z2401,(R Z4399 u114 114),Z5866⟩,⟨(R u84 Z952 84),(R u126 (R u102 Z2806 102) 126),(R Z4813 u76 76),(R u84 Z952 84)⟩,⟨(R u84 Z1225 84),(R u127 (R u126 Z3293 126) 127),(R (R Z5315 u90 90) u100 100),(R u84 Z1225 84)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3854,(R Z5524 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z635 78),(R u46 Z2465 46),(R Z4626 u114 114),Z6983⟩,⟨Z1058,(R u127 Z2868 127),(R Z4884 u76 76),Z1058⟩,⟨Z1341,Z3519,(R Z5349 u90 90),Z1341⟩,⟨(R u102 Z1953 102),(R Z4024 u76 76),Z5584,(R u102 Z1953 102)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z2036,(R Z4264 u90 90),(R (R Z5696 u100 100) u114 114)⟩,⟨(R u71 Z751 71),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),Z4695,Z7489⟩,⟨Z1127,(R u57 Z2946 57),Z5228,Z1127⟩,⟨(R Z1496 u125 125),Z3615,(R (R Z5405 u90 90) u114 114),(R Z1496 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z2260,(R Z4308 u90 90),(R Z5838 u114 114)⟩,⟨(R u65 Z853 65),(R (R Z2741 u54 54) u61 61),(R (R Z4786 u76 76) u90 90),(R u65 Z853 65)⟩,⟨Z1197,(R u126 Z3203 126),Z5288,Z1197⟩,⟨(R u127 Z1586 127),Z3801,Z5484,(R u127 Z1586 127)⟩⟩,⟨⟨(R u71 Z368 71),(R u107 Z2434 107),Z4416,Z6905⟩,⟨(R u84 Z1011 84),(R u126 (R u102 Z2818 102) 126),(R Z4821 u76 76),(R u84 Z1011 84)⟩,⟨Z1232,(R u126 Z3303 126),(R Z5325 u90 90),Z1232⟩,⟨Z1652,Z3861,(R Z5530 u100 100),Z1652⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z2500,Z4643,Z7203⟩,⟨Z1073,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4890 u76 76) u114 114),Z1073⟩,⟨(R Z1389 u123 123),Z3531,(R (R (R Z5357 u90 90) u100 100) u114 114),(R Z1389 u123 123)⟩,⟨(R u102 (R u98 Z1963 98) 102),Z4199,(R Z5626 u114 114),(R u102 (R u98 Z1963 98) 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R u7 Z1993 7),Z4226,(R Z5640 u114 114)⟩,⟨(R u7 Z707 7),Z2507,Z4655,Z7309⟩,⟨Z1079,Z2914,(R Z5200 u90 90),Z1079⟩,⟨(R u84 Z1429 84),Z3564,(R Z5390 u90 90),(R u84 Z1429 84)⟩⟩,⟨⟨Z247,(R u102 Z2070 102),(R Z4286 u90 90),Z5818⟩,⟨(R u78 Z788 78),Z2651,Z4715,(R Z7520 u52 52)⟩,⟨(R u71 Z1161 71),(R u57 Z3022 57),Z5239,(R u71 Z1161 71)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z3737,(R Z5415 u90 90),(R u126 (R u78 Z1536 78) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z2321 u61 61),Z4344,Z5848⟩,⟨Z873,Z2758,(R (R Z4794 u76 76) u90 90),Z873⟩,⟨(R u84 Z1213 84),(R u127 (R (R Z3258 u123 123) u125 125) 127),Z5296,(R u84 Z1213 84)⟩,⟨(R u127 Z1595 127),Z3826,(R Z5495 u114 114),(R u127 Z1595 127)⟩⟩,⟨⟨(R (R Z540 u73 73) u76 76),(R u107 Z2440 107),(R Z4484 u100 100),Z6950⟩,⟨(R u84 Z1022 84),(R u127 Z2853 127),(R Z4836 u76 76),(R u84 Z1022 84)⟩,⟨(R u121 Z1274 121),Z3335,(R Z5337 u90 90),(R u121 Z1274 121)⟩,⟨Z1825,Z3868,(R Z5566 u114 114),Z1825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z2016 71),Z4239,(R Z5680 u100 100)⟩,⟨(R u71 Z739 71),(R u121 Z2544 121),(R Z4675 u114 114),(R Z7356 u28 28)⟩,⟨(R (R Z1100 u30 30) u54 54),Z2925,(R Z5206 u90 90),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1461,Z3589,(R Z5394 u90 90),Z1461⟩⟩,⟨⟨(R u102 Z289 102),(R Z2081 u100 100),(R Z4295 u90 90),(R Z5823 u114 114)⟩,⟨Z804,Z2697,(R (R Z4772 u76 76) u100 100),(R Z7641 u52 52)⟩,⟨(R u71 Z1169 71),(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5251 u100 100),(R u71 Z1169 71)⟩,⟨Z1553,Z3763,Z5435,Z1553⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z2345 u110 110) u125 125),Z4391,(R Z5858 u114 114)⟩,⟨(R (R (R Z915 u66 66) u90 90) u114 114),(R Z2769 u125 125),(R Z4806 u76 76),(R (R (R Z915 u66 66) u90 90) u114 114)⟩,⟨(R u84 Z1220 84),(R u127 (R (R Z3263 u123 123) u125 125) 127),Z5305,(R u84 Z1220 84)⟩,⟨Z1606,Z3830,Z5506,Z1606⟩⟩,⟨⟨Z615,(R u127 (R u107 Z2446 107) 127),(R Z4508 u100 100),Z6973⟩,⟨Z1051,(R u127 Z2862 127),(R (R Z4847 u76 76) u100 100),Z1051⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z3388,(R Z5345 u90 90),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u102 Z1905 102),(R Z3996 u76 76),(R Z5575 u114 114),(R u102 Z1905 102)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R u71 Z2022 71),(R Z4259 u90 90),(R Z5689 u100 100)⟩,⟨(R u71 Z746 71),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R Z4686 u114 114),(R Z7401 u28 28)⟩,⟨Z1124,(R u57 Z2939 57),Z5218,Z1124⟩,⟨(R (R Z1472 u30 30) u61 61),Z3596,(R Z5399 u90 90),(R (R Z1472 u30 30) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R u107 (R Z2239 u105 105) 107) u108 108) u123 123),(R Z4303 u90 90),Z5830⟩,⟨(R u65 Z847 65),(R (R Z2713 u100 100) u114 114),(R Z4782 u76 76),(R (R Z7761 u28 28) u52 52)⟩,⟨(R u71 Z1175 71),(R (R Z3119 u122 122) u123 123),Z5285,(R u71 Z1175 71)⟩,⟨(R Z1579 u63 63),Z3780,(R Z5452 u100 100),(R Z1579 u63 63)⟩⟩,⟨⟨(R u71 Z365 71),(R u107 Z2428 107),Z4403,Z5869⟩,⟨Z958,(R u126 Z2807 126),(R Z4818 u76 76),Z958⟩,⟨(R u84 Z1226 84),(R u127 (R u126 Z3294 126) 127),(R Z5319 u90 90),(R u84 Z1226 84)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3858,(R Z5525 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R Z651 u73 73),(R u46 Z2467 46),(R Z4628 u114 114),(R Z6990 u52 52)⟩,⟨Z1067,(R u127 Z2869 127),(R Z4885 u76 76),Z1067⟩,⟨Z1358,Z3527,(R Z5350 u90 90),Z1358⟩,⟨(R u102 (R u98 Z1956 98) 102),(R Z4044 u76 76),(R (R Z5592 u100 100) u114 114),(R u102 (R u98 Z1956 98) 102)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z2047,(R (R Z4267 u90 90) u100 100),(R Z5700 u100 100)⟩,⟨Z758,Z2613,Z4703,Z7503⟩,⟨Z1128,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5229 u114 114),Z1128⟩,⟨(R Z1497 u125 125),Z3616,(R (R Z5406 u90 90) u114 114),(R Z1497 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z2261,Z4315,(R Z5839 u114 114)⟩,⟨(R u65 Z854 65),(R (R Z2743 u54 54) u61 61),(R (R (R Z4787 u76 76) u90 90) u100 100),(R u65 Z854 65)⟩,⟨(R Z1203 u20 20),(R u126 Z3208 126),Z5289,(R Z1203 u20 20)⟩,⟨(R u127 Z1588 127),Z3803,Z5485,(R u127 Z1588 127)⟩⟩,⟨⟨(R u71 Z369 71),(R u127 Z2435 127),(R Z4447 u114 114),Z6918⟩,⟨(R u84 Z1017 84),Z2825,(R Z4822 u76 76),(R u84 Z1017 84)⟩,⟨Z1235,(R u126 Z3304 126),(R (R Z5328 u90 90) u100 100),Z1235⟩,⟨Z1654,Z3862,Z5559,Z1654⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R (R Z2501 u108 108) u110 110),Z4644,(R Z7205 u28 28)⟩,⟨Z1074,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4892 u76 76) u114 114),Z1074⟩,⟨(R Z1392 u123 123),Z3534,(R (R Z5358 u90 90) u100 100),(R Z1392 u123 123)⟩,⟨(R u102 Z1966 102),Z4203,Z5630,(R u102 Z1966 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z2010 71),Z4228,(R Z5641 u114 114)⟩,⟨(R u7 Z713 7),(R u57 Z2509 57),Z4659,Z7314⟩,⟨Z1082,Z2920,(R Z5201 u90 90),Z1082⟩,⟨(R u84 Z1438 84),Z3566,(R (R Z5391 u90 90) u114 114),(R u84 Z1438 84)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R u102 Z2071 102),(R Z4287 u90 90),Z5819⟩,⟨(R u78 Z798 78),(R Z2661 u123 123),Z4716,(R Z7526 u28 28)⟩,⟨(R u71 Z1163 71),Z3071,(R Z5241 u114 114),(R u71 Z1163 71)⟩,⟨(R u126 Z1541 126),Z3738,Z5424,(R u126 Z1541 126)⟩⟩,⟨⟨(R u71 Z332 71),Z2336,(R Z4347 u114 114),Z5850⟩,⟨Z881,Z2761,(R (R Z4795 u76 76) u90 90),Z881⟩,⟨(R u84 Z1215 84),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z5299 u114 114),(R u84 Z1215 84)⟩,⟨(R u127 Z1597 127),Z3827,(R Z5496 u114 114),(R u127 Z1597 127)⟩⟩,⟨⟨Z551,(R u127 Z2441 127),(R Z4488 u100 100),(R Z6957 u52 52)⟩,⟨Z1023,(R u127 Z2856 127),(R (R Z4841 u76 76) u100 100),Z1023⟩,⟨(R u121 Z1276 121),Z3341,(R Z5338 u90 90),(R u121 Z1276 121)⟩,⟨Z1871,Z3875,Z5567,Z1871⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z2018 71),Z4247,(R (R Z5681 u100 100) u114 114)⟩,⟨(R u71 Z740 71),(R u121 Z2548 121),(R Z4679 u114 114),Z7364⟩,⟨(R (R Z1101 u30 30) u54 54),Z2926,Z5214,(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1469 u30 30) u61 61),Z3591,(R Z5395 u90 90),(R (R Z1469 u30 30) u61 61)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R u107 Z2233 107),(R Z4298 u90 90),(R Z5824 u114 114)⟩,⟨(R Z809 u76 76),(R u84 Z2699 84),(R Z4776 u76 76),(R (R Z7693 u28 28) u108 108)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5252 u100 100) u114 114),(R u71 Z1171 71)⟩,⟨Z1554,Z3775,(R Z5437 u114 114),Z1554⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z2346 u105 105) u110 110) u125 125),Z4392,(R Z5860 u114 114)⟩,⟨Z917,(R Z2770 u125 125),(R (R Z4807 u76 76) u114 114),Z917⟩,⟨(R u84 Z1221 84),(R u127 (R u126 Z3291 126) 127),Z5308,(R u84 Z1221 84)⟩,⟨Z1614,Z3832,(R Z5515 u114 114),Z1614⟩⟩,⟨⟨(R u78 Z628 78),Z2454,Z4621,Z6976⟩,⟨Z1054,(R u127 Z2865 127),(R Z4881 u76 76),Z1054⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z3425,(R (R Z5346 u90 90) u114 114),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨(R Z1923 u97 97),(R (R Z4004 u76 76) u100 100),Z5579,(R Z1923 u97 97)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R u71 Z2023 71),(R Z4260 u90 90),(R Z5691 u100 100)⟩,⟨(R u71 Z748 71),(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4687 u114 114),(R Z7424 u28 28)⟩,⟨Z1125,(R u57 Z2940 57),Z5220,Z1125⟩,⟨Z1487,Z3611,(R Z5400 u90 90),Z1487⟩⟩,⟨⟨(R u71 Z320 71),(R (R u107 (R Z2241 u105 105) 107) u123 123),(R Z4304 u90 90),Z5833⟩,⟨(R u65 Z849 65),Z2719,(R (R Z4784 u76 76) u90 90),(R (R (R Z7764 u28 28) u52 52) u108 108)⟩,⟨Z1182,(R (R (R Z3120 u108 108) u122 122) u123 123),(R Z5286 u114 114),Z1182⟩,⟨Z1580,Z3783,Z5481,Z1580⟩⟩,⟨⟨(R u71 Z366 71),(R u127 Z2430 127),Z4407,(R Z6796 u28 28)⟩,⟨Z969,(R u126 (R u102 Z2812 102) 126),(R Z4819 u76 76),Z969⟩,⟨(R u84 Z1227 84),(R u126 Z3301 126),(R (R Z5321 u90 90) u114 114),(R u84 Z1227 84)⟩,⟨Z1638,Z3859,(R (R Z5526 u100 100) u114 114),Z1638⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R u46 Z2469 46),Z4631,(R Z6995 u28 28)⟩,⟨Z1070,Z2874,(R Z4886 u76 76),Z1070⟩,⟨Z1373,Z3528,(R (R Z5355 u90 90) u100 100),Z1373⟩,⟨(R u102 (R u98 Z1957 98) 102),(R Z4191 u90 90),(R Z5596 u100 100),(R u102 (R u98 Z1957 98) 102)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z2049,(R (R Z4268 u90 90) u100 100),(R Z5703 u100 100)⟩,⟨Z777,(R Z2635 u52 52),Z4704,Z7507⟩,⟨(R u7 Z1132 7),(R u121 Z2962 121),Z5231,(R u7 Z1132 7)⟩,⟨(R Z1498 u125 125),Z3617,(R Z5410 u90 90),(R Z1498 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z2262,Z4316,(R Z5840 u114 114)⟩,⟨(R u65 Z856 65),(R (R Z2744 u54 54) u61 61),(R (R Z4791 u76 76) u90 90),(R u65 Z856 65)⟩,⟨(R Z1207 u20 20),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z5290,(R Z1207 u20 20)⟩,⟨(R u127 Z1589 127),Z3805,(R Z5488 u114 114),(R u127 Z1589 127)⟩⟩,⟨⟨(R u71 Z370 71),(R u127 Z2437 127),(R Z4448 u114 114),Z6920⟩,⟨(R u84 Z1018 84),Z2826,(R Z4823 u76 76),(R u84 Z1018 84)⟩,⟨(R u57 Z1239 57),(R u126 Z3305 126),(R Z5333 u90 90),(R u57 Z1239 57)⟩,⟨Z1655,Z3863,(R Z5560 u114 114),Z1655⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z2503 u108 108) u110 110),(R Z4649 u114 114),Z7227⟩,⟨Z1075,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4899 u76 76),Z1075⟩,⟨(R Z1393 u123 123),Z3545,(R (R Z5359 u90 90) u100 100),(R Z1393 u123 123)⟩,⟨(R u102 (R u98 Z1969 98) 102),(R Z4208 u100 100),(R Z5632 u114 114),(R u102 (R u98 Z1969 98) 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14102 ok14102)
