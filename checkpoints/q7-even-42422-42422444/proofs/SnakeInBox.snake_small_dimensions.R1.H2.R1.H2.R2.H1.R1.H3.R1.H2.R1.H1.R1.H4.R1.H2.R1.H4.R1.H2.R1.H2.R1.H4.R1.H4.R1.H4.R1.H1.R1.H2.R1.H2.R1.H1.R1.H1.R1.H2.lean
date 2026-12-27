import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s25775 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 6863008542915004121128) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 97318121808009) (lf 2080894) (lf 97318121808009) (lf 97318121808009)) (node (lf 53332287348761) (lf 7969849200743446724620) (lf 53332287348761) (lf 53332287348761)) (lf 140204243271902)) (node (node (lf 14161207443) (lf 126455380754476) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 117661971955796) (lf 1482805) (lf 1482805)) (node (lf 123709958062240) (lf 8191210140623480274976) (lf 123709958062240) (lf 123709958062240)) (lf 3391821)) (node (node (lf 119307817394327) (lf 136351522422836) (lf 119307817394327) (lf 119307817394327)) (node (lf 13624713411) (lf 8265123246295321624660) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642281) (lf 999903577860980798) (lf 66528037642281) (lf 66528037642281)) (lf 3416479)) (node (node (lf 15235063971) (lf 1523770) (lf 15235063971) (lf 15235063971)) (node (lf 7449731143) (lf 855771897982861344) (lf 7449731143) (lf 7449731143)) (lf 1007715) (lf 8265105198911463276568))) (node (node (node (lf 4630814725) (lf 126455112319016) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 131955623329876) (lf 1417261) (lf 1417261)) (node (lf 1117015867454570708) (lf 7969741118750436147220) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3211535)) (node (node (lf 117110136283283) (lf 8633995055385167888428) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968320663) (lf 139652339056726) (lf 135801968320663) (lf 135801968320663)) (node (lf 15504007331) (lf 7969849213937586257956) (lf 15504007331) (lf 15504007331)) (lf 3473755)) (node (node (lf 14698127515) (lf 8265123228703135580212) (lf 14698127515) (lf 14698127515)) (node (lf 117111747289221) (lf 9372026969911710318676) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584194667) (lf 8781650096957661364312) (lf 7584194667) (lf 7584194667)) (lf 92369177608216)) (node (node (lf 125906229436579) (lf 123157785346106) (lf 125906229436579) (lf 125906229436579)) (node (lf 14698586323) (lf 666607518621007880) (lf 14698586323) (lf 14698586323)) (lf 958517) (lf 8043555121041219354652))) (node (node (node (lf 92369178402948) (lf 8634031081983163662376) (lf 92369178402948) (lf 92369178402948)) (node (lf 11611185293) (lf 139652607492186) (lf 11611185293) (lf 11611185293)) (node (lf 122060489179290) (lf 7969714098252183502870) (lf 122060489179290) (lf 122060489179290)) (lf 3277089)) (node (node (lf 1252030384833749010) (lf 9371909854331165917228) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 8120508441) (lf 131956697071716) (lf 8120508441) (lf 8120508441)) (node (lf 107598678076773038304034852) (lf 8191327237512327004198) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3424615)) (node (node (lf 10537361557) (lf 9150422830154240180278) (lf 10537361557) (lf 10537361557)) (node (lf 15436792007) (lf 8855491115348650704982) (lf 15436792007) (lf 15436792007)) (lf 69826438324327) (lf 100065759117336)) (node (node (lf 10847144912192706764834) (lf 9150539925943575281722) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 119311307530437) (lf 7969786148149640167432) (lf 119311307530437) (lf 119311307530437)) (lf 17114783975) (lf 125354795368476))) (node (node (node (lf 1140957193) (lf 7822239236948668891180) (lf 1140957193) (lf 1140957193)) (node (lf 16107577516) (lf 131957099724906) (lf 16107577516) (lf 16107577516)) (node (lf 17114603743) (lf 8191210137324945391642) (lf 17114603743) (lf 17114603743)) (lf 3391797)) (node (node (lf 1253401) (lf 100067638165556) (lf 1253401) (lf 1253401)) (node (lf 1532061) (lf 8043744298613848326220) (lf 1532061) (lf 1532061)) (node (lf 135805189808295) (lf 8781587024572645507120) (lf 135805189808295) (lf 135805189808295)) (lf 3391859)) (node (node (lf 18143888220177) (lf 123157516910646) (lf 18143888220177) (lf 18143888220177)) (node (lf 12249124497688531386380) (lf 9371981942711529554020) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 13577312605488510992464) (lf 139648178307096)) (node (node (lf 26940786663433) (lf 9150620990736868098106) (lf 26940786663433) (lf 26940786663433)) (node (lf 135804653084887) (lf 7969687071156861091852) (lf 135804653084887) (lf 135804653084887)) (lf 2040024) (lf 9150539909450900865052)))) (node (node (node (node (lf 1335443) (lf 8486322021404397453352) (lf 1335443) (lf 1335443)) (node (lf 96768366002312) (lf 125358016593996) (lf 96768366002312) (lf 96768366002312)) (node (lf 66526426865689) (lf 972854492306014220) (lf 66526426865689) (lf 66526426865689)) (lf 1148553160883421374)) (node (node (lf 1220629) (lf 139649520484396) (lf 1220629) (lf 1220629)) (node (lf 12148170917) (lf 126458065109076) (lf 12148170917) (lf 12148170917)) (node (lf 1859683) (lf 972865487422292000) (lf 1859683) (lf 1859683)) (lf 3375445)) (node (node (lf 119307280490633) (lf 117659824472116) (lf 119307280490633) (lf 119307280490633)) (node (lf 14161600707) (lf 9371954912317672259668) (lf 14161600707) (lf 14161600707)) (node (lf 109412288176133265261609034) (lf 936856481612562500) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3539325)) (node (node (lf 12013887651) (lf 119859250413626) (lf 12013887651) (lf 12013887651)) (node (lf 62128917192781) (lf 972881980969123902) (lf 62128917192781) (lf 62128917192781)) (lf 679987) (lf 9150566928849641881624))) (node (node (node (lf 13221568645) (lf 139649252048936) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 123159664394326) (lf 26941055082509) (lf 26941055082509)) (node (lf 1117015867454570648) (lf 7231979442191768993812) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3211543)) (node (node (lf 117108257235077) (lf 7896161321232462676012) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107986125593821334) (lf 128657491050586) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1876069) (lf 8781587017975575740452) (lf 1876069) (lf 1876069)) (lf 3342687)) (node (node (lf 14698373275) (lf 9150611980239078457396) (lf 14698373275) (lf 14698373275)) (node (lf 954875284410613892) (lf 8855419057754612645974) (lf 954875284410613892) (lf 954875284410613892)) (lf 7584194661) (lf 94568200896536)) (node (node (lf 125906229469349) (lf 131953878499386) (lf 125906229469349) (lf 125906229469349)) (node (lf 14430134467) (lf 6125039683181291503624) (lf 14430134467) (lf 14430134467)) (lf 8121147479) (lf 98966515908636))) (node (node (node (lf 11275534473) (lf 8855464068462118993960) (lf 11275534473) (lf 11275534473)) (node (lf 3154468903) (lf 131956428636256) (lf 3154468903) (lf 3154468903)) (node (lf 69825498701915) (lf 7969849206241004863510) (lf 69825498701915) (lf 69825498701915)) (lf 3227943)) (node (node (lf 1252047979033059346) (lf 9150566939844758159404) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 34638576050203) (lf 131956831289446) (lf 34638576050203) (lf 34638576050203)) (node (lf 125909249589412) (lf 792726999885283370) (lf 125909249589412) (lf 125909249589412)) (lf 3391851)) (node (node (lf 1319067) (lf 117659958689846) (lf 1319067) (lf 1319067)) (node (lf 120410282221763) (lf 9150593986731289870426) (lf 120410282221763) (lf 120410282221763)) (lf 132507192090855) (lf 9150422813661565763608)) (node (node (lf 127005875314855) (lf 8412697184591615311930) (lf 127005875314855) (lf 127005875314855)) (node (lf 118761551708308) (lf 8191210127429340741640) (lf 118761551708308) (lf 118761551708308)) (lf 16577781943) (lf 136349911810076))) (node (node (node (lf 3288604689) (lf 8412553061706957799468) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 139654083887216) (lf 3691421747) (lf 3691421747)) (node (lf 17114587351) (lf 7010501426313609642016) (lf 17114587351) (lf 17114587351)) (lf 3277113)) (node (node (lf 2214797335) (lf 8043618184630142189620) (lf 2214797335) (lf 2214797335)) (node (lf 102266662387868) (lf 9371972922318135263308) (lf 102266662387868) (lf 102266662387868)) (node (lf 1108012517094375590) (lf 8781650074967428808752) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539315)) (node (node (lf 10805813401) (lf 136351656640566) (lf 10805813401) (lf 10805813401)) (node (lf 114912724082829) (lf 9372026978707803340900) (lf 114912724082829) (lf 114912724082829)) (lf 132507191877809) (lf 119856968712216)) (node (node (lf 57727112241161) (lf 9372026955618059157562) (lf 57727112241161) (lf 57727112241161)) (node (lf 118211661586583) (lf 8781370831999322030092) (lf 118211661586583) (lf 118211661586583)) (lf 1007675) (lf 9150593952646429409308)))) (node (node (node (node (lf 872488965) (lf 9371783751342576058408) (lf 872488965) (lf 872488965)) (node (lf 10994736874783114616866) (lf 136353133035596) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 119311441764505) (lf 5903633724897170210836) (lf 119311441764505) (lf 119311441764505)) (lf 3318163)) (node (node (lf 46732801155093) (lf 125355869110316) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517749035156) (lf 139652204838996) (lf 99517749035156) (lf 99517749035156)) (node (lf 6913024067) (lf 8191102056431446442020) (lf 6913024067) (lf 6913024067)) (lf 3539285)) (node (node (lf 972861642219094152) (lf 136351522422836) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8338874188302428700867) (lf 8634112170965712289876) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407411962027) (lf 8781623064364780814404) (lf 131407411962027) (lf 131407411962027)) (lf 3441023)) (node (node (lf 55528357437477) (lf 128655343566906) (lf 55528357437477) (lf 55528357437477)) (node (lf 15034097868) (lf 6493884492663606050824) (lf 15034097868) (lf 15034097868)) (lf 2023603) (lf 9150611964845915668504))) (node (node (node (lf 11074183301) (lf 119858042454056) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 131955757547606) (lf 97318390292645) (lf 97318390292645)) (node (lf 12765696389844703002698) (lf 8781505944386189901844) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3326231)) (node (node (lf 6641530511650192507012) (lf 8855392013067104190508) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691421721) (lf 125359358771296) (lf 3691421721) (lf 3691421721)) (node (lf 59930162520101) (lf 999889284209819684) (lf 59930162520101) (lf 59930162520101)) (lf 3514795)) (node (node (lf 18143888236565) (lf 8855491096656953032756) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026937276964839556) (lf 8486529212276024311894) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7315693613) (lf 8412490000317058220056)) (node (node (lf 125906229436549) (lf 8633995063081749282874) (lf 125906229436549) (lf 125906229436549)) (node (lf 8043744303020015894674) (lf 720650714149552136) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8523800631) (lf 100066027552796))) (node (node (node (lf 9887797121270329483268) (lf 7527082324569524437036) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26941055115281) (lf 128658162139236) (lf 26941055115281) (lf 26941055115281)) (node (lf 69825364418639) (lf 8781623039076013375510) (lf 69825364418639) (lf 69825364418639)) (lf 3195179)) (node (node (lf 12282175639) (lf 8855464070661142249516) (lf 12282175639) (lf 12282175639)) (node (lf 11585104751532957843482) (lf 136355146301546) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 61029942616135) (lf 855777394668585002) (lf 61029942616135) (lf 61029942616135)) (lf 3309935)) (node (node (lf 1269911) (lf 126456051843126) (lf 1269911) (lf 1269911)) (node (lf 119860459299010) (lf 8855491117547673960538) (lf 119860459299010) (lf 119860459299010)) (lf 1144046262788374758) (lf 117657945423896)) (node (node (lf 1035927981128999074) (lf 9150593969139103825978) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1761367) (lf 972852293282758664) (lf 1761367) (lf 1761367)) (lf 66528440295513) (lf 117658213859356))) (node (node (node (lf 1543675923) (lf 9371783753541599313964) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 119860458373196) (lf 12148170915) (lf 12148170915)) (node (lf 53332690018337) (lf 6494001599448057430048) (lf 53332690018337) (lf 53332690018337)) (lf 3473723)) (node (node (lf 2214797333) (lf 116560312827956) (lf 2214797333) (lf 2214797333)) (node (lf 12819325111) (lf 9150639015030982262860) (lf 12819325111) (lf 12819325111)) (node (lf 66527500755045) (lf 882809987549134910) (lf 66527500755045) (lf 66527500755045)) (lf 3424633)) (node (node (lf 123156108116120) (lf 8486457137089800208438) (lf 123156108116120) (lf 123156108116120)) (node (lf 114362968260748) (lf 9372063008604333998182) (lf 114362968260748) (lf 114362968260748)) (lf 132507124760752) (lf 128653061865496)) (node (node (lf 7046766629) (lf 1753174) (lf 7046766629) (lf 7046766629)) (node (lf 9076770979996205891734) (lf 6494001588452941152268) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 69826975227999) (lf 9371981903129110954012)))) (node (node (node (node (lf 1409392645) (lf 117659019165736) (lf 1409392645) (lf 1409392645)) (node (lf 128654404575394) (lf 123159530176596) (lf 128654404575394) (lf 128654404575394)) (node (lf 136904298930389) (lf 7969687075554907602964) (lf 136904298930389) (lf 136904298930389)) (lf 3211529)) (node (node (lf 86321931657363) (lf 136350985551916) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730988573316399126) (lf 126458199326806) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15369789635) (lf 792723701350400036) (lf 15369789635) (lf 15369789635)) (lf 3490135)) (node (node (lf 32437539397651) (lf 9150539922645040398388) (lf 32437539397651) (lf 32437539397651)) (node (lf 117111747289283) (lf 8855491114249139077204) (lf 117111747289283) (lf 117111747289283)) (node (lf 130857656139946) (lf 8191327255104513048646) (lf 130857656139946) (lf 130857656139946)) (lf 85772107743256)) (node (node (lf 95119098552483) (lf 112162668904506) (lf 95119098552483) (lf 95119098552483)) (node (lf 5839167571) (lf 6124985639985762959368) (lf 5839167571) (lf 5839167571)) (lf 135255098540210) (lf 92369446043676))) (node (node (node (lf 9740061028098951421956) (lf 131952670539816) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11611234445) (lf 126458467762266) (lf 11611234445) (lf 11611234445)) (node (lf 122610245066955) (lf 8781623037976501747732) (lf 122610245066955) (lf 122610245066955)) (lf 3440925)) (node (node (lf 7822230220957683957892) (lf 8412679162496524402732) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120623129) (lf 136354475212896) (lf 8120623129) (lf 8120623129)) (node (lf 107598678076773038304280644) (lf 792724800862027814) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457381)) (node (node (lf 1279039888305635348) (lf 7527109351664846848054) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 127008023044291) (lf 9371972927815693402198) (lf 127008023044291) (lf 127008023044291)) (lf 69826572574827) (lf 98966247473176)) (node (node (lf 1368103) (lf 8265096210403906191418) (lf 1368103) (lf 1368103)) (node (lf 12544308436063486623764) (lf 7010510420318724866056) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 17114800375) (lf 1277980))) (node (node (node (lf 112161729912964) (lf 9150395803058917769260) (lf 112161729912964) (lf 112161729912964)) (node (lf 11215841098488869093392) (lf 128658296356966) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 140202833862875) (lf 6494001596149522546714) (lf 140202833862875) (lf 140202833862875)) (lf 3457325)) (node (node (lf 14429642899) (lf 8855491092258906521644) (lf 14429642899) (lf 14429642899)) (node (lf 12550758555) (lf 139654620758136) (lf 12550758555) (lf 12550758555)) (node (lf 108203214782563847118798886) (lf 972870984980430890) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3441009)) (node (node (lf 1826967) (lf 139650191573046) (lf 1826967) (lf 1826967)) (node (lf 1679437) (lf 8855464099248444571744) (lf 1679437) (lf 1679437)) (lf 1974385) (lf 126454038577176)) (node (node (lf 26940786663461) (lf 9150611983537613340730) (lf 26940786663461) (lf 26940786663461)) (node (lf 103367511432038939215151174) (lf 6051207673089068548108) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16712122584) (lf 131951865233436))) (node (node (node (lf 10403094675) (lf 117659287601196) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 128656551526476) (lf 12282388627) (lf 12282388627)) (node (lf 1585320401054597152) (lf 7969786161343779700768) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3547567)) (node (node (lf 5972959257) (lf 125356405981236) (lf 5972959257) (lf 5972959257)) (node (lf 139650796044470) (lf 8265105231896812109908) (lf 139650796044470) (lf 139650796044470)) (node (lf 66527500754985) (lf 7969903271426765963326) (lf 66527500754985) (lf 66527500754985)) (lf 3187075)) (node (node (lf 2886000675) (lf 8855464076158700388406) (lf 2886000675) (lf 2886000675)) (node (lf 6376005711) (lf 9372063014101892137072) (lf 6376005711) (lf 6376005711)) (lf 1007735) (lf 9150503878454858579992)) (node (node (lf 7046766601) (lf 1884262) (lf 7046766601) (lf 7046766601)) (node (lf 53332287348821) (lf 7010555458514021908492) (lf 53332287348821) (lf 53332287348821)) (lf 14093884496544902398014) (lf 7527046293573482151976))))) (node (node (node (node (node (lf 1204357) (lf 100066832859176) (lf 1204357) (lf 1204357)) (node (lf 792726454291169416) (lf 116561923440716) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 66526426882073) (lf 855760901994168332) (lf 66526426882073) (lf 66526426882073)) (lf 140204243271870)) (node (node (lf 12013756563) (lf 128654404042796) (lf 12013756563) (lf 12013756563)) (node (lf 3557187605) (lf 119860995244116) (lf 3557187605) (lf 3557187605)) (node (lf 123709957996704) (lf 855771897110446112) (lf 123709957996704) (lf 123709957996704)) (lf 3457357)) (node (node (lf 119307280507017) (lf 139650057355316) (lf 119307280507017) (lf 119307280507017)) (node (lf 14161584323) (lf 9150566961834990714964) (lf 14161584323) (lf 14161584323)) (node (lf 13282196226605860028456) (lf 1071961172301643838) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3441021)) (node (node (lf 11476983971) (lf 112162668904506) (lf 11476983971) (lf 11476983971)) (node (lf 7449862223) (lf 90168208719908) (lf 7449862223) (lf 7449862223)) (lf 1007699) (lf 9150548914451132366872))) (node (node (node (lf 9463472261) (lf 128654135607336) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 136353669906516) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008925627905638552) (lf 747678908983590932) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3293455)) (node (node (lf 99516339658901) (lf 8855355984270085161004) (lf 99516339658901) (lf 99516339658901)) (node (lf 855784546461073558) (lf 123159932829786) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15772442819) (lf 855774096133701668) (lf 15772442819) (lf 15772442819)) (lf 3490139)) (node (node (lf 120407060603027) (lf 9150566944242804670516) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840311429) (lf 9372062998708729348180) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315742821) (lf 1071978764487688286) (lf 7315742821) (lf 7315742821)) (lf 92369177608216)) (node (node (lf 95119098552453) (lf 125356808634426) (lf 95119098552453) (lf 95119098552453)) (node (lf 14295916739) (lf 5903633718300100444168) (lf 14295916739) (lf 14295916739)) (lf 2023543) (lf 8412490002516081475612))) (node (node (node (lf 10201669764) (lf 9371900844932887904296) (lf 10201669764) (lf 10201669764)) (node (lf 792728653582860428) (lf 125359358771296) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120410617757850) (lf 6272631657866327261206) (lf 120410617757850) (lf 120410617757850)) (lf 3195173)) (node (node (lf 1252047977019793426) (lf 8412697176895033917484) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 1405152774043533336) (lf 136354743648356) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 125909316706469) (lf 972868785957175334) (lf 125909316706469) (lf 125909316706469)) (lf 3457383)) (node (node (lf 88521223348365) (lf 1490998) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663051) (lf 9150666042126304673878) (lf 1663051) (lf 1663051)) (lf 69826438291535) (lf 9150404799263056248856)) (node (node (lf 10847144912193109418018) (lf 9371900854828492554298) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 117112149942421) (lf 792708308187611144) (lf 117112149942421) (lf 117112149942421)) (lf 17114783959) (lf 126454307012636))) (node (node (node (lf 2214731789) (lf 8633895976193365557292) (lf 2214731789) (lf 2214731789)) (node (lf 16107577512) (lf 136355146301546) (lf 16107577512) (lf 16107577512)) (node (lf 140202699612375) (lf 882790196339834906) (lf 140202699612375) (lf 140202699612375)) (lf 3424565)) (node (node (lf 18143619768341) (lf 9150404814656219037748) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482925) (lf 8634058123372137234508) (lf 1482925) (lf 1482925)) (node (lf 1108016365720846534) (lf 8191327243009885143088) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3424627)) (node (node (lf 53328528777241) (lf 125356540198966) (lf 53328528777241) (lf 53328528777241)) (node (lf 12249124496039062568972) (lf 8855491123045232099428) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 13577312605488510992432) (lf 112160387203096)) (node (node (lf 57727649128487) (lf 8855491099955487916090) (lf 57727649128487) (lf 57727649128487)) (node (lf 122610110881943) (lf 693631315408535564) (lf 122610110881943) (lf 122610110881943)) (lf 1040507) (lf 8043744272225569259548)))) (node (node (node (node (lf 1597587) (lf 9150404808059149271080) (lf 1597587) (lf 1597587)) (node (lf 96768365985928) (lf 126457528238156) (lf 96768365985928) (lf 96768365985928)) (node (lf 66526963769369) (lf 8781623033578455236620) (lf 66526963769369) (lf 66526963769369)) (lf 3162371)) (node (node (lf 46731190509587) (lf 112161729380396) (lf 46731190509587) (lf 46731190509587)) (node (lf 12148170901) (lf 128657088397396) (lf 12148170901) (lf 12148170901)) (node (lf 6913040483) (lf 999887085186564128) (lf 6913040483) (lf 6913040483)) (lf 3391829)) (node (node (lf 119307817394313) (lf 125356405981236) (lf 119307817394313) (lf 119307817394313)) (node (lf 15235342531) (lf 8634103163766457532500) (lf 15235342531) (lf 15235342531)) (node (lf 109412288176133265261609002) (lf 8781587035567761784900) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3359103)) (node (node (lf 15235113123) (lf 123157785346106) (lf 15235113123) (lf 15235113123)) (node (lf 12396716465226540220432) (lf 1071961172771455038) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 111830139851395718072385586) (lf 9371927857734559154200))) (node (node (node (lf 10000375941) (lf 112161460944936) (lf 10000375941) (lf 10000375941)) (node (lf 11068532859376786292772) (lf 125358687682646) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1117015867454554264) (lf 7969849205141493235732) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3227927)) (node (node (lf 117110136316053) (lf 8043735273822407524396) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974220062870) (lf 131956025983066) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 59930430972003) (lf 8191327236412815376420) (lf 59930430972003) (lf 59930430972003)) (lf 3408225)) (node (node (lf 120409073868947) (lf 8634112153373526245428) (lf 120409073868947) (lf 120409073868947)) (node (lf 1026932878448541828) (lf 9150566962934502342742) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7584194637) (lf 94568200896536)) (node (node (lf 125905424130181) (lf 136351925076026) (lf 125905424130181) (lf 125905424130181)) (node (lf 14430134419) (lf 6493974564656153624584) (lf 14430134419) (lf 14430134419)) (lf 8121147447) (lf 98966515908636))) (node (node (node (lf 1155085) (lf 8855473075661373751336) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 136354475212896) (lf 4228243499) (lf 4228243499)) (node (lf 69825498701911) (lf 8781505945485701529622) (lf 69825498701911) (lf 69825498701911)) (lf 3260711)) (node (node (lf 10268893331) (lf 8412724198492798189612) (lf 10268893331) (lf 10268893331)) (node (lf 32439015923739) (lf 136354877866086) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369535652) (lf 7231979454286396899370) (lf 15369535652) (lf 15369535652)) (lf 3441003)) (node (node (lf 1319063) (lf 119858981978166) (lf 1319063) (lf 1319063)) (node (lf 129206375243971) (lf 8855464095949909688410) (lf 129206375243971) (lf 129206375243971)) (lf 140203907735787) (lf 1245208)) (node (node (lf 127005875298467) (lf 8634058113476532584506) (lf 127005875298467) (lf 127005875298467)) (node (lf 972894631594852500) (lf 855758702970912776) (lf 972894631594852500) (lf 972894631594852500)) (lf 16577650871) (lf 139648446742556))) (node (node (node (lf 5436088337) (lf 8633913990591875072044) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 139654620758136) (lf 3959857203) (lf 3959857203)) (node (lf 1144037465621479638) (lf 7969732118148251156512) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3309881)) (node (node (lf 1677910025) (lf 9150422829054728552500) (lf 1677910025) (lf 1677910025)) (node (lf 1564735) (lf 8634112166567665778764) (lf 1564735) (lf 1564735)) (node (lf 1108016365720617126) (lf 1071953475720249392) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3252619)) (node (node (lf 15100813469) (lf 139650191573046) (lf 15100813469) (lf 15100813469)) (node (lf 112713566560397) (lf 8855491124144743727206) (lf 112713566560397) (lf 112713566560397)) (lf 16175186128) (lf 123155503644696)) (node (node (lf 3288670245) (lf 9372062984415078187066) (lf 3288670245) (lf 3288670245)) (node (lf 135804653068487) (lf 7010501415318493364236) (lf 135804653068487) (lf 135804653068487)) (lf 1007725) (lf 8855464061865049227292)))) (node (node (node (node (lf 1409359877) (lf 1376296) (lf 1409359877) (lf 1409359877)) (node (lf 129204227498147) (lf 139651667968076) (lf 129204227498147) (lf 129204227498147)) (node (lf 136904298930391) (lf 7010438369321756573716) (lf 136904298930391) (lf 136904298930391)) (lf 3482023)) (node (node (lf 46731190509573) (lf 126455380754476) (lf 46731190509573) (lf 46731190509573)) (node (lf 1499191) (lf 119861129461846) (lf 1499191) (lf 1499191)) (node (lf 6913024035) (lf 7969759141945038684196) (lf 6913024035) (lf 6913024035)) (lf 3359063)) (node (node (lf 972865490711134344) (lf 139650057355316) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1613893) (lf 8855473099850629562452) (lf 1613893) (lf 1613893)) (node (lf 131407411765419) (lf 999906876395864132) (lf 131407411765419) (lf 131407411765419)) (lf 3473791)) (node (node (lf 55528894341157) (lf 131953878499386) (lf 55528894341157) (lf 55528894341157)) (node (lf 16107839692) (lf 630578721601978376) (lf 16107839692) (lf 16107839692)) (lf 1859795) (lf 9371981900930087698456))) (node (node (node (lf 13221666949) (lf 125355600674856) (lf 13221666949) (lf 13221666949)) (node (lf 11879686315) (lf 136353804124246) (lf 11879686315) (lf 11879686315)) (node (lf 12765696389844703002650) (lf 7969903248337021779988) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3195163)) (node (node (lf 7822122132367603810436) (lf 9150539918246993887276) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120623157) (lf 126458870415456) (lf 8120623157) (lf 8120623157)) (node (lf 59930430971973) (lf 1071946878650482724) (lf 59930430971973) (lf 59930430971973)) (lf 3375461)) (node (node (lf 18143888236557) (lf 9372026952319524274228) (lf 18143888236557) (lf 18143888236557)) (node (lf 1630279) (lf 8634103164865969160278) (lf 1630279) (lf 1630279)) (lf 7315497005) (lf 8855211858086892765208)) (node (node (lf 6641602578041397330052) (lf 9371864826031473524794) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1744981) (lf 7010501413119470108680) (lf 1744981) (lf 1744981)) (lf 7986798679) (lf 102265050841116))) (node (node (node (lf 112711552835717) (lf 7896017206044386557996) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695672361) (lf 131956697071716) (lf 62125695672361) (lf 62125695672361)) (node (lf 12913153249393756520526) (lf 999881587628425238) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3244331)) (node (node (lf 14429659287) (lf 9150611975841031946284) (lf 14429659287) (lf 14429659287)) (node (lf 11585104749883086422042) (lf 139653681234026) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 57731273252903) (lf 8781505956480817807402) (lf 57731273252903) (lf 57731273252903)) (lf 3342703)) (node (node (lf 1564827) (lf 128655075131446) (lf 1564827) (lf 1564827)) (node (lf 128656552321218) (lf 9150639022727563657306) (lf 128656552321218) (lf 128656552321218)) (lf 131957436268774) (lf 119856968712216)) (node (node (lf 126456052383911) (lf 8486529196882861523002) (lf 126456052383911) (lf 126456052383911)) (node (lf 52232775721031) (lf 999873891047030792) (lf 52232775721031) (lf 52232775721031)) (lf 8121147497) (lf 123155772080156))) (node (node (node (lf 1812111379) (lf 1409068) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 123158993305676) (lf 12148170899) (lf 12148170899)) (node (lf 53332689952801) (lf 747685506053357600) (lf 53332689952801) (lf 53332689952801)) (lf 3506491)) (node (node (lf 1677893641) (lf 117659824472116) (lf 1677893641) (lf 1677893641)) (node (lf 140200551866551) (lf 9150666036628746534988) (lf 140200551866551) (lf 140200551866551)) (node (lf 57731273498665) (lf 8781532989073698357310) (lf 57731273498665) (lf 57731273498665)) (lf 3449251)) (node (node (lf 1335331) (lf 9150539923744552026166) (lf 1335331) (lf 1335331)) (node (lf 112713499443340) (lf 9150666053121420951658) (lf 112713499443340) (lf 112713499443340)) (lf 16174940336) (lf 131951596797976)) (node (node (lf 3288670217) (lf 1785946) (lf 3288670217) (lf 3288670217)) (node (lf 9076798002144061472918) (lf 747674510937079820) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 69826438225983) (lf 9372026939125384740892)))) (node (node (node (node (lf 2483134469) (lf 119858042454056) (lf 2483134469) (lf 2483134469)) (node (lf 128655344107691) (lf 125358553464916) (lf 128655344107691) (lf 128655344107691)) (node (lf 123709622493337) (lf 7010483405318030360596) (lf 123709622493337) (lf 123709622493337)) (lf 3326217)) (node (node (lf 99516071190675) (lf 7822338316140471222316) (lf 99516071190675) (lf 99516071190675)) (node (lf 100617327796375) (lf 128657222615126) (lf 100617327796375) (lf 100617327796375)) (node (lf 15369789603) (lf 7231979450987862016036) (lf 15369789603) (lf 15369789603)) (lf 3359067)) (node (node (lf 50031738724379) (lf 8043744285419708792884) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840311491) (lf 9150639019429028773972) (lf 125907840311491) (lf 125907840311491)) (node (lf 130857655943338) (lf 8191327257303536304202) (lf 130857655943338) (lf 130857655943338)) (lf 85772107743256)) (node (node (lf 99517145063587) (lf 116560715481146) (lf 99517145063587) (lf 99517145063587)) (node (lf 6107603027) (lf 6493920521460625080328) (lf 6107603027) (lf 6107603027)) (lf 991349) (lf 94568469331996))) (node (node (node (lf 1188963496839159812) (lf 136350717116456) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 11879686309) (lf 128657491050586) (lf 11879686309) (lf 11879686309)) (node (lf 122610245001371) (lf 999880488116797460) (lf 122610245001371) (lf 122610245001371)) (lf 3490077)) (node (node (lf 7822230220957885309060) (lf 8486466138791496826924) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3557105689) (lf 139653010145376) (lf 3557105689) (lf 3557105689)) (node (lf 107598678076773038304280612) (lf 8191210143922015158310) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3506533)) (node (node (lf 1279039888305635340) (lf 7822257256844736544822) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14362927298) (lf 8855473100950141190230) (lf 14362927298) (lf 14362927298)) (lf 69826572574823) (lf 8633886957998994522136)) (node (node (lf 56628540153895) (lf 8412670162993851039802) (lf 56628540153895) (lf 56628540153895)) (node (lf 102762974708232082422267924) (lf 7969741112153366380552) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16712130791) (lf 112160655638556))) (node (node (node (lf 112161730035853) (lf 100067101294636) (lf 112161730035853) (lf 112161730035853)) (node (lf 11216124826914795094032) (lf 131956831289446) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15101321435) (lf 6494019610548032061466) (lf 15101321435) (lf 15101321435)) (lf 3178801)) (node (node (lf 118209782145171) (lf 9150638997438796218412) (lf 118209782145171) (lf 118209782145171)) (node (lf 855786745484361882) (lf 8043735291414593568844) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 108203214755541699262988326) (lf 8781623050071129653290) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3457393)) (node (node (lf 1827007) (lf 116560447045686) (lf 1827007) (lf 1827007)) (node (lf 59928551710733) (lf 9371981940512506298464) (lf 59928551710733) (lf 59928551710733)) (lf 62129856946281) (lf 128653061865496)) (node (node (lf 2751782949) (lf 9371972912422530613306) (lf 2751782949) (lf 2751782949)) (node (lf 103367511432038939215151126) (lf 6272568601973985820684) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2040054) (lf 136349911810076))) (node (node (node (lf 12013707411) (lf 119858310889516) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 131955086458956) (lf 12550824099) (lf 12550824099)) (node (lf 123710025179345) (lf 792721502327144480) (lf 123710025179345) (lf 123710025179345)) (lf 3178821)) (node (node (lf 5972893705) (lf 126455917625396) (lf 5972893705) (lf 5972893705)) (node (lf 4765294659) (lf 8486466160781729382484) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642341) (lf 8781587032269226901566) (lf 66528037642341) (lf 66528037642341)) (lf 3219847)) (node (node (lf 11208532131) (lf 9150611981338590085174) (lf 11208532131) (lf 11208532131)) (node (lf 5302214727) (lf 855760903269236748) (lf 5302214727) (lf 5302214727)) (lf 974947) (lf 8634031073187070640152)) (node (node (lf 97318121824421) (lf 1917034) (lf 97318121824421) (lf 97318121824421)) (node (lf 66526426882133) (lf 7969786150348663422988) (lf 66526426882133) (lf 66526426882133)) (lf 14093884496544365527102) (lf 7822194198753371848744))))) (node (node (node (node (node (lf 1335429) (lf 7822239234749645635624) (lf 1335429) (lf 1335429)) (node (lf 96768366002340) (lf 117661435084876) (lf 96768366002340) (lf 96768366002340)) (node (lf 66526963769429) (lf 8781505939988143390732) (lf 66526963769429) (lf 66526963769429)) (lf 140204243140798)) (node (node (lf 14161240211) (lf 131952938975276) (lf 14161240211) (lf 14161240211)) (node (lf 3557072917) (lf 123159530176596) (lf 3557072917) (lf 3557072917)) (node (lf 1013431976446263456) (lf 8781532972581023940640) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3490125)) (node (node (lf 88520954912905) (lf 112162266251316) (lf 88520954912905) (lf 88520954912905)) (node (lf 15235326147) (lf 9371927890719907987540) (lf 15235326147) (lf 15235326147)) (node (lf 61030076604459) (lf 891820485338775620) (lf 61030076604459) (lf 61030076604459)) (lf 3473789)) (node (node (lf 12013854883) (lf 116560715481146) (lf 12013854883) (lf 12013854883)) (node (lf 1712209) (lf 792724801734443046) (lf 1712209) (lf 1712209)) (lf 811091) (lf 9371909843336049639448))) (node (node (node (lf 10000343173) (lf 131952670539816) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 139652204838996) (lf 26941055131661) (lf 26941055131661)) (node (lf 9150593986187843240088) (lf 7969759133148945661972) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3195157)) (node (node (lf 117108525703317) (lf 9150503889449974857772) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107989974220161190) (lf 125358956118106) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15772442787) (lf 8781505953182282924068) (lf 15772442787) (lf 15772442787)) (lf 3244383)) (node (node (lf 12550627475) (lf 9371927873127721943092) (lf 12550627475) (lf 12550627475)) (node (lf 125908377182341) (lf 8412697199984778100822) (lf 125908377182341) (lf 125908377182341)) (lf 7315742797) (lf 7895963151853741735960)) (node (node (lf 125905692598437) (lf 126456320278586) (lf 125905692598437) (lf 125905692598437)) (node (lf 14295916691) (lf 7010438362724686807048) (lf 14295916691) (lf 14295916691)) (lf 8523817079) (lf 8855211860285916020764))) (node (node (node (lf 11275411588) (lf 8265105207707556298792) (lf 11275411588) (lf 11275411588)) (node (lf 3288719403) (lf 126458870415456) (lf 3288719403) (lf 3288719403)) (node (lf 1826911) (lf 6493992586751244533782) (lf 1826911) (lf 1826911)) (lf 3227941)) (node (node (lf 10256777044238889312274) (lf 8634058105779951190060) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 1405189058061565976) (lf 139653278580836) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 15369781444) (lf 999890383721447462) (lf 15369781444) (lf 15369781444)) (lf 3342697)) (node (node (lf 10805813389) (lf 112162400469046) (lf 10805813389) (lf 10805813389)) (node (lf 50033081294923) (lf 9372026971011221946454) (lf 50033081294923) (lf 50033081294923)) (lf 69826438291503) (lf 102264782405656)) (node (node (lf 100616656707747) (lf 8265105217603160948794) (lf 100616656707747) (lf 100616656707747)) (node (lf 119311307415701) (lf 7231979435594699227144) (lf 119311307415701) (lf 119311307415701)) (lf 17114783927) (lf 128653330300956))) (node (node (node (lf 3288473613) (lf 102266124582956) (lf 3288473613) (lf 3288473613)) (node (lf 131953275011240) (lf 139653681234026) (lf 131953275011240) (lf 131953275011240)) (node (lf 14967070935) (lf 8191327230915257237530) (lf 14967070935) (lf 14967070935)) (lf 3522869)) (node (node (lf 1677910037) (lf 102266661453876) (lf 1677910037) (lf 1677910037)) (node (lf 1482909) (lf 8634103159368411021388) (lf 1482909) (lf 1482909)) (node (lf 1108016365720846502) (lf 972874283515314224) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3473779)) (node (node (lf 1297054836503805968) (lf 126456051843126) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12249124497688531337228) (lf 9150639028225121796196) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 13577312605488510795824) (lf 116558433779736)) (node (node (lf 2751782921) (lf 9150639005135377612858) (lf 2751782921) (lf 2751782921)) (node (lf 135804250415303) (lf 7010483400919983849484) (lf 135804250415303) (lf 135804250415303)) (lf 1007723) (lf 8634040082585348653084)))) (node (node (node (node (lf 1597603) (lf 102265856147496) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 128656551526476) (lf 1400875) (lf 1400875)) (node (lf 123709622509781) (lf 999876090070286348) (lf 123709622509781) (lf 123709622509781)) (lf 3195139)) (node (node (lf 29139004497941) (lf 116559775957036) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 131955623329876) (lf 99517816152213) (lf 99517816152213)) (node (lf 7181475939) (lf 1071944679627227168) (lf 7181475939) (lf 7181475939)) (lf 3424597)) (node (node (lf 720660063086346376) (lf 126455917625396) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14161633475) (lf 8855464092651374805076) (lf 14161633475) (lf 14161633475)) (node (lf 109412288167125515646877738) (lf 8191327254005001420868) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3383707)) (node (node (lf 8338730055520019054755) (lf 125356808634426) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 132506252353741) (lf 118755511042136) (lf 132506252353741) (lf 132506252353741)) (lf 2023651) (lf 9371954879332323426328))) (node (node (node (lf 11074117765) (lf 116559507521576) (lf 11074117765) (lf 11074117765)) (node (lf 11068532857727317475340) (lf 126458199326806) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1794139) (lf 8191210134026410508308) (lf 1794139) (lf 1794139)) (lf 3277079)) (node (node (lf 117108525670533) (lf 8412670155297269645356) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 136354072559706) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 57731139264581) (lf 972867686445547556) (lf 57731139264581) (lf 57731139264581)) (lf 3440993)) (node (node (lf 981886983818403986) (lf 8855473082258443518004) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1026937276495052932) (lf 9371927891819419615318) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7584194605) (lf 7822194189957278826520)) (node (node (lf 125906229502117) (lf 139650460008506) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698569923) (lf 7010483398720960593928) (lf 14698569923) (lf 14698569923)) (lf 8523800679) (lf 9150395794262824747036))) (node (node (node (lf 42334217805837) (lf 9371999924124690235432) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243495) (lf 139653010145376) (lf 4228243495) (lf 4228243495)) (node (lf 69825364451415) (lf 882787997316579350) (lf 69825364451415) (lf 69825364451415)) (lf 3309863)) (node (node (lf 100615582834835) (lf 8855446056262632734764) (lf 100615582834835) (lf 100615582834835)) (node (lf 11585104751532957909034) (lf 139653412798566) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892455) (lf 7969849217236121141290) (lf 1892455) (lf 1892455)) (lf 3457387)) (node (node (lf 1564833) (lf 123157516910646) (lf 1564833) (lf 1564833)) (node (lf 129207314784459) (lf 9371972930014716657754) (lf 129207314784459) (lf 129207314784459)) (lf 140203907735783) (lf 112160387203096)) (node (node (lf 100066833784994) (lf 9150566947541339553850) (lf 100066833784994) (lf 100066833784994)) (node (lf 117112082825364) (lf 8781505937789120135176) (lf 117112082825364) (lf 117112082825364)) (lf 9372063017957162926262) (lf 112160655638556))) (node (node (node (lf 5436219409) (lf 8855274919476792344620) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 116561923440716) (lf 3959873587) (lf 3959873587)) (node (lf 1843297) (lf 738678306798600224) (lf 1843297) (lf 1843297)) (lf 3359035)) (node (node (lf 5972893719) (lf 1474612) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705591) (lf 8855473095452583051340) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870067985174806694) (lf 7969876249829001691198) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375481)) (node (node (lf 15100813465) (lf 8486421108292781178934) (lf 15100813465) (lf 15100813465)) (node (lf 114912724033677) (lf 9150639029324633423974) (lf 114912724033677) (lf 114912724033677)) (lf 16175186096) (lf 125354526933016)) (node (node (lf 26940786647049) (lf 1671244) (lf 26940786647049) (lf 26940786647049)) (node (lf 8191327264458147414166) (lf 7969732107153134878732) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 208915397509228) (lf 9150611967044938924060)))) (node (node (node (node (lf 2483101701) (lf 112161460944936) (lf 2483101701) (lf 2483101701)) (node (lf 129205167038635) (lf 117661971955796) (lf 129205167038635) (lf 129205167038635)) (node (lf 123709622509721) (lf 7969669061156398088212) (lf 123709622509721) (lf 123709622509721)) (lf 3514795)) (node (node (lf 46732801187861) (lf 128654404042796) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309031) (lf 123159664394326) (lf 4228309031) (lf 4228309031)) (node (lf 15504023779) (lf 765702103586127908) (lf 15504023779) (lf 15504023779)) (lf 3408215)) (node (node (lf 972865490711117960) (lf 8633995059783214399540) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 55531042086981) (lf 9150621005030519259220) (lf 55531042086981) (lf 55531042086981)) (node (lf 129207851638955) (lf 8781650085962545086532) (lf 129207851638955) (lf 129207851638955)) (lf 3506559)) (node (node (lf 88253503491431971867082756) (lf 136351925076026) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16107962577) (lf 5534689829625983565832) (lf 16107962577) (lf 16107962577)) (lf 1859763) (lf 9150638986443679940632))) (node (node (node (lf 13221798021) (lf 126455112319016) (lf 13221798021) (lf 13221798021)) (node (lf 11611234469) (lf 139652339056726) (lf 11611234469) (lf 11611234469)) (node (lf 12765696388194831515674) (lf 8191327227616722354196) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3375389)) (node (node (lf 7822230220957885309074) (lf 9371900847131911159852) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3691323417) (lf 128657893703776) (lf 3691323417) (lf 3691323417)) (node (lf 57731139018789) (lf 7969786164642314584102) (lf 57731139018789) (lf 57731139018789)) (lf 3391845)) (node (node (lf 15944730714125) (lf 9372062981116543303732) (lf 15944730714125) (lf 15944730714125)) (node (lf 1468220762757849154) (lf 8855464093750886432854) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 1957999) (lf 9150359763266782461976)) (node (node (lf 8412490009117514285188) (lf 7896161328929044070458) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734814781461) (lf 7969732104954111623176) (lf 46734814781461) (lf 46734814781461)) (lf 7986798647) (lf 8633913981795782049820))) (node (node (node (lf 94568470126724) (lf 8633886968994110799916) (lf 94568470126724) (lf 94568470126724)) (node (lf 62125695672337) (lf 136354743648356) (lf 62125695672337) (lf 62125695672337)) (node (lf 12913288357932668993614) (lf 7010483408616565243930) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3326251)) (node (node (lf 118209782161559) (lf 9371972904725949218860) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325099) (lf 136355548954736) (lf 12819325099) (lf 12819325099)) (node (lf 61029808136231) (lf 882798992432857130) (lf 61029808136231) (lf 61029808136231)) (lf 3375473)) (node (node (lf 1826971) (lf 131953610063926) (lf 1826971) (lf 1826971)) (node (lf 128657491853515) (lf 9371999951612480929882) (lf 128657491853515) (lf 128657491853515)) (lf 139654084813030) (lf 123155503644696)) (node (node (lf 126456052375714) (lf 8634103149472806371386) (lf 126456052375714) (lf 126456052375714)) (node (lf 52232775720983) (lf 7010429357724455305228) (lf 52232775720983) (lf 52232775720983)) (lf 8121032793) (lf 125354795368476))) (node (node (node (lf 1812127763) (lf 112161729380396) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 125358016593996) (lf 12550856883) (lf 12550856883)) (node (lf 1585320401457315920) (lf 7010528447911373914144) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522875)) (node (node (lf 5972893717) (lf 119858847760436) (lf 5972893717) (lf 5972893717)) (node (lf 17114325179) (lf 9372026965513663807564) (lf 17114325179) (lf 17114325179)) (node (lf 66528037642343) (lf 8191246185913173721150) (lf 66528037642343) (lf 66528037642343)) (lf 3473785)) (node (node (lf 2617548835) (lf 8486466144289054965814) (lf 2617548835) (lf 2617548835)) (node (lf 114362968211596) (lf 9372026982006338224234) (lf 114362968211596) (lf 114362968211596)) (lf 974965) (lf 136349643374616)) (node (node (lf 7046832169) (lf 1835104) (lf 7046832169) (lf 7046832169)) (node (lf 9076798001593970114710) (lf 7969759128750899150860) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14093884496544902529118) (lf 94569274638376)))) (node (node (node (node (lf 2483200005) (lf 123156577386536) (lf 2483200005) (lf 2483200005)) (node (lf 1053944578930204834) (lf 126458065109076) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 136903762026649) (lf 7969714097152671875092) (lf 136903762026649) (lf 136903762026649)) (lf 3178765)) (node (node (lf 117108257235091) (lf 8043699245025388494892) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642742935) (lf 131955757547606) (lf 105015642742935) (lf 105015642742935)) (node (lf 15772475619) (lf 7305766427282834440228) (lf 15772475619) (lf 15772475619)) (lf 3391835)) (node (node (lf 1270064576834265106) (lf 8265105214304626065460) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 125908377182403) (lf 9371999948313946046548) (lf 125908377182403) (lf 125908377182403)) (node (lf 129207784521898) (lf 8781623067663315697738) (lf 129207784521898) (lf 129207784521898)) (lf 8633778871607937433624)) (node (node (lf 125905424130211) (lf 117660227125306) (lf 125905424130211) (lf 125905424130211)) (node (lf 6107619411) (lf 7010429355525432049672) (lf 6107619411) (lf 6107619411)) (lf 958565) (lf 94568469331996))) (node (node (node (lf 1188972292932182020) (lf 139649252048936) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 97318390243469) (lf 131956025983066) (lf 97318390243469) (lf 97318390243469)) (node (lf 122060489244874) (lf 7969687076654419230742) (lf 122060489244874) (lf 122060489244874)) (lf 3522845)) (node (node (lf 1237015) (lf 8855401020266358947884) (lf 1237015) (lf 1237015)) (node (lf 8120606761) (lf 126459138850916) (lf 8120606761) (lf 8120606761)) (node (lf 107598678058756990325784612) (lf 855775195645329446) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3359079)) (node (node (lf 1279038238836817932) (lf 8264979114614571089974) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15436669122) (lf 9150621006130030886998) (lf 15436669122) (lf 15436669122)) (lf 69826572574799) (lf 9150395792063801491480)) (node (node (lf 10846928735012546469922) (lf 8486457139288823463994) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 12544308434414017740820) (lf 8191102041038283653128) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16712130775) (lf 116558702215196))) (node (node (node (lf 918828892453707908) (lf 100067101294636) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 132503030833321) (lf 136354877866086) (lf 132503030833321) (lf 132503030833321)) (node (lf 140202833862871) (lf 7969759136447480545306) (lf 140202833862871) (lf 140202833862871)) (lf 3260721)) (node (node (lf 14429905047) (lf 9150666019036560490540) (lf 14429905047) (lf 14429905047)) (node (lf 1532085) (lf 8412670172889455689804) (lf 1532085) (lf 1532085)) (node (lf 127008828350631) (lf 1071950177185366058) (lf 127008828350631) (lf 127008828350631)) (lf 3482023)) (node (node (lf 999903581619568790) (lf 117659958689846) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 44535388872717) (lf 9372026976508780085344) (lf 44535388872717) (lf 44535388872717)) (lf 62129856913489) (lf 131951596797976)) (node (node (lf 22542605918217) (lf 8634112156672061128762) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311441748167) (lf 6493929530858903093260) (lf 119311441748167) (lf 119311441748167)) (lf 16712122584) (lf 139648446742556))) (node (node (node (lf 14161191059) (lf 123156845821996) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 136353133035596) (lf 12550824083) (lf 12550824083)) (node (lf 123709622460577) (lf 7231979448788838760480) (lf 123709622460577) (lf 123709622460577)) (lf 3162439)) (node (node (lf 84122774184073) (lf 128654940913716) (lf 84122774184073) (lf 84122774184073)) (node (lf 5033730115) (lf 9150548947436481200212) (lf 5033730115) (lf 5033730115)) (node (lf 62129454227497) (lf 8191327250706466537534) (lf 62129454227497) (lf 62129454227497)) (lf 3375485)) (node (node (lf 11476967587) (lf 8855473083357955145782) (lf 11476967587) (lf 11476967587)) (node (lf 6375989323) (lf 76974069186572) (lf 6375989323) (lf 6375989323)) (lf 974931) (lf 9150539907251877609496)) (node (node (lf 92919941079177) (lf 1966192) (lf 92919941079177) (lf 92919941079177)) (node (lf 48934106603545) (lf 792710507210866700) (lf 48934106603545) (lf 48934106603545)) (lf 140204310388927) (lf 8633850937998068514856))))) (node (node (node (node (node (lf 1597573) (lf 8264961092519480180776) (lf 1597573) (lf 1597573)) (node (lf 92919873962120) (lf 123158993305676) (lf 92919873962120) (lf 92919873962120)) (node (lf 53332287332377) (lf 8191327223218675843084) (lf 53332287332377) (lf 53332287332377)) (lf 140203706269886)) (node (node (lf 7748434236364146507923) (lf 136350985551916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716796102272647188) (lf 125358553464916) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123709555343520) (lf 8191327234213792120864) (lf 123709555343520) (lf 123709555343520)) (lf 3178833)) (node (node (lf 119307817394325) (lf 116560312827956) (lf 119307817394325) (lf 119307817394325)) (node (lf 13624729795) (lf 9150593983432754987092) (lf 13624729795) (lf 13624729795)) (node (lf 58830516477995) (lf 909834883848290372) (lf 58830516477995) (lf 58830516477995)) (lf 3506557)) (node (node (lf 15235080355) (lf 117660227125306) (lf 15235080355) (lf 15235080355)) (node (lf 53331750412365) (lf 855777395541000234) (lf 53331750412365) (lf 53331750412365)) (lf 811059) (lf 8265123213309972791320))) (node (node (node (lf 11074084997) (lf 136350717116456) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 119861129461846) (lf 24741897609229) (lf 24741897609229)) (node (lf 1117012018962530456) (lf 792714905257377812) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3162391)) (node (node (lf 99516071190661) (lf 9371864818334892130348) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220161174) (lf 126458467762266) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8634112179769926238370) (lf 936838889426518052) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3318163)) (node (node (lf 14698111123) (lf 9371954894725486215220) (lf 14698111123) (lf 14698111123)) (node (lf 1026937276964839618) (lf 8486484176279750525014) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 7315742765) (lf 8264898033328603856920)) (node (node (lf 99517145063557) (lf 128655343566906) (lf 99517145063557) (lf 99517145063557)) (node (lf 14698602707) (lf 7969669054559328321544) (lf 14698602707) (lf 14698602707)) (lf 8121147495) (lf 9371720694350722990108))) (node (node (node (lf 92369178402948) (lf 8486529186987256873000) (lf 92369178402948) (lf 92369178402948)) (node (lf 4228259887) (lf 128657893703776) (lf 4228259887) (lf 4228259887)) (node (lf 53332690034775) (lf 6494019608349008805910) (lf 53332690034775) (lf 53332690034775)) (lf 3211559)) (node (node (lf 1252047979033067543) (lf 8855419034664868462636) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 34638576115739) (lf 128658296356966) (lf 34638576115739) (lf 34638576115739)) (node (lf 15369781412) (lf 7969786166841337839658) (lf 15369781412) (lf 15369781412)) (lf 3359083)) (node (node (lf 720662262378037388) (lf 116560447045686) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 58829979623499) (lf 8855446081551400173658) (lf 58829979623499) (lf 58829979623499)) (lf 110620845065368920025317422) (lf 102264782405656)) (node (node (lf 127004935774371) (lf 9150548933142830039098) (lf 127004935774371) (lf 127004935774371)) (node (lf 118761551708356) (lf 7969849198544423469064) (lf 118761551708356) (lf 118761551708356)) (lf 16577781975) (lf 131951865233436))) (node (node (node (lf 2214731785) (lf 8043618180232095678508) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 136355548954736) (lf 1466419) (lf 1466419)) (node (lf 17114587355) (lf 8781623041275036631066) (lf 17114587355) (lf 17114587355)) (lf 3408183)) (node (node (lf 48929945346069) (lf 7822257255745224917044) (lf 48929945346069) (lf 48929945346069)) (node (lf 1417373) (lf 8855464088253328293964) (lf 1417373) (lf 1417373)) (node (lf 1071983720075411622) (lf 999895881279586352) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3506547)) (node (node (lf 1297089471455625232) (lf 131953610063926) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 114912724082885) (lf 9150666049822886068324) (lf 114912724082885) (lf 114912724082885)) (lf 13577312604388730732592) (lf 117657945423896)) (node (node (lf 7046766631) (lf 9371999934020294885434) (lf 7046766631) (lf 7046766631)) (node (lf 122609976631447) (lf 7969714092754625363980) (lf 122609976631447) (lf 122609976631447)) (lf 1007707) (lf 9150548916650155622428)))) (node (node (node (node (lf 106663500726404) (lf 9150422822457658785832) (lf 106663500726404) (lf 106663500726404)) (node (lf 58827831877675) (lf 131955086458956) (lf 58827831877675) (lf 58827831877675)) (node (lf 136903762043093) (lf 1071933684510949388) (lf 136903762043093) (lf 136903762043093)) (lf 3260675)) (node (node (lf 46731190542357) (lf 117659287601196) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148056213) (lf 136353669906516) (lf 12148056213) (lf 12148056213)) (node (lf 7181492323) (lf 7969741127546529169444) (lf 7181492323) (lf 7181492323)) (lf 3490133)) (node (node (lf 972865490711134356) (lf 131953475846196) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15235375299) (lf 9150611997831264501844) (lf 15235375299) (lf 15235375299)) (node (lf 131407411962059) (lf 972885278631592004) (lf 131407411962059) (lf 131407411962059)) (lf 3408255)) (node (node (lf 1351717) (lf 126456320278586) (lf 1351717) (lf 1351717)) (node (lf 131956429430988) (lf 6124949611188743929864) (lf 131956429430988) (lf 131956429430988)) (lf 2023635) (lf 8855464059666025971736))) (node (node (node (lf 13221601413) (lf 117659019165736) (lf 13221601413) (lf 13221601413)) (node (lf 11068532859376786243596) (lf 128657222615126) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232909840411) (lf 855765300040679444) (lf 52232909840411) (lf 52232909840411)) (lf 3293463)) (node (node (lf 117110136283269) (lf 8634031084182186917932) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691421737) (lf 139652607492186) (lf 3691421737) (lf 3691421737)) (node (lf 59930162520133) (lf 8781623046772594769956) (lf 59930162520133) (lf 59930162520133)) (lf 3490145)) (node (node (lf 1286173) (lf 9150620987438333214772) (lf 1286173) (lf 1286173)) (node (lf 8412670172895966150788) (lf 8855446079352376918102) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7315693645) (lf 8043555118842196099096)) (node (node (lf 125905692565637) (lf 8043699252721969889338) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698569875) (lf 7969714090555602108424) (lf 14698569875) (lf 14698569875)) (lf 8523800663) (lf 100066027552796))) (node (node (node (lf 9887652997286160605188) (lf 98967589650476) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1450033) (lf 126459138850916) (lf 1450033) (lf 1450033)) (node (lf 69825364451407) (lf 8191327228716233981974) (lf 69825364451407) (lf 69825364451407)) (lf 3326247)) (node (node (lf 118207768879251) (lf 8634103141776224976940) (lf 118207768879251) (lf 118207768879251)) (node (lf 11585104751532957909018) (lf 131957099724906) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 65428391796839) (lf 8191210146121038413866) (lf 65428391796839) (lf 65428391796839)) (lf 3285391)) (node (node (lf 1826977) (lf 125356540198966) (lf 1826977) (lf 1826977)) (node (lf 129207314768067) (lf 9371981937213971415130) (lf 129207314768067) (lf 129207314768067)) (lf 140203773485287) (lf 116558433779736)) (node (node (lf 126455112851618) (lf 9371927876426256826426) (lf 126455112851618) (lf 126455112851618)) (node (lf 118761551593620) (lf 8191327221019652587528) (lf 118761551593620) (lf 118761551593620)) (lf 2039929) (lf 116558702215196))) (node (node (node (lf 1204243) (lf 9150422824656682041388) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 117661435084876) (lf 12282405043) (lf 12282405043)) (node (lf 53332690018385) (lf 8781388857392947822624) (lf 53332690018385) (lf 53332690018385)) (lf 3391803)) (node (node (lf 18143619751945) (lf 112162266251316) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823216705583) (lf 8855491109851092566092) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129454243941) (lf 8191237178713918963774) (lf 62129454243941) (lf 62129454243941)) (lf 3408249)) (node (node (lf 123705863938201) (lf 8633995060882726027318) (lf 123705863938201) (lf 123705863938201)) (node (lf 114362968260804) (lf 9150666050922397696102) (lf 114362968260804) (lf 114362968260804)) (lf 132507124760752) (lf 126454038577176)) (node (node (lf 2751766537) (lf 1736788) (lf 2751766537) (lf 2751766537)) (node (lf 9076798002144061571222) (lf 738667311682322444) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2089087) (lf 9150620974244193681436)))) (node (node (node (node (lf 4630585349) (lf 116559507521576) (lf 4630585349) (lf 4630585349)) (node (lf 102266125508770) (lf 119860995244116) (lf 102266125508770) (lf 102266125508770)) (node (lf 136903762043033) (lf 7010456383720266088468) (lf 136903762043033) (lf 136903762043033)) (lf 3178761)) (node (node (lf 83417800140907063963435012) (lf 131952938975276) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638307581975) (lf 125358687682646) (lf 34638307581975) (lf 34638307581975)) (node (lf 15772459235) (lf 7969786163542802956324) (lf 15772459235) (lf 15772459235)) (lf 3424599)) (node (node (lf 1269787) (lf 8855355988668131672116) (lf 1269787) (lf 1269787)) (node (lf 11953940561512599404548) (lf 9371981933915436531796) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 130857656139978) (lf 1071964470836527172) (lf 130857656139978) (lf 130857656139978)) (lf 3539327)) (node (node (lf 88255274378863047984037892) (lf 139650460008506) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728595) (lf 5903624711100845686792) (lf 1728595) (lf 1728595)) (lf 1728691) (lf 92369446043676))) (node (node (node (lf 7231862348606289805445) (lf 128654135607336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 125358956118106) (lf 95119232770189) (lf 95119232770189)) (node (lf 104576584825607806998102042) (lf 972858890352525332) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3391773)) (node (node (lf 7822230218758660702340) (lf 8043744281021662281772) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120623145) (lf 131956428636256) (lf 8120623145) (lf 8120623145)) (node (lf 59930162274341) (lf 8191147093527231856678) (lf 59930162274341) (lf 59930162274341)) (lf 3424613)) (node (node (lf 18143888187405) (lf 102266795671606) (lf 18143888187405) (lf 18143888187405)) (node (lf 1468229558850871362) (lf 9150611998930776129622) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 62129856929895) (lf 98966247473176)) (node (node (lf 8412526040113556504708) (lf 8043735281518988918842) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12544308436063486623812) (lf 6494001586253917896712) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 7986667575) (lf 9371783744745506291740))) (node (node (node (lf 112160656171140) (lf 8855247897879028072492) (lf 112160656171140) (lf 112160656171140)) (node (lf 62125695639569) (lf 139653278580836) (lf 62125695639569) (lf 62125695639569)) (node (lf 123710025195735) (lf 7969714100451206758426) (lf 123710025195735) (lf 123710025195735)) (lf 3375405)) (node (node (lf 12282159251) (lf 9150620983040286703660) (lf 12282159251) (lf 12282159251)) (node (lf 12550824107) (lf 139654083887216) (lf 12550824107) (lf 12550824107)) (node (lf 108203214782563847118798918) (lf 8191327239711350259754) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408241)) (node (node (lf 1564823) (lf 136351656640566) (lf 1564823) (lf 1564823)) (node (lf 128657491845314) (lf 9372026973210245202010) (lf 128657491845314) (lf 128657491845314)) (lf 139654017663206) (lf 125354526933016)) (node (node (lf 1384489) (lf 8855464078357723643962) (lf 1384489) (lf 1384489)) (node (lf 48934106488855) (lf 7969660049559096819724) (lf 48934106488855) (lf 48934106488855)) (lf 13872496543863466164312) (lf 126454307012636))) (node (node (node (lf 10134659219) (lf 116559775957036) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 126457528238156) (lf 12282388643) (lf 12282388643)) (node (lf 1585320401457315872) (lf 7969759139746015428640) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3350935)) (node (node (lf 2214797321) (lf 123157382692916) (lf 2214797321) (lf 2214797321)) (node (lf 17114325175) (lf 8043744303011894837332) (lf 17114325175) (lf 17114325175)) (node (lf 62129454243881) (lf 8781541996272953114686) (lf 62129454243881) (lf 62129454243881)) (lf 3506553)) (node (node (lf 2885984291) (lf 8486529194683838267446) (lf 2885984291) (lf 2885984291)) (node (lf 5436465223) (lf 9372063010803357253738) (lf 5436465223) (lf 5436465223)) (lf 958563) (lf 139648178307096)) (node (node (lf 57727649128457) (lf 1867876) (lf 57727649128457) (lf 57727649128457)) (node (lf 1777753) (lf 765688909446594572) (lf 1777753) (lf 1777753)) (lf 14093884496544902529086) (lf 94569274638376)))) (node (node (node (node (lf 4630683653) (lf 125355600674856) (lf 4630683653) (lf 4630683653)) (node (lf 128655344099490) (lf 128657088397396) (lf 128655344099490) (lf 128655344099490)) (node (lf 136904298930329) (lf 6494001592850987663380) (lf 136904298930329) (lf 136904298930329)) (lf 3162383)) (node (node (lf 117108525670547) (lf 8412634126500250615852) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505322663) (lf 136353804124246) (lf 135802505322663) (lf 135802505322663)) (node (lf 15504007363) (lf 7674701308757696561188) (lf 15504007363) (lf 15504007363)) (lf 3440987)) (node (node (lf 10537361555) (lf 9371909858729212428340) (lf 10537361555) (lf 10537361555)) (node (lf 125908377247941) (lf 9150666041026793046100) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071985919098699946) (lf 999917871512141912) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 9150287705672744402968)) (node (node (lf 125905692565667) (lf 119859250413626) (lf 125905692565667) (lf 125905692565667)) (node (lf 14430150867) (lf 7969660047360073564168) (lf 14430150867) (lf 14430150867)) (lf 958549) (lf 7895981168451274506268))) (node (node (node (lf 92919001325701) (lf 8633995053186144632872) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879686285) (lf 136354072559706) (lf 11879686285) (lf 11879686285)) (node (lf 122060489244826) (lf 7010483406417541988374) (lf 122060489244826) (lf 122060489244826)) (lf 3178785)) (node (node (lf 47832447000599) (lf 9150548925446248644652) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120606745) (lf 128658162139236) (lf 8120606745) (lf 8120606745)) (node (lf 107598678076771388835266596) (lf 882796793409601574) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408231)) (node (node (lf 10805813403) (lf 8412553067204515938358) (lf 10805813403) (lf 10805813403)) (node (lf 126458200121538) (lf 9371981935014948159574) (lf 126458200121538) (lf 126458200121538)) (lf 69826572574767) (lf 100065759117336)) (node (node (lf 10847144907794660253730) (lf 8634031091878768312378) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 12544308436063486509076) (lf 747672311913824264) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 16712130743) (lf 117658213859356))) (node (node (node (lf 148439304618000) (lf 7527091331768779194412) (lf 148439304618000) (lf 148439304618000)) (node (lf 11879678120) (lf 139653412798566) (lf 11879678120) (lf 11879678120)) (node (lf 15101321431) (lf 7969849208440028119066) (lf 15101321431) (lf 15101321431)) (lf 3309873)) (node (node (lf 963870386017198226) (lf 100067638165556) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1532077) (lf 8634031101774372962380) (lf 1532077) (lf 1532077)) (node (lf 131407143297191) (lf 7674701315354766327856) (lf 131407143297191) (lf 131407143297191)) (lf 3359091)) (node (node (lf 1318945) (lf 119858981978166) (lf 1318945) (lf 1318945)) (node (lf 12249124497688531386436) (lf 8855473108646722584676) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 62129856716849) (lf 136349643374616)) (node (node (lf 3288670247) (lf 8855473085556978401338) (lf 3288670247) (lf 3288670247)) (node (lf 122610110881991) (lf 7010456379322219577356) (lf 122610110881991) (lf 122610110881991)) (lf 16712122584) (lf 8634031075386093895708))) (node (node (node (lf 10403111059) (lf 125355869110316) (lf 10403111059) (lf 10403111059)) (node (lf 6863008549520194945170) (lf 139651667968076) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709958062288) (lf 7969849211738563002400) (lf 123709958062288) (lf 123709958062288)) (lf 3293511)) (node (node (lf 119307280507029) (lf 131953475846196) (lf 119307280507029) (lf 119307280507029)) (node (lf 13356277955) (lf 9371909876321398472788) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738601) (lf 8781623061066245931070) (lf 66527500738601) (lf 66527500738601)) (lf 3391869)) (node (node (lf 12013838499) (lf 9150620988537844842550) (lf 12013838499) (lf 12013838499)) (node (lf 7449731147) (lf 972859990736568342) (lf 7449731147) (lf 7449731147)) (lf 974899) (lf 8043744270026546003992)) (node (node (lf 97318121824393) (lf 2031736) (lf 97318121824393) (lf 97318121824393)) (node (lf 66526963769431) (lf 7231979437793722482700) (lf 66526963769431) (lf 66526963769431)) (lf 140203773386943) (lf 98967321215016))))))
set_option maxRecDepth 524288 in
private def p25775 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13c07186270c39013e09b804e8077127428b4017802e0cdc30b803a8147060401880a304fe16640c0800f093206da6f1c3a708ae10f26e6c4a51b99378622e847e86130c2c18485989bbf0b940594ddd8e120ca26edc39f078d37662c685da9baf170c22e86049bab125c26246458a96146a0cbc177042219140cb433585f60cd26e9c0350651374601380449b931c241964dbb8006010a6dccda505991a1e24b851c85870b0c3434db78bfe15526d7c26b0599369633686fc87bf0bfc1ef833a9b3f0bfc1944d89801a0caa1c5c1810369017e02f838a9aaf0b2c69e4669830206da325c5c30c010b0e3258669058534a66af84be8e1b35f42184709860a0c0c2cc40c1807236bc06046538b861174300401d803a05dc1428211032a191632286528e0f36d42fa47058e061abc23a470186be1bfe34287028557009c0214145805a05146e442a38546164415546fb8bc636e237cc0331aad0fb6012804280e70fb41f7401380e6004a379c5e31b6d1bae69389fe8dbb09246d246d38bd236ea368c5e31b3d1b3e2f18d888a1b1794286450b8bca142a284c5e50a1110c62f38430897b167425e44bf8b3a12fa360c3891a510a1e2d082868777167c1dd43bf8b3e0efa1dec59f07790ee62cf83b88beb178c2fa42cd8bd20b3221ac5e7086910ce2f3843285a717a416942d18bd20b42167c5e9059d0ede2cf83b68bef178c2fb45fb8bc617ea260c59d098112e62ce84b88977167425d469b8de61a6a35bc6f30d811a5e37986968d631bcc35b46818e021bfa33cc7010d0118de38086368c8b1bac322405f8df2017a305c6f90c1519d633c86748ccb19e4332463d8cf218f2357c6b10d5d1a8e35886a28d331ac434c468f8d621a3a342c6b10d0918ee358863a8d9b1b7436646c38dba1b0a341c6dd0d051ae636e86b88c1f1c3430746c78e1a1b1a35ec70d0d7919de33b86d28d8b19dc36246a98cee1aa2353c6a70da119ae353866a8cd31b3c33446418d9e1902306c6fb0c19190e37d86428bdb1c242f647038e0e17b237fc6ff0bd91bf637e85ec8dd31c142f646e78e0617b22c5c6e90b151b96373858a8dbf1b942c5460f8dbe162a000c60f0001183630680008c17182c00040c180ea03026d8c5e71b6117e62f185f89b2b16f46ca428d80620a326e7c307067535560148d549b9b128c0074dcb828a01526e4c24100a9371e1d384428c0f152c30340e380e2038c0604dc580160cba6a6c0271a99369e06680868c7f00a40214625882a010a028c62500a1185e31f86168d0f09246d3461f8a6e2b4a1c5c6870715017e30f805e9b5336a40df46e18e021b842c54dc385fe0cea6b2c157054918966b2805e8c4305f40d940978c42017a009c01300ce04c401d8625012d36c61ce8447086519be380866e8ef7025450f423d847a36c238ec71d011a02443ef471d8ef6025438e4dc18bda1bbc38086fe8c2b1854347469d8e021a72378c6f30de1188e311805e8e2b1a6435887148d171c043454dbf83920a926dec157055117e62d7844b0bf136ee13682ed059d1c2e386870b1b19189631286fb0c31192637586488cdb1c343364d3d8b1617b469e86de9b7336d42fc4db78b3636346dac5ed1a7a1c2a6d9cd350d6536b62c58dad0d6536c601680549b4b05e433e82110c8e194637d86509acb187c37c861c8cff008c02a464d8c9a1a9c33f467d82f206fa32fc0251ac9010601280408c571bac31546118c22197a0a1c1431b45189e37c86268c671bec319463f8df219f20b2c16500be369431f462d8c5a1b3c3254daf8c4e1be430b4dad8e1a1b7a6d5c285003a0652364c7010d9136a6326805f0c22188a6d3c1790379196e12c805f0cb6369637c861e9b4700ac02a4da182f6073a36dc5630c27184c36d4d9f8b4a17dc69bcd370bad3676003800d0365366e01480449b330e141b74d978a9a180a6cac40f0bb906160c281870b31185630a86f69b27058c23b4d9181aa0aa26c7c11b027136362d286e28cc31c043304d8b8302003a6c4c5b10bf1361e1cf84111b0b02941e446e38bc617e234dc6e30b1518e631c868d8de61a3231ac69b0e1a18d26c1c5b90c0536062dd85da8ce71a8c35886729aff1a246bec70d0d3535ee34486938e1a1a4a331c6f30cc535e6004800b094d35de2db84011aeb02fc1ed4d73869a0dba6b8c5d71adf11d4356c6f10de61ab26b6c00300160ca26b5c17d046a085a146c28d00f602c26b4c30706a1359e18383569acb04140214d638d9e18b26b0c59d0982357e2f686b70de61c0a0c0c17f030216621f6c5c7067a0fb26aec5b90b7a11aa6adc07d076135662c6859307dd355e0058303060a02e414685989aab042c0214d53910e0b7c4ca4d518b7217726a7c5bb0bb93536100804487e70fcc2c783ec9a9706a42654d4987de0fb42e38d469a8b0c046a24d4785fe0cf26a2c36706a1350e0d881a1001d35062f383470a4a34fe21885ed0d3634f638686fc9a77060c10b46b58dde196638086b4889f17b432c86dd0e0910de2cb858f03920aa21bfc5e7089e10dc1bf85f49a73179c1a384349a6f1bb469ac70d0e1534ce20f85dc9a63164c2c781cd09d134be1d183a5001d34b60c181d49a57179c223839d086134a6295835e9a4f27c41ff89f49a4b349415b894907fe2532692c81907fe20722ebc59b0bad) (q (ReplayFast.packedGroup 6 0x2954159894e9e4f0fe44f84f25856624da791c183043d3c862dc86049e3f01e405c4f1d880a0fe454f4edd87f21d9a738c5e50a4612347104de78bd2379a734c2b312a5025e12280968dbb16b476e4257848e095a327c6dd0c9d0de61bc8e689cc710447384d7b89e2398a077c3991af5004e07780129cbb148c72e4eb58a423ad2730c4ef1cc13c6e01180449e330d541a983a11e2f0c041e64f158bc61ba2789c27505493c460488e909e1f13cc0c885311ca13c3603b80030016386c1964f0b82f60742784c59509d13c1e2cb82a89e0b118c05d4c57806202e24e9c4fb09ea274a5f3cbe718ae14ac2948ae498af2f9c5b1852f15dd2f9e29085250a462b9a56dc8af0a5a2c62455cadb0a6622aa5f2cbe518bd2f865f08be718ad2e7e5d48ba701ca2e7a5cac5b30b5216bc5b840f581ea2e5230fcf030c3e2b32781c53b0a722b1a780cf0109ea140441a4f01907613dc5654eff91da0afc3a54efd958614044194efb862a20aa72fc4ef09f62b2a126cac31cbe2af20dec175049a06f277cc3a1087d3bde250800e9a6f169469b85f49deb060c10c403981ee019c01c4ef382f60752778c02f00a93bbe5cf80eb18293bb61fe840108062c1a775c52f09713ba61cd83b6837f191c0df4e5b9cb611e2773c2d51ad53b961d8859897c304dc0988be08c1b05e43064ee3898a3b862c983cc9dbf12542624edd8a76135a33ec2490cf939c62e58e709db7006c0284ed9891a148c25d4ed7892a131a6d4c5930b1a0fc263dc495099113ae24584b889cf13ac2c684e698e716942fa4c71832614c42604c278a523a9a608c5bd0bb507761cc83b6802f0bec00b41d983b207745e04ba381da2e8a5d5c0e917292e5e5d180e5172d2ea607b80f301d630425cdcba903c62eaa36ec1e903ee31c2353cc27173607a460f46778b72176a32ac49509d1194601480468c9f31ec0f08c7286d70dac2a3c30106a1096e2e2860284af07d412d411d885e0472064c075019109561d48251861e1662108c0330655025e26a850502f2025c6d481bf0dba193c12a86770a8d025e12882110caa194433b809704ae151a128c25304a21a9c2a34ed58a1e3b4e18783529d47103473c814b1d453b4608b834308813b3e37486cd0a111a8636686a09d9b013c1b846358dde196425c413b886618d409d4ecb8a9a3b262e086009d8f169c2eb4ec5873e3b0e2e585989d83123425c4ebf874e10f471e83f49d7b16942eb4ebb8b0a0ed425f4eb99ad61a1a75bc34d06e538de26384c5006a38da1b2c533009a1ba434183648d9714a429c848d0d96142237fc6ff0d813ad629b848f0a1137160018dc49d67106c7184eb1805e0172757c69307b5365e2e08d969d5b167c13682ed17bd3aae1758bde9d1b14947464ea98916167469e4ea79cb611da752c4131c653a8e1cf845d1d43170c1f746e58dca3a7e34783b69d3b1a3c3724e9b8a6a17da74cc5490ad93a5e2068e1a8d4f1a9c3114c039806089c6514e95891a12ea749c39b07713a461cc83fd077135ee2db80bf07fa023c1ed8d7b07713a3e2f48e0c9d1b123410783470a193a2e33286909d130e7c20883c89d0f11143024e85870a3a0e37486130ac119c636686708db71b6c3744deb8dd21ae425c4c5d9bd6142a62acdb50bed159637486130ac930061078c5c97bf17a46dc4bd597aa2f7a5f2cc2b026a30025eacbd5183604d45f24bdf97be3152740c11b1b4a0b3a73fc615077139f630986e89cf738341db4e7988ba120273bc59b0bae1bbc60bc6590d02160425d4bdf982e04dc5ef4bd5826204cc5ea4be7826a2f9a73ac5bd082e1772739c17b03f6073a738c0d5073e0f1c6a383f09cdf178c29385410d021c3c7334db98a4e083c6dc4e6d8312062c2cc4e6b80b20b9c02b4e6988de1152733c5ad0bed39961188cb982fa085a5e1c00b1cae34bc0594bbf977e2f0c0f28cb8977f07d40ef81f3177d398e27d8ac89cc314a47284e5f89ea13c4560470b8e161bb21f5c3a907d60c2c2cc4e5d891a12fa72dc6af0e05396601a800e9caf127c72ac5c90b31394e20f85e09ca3122c25d4e4f87320fe41dc4e4d8916183a725c39907f217e41dc8e498d1a1c42723c4ff0bad39162df85da81770e9c21f40b58176000c05a4e438a7217da720c5ed0cea0b4271fc3a1078d38f6183833c9c770f1c2c785dc8d9712e4198c6b10d950c9e19380070661159e37486130acd38e6017836b1c6f0c0419445d98bb238d62c684c69c6716f42ee4e3187420f22717c68b0cb212e42c283b69c5b0e841e64e2b87420c7c1e64e2981aa389e2e583f49c4b09bc7084e238b960a9a1e5c39f079508b6227822c9c431ba4366850c9c3f164c26384c5006a0c0c1944e1d833a003a70dc39f0791386613782909c2f0d342214e15863e1322709c38d090d38462e580d5054d383e1dc8e0d8d1e1c0a705c4970a2d38261a6843c9c0f18ec3814e0589321312701c6ab08e938062e580d508220fba6ffc49b001d37f634f868d077137ee18984b8815b02b41e64df9893612640074df7874210f26fac58f087937ce0af84829be3025409e4def8b1e37b60a986049bd71b343744de9892e131a6f3c6fd04d619b41694de59b82175a313c26b05a5187637886ca8c2f0e6c21a4337800606ca071c02f00ad013e1aa835706020dd200cc01900c6) (ReplayFast.packedGroup 6 0x421e246850aa03f179480f5085891e16d429b81bb09b1420e15a8736a0cf1a842845065a0ce41927f3c39913e13ede2ce8fe695cb3edc57250819afa1aca83fc59d1f153fee18a8ffaa0fb131401a81b2a0f72a042008764a0f32a541fe876a9b330c4c6cc50778752350a83ac2b710b541ce15b873e9f773eec5075071868636627e3c6ab0e1e3f1a837c2530ac541b61d48598a0d735f421950698bb617842de8422a0cf1a7c3468ee89f8f16bc2258fc69fb3112c58c4fbb871227f26bbc39d088e35da75ac3471d692b7e2d68a9892df3f64221491582f613a233dc3a7204d182e29a8600862f182c33d831690c71114765485f8566217c299852510c5217e4b7852710bd22be48a85330a4a22ba48acadf0a4e226a42acfbb122a2152832c39b0865418e1cd8d38a0c300140068328a0bf15f473d4e55892a39525aac5e516a940be81785250a4e227282eca8909f220b282dc1ab0995415e82b877495b72b6c290852711613e8e7d188dea0b314b46f249718b56169c4b85057880e2ae282ac14b1a91414e77f89fea0a3255c1578826a09f0af41598802a09b0af4390504ba0221cda7a5c2bd102d3c768258f1d1e962a3a776d04b1e3a41143be8eed15f9412e5428ab907f62a52824c59b0d01380e6d884471c05411e24785370a1540662d58de4924b0f1c80c83cc923f411c4928447123d411e2258449123524562998914a08b102c821c3ff0ecd40f61cf8f8684fb1dac2018a9484f709ec13e800ea023404481e8956a0830bac302503f8bce179451d503d85621d7a81dc35706e540e637e8d7d1a7140de1808352a06b09ec24d8598a06710742f04d2b888e380c69548a191421494293852111452bbe57785270a422372578caf10a4a149c4524af191b614cc57850318b92072424a84e4a05f23142998ae2a05b112c5134dbf8b9236fa815c53b09ea1582814ca4b05662532813c33b09d1409622583ff1a6d3fb629c85090af617da5aac5e30bce2d526c9c5e71fd90d861c4804d06c12bbe5b9852d11b523662258d928dbb122c73086b30d7234d435e86f516321b741e98f6091432284577853311b12286295852d1141408e56784fb157d233e811852d0a52233a811cb630a622362810c35307420c041e350018326400280fcd5f1d8140762ab856aa037161c1435019814a10a280bc5c90942166280acda306e9404e2e38428a0230acc15f873ea01f21f443d8d2b10f1403635a85d6a0170294771500987ee37962cd8de4a0031b9c33186b1050e400425f421187420842803c49b033a131a802c5c70b3108461e38e3106020842801c2b911bd4006189808907993ffe1d0803500620f32454c39d115135be6b78ebc9ffb14c43404ffb9d823a7e74f86ba9ff30e6c7fbc39916553fd618a8a789f8f17d47e38474895b12b469e4ff38a62220a7f8c52f062a39ea7f7c5410b5a17d27f6c39b1cf53fae18a8e2e9f7307247dc4fe9850634f20b2c06b02c90d561c683549eab0c547aa4fe783263e2a7f2c6b11ca13f8e1cc860e9f533ea435d4fe1889617d217ac12905ea10fc2c786049fbf09a42da860e9fbb15ac6c085569bff132c26383231bfd3f6e0b684269fb3163c2ed4fd78b920aa27eac2df10e53f4e29389fa9c3b06ac70e4fad8b923eb273dc59f1cf53d767ae82869fa30e9c2e580d507dd3f3e1c684829f9b0e3423f4fcb871a15aa7e4c5b90c013f1e1c285350ad53f16016805c9f8716442ed4251861a09427dec6e90d9a3ef27e0c117087d3ede2918fb69f7f3d9c1a94fbd891e15042844fbb8a4e14944284363809a0d8a74dce9b0ad53ee62e48f1295cb2b94298852f11412b96467853315c93ede2938525113d3ed602687030d0a0d8a7d9c32909913ec65118f739ee623c27d7c4f11d8d3eb60e484e89f570af440e4fa98d1e0efa7d3c5a914690c3e18784a69f4b0e1423f4fa3856e1ffa7d0c11701753e7e15e88149f3b063c6b04f9b85e63e662e286049f2f09742b94f9587f62a6a7c9ce0d077d3e4618a81dc9f1f14bc7534f8d860e0d4a7c5c5e5091a148c7c4cd5f09753b3e2f2848d0a463b3a7c3c5c30b313e1669783c707920c0404f800e8c3b3ad430e8f609f0716a43df4f818b5e113437d4f17801e02c478b4f7f813a369a795cf2b0f813df6205876c8d5b11dc35685d69ef713ec56840ad864202b2494c59b0b3a24a27bcc149090119ce33982d29c071a747014f77857a20a27bac2bf0e9d3dce15989469ee30afc3ae4f6f8566252a7b6c3a9001d3dae1de8f698d1e1aea7b3c30f060213127b2c18b02fa131a7b1c21f001a0d5a7b0c4f51d8d2ade2028ab69ebf14ec27a86d09ebb16241dc4d7f9a5635fc7274f5b89f6158a7acc48b09de14a46f54f57834a132a7aace0d07793d4e36486d70ac12c662d6853b0be92c465888b189ea30bc41534b118a762c427a7c5390a822b227a6c5390a822c4a57bc44908962bda76ec4071db924b629c854112593d2e1ff8a809e93356c2cc4f47875616627a2c3ab01b6389a7a1c537162d15c611985709e831a3c37b8ebc9e073c0c5674e4d8b66393279fc3231e7b06bc2644f3b8b36167c48c4f398a76399a79bc149090538862f28e209e6b178c34086ef1d793cce2028ac29e63207c15e8a549e5f0af44114f2d8dde175a795c1630ead39c62ce8e709e53))) (q (q (ReplayFast.packedGroup 6 0x126417f84c703f6455c13f870907c210f4491ca0122f2248c55c517991da45de1598942a2bb41cc70f90070356416c01780290066131c103858d03aa45dc8ae913f084e351c86a5177a0e606ac263849722a5451e4f789f1228e45d64fc854113f545ce192905aa2e3054c1515149899613140fd9148a2df0a8c0fd84c722db16542c682a6a2d707140c651698086081a6aacd55040d459e0b7814702a204328b2c0b7227f05ac89f5163a2ba0ca424c91590402131a8b0c48f14b904860908146a2bf05bc8ad515d82de00a4019915b81a204328acc16f022605642404ff79fee39ea891c4972245367e76b8495039232bc0d58d9ea2af10ac2108e2902b6439a8aac14d0219454e2ab9151872215aa8a7c43d229b05542214caf8b9213a2655cca1195632ba8a5c49b033e131a8a4c5950b1a36f28a3c399216902de01980b6a22b44540075145962a150458d4b5389362d4a836c5cb20d9414604c8da6972b2e54828514388961c128a0c0a502de106c89fc48102aa051a839c2e52225200e839880305721c82839c2c120e544f61dc839b13e53e7e7cf88eea27706cc89cc17b212d43a687488eca26f112c4f8513584de395a0a0c03302820ca418184428457083c115513389f227e2898c4f9153144b64f783fb13e1443e22b80ba93cf17a42f289e6939f179c2f489ce9a1b0c741d183cc9927152428c4bfb8a66149c50648c99a7644b242cc8b311920e6c42c4bf59a1a33b23fbd10f0fed2fb65f68cc717f6089c64b4bed97da088c1148bf497db2fb41128c92995717cc655512fa1ea3b0a792c8f11dd223d2688cf2511c9343668685f31a2119ee2c7867aa25b139c8628dcea1af048c86b4ec3874e3b0a895c49705c2448e89184c68da30bac3684621892e131c3108035098944a64a182b90e95449e0be821ca24b3d9c88d507d8b2a05fc83e4eef9dde03cc0728ba6a247125c88ece3722350cde00483369f670c040074db9934210144cd4b53800a00347d949238bc63cec44c8af71b72248c4e6911d16a5448603880c29ecf3d9c1a84db995e2226422489ab0df615fc2d68db916d9447e1868350a23b09ac6dc5077a23241367a390769e77168479d4b3d972a2cf23ffc1cf212d0aee15d8737a09a1cdc16087fea237125c28e817d21f544661378ec2a22f4414443494b929611244a65115875e048c857c35308853fde8578ff6a22723b487489fea223256c4b0840512d1443e27c8892a21b0e442b9510b8b9243d42cc5105a20a288a884cacd09f220f2883c6c70a1544164ab89951d5a298a822c159021909f6822827ca20723cc15e88189e973d2c47851018b3e3e4a7a3c5cb1e8d43fe24b851d21fb3d9487dc2170a39188624b851d0c42131a87cc27104e6003a87ac27721e9216646d88d710de2164459848f0b5a09ac2d086e4a1ef117c24150f584f2003a3b5c76b0eca102c542476b881210143b550f38bea16b452e4af7932a0bb44ab478195ee1e0282bd057151d43c65268a35088e29027d5cfab11ed43be06682a287fb432c1fe4f7792063ddc53550ed823e02640b48146a1d7172c1d582790b31027e697800f013e0f22874c2bd1025439e06a82a2a0f7165c1524edd8ec229ac15f89029c5310ac71484209bcf16846f34b0193fe2be64f7840513e91e1e0b784848f032be42268b008eff1dfc3c3844d0f011e2e76e907a8f0b1e2c2238784a1cb00cc19480b704de1c2215dc901104e0aec3af50e392ae209c15a875ea1c326141768946a1b3056c86c50df81ba389a86ec9b5089a26da5dfc989089a261a5dbcbbf03f207d40f38bb680f701ec03e85989b7b36f415250db9e0220e456484f915a943660ac82a2a09b0afc8264fab9f56292a86bc3af087d435622f80dd07e9434e47a844d11e543462958de4a0a3169c59f504f9f4641444804fa3a09e3e8a865d0cb07f6432c2048750a19f111423f50cd875a0d4a865ca1508061d3a1feca8f14660ff43af4f959f2a2a2a864ca8307f62a4a863c39b20d543162e384e4a1033af47d385d6a09713ec4fe50038b9e400c8254d39a10234e259ec5ad16790cfe17f833ea187123428450c184120aac10250bf89fe13ec41c4d75889a35d2594c39b07322ca274dc5a50e1e3a6a85ec5a91bc942ee1cd8a278732289a6bac39d1ae942e622e8ecaa16f10540b78e78a0d741ac37e50b58b5e42942fa50b38e1e17da858c31514e122a61cd88a8a15f0e6c1ce8afc9d2b13bc29b8e948d431a8469c50018b3a400281cc5e5207142b62c983a3204d42ae2e385991def127c77b50a9a02e003a853c319079906d601a832b001a06d2852c71507b521862c4843280d71cb415c886080bf01ac02f50a38d163f1a850c0bd0545196e123806d0cb53abe75786eca13f4044480460b888a182a84ec3f706260f3a35ac5230d69426e0cd81a7001d426648182b312b13f8e7f186b2a12f172c6c850878a62148c46d4f8b82b63b2a74ac5310b3a1a0437e8f8b0dae1b1c2b18223210d380e34e86c90866421c22285350c1136662238e031b32419235ac5d70d6a3a52840d0811cb9425618a8a7a8e1b1c3435950938d3a10ca848c2690b6e1a6a847c3891cb5233e46785210a4e148c46844bf862612fa846c44908962ca2845cb571b622d12844c0a5083a0f223bfc44908961dfa816c4492059) (ReplayFast.packedGroup 6 0x2e9e7808ad48cbb07845f946418c82197207cc0e901ee03e45d3516580ea030a8b1c07b0161457e7368216a2bb14b4294889087af0f5c3b34dbb800636ea5d5c26d059d0926078815f17522eaa0dfc249037d36ee005832a839b060c0e6460d9b76037a0dfc60d037d136e27884daa2b3116421f515780ee037a8a9c945056623ba8a4c0d50225451e27490f5212d451601a81b6a27f072c0d950d58352435289ec1a91dad13a624f833909d144e61cc83fb1e820ee2895c26f22721ffa892c4fb0a5244862ce8e770af615e47c451178352401c6a584c705220c14019809b001d44562d385410be93b4e2c98ed3088544162cb859107dd43fe2f18c54a1ef127427246dd89ea1b72876c39506e94376838861ca1ab38d42ed50d3869e10f26d9cf391b663982868cd2d0409430e29c85e50b361b6c2d28539091e17942cd81df09b21a0435f4f538cda0b3a17ecf530a11008601a8fb280030bf40108000a13f06cc16e8216a1330f54890418b8436085c0c58516a1270da402b800706a141ce24b8518a0cb152c2b650298a961462743c2eb1d0d1bfe29586fe8183018400880c0a017144c1a94db1823636c27e0c26b059d04e67e081389f27357c7754f8b812a0efa7b9c5e904d6183a73fce7f0bad3d8e77084c886ab0d540274ec18a46430a699c5131ec5309e2918ec0939f178c4e749e78bc6279a494c5a112512f0e2df8d328c4700345e146118b3a309a0dec2950379095e12386230c22095a7b7c59d1ff9305e2ce8c169e8f00cc6b680b289cf139c272849f06753c962d484030bad38e67c58d969a2300cc1944b558b7234ca4a5c46109051c2e377811b212518e620d83c886d713d4868411f8736023c1dc86391b1d027e22c848281331c2c75e407f85ca0b9c04f807f023e0c7c04c411f871a15ac76f80cb898a125c2ab4099a0e6027c03f838d16aa0504803831b001e02644a58426813315cc5aa856b05c205bc04c84150906047c876845b01960dac42f90ff0aae3b5c24a81fb204d2d560b5848692970e340b590f688ef036c6d441238086082a090c0db067a0fc2067c1d522d1028e87a8f4680ff414c04f807f063e402a03fd073013e0504803807f098a164c2ca8499024641cc03f84c5093216542c982e1200e048410e809f0282003c04c8477023e021c06680cf0146216684c8ad8814711ac21082f9124640b466b8c6519fa0b244c0407fa0e6027c0a090070636028c2c9859500fe048e00780990246032c043407f8146130c24a85950b26027c18d831305c204846ff809908ee01fc04380bd019a033c5008923205a451a03fc58d0b2a01fc09f81171402344488b4477813216542c98f1d019e047c0434145819a0aa209fc153054d028e83984c7013e0c6c17090070242050400780a301320c4c09f81450842216478e815f08ed21660a3811506da08042b941458132033c876836d028a15cc100810c827f2d5408b8083010a04fc2cc83f70842172c2e38859140111de23b90f5019a217c08881fd055111de79d847716aa248c53290f11112149c7534477a22e3dcc491894b08ee1aac3458f251dd23dba42cce39220a216271ccb011a233dcc491894b20ca27ca4a5c44912960acc47a40a3875e048c0518442827f026403f813f021d217e2c78591010d048604f849702420c7c26241418646416a090d073013e0b848038497098a131c191911b014738e48768fb2813f0b9c8398121200e028c8b9816920a6106c04f4121a0e6028c0b49173200e048488a907301460484803917302d2050424a885f20063e144a4d0f51d89217e1708d871f0a217c1fb809e90bf27fc50089230b362d54816885f0de61a047e38d1105da25227c2c5c90392409a0b4c499063a13120a0d153024341cc0519173200e125c26284c7063a04841d0814105c2446c7c28fb321ea0f1409180d7010d050605190730242125c262831d22e6401c801800f014a435c091814f00b2051a090c497098e0b8489240a3a0e6028c76f8d9f016f45e44ff40a3a0e645740b480a3016e0fdc1709123167a01648a48d6d22c6459205bd07305c2028c891915d016e2cf470f90070242452409f8d6d1f66110a090d00700b245240908d6d1f66050205bc2e1224602dc59ec5570ad902de839915d02d2028c70f8059229235b419482ff205e02dc8398e1f02d20b8489180a322ba40448a4832905fe40a4817831304023cec8b1915f011203fc8b782eb15e22d5456c86811f262cf438791450bed40a68ae907302d2028c8a4832905fe35b402c8e1f205e40a405bc0b7084e44fa814d0731c3e05a4170912301464574808914906260ca417f902f0402458c8af808901fe45bc1759028a05f172c86a502996aa3cec50090290de63634457870f0d1644f2814d0d3205240bc5fd844d10f140a637e8f930cda437450f8877041e36ba051c0a30ada0b848918556814741cc0b4900305c245748088e1f040201648b3809922b210542e680a290bf217c42a416982d24432491d02911ed05a6829907322ae248c8ae9011040205a40688112924741cc8ae912b05c2387c8038923213e131424c9114a13f35b47d9914ea023132c26384990651400e84f90112005455e886912b05c24574839900722ae13148a48499222a248a8abd07322560b84210915d1c3e401c6b683291f66)) (q (ReplayFast.packedGroup 6 0x1b6e2cd86da97df023c707473b8016001c058471d8e3a1cea2afcc4517fa2fbc1118bf68abb15742af8ce6968b111c5a24b47968e42345ab496f8b1e165c15340f981f225ba788c39f23013bd62998fb4845b14cc026822c9ddf14848234e5f841e41ea72cc3fb1f21392621483c8842b085428e4dfd869a14726bdc00f1a5e429a6bac05506e535ce2f38d5d8b3e431a664c5950b1a0a9201ec52d0a6e123c01e4c95834a3b5a07aceef01da03ec07a473f8e7e1d841768744988b31146648227193131161148225192931062b48260849b09346bd8e5f15a9308e0bd8b9a97e30ffc2028a1497bb06140e744e1892e132226ec4dd09c216625ecc4df06792ec616f8ef505b517f62fe85110b312ebe300858d0a2d2ea61278204974715a41ca462d8536166438480811a5e0ec214bc4f513f1070e184833c819305e414b81c30c5a03225d0c2df043d2e6e3848e58973303441534b9786ce40da5c9c2e722bd2e4616a82e7042d1ce62f28738971f1dac82b47118e22137c71e833d001a0c2c0ea851d05ee155a56fc74d11de0afc50848a78a6214bc4534a27944a265c520811f0f95272e1368bde8e23137c71e871087cb253c176898c87bb0f941ee859892df25bc5d780eb188125be07d8ba292272bdc535488f95ee4384202894d05da262a26dc48b09b5217642e822704462f7242ecbd9044a31123eed0f51c451d9e06e85cb07dd1c4638884df06811ce62f385e913951c4626f917f0aae14742ca818703aa1a9e06e8e228d2f00cc05c465d86020cb2242c54921ed07de0b6848483d305b424041e38cba07a45c881e3171d07a60f481f717e119765fe865d1725193e3278b9b176116fe2df872081df03bc2ed461b873637f421845bf903a058c3cb43bb8d4e0eec5d081e118450eee30d81e3173103be07790390b1e35741c881551c2d03be2f0856b0a9214d42b9844507ee0eec6ea85bf1d4a106420f80ef0bc625bc2fa870f0ece391422285f50e221c3c2f186970ede1d943b687410b3e0e6424590910dc21ce413682dd0e8d1d9e5408a970b3e1a047b7852f111e29bc11f83748d2f11142fa87110d2e1c3c3b3895b1aea116c54147678d16178c1cc90b5017e258c7888f6f11c20b8c42e40ef8ad615248cc8a91159a2a843bb85b31c8a25ac1cc80bf01de0f6c3ee869505ca1a2c78889128b7f0eec6ea83f70ad6152429a8445233230442358d730b7e10748cc8a0112de17d43b3870e92df16bc56f476793ee178c4b782e705c63e3a2dfc3f7233228042df85ad0bea1c3c345876692df16747b786810ed314bc445476793e227b44fb8f9113dd16fe54490a314ee0c5455e43bb82aa46e42b58573029e0c4c1fb85490a6a11148cc91bb0b7e3a9420c910708b605640ad83bb0ede1d943bb87670ed216cc4b743bb87ee46641dd8a91155e2b34550839b1dd216cc344869307b602fc151896a87770fdc5cb85db0492168c04485f50e1e1a2c7748a2707752e5e5408a83073a42d405f82a312b516fe2df8d5d0bb525be2fa8e491dd116fe8dd91b90ad615cc0a7896f060246d41e281590bb616442df885f237e092439c82e30522426c12f4249975209245cb51bf928646f6158874a9f1f178c4fa874b13da23b43dc89f702c616847c751bb8ad646648db841d236a25ba851cab315322b34544839921460eda8dcc573233200a40218155236e35346f485db0bc2163c20e8e17064d46de20f841708d546d61a68ed5236738dc19351079ce637a472281d5000a003419650678832178281cc47b0bc1401629290389d9f0e7c8024c1f87320fec1dc4be18736023c1dc484997c22122362c5251cf5195e1a3852520ce10c230dc1e903ee307a281c23b1dad08ae2ce8ece807b08ac10791070cad00460088503007a1b1430d51b1831e090a784c5911e1146be1e2832ca35b19b47e051898b8212748c445718a9615c481444bf872e161425f83cc9dc30c7c7708e14a35717942928680a3530eb48a7500da01a309a365c37506e20c4c1a186ca9e7b0c9479e51a78936067c70a4dcf87ee3542325c4630c9513b62768dcf0a2d294e6bd8a52a34b0c546134f5b8a523d6a8d1c14d1c45031603880c49fcb0a147f286e69b5b36b425c40e386da038a8d0c1d50405467e2948deb891637aa80fc16d0f5b117c240478d8a46407a3c2ca8709f62a32048c7e101221eb23bfc77f0f0a1e328cec5b10bc60bb462a519b893a14628ccc54b1ae1465e24e91958a9e14628c9c1911db146461798fb8a31f0e848a7518d82aa10f2717ce2f1e59462e29a8e82a313153c2714d89800a36228c3c02b00b946160d68ed6a30706942635181863e0f1a051c0a3001d45fe2e184690c0945f61d3911e9eff0e8413a812b1efd45ee1cf90a58b9603541f84d719f92056c6c146e38b52111c6b840598b5e4294371402380460162700c39f1c011c361cd848d062a3bac1a3870ca2cf3a5c2068033078d41ee176826d05993fb606a8110992712746494c1d80f201f421f4bf3871a0dba5ebc54900752e9e64480f1186d1c4e2c7907a80c3297c4c782ed12a100f6030803c8aef179429087130d9a14247f685771b691c4e38986e90aea17da5afc59f0d01212e27d901e90932f5c60c81331839211e5d38b5f1096212427a8846909713c427d884a96bf13e427f850116bd) (ReplayFast.packedGroup 6 0xf8460890028e2f125c8c143e187c2105c2efd17713fd0f8617182df0442250c1f0920d11c90f864a1895324020b8c8fe8fff07c238cc38b904f1b8e3d5c12e83670ae50f864a182df05c60f844a991fd05da458c17c8f3d0bbe454c24b85511c662c044958cfea2a7254c1718e332306413a2efc2e30b8e32542ef904e9e7b0d2422b80729e53115c7e6495392a647fc8a982df05c60e9c47c88df11ca148c38b8e1711f9254e8a983a71e7a385c4a98f290a460acc7198a629e5338cc7944953929e148c4a94f3da3fe454c1d39211129e148c79e8952a423088438b920d9c660acc6a94717822e0d2417686d30cea1c5c367844500e547fe17191fda2c638cc42c5163874e118c78285c302a20fba8a9c2e324023ffa7d0c6d3088a3e827ffce3318393cf61a691c087c336541f04f1789ba0aa21f0c3e107c63cf2786c3491e190f8e1a482e307c6400c786c41108ca01ca1f1c2e706920b8c8ff921305760b8c173834923fe484c1d383e3078e38c48a991fd238238f478681c91e2d0f8e17182e7069247fc2e583e31e2e07248b14f178692484c2e583a7055209e48a78f1720ae3ffc0128206a3ff172c1d3901704ee061419e82a907c6454a79ec2e324020f8479e51539c620e9c2e5909907e201dc8fe4f3d874e365456f841123fd30768a98a1087c30f8418e8c1d2296484a60ec3e1063e0b8c6ca920115bd0f861d382e705c638fc1e684111e7a16341f08c1c9e7b0e9c1e68e3f08220f8c79e849522c7119475f4f3d85ce0b8c79e9162a4034804906914b02d24844909d0831d114846900920d06b205a41718d95074e47041a9849723060aea8fdd1fb148d307679e8c1d016101ce1d380bb02a201ca906cc11240214941ac82e305be48347ab92031261483e76a843ca41b48041ac83a71ada41848a78021060237a41a94e8b877e3a2c5ee520b9d160a1a904c4631e0a170c6f6520785be480a902c3e31d7d480e24b84c71c6e3ae2900c52f13ed0f8e1f1815101750f961f28a56a3ff08448e051e7a21e115c7bc464b8a96192a0bfc59506563ecc0bf84c6843f16442cb8e6d043d46a6294919ca2f7020c0965083813a02a40074feb8a5e3faa7f0c5ad23cd19ee15790828b5f16bc7f04349869246a226dc5a709b50dde2c9867a866b0ddc19a44e38b8e138a84cc41122f513a62e384e881cf039c84c41bd83b606f25cac5cf1729459e1cf9166a00314c48004e038a46380a826c26f209943966b690e49b330fe46cc50f398e643ca372c59f0dc93fee2918ffa9e6b166c79a467b875a19ea74ac5e51d29025e1c08096972b16945ca42f588ce0bd280bc277202d2abe5498aaf08962a8a6c5c0311b1547f605880b5006638fa783c58f1e0d47ae24584f107f647aa8fdc75b02c61f12717c315080a38ba8fcc0ab1d1147de2788ac6a0e311d4838843086d7169c1b54f6989163e442778f692121124e1898eea862f122c2498316a3eb1bc47d751f389e214c46f251eba3d6077231acde50bae160431a51f1839606328f7c59f1c1d3abe75785d69b0b106c6c24bb182a22ec2835c11b20d52fbe2cf8beea3db14b43734e8184da3a0282ad055078d367e6cf8edea3d73da425c4f2f86263b7a734c3a11ffe0e2a5bcc39308fd25f60c98e508fe72d5c08d87f29263298c79788fc925b23fc4aa82b314cd24ae5b7892d0a7214ec734892a925b24c44968541056625f2498ce6912612dbe5bc8b6f0a822dca5bcc5390a762db25bbcb7116f214dc5bb51e98b8e0fc27f9c5231fe5479e247854109b11f2e16082bd0eae389447c4609944a02543e5444f88ce110421e81530b1e1822117c04d089e08ba01dc54f007547962ce859f150d2e865d08242a35f14cc3405079869a453c1d780b3006600ac75b4a858aaa145a3c5c78b20f22a125edc47d0721217601991ae845308a442e8bdaa3c70cdc62b5055a0aa12025d4c1b91751421627b908497bb09ac14341bf97ba0aa20bcc179037d14261a386a10a1141de13790769fa3118c7e8513b81aa36747da90f5227547862f4826d0dc1477e23183a71c112c662378b18a31b37f42c98e169f230fe47c850959b9a147279fc4fb15b1363684a8a8c988f09742b6458b891616cc2c54c439e7e44ba430cd8d0e1e19bc34e8861059d2fe68c6812c97d72fac0f58bf88453012c42e8c430452311a8eec74b056a250a8edc309067500260028009016547661ae84b514e9475e004800d20c237fc19651d59216241418a89069df720cc77d882ca3a700bc6e451d18bd21a028e7c5c10c0947361768a00a397083c77751c98dce160425c4f6d80fa3db28e3c0ab079247162cb83a3074a426c14846718a1619c416650a984de44d485451c3a1ea10448bd839f09ba425a8e0d18d1b8d381e7038d8ea37f0ebc1d68d429b23171c0e48d9121ce03542cb815b07dd2516299852f11851b064aa894d0d8225128ddc00d042d46e61a68644a36b13441ec5199880a3792883c4a51bf943de08483ec808f009c02350e188d6056c6cb50c79bd200d46ea50b58a96180a851c39f07463e127a8c0d104ea3d42848c3151dd5415e19083cca08f09bc0538290a07315f42bc8e0ea03f105480f44e3893e0ce42714fb58062009c0884f8f84de425a622c26f092a41dc76b4bfd84de035420a90971c22137c5fbc15b07e5)))) (q (q (ReplayFast.packedGroup 6 0x19944fe8627027a2f7412e820d009646c200dc05713e60b8c2e782bf05660dfc15e837d00ea0234254826b0bd2166c173822113de1ee4409839b060e046c64a86890d2227e46be866d0c7a19942d38617059e189c09e8bdd0c1e141c125801b032d0dfe1cf905312863a2404e80a90b960d6c6fc82770b310df600089f486b70e7c74484112132420c17f83c6860f101474942ef873e0b4e74480a9213210441e382ff23860cf215fc2e311d90236171808d11d90a16096808500160a120cac64303290ab671c890c850b172c8bd815102aa437c0a984dd067909fe87a800f094a3b12131c33d21bd0236173808d012a1ee2046c08d13dd09661429124811b0b9c0448e890f7202343a54241856623b2119c44900e1087e0d2825d0996452c6f4857302ff038c5d041778b86059e22e8605029a39e20b0c45f0ecd04d6106919a823b002c00380b8819316542c980db010d031627f89f6816b0cf46d4400180020fdc22f848105c6407c0a5814d220a3a9471190028123256415b882880eb0b7c4c0407182362182000d01f000101a60cc81a3001d018603482590c82059a028cd6d0d2d000617382e300c2000474b87ad22ce02c403b814f0121000622f82e305ce02d40bf816100c2015c1e882df04423de423f84810296053402880c900e231245f2807522ca424c11c824101c6358c67c8ccd194233b40bb800080e30b7c030817f1ef211fc17384810296053411082e300ae058402880c91ab244141f980b50bde1cfc14985cb055a41b45ec80711a4230d409a8c07212608e468d851719ae141438e407180ae0f4417385f31872314409a8071018a302c3149093047218cc68e8cdb05920472064cd59220a0fcc2f78c6518be17cc39f8c670b960ab48368bd880a312040a580b500a230f40728c1880a312040a583f3029a02d41e880c9023623d471980508193087c61580c91311087e046808f11cd032661a8c150be610bc61c8c331a6635a46b3834b184a0cf412584cd09be0324610417f80c2015c17382df08be12040af814b029a45fc3b08091144d058603082e705c638cc8a94091873e35241e340638d163a4a030c40d0826015c17382e305be08840309153081a104c47680631eea025476e82bf0b86117430287530e8a0bac749826b02363d4c3444063881a104c51f8a23012229ac6a98e930b861174302811b0d120bac8d6406185c60b9c16f822111da01468a985e31e76014451f8a230122354c3af811b07362f8408f8e0f0d121a440b08d7d0cda18f4332843508663f046f88bdd06fa0bbc1ad8eda80a3454c2f18f3b0b4a0afc3a9874f0e8a046c1cd80950772383c34486911a6a35f4336863d0cca10d41bf8fc11b1e37c45ee82ef06b6006c031805080af015c887815108ae30441718061082a400c15d85cb1d7e07248b8409182fe0244047808d123105fe3be871f012a1cf2030d1e700af01841d980570b96163460883a705c6400c2088e89078e470405483011e1a0b8c82791830655018602b85cb0b8e168c2c68c1105be482411982e304423cec42c85e3209e1bf433680610df6111405d811702fe087c47286d311bd087e1598fc1126d05fe37e866d11c63f046a9406185c63cec16f88590bc61a043778af7111e01847d7918307c9015e1d3805708ca10fa02bc465074e015c0a88ebf087a0fd418383ef06863044171817f1c123c5c2ca8c4302a60a8c0e48931043e098c115881e84c708ac3e58a54843f0b7c0a8815305460724608859518860f8c1fb920904660b8c13f82e318223eac16f92091eee14d44f383a7202e045c119822104ce165404190f5043e310c02982d3070a15ac1ba82630042090a169cf3b0d021bf435586ef0cda11d42f985f1059e26347238d5284ff14d44f383f7022e0aec7bb89311f56104429c8f3b0d021bf4355866d104a15ac0a983851c2211d413385f3059e20320bfc3f7074e10f416f8151022e3044904823305c63e3424e83dd04ce05240a983910546137c0e48f310ad6466c15d8f7704c63eac494820d046a08e420885e302fe09fc37e866d05a6203213fc32704fe15742f9847317d631f464191d918d115762ae8fba84ff178c13f85f30e0909fe66f81eb193d05fe193817f1df609fc2b28ce103d632a22b2c47317d232348ec8c6e84ff348c0fa8ce882ff345464284731a15015e1d3843d05ce0b7c0a883f5060e0fbc608920904660b8c09385771f1a3afc24e83dd04fe0014736818100ae05fc649919b09c2090c29a8929049e216460e8923125a178c1c4856491c7238c49a88eb23fb369436945778aee30442ef4577874e10f40a883f5060e049c75f91fd1c120d0c60882e311fa15dc827825d0ada14d411588f88aef0e9c70482e311fa15dc21e51fd9bfe12548a58021098915de1a18c1105be48241718859209e24b464a853904560f942bb4f0d98220b8c7d88f0d200545de42491538f521c6415f87c887c328742a08a1e8467119411983e11e630e9c21e80bb02a2389c1838f311caa3b5c0d790f49e630e9c21e80bb02a238f4713423387c2172c1d380bb02a210f4713892b0546176c90082e31d7e072426f82331e62148c4984f319e6223e2119c34d233608cc2b68f3c89bb13741564fff871a15ca79eca091b8f14a450749538a422942495c15301750f8617188ed05c6) (q (ReplayFast.packedGroup 6 0x47940c48a7114fa29ec5368a7509f614a413385a7231229da133c39b05ea46645248de5042729cc22283f716f1062602d8d692312016c6b482f5121e27bc0c4824d182a0c9c8f282f50736084c4d48ad515922b046c685a70916318c66a82cb1b59084e1cd8c150686479417a82c7062a1bfc4858ab30e06364c524868507ee0d7a0c4c5130a2a27bc1268c1523ca0bd41cd818915aa2b245608d8d23d6122c2d38a9d1b5a099c7c34189849a305419391e5058e0c546318d051a2e062469d8cbf09aa269408d88928313062408d821283130c54355405b80b606244f6836b0a230bd448789f713de0f9660a831506fb373c6c9418980b606221b5c49d0a9e147a164c315135626942d3892d23d6268422e899c858f093460a82f5150e2b0c5608abd0b4e19041b59199152e0fdc0bb8ab0831300ec28d89ed05ea243c60a824d064e47944fb89ef07360c5466a842f18c617fc67882c705921aaa02dc20d031200ec02d85b91b063c847368511088a085c2cc82e3060e0b9c133837d14e2266453d8a75120a239c3e6437d85ea243c60a91e506fa0f9447282f507360c545c8906b13512e4648582f520d62692485c2f512410f9617a87d10f9e1f643eb83e5073239321bec90b0fa9016e0c4803b05ea0df4126805b14fa29ec536888b14ea29dc2d3852d23e646641fd8a731bae29ba02dc18906fa00ec17a890f182a00ec126832723ca30645c8812f1842266c446811b009a016c5f14c2187360c546788c6302361aac1634c19982a0c9c8f282f5049a2e4460c8a8d0f9e2a2444686e90d7239840c982e5120d30661cd831519e2318c44982c785ea26a456a8ac9058e169c2458dac91270bd44908d6111261f5c0c982e512191aae35589a49723093460a82f5150e2b0c5608abd0b4e19048cc8a971bae2ac21bec20d06fa2e44538899914f629d408d85291bce0b8c4824b9186fa00ec17a890f0076083418382e317210df61be82e70f99243e5528a8315562a9c858892086fb00ec109c2f506fa0c1c17387d10f9e1f6432087d6831308341758213031216e48af82e30076243c538899914f629d44738904921f479460a890f154a2a0c55583151831243e60a91e51216243c472c99b11ca241a487c315183226a4472890e98330bd437e89210cda26946d7890c921730544d188e512150626109820d031247941758c1905ea0c1c171803b17222a945418aab154e0c544904b91982a47942fe8b9111ca266a5c8cc1505ea0e6c04a8f55049a2b0c55e85a71721306617a8a71133229ec53a811b0a523902217cd131a0e10bc6314b91952e2b0c3d9c3fb1cfd17f64888907121a475448591eb1211084e1098189842e062c0c485fc84270bac10691e505ea084c1718b910f661f343ec87ab1b5e19b41f24c158a5614bc56042d985b2110a606c34d1bfa146c24e8db685eb0bd42f18a0098170d340a9844097d738dc21e4be9875a434c0074be584921d2a5b9c2dd20a52dbe6e6859885eb2dcc17a8b6e97b311643824ba1882238c25cec4590c012dde0cd909b09460eba5b9c5e713e51596251835088eb159423a4b6f8bd226022c3c4590901142e2e091cf0c020bac29a82cd0b0e142a57bc9f508b22802524c5e71a7d289e18c83c681eb109c07a49eb8af2160c73f4959873247ba4a7c52916bd193e223906a89bb102404784dc83c7107c86041378c9e04dc0f149359cd6051a496c52f1c5d12b62568e7a8ac314bc2458f928923148429b8560862f124418b492987f607720f6c1ed1775249e24584ef097124862ce8f58923f141c681491d863e3b8a48cc10b1b360f3a0bdc49b02f6131a47ac2f722fd23ae613833186623b0216ac2d51e4507de20a81f691d314a480c48e78a52239608d8de691c7408c5b28f7b16e517ce48f85f31241237e46f90bf1dfa2b0246fcad51dfa13f441d401998a6322c60680191875009e01381fd0089223e51e8a49088e28c2430cf8b012a482a14dc29b01aa0ebc31644398872447a42cc5cb07e236a42cb80a2901716742cf8b0e900f34bc1e640a3a0da028a402c39d142d0ebe2cc83ad875e0eb400747cb929e295415b881e8f5b1e5c3d782b70f911dd618691348ecf0adc4aa41ef81fa010201cc1ef00711d1603e8c568e7b121c0a7847e8e3b0f0c6ad4657891e14dc32b47058c0a0534240469798ae1a5c26446ab8bce467a320c3fb06d518ce2f185e913d518a607580e51739189e60980f3174917ce493844d123917c627885a7201915de14e81d487df0e9c1f7456587a209f455c84010ee91576403880b080a2012283cb6f16ed14161c6847089bb0c547d4909088eb09f454f447186e23bc41b744139dae08ec2b943e58a561bf21f1c213094a45aa1eec5c508b218121afc4451f4a0d7a1d9d1810b2638521bfc2791b4d0df617387c8850b14d42d7418d842612940c640c9850a0322046c25d034a37a40464307800230444ff411f82c6101c08f42d38bce17a447442bf8b3a092e29491d0832f16743c6408d85ce06947ab8573229605fa03ac3131eb1018e1cd811b0bd235cc70784711c0d015e8cd8a628037018c3774001857e173c17182b300020e7c82982d31285000615f82bd0036000402b82e706fa01d42f4808d0b9e166c4f789f70f7227cc4098b0107360c1c08d8e0f0d121a44294866d0c7a) (ReplayFast.packedGroup 6 0xb36302895d02a63c12122c4fb0a5207ae17a8de4803b27bc01d801d07ee2f642e1912c803b00ec4c089f723ca0bd422c84fb0a521bf437491251bca19b4309857d0b4615fc7078b9d0c0a14d41758f5b059e0b3412281eb022e088c00e84410a2b0d0c11545118b4e4662286c315125a15ec2be8e9f1dd5142e7f58f2c8a13063c267c0891c3111561718872807719dc01d4379891e3a7201dc03b13dd0b1e377844506f1016e431906a807727cc02d803b08aa0b1c8f28b01099d13567998ab0899f0e6c17a89f713fe21cc4fa85311b261bf43738703062635f437886af1f5e41c443189f888ab0b1c4c0805b05c60b9c4f9830711da27d43dc89f1012a046c6cc83431afd0de6765835f9f5e27e2163c9810076016c8f2835f07aa0b1c4fb82e906f227ca1f2c47107ca01521bcc38d06f20fdc2438de102de0ff21bccff305ea0e6c1c68e7b06260dbc1a18a49088a05ac24142c787aa0b941638ff3085e0fdc1bc89f2885f0e342438ecd1b9611c41f2c00706ad0de617282f507ca046c1bc43e587360bd43ed879d1ede39ec37783131f5e2fcc3eb83431d96111452442c7871a2a9456188910faa046c1f283f707f60b1a1f2c38d05ea0de4293837d157d0de61cd86fd1cf635f4189843506862fca1afc05b00760e344c091e505c627dc173837907aa27ec291835f13e50f561c6837d8a9615aa1bcc38d06d70fdc39e435f87360d7c3dc811b012a3a4c34486911afa18f42198d8f088a37ca1afc39b05ea24443d58b5f20d61bbc2228faf1d96243201dc67700750b2e17287b88313268c27d89a881cf0964707403b93de27cc4fb816713fe26048f2803b13ee0e6c17a89fd13f614a424686e90d021b9c36186cd0dde039c4fc818912860b2c476826b1f6e1a6c43985a9060e27c2165c52905ea09bc1658409225a2c043a58bfd0ca500ee4f989f7007614a44fe403b93ee059c01d42fd92ce13ec4b4416793fa13ec4ff403ba3ca27dc4c0803b02ce27e42a7825a85970e6c70791250112063c1484167930200ec4ff82f50d021bbc2e28faf07ee44b40b38b008593204c160874a80770e6c17a82c90d021bbc01d89ff13f216ac2a785d7225a194c580403b92ca00ec2a7834305fa2922164c39b05ea122c164826d0b6a34f2164c2f512d2169c8cc8de512c20fdc1fd817712b90b1e6f08a9680b7016c4f642c38316447c8af405b93de016c4fb89f3062a14bc1be42678c8a1594814405b80b627b20c4c26d0b561a6a02dc05b23ca0bd40c48aa515062ab4858852f0dce1bc43468e591526099c554878d09e238e455342678a96194c55184051f5e099c55341898312016c4fb82c313de38e48f2839b05ea0b1c1648ad1159612341a3852f1c4208ac80282cb099e34f2164c52f05ea0f548fb42c787360c5429782f505920d1c246870d184e0b1c22286b30d7214d43008d7d0d8e168c831850d05961b7a164c2f51bd62b1a163c34711d50b0e4f789f7062a016c2a5852f23ca0bd42b5838505860d0c38042c38a962ebc28b815b0b1a42d212dc5c504b6084e0ad86008313016c4d189ab133e266c18a852f0426269c1a38d93031208aa109c99f1336152c1af405b8cee016c4f640e789f641fc24685370b4e3aa426c8eef1ec209b413581db08120b0a02dc9ef00b62f9c8f282f501ce170410982c9058e2aac5678ad506f212341a3839b062a0dac73d4379868e0c541bc43d5891a0d1c1cd83151cf61e341b5d0051ce217446ab42c7a3ca016c073821305920c545f382c723ca016c073821306d60b221bcc70d0c1623aa1b5c31513f627fc1a384fb11d61c3429a82fd888a3b22164cbe705ea2a9455f839b200a1ba437e8d4102361b3433684450faa142c10782e71121084e4d389a3133e26a44d58347062a0e6c27d88eb1ff6062629a82c881cf2f9c12680e703120c541098aab159e2b54564834723d617c44758a9d156e14d432942c7955a212c5544213862a242c563884b159506261268aa5157e2b0c5608abd07360d1c29b861d091e195c28482fd07ee3ccc204844502360e14558876d0f0e1f52073c9a71346267c4d489a5068e0c5429b88ea80b719dc02d854f0b8218040ad860280b7016c08b824d01ce29c453e8a6d14ea29dc53d85290b4e0bd46ae8de52332084a073c9ef00b630541268151022e0c9c2f782c7062a31340c4831515562b2407384ea8313054418a81170312163c1a2c1551bd9039e35d868f0d6635f41cd86171dd210cc1de834507aa039c31886a908aa0de4236838f1a11062617a890b154e2b2c1cd8e7b1aba0fdc1fd84451d422a6202dc05b223e00ec4f689ef031227dc1b589f703120f94555436b862a0bd41f28921154d0626133818886bf364c164c99b1b720fec329899c84cf46246b4803a8313016c126818914fa29ec5368a7514ee169c294858f05ea46646f28a7307ee0fec382845d14dd0626126805b23ca30540c4826715062a345438a8f1512169c1cb82f50dd21c0c75486b90c7609b41358e6112b6241c0c78e1905ca022417187cf111a046c09ec04d0279099e02d824d182a06241cb832723ca0b1c18a8c6305ea099c6f58ac884cf0bd44908e7b154e2b2c1fd8409080a046c54c876f156642dc3eb4189864e268c4cd899f062a0b2488f842e80b7016c6c0851113d9016e02d8d690686))) (q (q (ReplayFast.packedGroup 6 0x1bbc18386eb0bf9016e476898104d6166c17a8ea3005e106c4f887b90a2a16a44f9811b073a016c4fc848b0b161a6c33a80b70d3e0b3c2e28e8708650b468708eca858714c422a412f803a059c09782f513ee0b0c17191f910e627c437585a923e61742165c02702190b0e025874a825f012c0b3801d05c60b2c09789f713021d2c43980ab08363acc31c83cf238e27cc1cb858f0626204c08d82c3032227ec2178d3913d90b1e5cd8290827713e455e404b93fe0384829859b080e012c0b382f513ee0b8c43989f50a623dbc0b1840b058e3a9a025c0e120a603841718b7313fe27dc203801d1d4611b40b385ef10e60ae44a185c513e2260416184030b52012c1d08af71bda4562025c9fb041e17144f9811b073a103c16889ed0d2a0e34766804b095a11141ed80e9027512b62e282f70c090b463378e0305d60b42207c6a11d19101e07082cb20a50b0e2a584ad07aa099e1618266857f154c3014167881e35444ff8167057e23b415989430b8a3d4435442bf85ba059e2078d510d2227f44fb85290b3a260420387b9081e007417a89ff02ce1acc4fa82bf0e061bf435f86ef0d4619b436388ed0566250c15e88130dbe27cc7e886eb0c611b7e08d8db11f8227c4175909921ce0ccc26dc1b90392136c4fc46c78b3a0bd429487030d4602ac71889f31b6247e44f846b393ee059c34889fd0a5216744c084070f72103c00e82f51d4614544f889f3073a046c83586fd088a19b435988ed016e3f042e290408d23103c6a8874b13fa27dc294859d080e1ee4207801d13fe059c348817113ea058c2058c888d770e7c85546919d461a444f846718ce23862359c0ab07920f3c2cb83131f3a0a42338c1a7033634bc1e445b995863df455845158742456422c8f78881f101c00e83f70ce227dc4fe87b90b72103c20e841913e21d2c4fa81630a52167417a8ea7211e111422389ed1f923c844f98535181637dc28a89fa8b7327f429483f705ea27fc0b386a9082216e2354c2dd1dfd19c633b83f7003a0bd4338841113ee27f44ff89f102ce1aa2355c0ab1c311aa629490bc8ce31aa41fb82f5085219c482989f713fa26044ff874b13ea167429482b902c6250c892818f1c3248240448e0713e51aa600e8ea3083627dc2ce89fd13fe27c43a581670a521a4679286570ddd1a1689489fe8ce3101c3dc45f1a0ae003a231c4630be1195e17a86808c97183c4a94645982a3cf2320c4610c0918f63b68403152d101e33b84070c77059c4fb40ad815a35ea203c2e513ee00748298d87080e1bac17389ff05ea18c44398f6f0ddd18c62eb85a913e116e685e89f08aff08446fb44ff8c7e081a0c4c1891355101e00e802f05ca414a09cc593214500be8a080a5083605bc1e78487090200bc1b681551269039e27f84f11069023e3ed83fb0fa100764f7867701ce27dc047801d23ca0bd44ff8b010b7223b42bf87b9012a414c15989430b8a09d41798e11216a27c44fd83990a46383a073c677003a27fc16e88ed0566250c2308f9a811f27bc00e91e505ea039c4fb89fd0a5218c44fa857f0f72023c16e88ed012a1c0c3478e4f1cea27c2047c7b90e96058c04784070a520bd45f787030c220e5c1cd863b088a04e44f9463193fa039c00e82e116aa1d2c4fb852923ca0bd470687b9011e3a4475289f084b30c543b140e7803a479417a825913ee27f44ff8167160227d429491990afa0b74073425984b2170c00e82f508ba3e6c4fb89fd13fe059c4a185290e0a16ac80440e791da14a4073461d8a5e371a12cd1e504b227da307c5230a522b3a12cc25913e1182e2988529112d09664ff83fb04b227f22dcc2dd003915fe170801c8967063c83f42ad88b24564866844080770c543e6401d8cee27bc01d801d0b7200ec00e84b3089e15fc4c091e51e3a27dc4ff82ad05ea3fcc37386f10bfb3ebc2e8ce3913f10ab617a82e313f6123429186e70dfa1bc47d782ac889f152c1a6844e8aff11647658fcd1f9e17c47ed42ad93e20bd41cc85a90c1e09ac156418b8a960d340c591b8896712cc4f7451f8b8a2f62259c03b23ca147c4fb84b3241217f417a86e70d1a17442bf89ec896700ec00e851f13ee192c78e84b30c16185e29789ec8c170bd47f38e7a8bff14c43b445d194fa2a7c7c88ab88b73118c76585f08a3f00744c0803b23ca11642568ecb0be2147c1718ae50b72174228fc03b003a12b44fb851f0bfb14bc2918a788a3f00ec22c801d1d9617c44fb84ad1302479417a85fd0dce1bf4135868d0cda1b1c28f848d0bfe168c7f38d3c8bff11645ce86050a6a0bac7608ed1059d17c62e1920522c51746572845905ea2afc55e8891091e083c62e8e210a6a0d0c6fa8b9c8b730bd4373868d13da27fc2bfce5913e1147e53c8ad11cb22a6a259c31513d912b62a58459173a181c2c7815322b112ae1078670803b19dc00e89fe848b16a41cc826d048a12b425584b30dc909162d483991bca175c377868b23c212bc0ee401d93fa00744fb84fb0a5200ec8f282f516020914231851f0acb42f4540451f88c6096627d852905ea44946f2818f0afa16ac2d48e0f12ba022412c8e191211091600e803b23ca26044fb8245059b0fdc8b18f1c848b27bc122857d0b4615fc2d585a90c0a0bac166852905ea1bf48928e0f0cda063c0448259059e386408b8f051211) (ReplayFast.packedGroup 6 0xddc27143e99dbe3b5c01a831b21ea12542e48e5521d6308c1f482a88bab171417b86408ba714941a38fbc8ba3155c7e545c7812a47ba12dc54b04b5162e6bc90ea85fb112c17e405980b227da1f5ce0121320fac19e405989e201644fc424b8bd2092a09dc4a50a31039e073813b1065156e0878113004a01122a9c10d1b360f32232c3a708ca437a2a6c5cf084d139e2a4856a89bf0e842cc40679a5e442a00bc067002d135618981dc897f356c5cf877e895b09d46de449f800e188a1c1c0af0705114e229846d87920f1c18c908288a70e8c697908306420f3a227c4a10b26127c84183c888930dbc8e98370886b2a5c1fd8a86818b20bc1fd882c80b3016406243efa2ce0fba1bbc4df01ba47a2062c0c51025016602c83d506ed10be7e6840f829e384a1f7c32b1bb50fa62c983e9195d0f666c583cc87ab07242e480d5228e439c01f8207029a00c4086405980b20dde77f812d83921724203405986ee0f64216840f025a242402c83f707f60fbc483437787b210b420789f106ee100c1fb912d07de1d2a1bbc2811dfe01661ec89f1085a280420781c900b227cc1ea81c906ee116c0a9843e87df07242e4814507dd10b60e485c90a9a139a207c1c90b92103c2038efe881f0f642e481c9090a0f541758a0113ee27d44f889fb0896148c37940ad814a02b2203c26f1b790f560e4824581a20a8a096c1c90b9205141378233048901e603c812c80b30e742e48059089a16541ea43ef827218e41e380a91dee3e1417f8cae87b3412c4fb43d58b4a172465784e5066614d41ec871518e50e0e050800e854b0e645f74059889a0e7415282a905d602f402c414584f2051217ec5d30baa02541cc8e4f0d1234d434991b518e50b0e1d690a8849717944ea42459dee32bc1848f848467069c823413592860adc409411980f202ca05bc07105ba02da038c9ff00af06242cd816705ea09ac05b89f71402015c4a189810f7227d411989f300e204d417186fd018714c443940718f7226044fa823313e6166c17a89ef160209144f882c30b361bf406186f280af059c500868513ee02dc0c4826b00ae250c15b89810f72204c1af824b07ee44b403891e713e501c62cd82f500e20464222852f1f9a27b2125c59b05ea092c36986750cde17b417e861686bf106c8e342fd871a3a6a14cc39f05310b462068dda8533103482a424b822e166c17a87b913de046c4f98245221e27c2039caaf0892113454a405782ce0bd402b807315b22b0c56a89691356167429481890fb6046455686fd026b0bb469a866d0d9e111409a8baa83130b9405b4135822e3be2039c0b70c7601ca08cc11b23f901ce03980570232023c1fb83c9079e163c2cb83a5056e0a44409819b173504660b3826b00e616ac172898100ae175c377866f1756045c4fb8a010132111477c81190fb2046c55541198b3614a432b407385ca260402b816712c6259c29482fd04d6103c1fb8073011f02ac342407392d61ec42cd8e3112be01c422482d11d2e258202bc0b723ca059c0398ad915862b544b489ab0a52023c33a907b041a467429a853b0a72015c565408f85ea17b2039c42f00e609340c4835f0f0a169404784fb02322adc1fb83fb153a171c887845702a20fba08cc0730f0a10bc0c4835f0b4a023c27d83d523ca0bd41228a9d02320b8c167411985da0bd437e86fb018719b47d0408f86be0f54176824d23ca0bd456084ad0e1e17dc72185350ab6238c37e866d026a41ea039c42f23ca059c17a824b1402101c0398a8712b62a342948da520f60834546919d0a6a14ec29c8a8923362a2a039c42f05ca092c2038167140216941fb91e507f601cc21a808f156e479c54e408f85ea14a46d282ed04da0fec20484050b4a10b417a86d320f6045c0478b5f233a046437d8667070614ec15b84530d4a18ac32480c30cfa0a62047c08f221e1f4a21ac3f72222479c4ae407387ee10bc560896309aa12b454b82ed0e1e115c6f180731c860d3c55f440787ee266c6dc83fb23ce2672125d1e5086a113c75e86ef095a101c1258a8c880f3af4377866f0b4a0bd4285846d0da641ec08b820d080e29ec5af918d0c1d12b633782f5150e2b044b186d320f62d7c08b820d0c8a4634325446d85ea253c4b3444f82ce0bd4562896b11d22b5a21ac167134626a420389ac885f0b940b3826b23ca0bd44fb894313fa26044f987b90a523a02207c96b12ce101e2948f3487ab0bf44b1435f82ce2b1479f8ad685a325ac4af8f8112b90b3e305915d1581023e04787ce84d7250c8e689808097083c025412f825e250a0b3c677003904be8de88ec80b7046c1ce840e80970d1c1ce811b0ce610d200ec9ff00b627dc00e85311fa9007602d804b0e9600740b389f70b360bd416e86810dde02dc17982751c22365c375835e803b007420d846103d1016e0258167003a04bc4fb89810e96016c29885230a5e21cc4fd89ed05ce0c1c1ea844f0f7227c437589f505a227cc6d889f923ea1a7a02dc8ed00b602dc16782e913020b3c20383a110e60af4409826b014a361c1e689f10dd6370c2d482f5200247cc2448fad13f1101e4398193057a204c4fa826b0b360bd44f986fd0bda1ba46be866d0d261af433286b90dbe2f743dc80891b0e12fc4f886eb0b52111c8f98d3d07b227e424483331f590b3e2cd82f50d02)) (q (ReplayFast.packedGroup 6 0x191471b82ff0caa009c19c85730c96453c31682bb075305b408643398a06016214dcfff071a0a6c80e823b1bd10a6e1c68412833f016419c83a9001a001c80881b3033e0b74891419f80b2173c03f8065033e0a6c273c25f16790ea62e7805900fe01940cf829b067219141aac5950b1a126c0e78d6505190ce6032825f1ffd0a6e76f8ed7006a0a6c00583032152367214dcedf1dae00d424a85c9204e191487a81cb1f963ffc28283af0a9208f41aa419f81ba173c02c807f00ca067c19c8de90752192414d43a99bd2172c83e83e886734074117c5cb071a387c117847b1c4e0cf46a38e04833f172c76b804f06720ea46ce83f504de067a027ced70c9615cc11e84e71dbe00d424a8645225e013c282464b892a0e3470f8645067240ba324c49721d5030607c877f180e2f3c62780c118c918ae06d81be8b13126c0e78cc887e30fac7cf86c512610fae1cd8399123616241cd839910c21f8a1c3c28d019a37e2194c9b507fe26e217ecbf114520fec50c406d819a0aa4013807b0221019602c80650c5601b412bd00704de06a46a584c7052212641c18d1080db01b477f422f9c3e02d41f884c505fe1912098c8730e2e27ea090c5cb024101b650080590262019431585cf00fe401c17e816922e6003c06690f507d62e542f180590ab2166c4f687b913ea27c4324844b098a131c8c18313031e21cc2998365045e1bcc036838704ad0bf602c862b0cce173c09880651c3e195c1948f1d05fa2802194c0d5214a02d419442fd80b218ac09880650b9e01fc2d280590cce166c32587b913de27d44fc88ed01aa0bf44f8466d85fe1312333c26f222d195e2e7805902620194315807f1402173c21080d507ee169402c859b0c97178c4f687b913de23b404a8649098a460c18988730a664402324c49722da45d44fd82eb235642ca322c4c51ba6131a31dc3c10b3118ae098836da266204a146c59506d907f64158835106e174c41841338996131c1928df880cb016431d85cf00ca04cc0fe81a920a507f602c85cf0c56414a099c0590c76019409981a91dfd04ce2e7805900fe01940fe863b02e20504146827d098e164c8b6864505c6056c0a9804300aa10fc07c877f18ca301c64381330e3519160328efe8c77019409886238c76188a320cdf91736131231dc2c1102518c616087968c5707fc03b8e188c471c8c27c876e86db16341f4428d83fa01940988059051a401c0a0836d01b60dee0078df906ef0c6c262436d8282401c05a88590653351c262428d80b20a3406d81ff0e6e0a6e6a1849920ed0a362e580b5098a0c6c19190f507d107fe265831b1bfd07f603281310b9e016403f842b085205a418f891d0996131419e8031051a37e406d8f45033f172c04bc15b054d01962e7805905360ca4210837706360c8c87a819f200e003c06681ff00ca044408781fd02923c1c043406583fe01946a6857300b20ddc191831b033e401c00780cd03fe01940fe82a31a9a173c03f832921ea445c78f87450112069414d8421031e04c419f83131e3a0d9c221815b05e2085c88d8557012e173c78e836d1401025e68c8d1b1982338c66b80971a410db62f98781205a3a2c4c540658b9e01641bb832306520c6c0cf829b0842401c00780cd022601942b9814d22dd01960cf805903fe06942e7829b065210841bb83230636401c00780cd0226050c098833f00fe43d488b8f1f0e8a15640a7814d22de28041b384430b9e3c7421080731a32301c68d8ce319fa0dec032825685ab40b452241ff80b20ddc191831b033e401c00780cd0b9e0a6c1948421098e16348b6814507aa07fc6f483290ae6173c78e842106da0b541218bed10e50f560a68112833f01641bb831b064643d4098829b0b9e0ca4210807f07aa188c066800f033e05ec6cd825f176e204a311d0f507aa12fc311809b1a85188e25f832923c6452c2ad860b839e17f60a682a287ab131c6ff85930b1a0f5225fcdd102210fa6154817b039d0dde2e7829b00b20ca421084cb098a16542c6837720b637e40a280cd004e044c0a682a686ef04c402c84c50b1a16542c983771bf20f5606681be86ef0a6c02c84cb0b9e0ca421080d11f690ca60b4831f123a131424d90828537016414d84111e210a6e02c813101aa0a6c05a84c506360c8c1949007067a2162194d0f506ee016205ac49901690a6e02c81310b9e0ca418d832321ea0f54803800f1c220eac14d43d580b20ca418d832321ea04c41bbc7ff02f6425a194c0d50b9604c402c85cf098a164c2ca8499054e0a6e19e815b1c5104c602c85c91dbe3b5c24a803506ee17f41bb85cf00b201fc76f8ed702620a6c01a8d9f1c3e35b485482ba853700d424a85c90bfa00d424a85c920c20ca421082ff0caa009c37c829b022104c61bb85cf00b23b7c76b8035092a172403f831f0636108478e902721ea072c01383af001e11ac03d8e550c5a02141ea8171097e321c61a8c6502621ee21eac0591dbe3b5c01a831b0b9212541bb90270396003c87a85cf063e1084013807b075e18b408843778b9e016476f8ed7006a12541f4837700b23b7c76b803507aa05a470090f502b638421eac0d507aa173c02c83e91dbe3b5c01a90610652387c19c91e91c52056c7128001036517f60b484e3a04e072c033437786ee05a41cf910a86ef0ca470f842b09d2) (ReplayFast.packedGroup 6 0x1d8e1a9918e8c83165c3209158825b44f409647458b321c241e18d108e7b0cac1e747399a4e3792354c6a910e9015e2e78056803b173c00e4737882a05da391caa107f62a42096c12d00cd1c562cb90a704e20e0c82b90f88e1b201450a470588b2027c302c14d0c0914564f385150e710f562f485e507aa2df43da804d13611c064ef84f113ad1bfe1d18d428827104c5308a0f147a29a42e98a5a8df302ac74b469183621a421cec39d089a41aa375c76710491b962f289588dbf025460f421f8bc6087a369c53916c1090e86882428d9f3a4c60f8b2c8d8f1a9440046c58afa16ac2d3897112da3fc44bb469b8b4e1a6a34ace59145910f634a895087e7082c779820881770e9c05d843d02a23e341f946b382b6055c1f942b985721eba354c9831cbe2832352c2b710191a8648a8d308d133ed40db46859abe3972255c527107d0db613684aa81eb03d435080010b9e0db40d484c70b2a445c342436d8d120db2350c0f5000201b234fc5e90bca277234dc5a90b5625d234ac2b90eb1032e2c680ca8d131a2407a4691834234ba344c001016f173c05b913d026919ce1d28d428ccf3fcc4488527157d18ee31d89548c8311646f6463b85721d72281c7f313d10a6622f829887d310441cf8a2724250f666978e48870f21fc528820f1319095e12b8acf0a4e225a12bc5210a5a22520d7c583076d012e136804a82ff0eb4093844280db173c03640f5800245e2036c2dd00ad019e2e780b680cb3bdc272405985ba0be2000c05900da019c12b8eff00ca016403680010b8a45cc3398169200e43d432080cd07b101960368059070e05fc032826f034206c46978e55033d01960bf806d00b2067c24a80f52296019207ac05900da05fc0cf8495070e140c00085c501e905fe1c3806d0002171402c8e3902d206bc0bf81a1039d06be000806d00b205a471c83870b8a0fa48a581af1a5e162687a859905ee16221f4c05900020e1c83e8e3907d1130e261863a87d3171406883e8870f01b402c84cb064a3b5c1c384c680db019c00085c500b201b413781a90cce0a441728d4b006619f6059807707b30bdc15343d58bd2179443540cb8b2611649078b9c80db3bfc00085d500b2000403380cb0b9e140c21083d90b8a19cc0d5806d1bf203340a2916d004e0f52036c6730356401c2e2806d06f619f417b90d90c0901b613c806c8cfb39cc88646738b8a131c2ca866f85ee2e62065c00100ce01642e281c90a061954065464b86a21a1a03dc07b0165019e32580668caf02041534655892a195417f90268c97000471c836c8c8b2fec43a8525110518b62f485e51321188e1d581208a0723d40004065898a0c740324257835238646a58257078a0eca271cd2f078d12b61d28e1c87e336d42d742bb9b0a249214bc495039212b432a400180020a5c15d80590b92072432a849507e212b63368f8488ff283c2998884800300044fe44138bc617945ba43f185760164000836507b10fae17f885887b30a5c4fe4365892a072427490eb1c3a3b5a19ccd2f02650cde083847e85e3366c08a42bb8002019a07ec0fd1e0d08be24c849b0705087e2f2884c833f173c780883909f22b220bfc1451a8503d66ce90270396019426240cb9dbe0162033c8130a0227f2032c495064a019a027cf7511e1000602c804f011a01640328001009e03d40658169229634bc3118133a10618e2065c0f52296067a027c0010b9e016403f8065009e04cc10f817f04ae03d40b49007001e032c2b9421f81ea401c0cfcd2f02d2067a099c04f04be15ca092c45b090503d6001832501ea04ca027c059000205a403285cf00fe0e34027900722e6095c69790f5001e0ba406b8125010e420c77f419f892a442a027c065071a173c02c807f070a00040b4804f2212178c0cf8313098a132c07a859309360cdc1c183cc833f166c0cf821f06ca1fda10fc82b09f229da0cfc79909f21f5a07ac169098a164c2c683d8809f05a42e48edf1dae125401a84e3073e10340b040018b9e016403f8001043e016403280010b9e01fc027817f04ae0aec0d5805d01ea15cc7398339045e3754891805105e2067c15143398576000402c806501ea15cc2e7807f009e39cc0bf85cb045e12b4891422f8002016403280f50ad6173c03f804f0aad03d62e7805900fe0194000804f02fe0aec0d5805d04ae401c19c822f07d637548918d6d00a209d4178864101ea034415090c081eb173c151802701e90fae02c80650b9e01fc000804f02fe0aec0d5805d167a0ce602c81ab04ae173c7398201045e0ce42628051033e03d61d480f50e950ce62ca858d1bf2035c154422f81ba08ba15dc0590002132c03285cf00fe013c0bf90110052131c12b80511d62387c6a3902f033e45b41d4814d17c9067e2e7814b01a205441fe842722ed05fe8038fff028217441bd8de90352032e17480d705e245ba027c5c91dbe12540e48d9f0636013c8134001833e000419c8572818b0fac1db400180ca067c2e7805900fe0a6c15d914b1c3e104c2b6817f031e06b40d780cb062635b47d992072212178c82e85cf0002453c06283f082ff452c2658de902fd104e0cf833984760ce2062d05d018a0fec898433980ca067c2e7805900fe0a6c15d914b039e131c664815705190aee02c8e1f2296173c2e48edf1dae12548c28051006a))))) (q (q (q (ReplayFast.packedGroup 6 0x9ac07b874a8fd71d0407bc7eb01ee03a45d247eb987e03ac5d647898846304421547838b3a3e222a4cc93093a2f5c2a488c88eff1cfc3bf42b985721f223bfc46b0efe33f23bcc2612341016e3ca871f0f061e243a487910ef2016c39a47a59ff247ba3d1c34f231d1cc62f385e91399047e29685290e6221a445688c31196047c3d1478f8fd61e3a399c7330f4a21b445888cd023e231a418c5e70bd22722417c21703d920b61a7914e90430d2c28e46d38a6e1b4a40dc81b0a5a14ac294889e9037206c468853315cd206e29785311145111e16a8b4f088e2cfa402c2d516b5200e296853116cd01ae34d806b1cfe0e6445488b68f1f14b4298878e8fd714b429887eb16b2275c586811f16951fde55f8ac7159e36cc569477791a21ddc4bc45418a822b3a3bbcb69161a2d8c75689d687df1034168870907dd0bfe20682d105fe0fba1ddc5271bc904de09b83ba8ee712541aa477195aa29f41c48ab88edf126c26446a19006438a30fc6a10ee10f9630f83e48e831dcc3b787770a761d023e6cacd15321134553474797a6079466247418e8e1db43a0877323521dda0f6c5550a3107866e6851883b307b40ec8bb503c2325a0f6ccb503da323a3e0c03300f51d9e019832c83e707cc0ef81e5178107ce5dd81f319691be61a083108d8b1a6c6f240078016001c05946a9877e2b6a184c309001d1a0e010830103420cb2039c07321e10cc61988ed88c3f187c34146a18d521dca33ac5930b1e1a82339c6730ce91ace2ca8310817f2bf405f89728d531dbc3958e950ed91a964dd820f11591a0e7a78ad68ceb2cbc5ae844d168d19ce8468b45168d150656b8a8d12ce26a4756889686f3393c1cc859f0b6e09b41bc445785c62bba221ca9b15162b4c7258ab4882700cc42e800b01650f967818ad287c337e44a443dd86ae2fca016cee1063e343481d802d100e469c02a43d3891e15047f783d309ad0f2e17983dc872f1f0408d8a3686c70e8441c830108850d1e72b8ef722150bb62d385a914590ace2d483ff1bc90a567708e15013a02a46fc40918122250a0e1c6c51bc9062649d893d127e143449c4177815619ca048c09113f502de37786f10cb21f32048c3970bca44a407a859b22f247e41b181c3016e20c40c48415056e0a543fa86a502ee09b45ef82ed01210a561cb9179225247e41b180f50bca070c05b88310312105409681770b3627f430f8981233a28020c4c5ab052902de0c4836300ce44a41cb80b722f247e42d580f501760adc57c85d70fee1bba14ac5cf160237920e1c2dd22f102ee20a838d1e520f9476640b7a2f2070c1b188a10bca166c15985ed0cea02dc16e86a8816f03d48bc81c306c616ac45085e50566166c37e8d350dd21b3436180bb016e104c1e58e43052a3f844fc42b3a2520e5c39b82b281770e5c1599129082a02ea0e1d129072e0acc1b1917905ca105405d81c30bca173c2cd82b707c2213440d80910f5a1fd440a83470ba63bd4797882087c30d8c416859b05660e5c89491790df2179437386b101ea0adc20a80bb0386173c22b812d07c227b42f291a5146e295c2e98a4e87c3286c4178a2507c208aa0e1c5c32172375c20a876703861aca22bc7cb102e469440a40bb88ae02ea1e5ca4114d23ad452f4363860e0e5a159c8050b9e2c04441887f22520e5c402882d07ee17942cd82b30dd21a0c47680ab17420f2c18983630f71220e171917890ff0b9489483971b0e20142e78923080a3ec2402c87f105a201243fc2e30bca16ac07a85cf1bca149460e41439c26050c38e4861916a0fec460483584e609c4264831b0646003a1cbc86122520e5c120884d225a17942d580f50bae1bbc15b82e30fea149c41a48618482218489480ab06be0bc21b1c87313e627b41a3836290d705a419c42f188360f3c435891905e1218e1bb850506ae05b422d8fce901714846f2439790c609041cb8a1b14560fec2f285ab01ea175c37782e31015218e1cb85ab01ea218c29185e52091218e377912d0bad1c3685d870c872f090443085ab225203d42e7859b083602ac1e483cf072e0c4c171866710fe09b4431835f0f9521fe16e835f0d4921ae20d816d0229218e2f2848d1b5921862d5912901ea45e415b88611a4e175c37782e30fef21343fb48618bca03d417186670e71213688b81a9109716542634673863e1fcc3eb8673079920fe1bb8d4303fd06262e7818890730e848574837892a3b3a41acb5f102d1fde2f2859b0fee1fd2419c31d21f11fe629287f8827b1f0443f813d141114464a689470a222542418c5270a422212402c0f5100920be5018347142d20b6293852510e920ae2928a0e9017199c5af48058bca4062354c6a9142520060b38a908fff05640a584828fef149c34047f39c2a08bc77047e59e56290a05ac49501691f8e2d08f728a1b101428646e387fe1b8a27cc52109f119062c886408fbf14a4493471d871a0dd20fbc45f03ed0c0e181871c8073005401c47db82ce2b121bbc49906ed1f662cd880a8faf0e8c85347d38b423f923e8c5e518b91f362ce91c88f6b172c8a345758aea40e23d8c17d213d1ebe2c9904c8f3b00148eb47998b423f7a3c6c26f0ffd13e627c90c286c314cc1b0478793de10243a54785948e287c7278a2e8ed31f7c60f87e489ab1a2c26a4767882a375c22e81572209) (q (ReplayFast.packedGroup 6 0x244c8e281711dae18a414882730e2a2fe475887eb0e7d016e171802505ba15246c082e505160a3c01980a1078a44f427f8043038e003c7d986bb0632463c8ab805a81d315046c0828b051e02840579169038e03ac35d842881cb039407880e91825039660d80e5187d03b63c7811f0e65004e6168c8118c2004c5e440eb815e138a012c2dd05f20094369826b01f604ec86a80ed0aa20f940758c310bc23a9420f84190c1a187a075cea5067e15441f28cf705c60b9416e828f0066080c67f80eb0ece01548dd886881d70284055868501be03ac1eb8c4a8407107c20c841281db435417182dd040603b42ee858f0b220f241b640ed8406435417182dd083203b41b6c291034e110a101c28f0aa904ee07d82dd04d61b4c1718071035204ec0488ad104ae0f94565889912d226ac247836c81f71b4c01282e3106a080c2f0841f01f5183607580e50c1a312a07dc2ab01f5187e8f2874084070b8c41a90d505ba09ac369802505f2080c2f0855107ca3a9420f861f01d618341f687f681d72f3407580f322ae30c2101c2e3106a435416782dd04d61b4c01287710bba163c2c885a3078e0a448f282030cbe120422286fb14011dc6012883505ba1b4c171841f0ef20fb43b848a397aa1ee23bcc025106a106420f86d305c60b9416e87790ee120d616e807103521384419c09113fd110e6e48443064d155686a82e305ba20cc2aa832690670b8c16e84190d0a080e2ee858d040607b23fbcc4b01ca30c2101cd3b04051ede20c8e3a8f17212c148477f864a20ca09dcde902761b4c17182dd064e03b41488555912e1d9a09dc6d301da0a4405780ab0d0a45a442e85551a5a04ea076c2e305ba03b23bbcdf909911b4e16e8d81227a01c2342c0ab07d918a614887151e3115068e283cc870f411424140f7835237a2012c2dd05f20b8c1728025031e0a3c0cd81a9034e03dc10e86291b020e1c13586a50a820be42a8877711461b4c528454184d6233c4f386e90d021ae438785db0a820f942d18e610bee2b321c3c21d100e34bc18983c904d6107417c8171119e1a143f2838718e91a1617c82b913ce1ba435c8e5d0fed18a601281a911ad17ee4f386850f6d110e196858d1129108e1a6817e81ef0b8c01281a903360b7407b80710bb60e562c6882e849b0cac6dd8fb309462a1207bc1a905ba0e52012c02501ee0a442ca8835084603dc14888cb0aa2164416e809105f209ac2ed824c884703dc14882710b2a0b8c16e882f05ba37a41cacd8100e103de16e82f9119618a407b8423012215441ca90d51e3a1084283891319fd0e56465842305ba279c07b86290112009417c82e3119e09ac1ca83130ece0d248dd85fb0d4a1b9c34683bd07360e645948b271eb22c921cac2dd119618a407b842304d60224012839506de0d0c1f28443045627da211c0f70c52009416e82e305ca108c04d80a71b9a1dfc33f90ed112a003c80387668eff009446582dd05ca0b8c31480f70846029c04d88cd04070984101442382e2455c211878b20f21dfc1f680f88eff0be43bf40f78c52232c01282dd05f20b8c17280ab0fe602bc050817122ae22a4021826b01ee187a454c8cd22d118a646582e305ca238c3148e7507da1de600487788c53238c46582dd05f20b8c468809113ce2bbc2a8850712262e2c31486fd115234d47338a6a919b34b446648e39196009416e82f901561fcc6ca80af014245a469688cd01221544489824c919b37340f648cb85ba0e3e6c088ca804b0e3c0128fc305211dc614880ed8b2a09c4417402585ba0b94171838f21aa36043b8826b10360be404488cd064e0bd48f289f713de1b9c34680ed004a21fc4718f2713e9238e17a8ced12b20c5453740ed813641a2012c17122ae02cc01280ec919b0b74172838f21aa36043b8826b05f202ac057817122ae0ae43a0804301ed1dc6608838f85ba0be4468809112262334048838f0aa2141c3b88cfa91af0b7403848d185ba37a403848cd85ba232e76b807091930b74135462996362c8c58a8e6f1165189e314862681d7312c0758bcc918f332c64d822717fd230e58f8959168523068458b5c916f256459888b9166639bc59c48a993c2235c5b68b711d5a25fa451c38719a517ee17c86a5119e17ec402c8051e9a2c42359c5970d65227e67984b51949226e37491011cf61ae475d4781a10e1eda2fdc9e70d021c3c51287810bf5225e2518895a3762082449c4a321f51a962ce86a48c3721c4453861b169920165908f4316391c1e2f18706888f111c40245f580e617d2104cc41041122465848aff1a562c12446ce93183e2514570487190e214bc298889a910717fc53a8533112121fe17a83f7082e0efc8f7839914de0c5454b424d849a247a438c8ad0a662b723dbc09112261eda436d07f1ac23fd454546a58b3e2e1c3528b0a90d315441f28873194a334c1138c0490bb075410347b793b225ec5b2826d10b901362f185e916f61edc4d9804d10e121764ec8bdf11a51d2678c914e857305c43a441638572058c52547eb97aa0ae23a4c59d0fca2e0207dc26107e503b617c826b23ca1faa02dc09105f2016c48980ed189203ac5e340ed81da03ec5d247438122016a39acb8f0e6a1d243a187951712272a39fc0910e921d0c13680910e7e1cd43a487910f2a16745ef45bb8b76404a41cc2f902e2) (ReplayFast.packedGroup 6 0xa2c007416382c6379215cc06d009a386405080af02ce00041378dcd1d8a0ae440d83288573386405580af112a0ae2194cb95061f175c377859b0d023cd42f4899685f70e8426f830f229d0ae61c182ab838a45a2145c31904a235d2139c2ed1bc90136172804c842344844188de50b4e293a026c12d059e0b74026821100da000413989cf0b363cd43738de50d1a169c5a78793162e2f843f84273809a01b4000800502c73cd408fc5a714bd013609682dd059e0844036804d0002166c0b186ef1d8e175c2bc86e70d1a047a133d0dd0921096624584d8809b482412c806d0422173c026824b884e147a124c5d71bca1bd42c085e913d61b0c26c89bc84230b740968267049201b4000823d172a175c377868b0422001600085d70dde166c79a8681049617a44ed89c3000a142c4d94211919e206c108834d0b1e453a124c12d049109c624e84ec84930924133c06d059e0004137859b02c61bbc76385d70af615e42be86e70d621a34138808904ce0a42138c3b91439058e32c868b0d0216042f48831097614240b1424980da1714000859b0baa09242f5920904221a3c34686f71d8e175c2d488bb23da2cea108c81b119e01b413882730a5a2c341088b3484e701b44568211117109c62948531116222f4108cc1f0422133a124c24904b301b4000859b04961bbc76385d70d3e15ec2be85a90dce1ac4346825904cf063c25d8a4e84b33864044920907722bea125c0010b36196434085810bd2179412584bb137e063c26789ea849301b4904804d8002166c0268ec70bae15ec2bc85a90dce2cc457d86b1097614242ba404d8002166c37786810bd215e4026859b0dde1a042f480011316260c4c6850d130908f6712815b125508461a6819b21f608cc1378b77075a03348b68e0922be3032101c58717b2163c0a4915883ab17042a7849d09ca34ec8cb4179859e07540bc4195812217ac2f4857902e606548ef8203009b2634002c5d7069a39dc05b818f06263adc02a80050056013487d420386520fec20289c4838f206c34d859b038e17a434086ef05fa175c0eaca5309f613d452741c7931e264c4c28987130626347b4898a80eb05cc2e7859b0c760b3c34086ef087a3d8406c80750b7106564e9870082f337942d385ab12a105ce2f385e91311058e2f38583077226da09dc54b04cd047e51c8a1d0eb22f843e140fb8e5e3a4c39640f38422463a078cae90a662352074c2f501cb3dbc395406f8fca11e4521405b9b9a137a01dc3151ed64242012cb5f1445007e1e280de802f200c46e852911a5004e1e48e1b0b1e42b2008c011109a00440098e5311ad00561c683750cba11c2009c03b004a0b7417c82e300b643542ed85910b4609ac00a8291003e279c89386a50cce004c6a6856d0a6a3154500401385c6016c86a801f0cce0b9401d82dd1b02004473a826b05f200942ed8591002a0a4489386a513ce069c0c785a30b1e17841fb828107e608f400b801306260cb41a489f700e6226c37d880080270dd41c2801302be396c4fa4013821a05440ac843f0025005e00b853522a1004e0398012803f009402d85db0b22005414881a703360b741718d8121aa00ec0088e7504d6168c2c682f903ae010c07784431ad6075428c8535002e37f444a8073001e33bc6168cf51976333c680806f003e0bec2698178802f479417a88830dce31543468abb15221f6c53f8f911541005616e82e505c6016c6c090d50076004473a826b0bb6168c2f083f701c20be414081d701120a3c04d80a7020e042442e83f3040e015400681730f3a34b419d801505ea479443988c701ca07843338017116e2a1a00bc4b5113e32746348bb309a20e0400b40e5a3ca0bd429a8ba306ea220c3738c550d1a21fc548405b8022213446b40439c7a0cf4006889280770044819801101560b7407440118022010c02d802505c60b9407280f320d218fc078803a81cb010c008805b05ba0be417280f320ce18fc0b883f3007608f413580e510721c6c0a88bd481cb05c40728151114503ce16e804301d301c40d4878a809b1654148403b852209c442e4011804a352c02182e305ca0b740eb88d70b9e17842ed858f0b220f34148906904d60aac008838d06ea00e611e8ffe8023063c17c8fc5009a0fdc2ac80e923ca220c01c8c29178a2ffc079801111361d9201cc03b0072189c0a887ff08fa2f5201dc7cf00761f52074ccf1185e2f2c067c0f300731d9412c876c802b2f2c6418ca319a200e400a8c03032a1862021c04300660a3c02d82e5019e037c1e285e100b60a3c021803311ae033e80380ce81bf001c3b3404387da0a3c17280430012016c42e4043851e132c16e80430f6e01c2021c28f05ca02bc05084cb05ba010c0388d9501be20e206cc3f71bb611d202dcd81004a0b7417182e50a92016c06c80e9071e03c60d481a7064e0cb4180850481b3024448982f90f1205c45c7873502c631fa02dcd8105ba0b8c01285490122244c17c80d901d2016c31f82e305ba360417280f1035201c2078ce970a923b5c31482910a0a165c13980df229e189c3a140e99b0220d206cc0e90c7e03a402d82e505ba0b8c01285491b0247141e485bb08520c4c078818f033606a41448b9b0122244c17c82b90f0205c406c82490bf61e52078cd8101d2016c17282dd05f20b8c01285490122))) (q (q (ReplayFast.packedGroup 6 0x15041e4833b07ee175c37786f50dda19643618d3503c20c4c0c781b903f601e42b985351a8a17d487d8489097a13645b04157813201b4037804d0b9e0b740d3819b02ae0a3c0f0c327019a05148b8885e82af04f40fd8027051e3ffc21080d102210266036813d00de069c0cd809905ba02ac403832b1b763ecc449413d84de389406a830901360eac0a98086813301bc147809881f7273c5ca85cf0b36220c37e86e91bca34d435c84350e4643cc72887cc813308f45ca806d00de0b7407d8535027a07844e78157013203442fe810e813300041fb810301321b4415141578a6a0824000815683c3069c0cd83ad059a43bc17d41578b9e166c44182f50d02379438783f70e463c748678c728297371419781438042224a09ec06f009a01b40fd80270ae604f408a814b022104f65ed915a81f701b403781a7009a01e407d81e10a3216340a240fb809a01bc16e80f19cca15b204cc0f11bc901e60fd856c80df0134036826f1c320b9403c809900de172c07d80af01420a2c13f40fb84de0b9416e8e190012085c09e835d0012172c07d850f01461f040158374827b14642b5838d00861e2406e8da880df026403c806d05ba386403780af01420aac19340c188d60302037c09900f201b413782e505ba386411e804d0012085c03784070b1a14641ae80df202901be0048217000204f42c6806f0a1e0d7407dc37106de00ac6e4406fa0f2273c5ca80890b9e146c2b58343070a0e342138d4507da0ff40b8846b0bae058c37786f70d161abc1c0806f0a6203ec07c8157195612dc5fa413d800e41e46ad8009042e14642cc82a106ba153406f814306ea05c433f80f90e9502660368e1904de026409e80af01423734762413d80da02642e5807904de0b9416e8e190012001c10b8407027a08441b5835086bb0fb41ae436b8b26002410b86a702b61c4486f435186a2146a108d11922fa43ea09ec3a7059a1a9a04cc06d1c3202640578079055601b470c8099014202bc11e8dcd172a0b9416e8d2f001e43ec3d18301078e0fdc0008089139e175c377863702c617fc09e40f1914e03c204cc07900da08f40008b950b9e0ff444181ea80f301b470c808904de0b9416e823d009a00042e782330156026c1088309172a01e419381c506d60e1402a838d01a2110c78e82a306e6175c17583430dde1a2c1c0807301310e06367889086d7368c2218374864f373444a800e861308cc1378f8f038a37340514079847a0b74036826f1c3208cc055809b0422273c5ca8079001a0714252830906a20c9c28b4309800209241844079847a0b74036826f1c320b9411980ab013601e21aecc41041501e610b81e1172a08444e78001001e4254128834300f20924184832798820812184c089066e0572124c15b048905762e78f1d0bae0c246f240798a6a2e548c389cf00f20224000859b03720a7c15082491882157c105810502ba1114193886111061c1a124cb95139e02241248337088a0dac1934337866e120a193cd370c363792124cb950b9e3c7412485d7061321c430a888c84233734108858f229e0d3c00781c5048a0b360a9815b087d0ae6007834f212908f6026825b00d904ee09d858d0457085c8144213842642d202ec109040d013602e822b0336069c697804d07ee0a3c1e4422b80da017470c868504c2082a09ec98d072e04f2075c0a1015e003c38480ea80bb04b402e42278692129c761405d80da013402e90cb07ee09bc3b5845f012f120406e91a280bb0b740368233009a0fdc137805d0b963e3c06a82b9038a0c2442c405d80da00040268097086a01740c7839480bb01b4000804d012e059c172822b086a279c11988cf0b3638641c08089043a3e54391805d00aa089c54683fb1539089e29c8e850d9501763918f95086a1544467805d059a0c9c11e85391966345c66e8c0f044e0d74445423d847a12342458a58859b2e544f3859b0d021b9c37e86bf0e1e1a346be82cd07720f141e98a30878b166c373868d16a21da45a0839d13c50ee65ba8b571642140c8318af4847b279c2cd87230dce3a0c35888050a7214ec8488aea8457025c115806d047a01340c78001086a0e5683f8f94845701b40b3823d012e08cc0268e1901360e0446783ad001e453c1a48343086a279c000859b0dce1ac47ca8723184e08ac29c8d8c859b2bb459d8e5916250ae6137809b059a0a4204bc2dd00da013415c90cb04de025c0cd81a70146164c1fb81610ed5025e036804d012e0ae486583f71c320b94004876b105e164c0b0438f80fa048215cc2b9051e0e3a15cc38f033601b41198097009a0fdc15c8dcd105d0e3e0368233012e386404d8dcd105e0e060e2836d84c2081217dc19b075a20b484d42b9872a0b32108c3af038a36f204bc097009a01b42ea876a812f013403685cf0466025c15c819b051e17141fb826f04220b360668145004e044215cc2330b8a09bc70c809b05723e3c0e2821085731714126cdcd042216640068d5a84233734007825121f5025e2ea82cc809b04b416e806d057201340c78001059e0842026c2b9033601b40268167000209bc04b89e7119e0bec2d18de4812f01341d082b9034e066c0b3806d04de20b41c1824d069a385c70490fb02a2163404b424d849a201a19dc3a1105a003c2118dba857301b40b380010572279c46781628653) (ReplayFast.packedGroup 6 0x3c2c6e88bb68557001409a883a8517255c52e8a33132a09b42da848b1fc63c3a13fc15108ce1102130c54b04c241ca13ec091104d098665c8b53042d095640a8825103a0d843fa425184be419211ec5e70bd2219a119c8870a5a089e3988a3f14461f24519899514961c342cf864e842734bc31c4211836a38b2104c34d1d71080e45785330a4e3ba4571400d801a229429588dc807b094c01e415d892e0572100c8490f5907863d8864a835306840d883d8834f00140cdc09121c5058e00286a082bb32e481441579bae054c887414b88b20ab40a991ce82873bb438187a50d3225cc3be8afd160e35dc58140bf8b3e2dfc05f877c827b07ec7ff412d8b8a19ba037c7310dce01bc38141238a5a221a008c1230fb2005c00841238bd2265208cc7d9002e1b9c3468a331496393c511406f8d1a1a8c08c813d024601bc096413d8fc21f9c72787e8825b2cac7278b4882472bf45818db1160d04664e089c71c9e2742083c0ab0e2a0a4207dc09b014e080c22c81071bf2120c2648367229e37bc22040bb81120c4c05d87310dce1a345118ff9077902ee2cf8a8e8023295453380bb1abe394452e400581f600447228004821b167469440fb8cee001600289fe8183160406040f78b1e1634264914f20c23eca075c54b042503a61d0874881bb299c52a8a5d142228cc5258f69144503663b18251231d035e07c875e8193192c18086868183179c2f48583106226bc01d89b68097221c3e48957142228cc4ca8a3f0096298a05dca5509de297204cc5e90bca279203cc42b171e2e7a037c06314950036299852d15e50016171812d000a352c002884d001900565ca912d13ce166c2eb86ef0de21a2c35486e6801b0014037831b0352005470c803300f21fcc00682e50526173c0eb8119016601f403b8099098e18fc19e85d122da01545c7878902e20b3423b80c0813300140d480151c3200cc130812280f3001403c8d4a812f368c81d4079800a06a400a8e19001a01bc16e826f043601e404d831b006637e48b5800e80f306a470c803304de17143f982e50cf901be0028d4b000a06a400a8e1900de02ac019901080df00140d480151c320b947a380050352005470c8033014201b66fc84c6809b05cc6f240438efe40f2015c7091dc9007e6f48090802b0244006c0f7000b04b416e804300da001400a801f0056028405782e50b9609bc026800d012d01362e5826f001e071406e82a880571f5c03c401f809a01b40218005002a01bc172838d04de02ec0158099003e001c004822707b901be1728015000a010c036806f0f1200ae2e5826f0056386403c81a704aa1c246ba402b800e002406f8227071e40ec01580b28133172c137807904aa112203cce190b16426a037c015008601b47c781c50132386404d806e802b0134002806d002a01e41fb842f07ee09f40558670812f02bc0508328802b0134002806d0b9e01e41fb8f1d1c26432c0b7823300aa005203cc0430cce01b4021800102ce279c5ca8de4800b010c036826f0b9e2b94002816700f2172c1cf91f90192025c1fb83c907ee03ac6c480d8819f12246fd40c98b960fba04bc9e70002058a03cc09700da00141fb80c90086059c31e89e715ca000403c819b034e34bc0674079812e01b400283f70192010c0b3863d13ce2b9400080790b1e033e1e383130b3637ac0cb8ac680f301b4002809704de01e46de40c9846602ac1e483a30e79025e0b38b950086279c0368ae50002379203cc3f700da071413780eb1c31001603680790086059c4f38005031e2b9404c80010f0e025a04cc19b1c4a3e3c06a8027029a04342c5806e812f37942bd85a70f06293a03cc2e500da00140c7804315ca00047e283d500f221b421a407980023f141ea818f15ca37942bd85a90b4e1e0c598400582ce01b470c826f05ca010c00085cf000a172c2c58407038a01bc00384a7223201e41fb8b8f012e056c1f38e2280f32b944f3816280df172c13782331c4a03540ad80a31eda003c18583f4800b010c0b3806d05ca2b9400085cf172a01e403783fd000901e65ca89e715ca166c03c84350e4643247ca86fd0dd234d435e86b9019e0f4c2e98a6e80f32e5403c406f80da010c57282e51c3202240b389e7172a01bc0008099019210d43918f950b361bf43748d350d72033c88a844503d1033e53b91a51511032603681670086000403c409980da059c021800107ee01e64f38ae51bc901be00085cf1e3a00140ae404385ba026403781a7033601b403c82e5051e010c13780a308ca03241934079813201e403781a703360134036826f0b9e03a4697832701420f242148fff03f6035c06740e9847a2e5404c807900de01b414785cf009a00041fe8427085e175c37782e502e232243f28ba701d1033e7839171010d026616e806f0336069c07d806d00de026409e82dd019d04f60d3819b04de172c05182a90946036c84d40cf80de0a3c037819b034e052c04c807900da00042e790c104020ff42138c3717a2033c687409985ba01bc04c81a7033603ee1478807065636ec0a1409985ba01bc0fd806d034e066c026826f0132028c2c98573008640bc1c84099809a01bc0fd8079031e08f403680010b9e2e54172856d0a6a0ff4441800501f501e603781a7033608f4026806d000204f45ca809902ae0b74055835f1a5e)) (q (ReplayFast.packedGroup 6 0x33646048849044a1e6a05fcda11b7902ee0b3808b00de1a44213408b8116059a049ceed02e207642df87f518d631dc1118c78811f14bc506408b801a09bc2e28599000a395424d81cf00e301d4171800500de06c4038881304be05c402a81370f7101d62ea800c80e30014023406f9c320032031c2e305ba00342e2826f1a7636f2006c2dd0019012e46d88bf0dca22ca024c04314cd00f604d80a7001d0036172803d1c720124006804b23f2170c1718091144602ec443899512ae167c1368063041e149c8b087d080c714d47558602809700140cd8049807a00342e180ea807b00f44ff404384a6221a01ec03d001a0014048849d0a9e43142a781cd233500f6171803d0122299c01e809115de00144138a5d01ee221a01ec04314ce010c01e800d000a209c091804906b2477c5258731110e094c4ca8a5d12ae1f2451f826d09ee16d408d804b1446167c1cd80631ae61b9c2b38d3d0126022c346846f062e3ba2025c00d008600148fc90e28093010c002803d104e048c132899514ba292c4438957142217a427b81bb04a60e242b3859d170a030452a4043800a1bac0068463009200f4006817300de1404002804b00860adc288406f809214b483a404b8b361b9c35882b70f96216c7878950809300342318005007a1fd429686c70bd2166c37386f10092012c0cf85ab1bca205c202881c809720242ae8f60809300f400691f900ea010e24b80431ba900f601e8a67000a00340ab85c3068a074c1328827110e094c52e899512ae1f2451f81bb0236316201ec0050dd600140068049007a17a42cd85c308ba18143298535033e3a14241404983a6099429687f50e6e01245db403d901a0adc49b400d85c60032012cb0f0fda2cdc1528790801b003471c804b001a1704037808f007a299c577800504fa02641328025110e094c531807114aa125427281cd017d009613e82650a6a086c012888703ea02fe78e842115a226ac1078cc6804b2bbc13e8099110e094c2b180250dad023e0ea809080df0014132800d0b820754048821b00de190422c87050296473c0a991db22b211041b38369011e237c33a855f110d023e2c991bf099101be2e081d5043602441328345104e299c44382530f922654531806f147d01c624684fd00d706443c1404b807a01ac00685c1000a012c87180ab1c5a01c4734810701d101c624a877f09bd012e01e806b02ce00148718177009501be107811b18b501ae048803d83aa0036171800c805b0c542b0400d82ce0034144884a802f38ac016401181ea17a42f289eb137d00360388005002e023c0068011007a1f6452a8827132a288c2f480dc807b02440c582fd01ce00f43e582b70bfe06242f481c2807b039c40f8817103a143440a4011801a023c038803d01120014423801100d604642f48b83101e21bc0c889d880d700340478071007a0224002813b00d50036047801700e200f4044800d00de024404c8a4b12ae2974519899514460de4531406f83160982006c089000a02fc006806f15de09f452e888714ce03de53184f7029d01be24b806e801b001404480bf001a292c51989951446167c7478e4e818305ec0e840bf8122125c035806f869a43f46fe406b8d360aac17e819f1bca17a44f58984802f01ac00b807100de024405d88870a4e089a05dc09114c501be002825080d7005c01e8005015609440cd401780e200f40448005011e01ac42387d9017604ec00b806e81771f6440d80c100de0bf4362406b811e01c401e806b014e026c05d80bf0122115c11340bf912e09346a18e348177023c03880bb001a089a05dc03d00d6026c053808f0122125c126911d1c6901ae0478071007a02248ab84251dda01ac4438a670e6202fc296814280d7001401e808f00e23bb40448173033e1b1431d852d00d5023e047803c80e301c401e816301ee0a3c07d815d01760e346d18ecc81770574048803d02c603dc14780fb0156115c05d84ca81ef00f40b1809b0156029c0ae82ad01960a3c3bb80f70e89058e0d3815d807a0a3c6f4415182a2102c1ff872482a321142018726829f094c29b85630dae1b6436486b7239642144a0403d807a01c206ec28b110d00460c780dd002204ee00281951a4a05e206ec1c701b904560028210807b04ec1488163000a06840d8803d03c205742108f1d097e054410483ad087e04540a78200822b3c6c6e5811484133c742109127000a1eb40488a3f110e2654531811b1801078601e8291034200140b181771a1a07841a982ad074237dc13f814f0aa5078624b822a807b04ec148818f02c600140f0817705e2209c119820914ce221c52e8995007a298a119c23314cd0bc6048869b033e3ae410483431a4a1bac0b985d70d8a1bbc296869d201d0aae37582558a5a14ac43a41e183c204ec1488163000a09542109203097e054413f8ed31c6d09560f0813b052238c471684c30626168c12a83431d7220ca12ac3f7000a09544ff819f0bae1bbc33c82b70d8109560028827000a067c2eb86ef0cf209543cb41e1852200140d882ad240634340f0413b82ce0a440b1800503620aac09d838d0a0a0bc417d8459237e027c0a4843e85f705741ab42f1871a0c0438e8f1b1b960e1a09dc00505e20bec09d82ad8122012a09dc1a102750aae14882ad05550bee22c91bf01962faa156c00504ca) (ReplayFast.packedGroup 6 0x16c06cc00d1dfd01ee6f285d70bca1bbc47e868b0f8a1dec3c2405b80b637a407a85cf01b2037478e842105da01ec5c68de480f7003407a85d70dde1a2c265831300f5037647a801e81b3016c2ea801e80f722bc42a81dd1f161efa02dc0f5001a37a402d8af901b22d4c06f8b950bae1bbc03d9011099600a4103857701b9037e00f80d501b2132c06ec00d00a24044014915480b7132c0068051003e036406e8b5301ea016c8088029040e15dc1d4405b8626016a06ec08b098d01ee2e78fab1e963ddc03d85e32331036600f84c701a245b2060c0d5082a044202dd12d00b502fe7a583fb2205016e2e78f4b2206016c7bb40bb8a06230205ad021231d02ce1cf9099067a0c741e340b195760ffc55040af84ee47c203dc59b10aa0af403d409989923d8c2c9859501fe06fa04bce9722ce0e7c206873b024202c2049c28d098d022e06a8415016902162cd85a518a901f603e88570a66245a040c54b20e501f6295852d10a101ee03d87f90ff901ee2f591af09550186123806080eb0ae47d983ad05b1010e1a68a84808302544294017835e1a02006c2e305ca3b5c0064015839600460688fd6801b0b7402b8011099601d43c3801700ae37a4037800d0b4a01d42e7800701ea3af4377868b00820c6c1918015016601f409085d1085501062e7800713ce0c4c81b8041074e453a020cde5040622bc774889d0a4a231200bc0571bd201bc00685a50b9e001c4f380050ca201d407a842707fa01041918015016601dc044842f02e203e400b8728802b386402b400d8102015c00a84c90086126c24c800c808701d43c380f5002a13840214015802a37a418980570b9e01d407a808b00f6386404983f7012e026419f8f1d071a021204cc00501aa38940a68d9b0225025e07a805700ea0c4c6f48005011601ec70c809320c21e348964093811200142e78007043e166c75e86ef0d161a041df87fb0a4e210203dc0f500ea015c6f480150082010c1fb842f0ed5010e2e78007000a022c2d2821f00f63792020cf471c31005616e8075000a173c3ce8de90626015c00380f5043a010418d80431c321e340448014808701d404585cf098e164c02b80f500860fdc1fe812103fd010e00285cf000e087c2cd8ebd0dde010c340408b8b9e001c002883c808309947588040810b0fdc0428f1d01aa2fdc7124085881e0cda040c2c10eb61d6427c875c80eb01d47b180af01421dda03ac07500ae172424a87f304de1d1470c407580ae0c7403a85e30d561fcc2cd8de90ec6020416087530e9a1d6c2e987588103178c002859b03f901ee002804280eb015c355806f8b9e001c002806f105101c6192831d07c101be2e7800705821d8202bc2dd003e015a031c40111b1016e7a089288097210c0c888b480930124413400785ca001a021c7f50a4e208a019c5a91d5d005e2eb8de50dde149c3458784801b00f470c4007801a09bc096800680233864823809b00d900266fc83ae800f001c004800d0022059c2e2826f092a20dc03d87c103621322008c167001a0024003826f1caa1ebc0374009800a00446d08017002200140378009039d005e0028011000e00341378ec5030e073a008c011051e059c00b8011001a001c2e2826f0552036c05980330995005e00b81668083157c3fa4017801a0044003826f045e3b12008c07102cd001e16e8017051e001c00b8005002200240208e39039d01061718075002e00440048217084a005c002804104be024a012c817103e1c8440a84dd0f2d004600b800d04de004424f806303960e0a008c017001a17140028063039e06141e1876f02cd001e00b828f05c600342e2801700b60204042808b04de02ec0448007000a3bb421288cf04ca009446780f5002237942be85a923de2852012c8270132012c01288c30322010c64b400780b600341258017001a021413785c500b6020405d808b000e037c04b40bb800e127483c8f48810b0b8c042808100b6005c044800504ca461c69d9197114201d42128eed17da1fd402582c10e5102161718084811712543e084c8810b0034040801700b60024137800504ca085c2ea8425012607bc7eb4081802e016c004800501d1018e00685c5080d016e0b3800d0102005c050826f00c6016c24f8d43002e0284006826f0102018c02d8e55078631ea031d1810dfe0eca02dc017015e028400685c504de018c02d80d880c7005c050800d0b8a09bc03185990746350c00b800d04de1714031859906061322031c0630019020603a842880f300141c54063800a0d5200bc2dd05c6003400b806305ee365a031c00d0b8a09bc00280be802f059c045806f237e030403a80630116164c06e9195002e001403781b1008e2e3c0b880bb01ce021404080790e36015442440e780c6022c2c980dd0182465400b800d00de06c42e2826f076200ac3ba805506e60372060c07502e2001413280dd0176022c2c9806301ce3bb40608847171a322467285bf0fca03ac6fe91fb096601ba075ceed01da09cc02440c18116164c06e84c7036201d40738eed0176018c41f808501020154002800d04ca13140b88849000a194403c80c100021c7a074c00d0b8a09bc0e78dbc81cf037405d83cf063e059a06ec16701160374006806f0362164c2e2826f1bba131206ec08b07460e946a1806e817f02fc03740c199ca)))) (q (q (q (ReplayFast.packedGroup 6 0x1b6c0c984510cb501163dd8a0311de281438680950f6500963dd8a0311de281407a8a12803b00744f6401b80363af200ec02500ae00042e7807b003a001400386ab05c6011417e852f01ee3cd40259120808b1aac8238005001238940a6852f000200a402283f72291007600e80250a5e015c0008f35015e349a067c8f7056623ca057c52f00ae01ec0578e01088a1bcc17590e721d24264199859b0a5e178c34086bf09b502be01280570a5e000457c8f3480f70094297805700023bfc002826f00de178c79a852f0b361b9c35883f700021dac0578151058201ec3aa40af873e3b141e38489092501ee1598750804b009400ec009003a280201dc00500022004297859b01ee0fec47987bf007628b2016c6310e31009602b80010a5e01ec13780250bc6166c37386b1005a3cd41fb82dd001204aa016c2d1019e3b12012c05700f638642f1852f0b361b9c3588119004a411c04d901f0bc614bc2cd86e70d1a1ac40008e1901120b8c16e8005005a086c05782c30e1a046c08888772326287a08dc823234a205a012c00500ae000401282c10eb646943a7402580ae00040048823091a009208cc07b00ae0b8c16e8e1904de0464823809b023612741a38015001e0c3487d411b80ae01ec08c901f00020b8c002802d8bc614bc2cd86e70d6200b443b88171e1e287208cc52f0232015a088c315077901ee874852f0b36015c0008f3507ee01ec004811d1dfe04447dc813705d61bcc222857f13e23e044f94111800214bc2f1859b0dce1ac416f812080f743a402b811d05be09d4297805700023cd4088811b023e01ea08ec52f0b36015c0008f3507ee04740048eff025604de17f9098825703cc2f187b9130227c41ce89f2824327e4476897d10e50476874852f00ae000479a83f7023604746c8912c823b046c29780011e6a0fdc095811d0b2e0582016c5e30a5e166c373868d005a1a5208ec0d5212e384409081c5023a0e3c0a68113007e003a095c52f024744b479a412181aa38440a6810e80f7178c2cd807b10ee00b4440411f8392425c896407b8bc614bc2cd86e70cc6047c0c9807b20361e0a08fc8f1005a23ea03dc5e3012a01ec50e411b8a5e046600087871e6904462f1852f0b361b9c35880010f7a1ea43cd831518e1041e2e2854f039209c202bc10700ae3e8a083c00522f103fe38786d7163240aa07dc6b91e2903e60c991208077122c0168095007503de18a801680533cd40148017100103d604a913881d71bc48f640e988123cd201dc583007500a6254802881bf000c0bf40d98016188a036cd8700d902fe002878c816b001489540af894202ba059c4a3104102061d18a2680f713c43e9407980f219a2036d089057500a618a880080133b5c004401f84aa2212004c00905ce0364014800901ea361c05282ed003e138471683cf0c8a40fc804401f805200246c3801f005e349a02dc2e10c5a379200fc05b005200246c3801f01ea0b84017806d014a343419290f5025901b6176807a80b700a40048d8705da007c07a85cf005e01fc1708d2700da0202027c58d028a37e2014c4cb00120b9c0068de90c8a0c4c004801f01ea016c01482e115f218b46f285a7002e2872014c04f225a3bfc0b78028810318b4076404f85c218b43228313009e05bc1398029a0c2105406a9149021e00a41f58d1080b737a4004801f01ea173c03f82e100b623d457c862d0c8a09ca02dc009003e173c2ea807e809f013c02d801680db125c2e280810a9642d428b860105e610e45c94009801a002477f405b8b9e2b7c03e852b1ee1002602d801f01ea00240368de901d602d405982ed017e18b439c40bf8b8a09d41798f1317620a9a05ac0f501660bb4693809880f70c3c1768d270bae1bb469a80df140201ec4fe4097816a1454075859b0dd21b344fe89fb13da27e475a89f280db007c2ea80091bd2003400f805b012e03d405f80e90bc601b2074c0eb05da166c37486fd0d8634d450089f101ee27ea05fc009003e00346f480eb00b6025c17680f50133379479a806d8bca2992004c05b003e003407a80b305da01b469380091bd203a404c903f017e0234076c6451bc902fe2e7893122063eac07682b28133171405a80ff05d202fc04c40e99a4e279c07d4009801a016c00f80b300da349c07a8de9001240fc07d40098b9e007c02d80b300da38d4004406d803e016c059800d01ea106c0368de90a2a03fc2ea859b01f603a437486fd0d8634d407c40ff811a0ba207dc2ed1bca03a62e78645011a03a4498406d803e09d4096800d003e016c05984cb00da0b7c192831d1bd2191481f82ed01ea166c6f286e90dfa1b0c69a80f9200e0ce207cc2ed0b9e24c48818f7701ef0f4c4fc406d9bd201b2004c275001102fe0468325063a0f042e2858880130e847bf84df206a002424c832501cd01b619280bf00d903a629289ec81cf38fc7169083085102fe09583628167104405940979cc6025a03dc52b140e3f64505405b803e003407a8de901ce016c05f912d01d60bb42ea807a817f37a402d80eb01ce03d489680e880b7003407382ed1bd2016c07a85cf011a24c405f85e51bca03b62928f9e81d703ac4158a6081d714ac2908a0c81d33cd408f81ea802f166c00b86ef0bae15e482f40178d16005a073c30700b5037e518852b14090376304890280b7) (ReplayFast.packedGroup 6 0x43a46938069003217240e484850c8a009400e80a5039204e41038013079a008c6aa810322e2051a034d0e9003200040b980a505c201a403683131a4e12a440d80730af612e435c86f502ce4202039c019000205cc05282e100d201b425483131a4e206c31a406d80da034421b40699a4e12a440d82ed00cb175c37781111c5a0c4c31a40578b9e001c0cf401985c6006201bc0810b9200da00cc0191dfd00ee2e4841b010200de22790270396114a00cd0e9060e006401b825d000217240e48145090a08140c781a3085a00ec7ff80d1054605fc20d81328077349c84086ef0dda196469a8ed9145e291c532828500c900de00c85c90392051401b84e900d201ca01bc2e7006e00640e4803b0316065201dc113026e053a01bc2e7003217240e48145099a088400085cf0526349c01b84210076330c0eb8207195a00fc0ba80b9038230dc32386431b5500ee0c7912513f900de01b80190392046c05d4037800205ca00cc30721d20b9c00c803704ba3ffc000801d031e04cc00c803704ba3ffc00e81a3033215b4254841b01e605742ea8556806f0b9c874803b05da000401b912d0236420437786f50cb21b0c3098057031e27f450089f90a7609645d48f5a80af27f473089f8806f015c0d1803680af00642ea841b01020ce487a81c503320f8c1028207049e021c18989fd13f20f9402b87de810f0f1c07e83ce807700740cc81a3010e12a40b3803a810f00740c7861d0032000420d8d2f04260ce41e3809d06263ecc18284c10d72021c2ce84a901e604ac3744087803a17143a28275012e08d428e4019860e0062039d09702f6081a029c15b04c500960c79120803343a4173801905fa0bb400080250236420404c81890dde17ac29184b7095e23f40a58a1e804b014c12e801905fa00042e7859d0952419484086ef004a10845c68073069a0d243408087041632b401f84b7065a343a043c3490332037c034407380020bf484086ef0d161bb42358d1f05be0462012c13b0a5e0092029c01905da0bf400085cf0bae1bbc34581430b3a1a042108b8c80330b9c000859d1a4e047412e808f21021bbc32c801913f6148c76c8c27031e0c4c105805300c304ac34040198002055c00c83a11c2e0d3416f812717f10066000808f1a4e42043768d350dea1b0c3778157023a09740eb80e104420a4c2358087006e082c10281b9038a04fc69782a1053e11b4084810b079a00642b7853500c204ac176859d0d0212c426c8a5f148a16bc516406198da32646518cb1194e11cc030401988d6038c0398018810f023c0008d2721021bbc34e865902ae063c0cc81a3016634bc034908321ea033404383cd022e0c4c25e85850916297c16a84331471023e08e825d1a4e000483283410ae615b41c28535011e058406882f7025a25bc8b68f9904f2119c0b18037041643d43eb81c521ee11b20b1c18f00d20c6418883430662291c51d86e3145d023e00e818f05da023a08ecd2705da00042eb86ef0cb2055c08e8277038a06640c6820513f6309c189823f21d90476000811b02ae173c69382ed0bae1bb469a81a7006e058c1a480e7062640340bc8a4714ca2984307811d14b105e6021858d027d058e000811b02ae069c01b8d2705da175c3778659025605e42358d2f04420a4c09f858d02c6420c00783cd06fe0334189814903da08e400c86730fbe111a0d3c0010236055c2e78d2705da175c3778659031e1ad40d3834901ce0c4c26084bd0a521224245804316d5069e0008d270236055c11a812b02f2068c69780b300d2420c066837f02a645b40f64037807e00da0a8c1510582410c3aa419f8b4a3e9a0cdc4151b210656000912d21021bbc345859d01a20a8c78382cd0256050c340418b839205820c4c5d7201a1bbc517868b03ba287a0c3c2491f9d061629189fa82330bb42f984470916046438687e3177d053e000801d031e04ce896814e8227106c0408133029a0344089417f82b607a2089c1c91fae044c0bdc03f21e904ce0e48dbf0e2609dc09940bb8002349c16f80bb0c5a05e62ce90810c1e370205dcd270b920514000827102ee14d4095859d21021bbc34e86810a52223c69b80ba82ef0e841a49017210617c209bc0010c3a046c0b9841b003a068c0cc818f000212a469783c7062603cc09b4173803a063c30e8d272241014e71f81091c5900de02980a9064200da0b1c31906961be209fcd2f02c609e4066809d027e0dfa0b1cd2f001e2dbc18c834b06821aca059c0b306320d2c11b837282c30bdc122408f8d6a023c890415d883634bc11a8639078e02742a3909482af349c00e818f029f185c890414b8d16198432c859d097a3d7414183b50dc104767ec811c828714a447f804b8f8e28c436f8a208077001400e818f000212a402581430bc600ea0a1c61d00961e0c6b0848b062a287209dc01d031e0bf489041379ac204ae2f185e71481047e86b8be8823b3af437a86130d861bbc32c85a509163944275902b1ebe14ec26c84d7037a193419a411b8952059a035c53100d504665268a2501ba393c51a41118b3a1a0460b82d3032608f207bc34d0a09019e254806681eb36248a240af838a425a00ec009003a27da042c30705d101ee2a5865280af196436b8f5a80970bb47cf81d70b3623bc5028a131416283c2f185290a761b7404287071d06)) (q (ReplayFast.packedGroup 6 0xbb4026402b80a601b400f800900be023c00d802f225a0004015809705da016c0ce81ab075a125c08f8a85069e10ec70e90f520a100ae89690810dde166c030401f80be1754029809d003e00ac02182568057007c036805f011e014c00d802f225a000484086ef0d1627bc12b90bb014a0eda00fc06d00be023c029801b005e44b404e800105da007c0218098803f0004176812b1bc9006e029808f00da000402f801b003a06ac0ce886b00561714020804b0c8a041c176801f0a660112025d12d0002012c03e82f51bca16a4484407da17627cc2f38de50b8e3e0a025ca170bce1592020c0cb0c820eba015d12d21021bbc345802b00fa0954025402b8b363cd43408a2501ba27aa00dc053011e01b4000805f013a0bb4040912d00564204377868b13de006c44480410a5a012c499404181323794021812a803744b409189fd21021bbc34e852d04ae125c0218a8510f60d0c1cd801b086202c422680408103106c040409381aa024a058c7a10f3e11343d340ad8116036401f403382de4524019810e807f0d6c06a84150d2e030401f800f0cda2162050c02506b610540508fed229205bc34b40a1807e0dea044c8631bd205b409e818680571714174827505e60f2c04482a7092e03340158dd4811f39148294043892e010a02fc05f010f3914889405f93ea017c47a805f010e096c0368e3905da000417a8d2710e60eec4fd408780da021c02980a11c8a017c4fc85a713fa21cc296905305ea00046f28af908d23802043c05f0b8a01b4000859b00a6021c8c881c9092a041c316902704ae27f41bb89ed0712023a043c06d05da000417a89fd1a4e4164439405f80da014c02f8365010e0004722905310e627e417785a715f23f4c04c405f940201b402980ad0b4a178c2ac80010b36349c054887313e227e4840844b204a1bbc3568d6f0a8615148d7805e815b280405880530bc601b400080a113fa21cc4fc852d015902c603680010b360bd44fe8d2710e603ac84040ad8b3602b2057c5d70dea184c13340ad9e6a1a0407f40a19c8a028482940898b8a0222043d007092e021c8038de90c92446c0108dd48157207c15e88f88153172476f80a90b923b7c76b8655006a44fa054c1c90ca902961898dd481433b5c0e481ab0f69027624a83771f09025e2e48296811f462c818408985e60afa040c081076612b48c04053802627da005c52d1cfa41ba001c0030016036c1d580530fb9021e13a84c5098e00d4051407983be339a037c55100dd01ce14e915480df141c675406d9c8a27fa034c2f51cf500de2ce8529006d01965e189fe80c7178c8a1405d8732171c17387ee80770e647f48958806f178c29d83f0806704141c9848680273914009402d819a45c41bf4023883a353a009c01313fd00666ef8e1880270064000801300460014037803305821fd4298802d01d2205a016c023000a00cc160802d04de000401b85cb073e459c74b82d101420c4c5b78197104500de00c8023000a00cc16087f50a62004c03785a50bc6000440c84031bc900ce009874a805b004c011806f0bc6001400c8001005a00cc3778ebd006e1dac3948721073e14c40c887830912446201bc2c108162072019c59d01ca0b047fe87f4805b004c011806f0bc6001400c80010b3a054475e86ef0dee1abc019802d1ffa21e443e80630e5100ce17280239dfe004e009901f004500a620a842e80470064061801309520064011800115f2059c01b402584ee02ba011c0231cc60fa413b81cb212d008e1cf84111b0e03542e5801d1f6a01e2009c02500ae0b942e780070026006400084a9004600cc01485311fe60b3c43b887911121e6c07b82dd07320fec43d88650bae11343854029804a008c02b912d005100ce02b826f0b9e001c00c800105fa175c37786ed0d1634d434980290a6221dc43e88791112393c22583990066022435683db0522057c05e82ca8053000400c802910e6064489040298b9e001c0028de51e6a17a416e88108047009400286ab0156008c20d80d1097d008e01280ab00321aac0c780570b9e001c00080c3224202c42f18022804b0094254816700320004896908100521bba01bcf35140100ce00085f908960bac8508032804b43a401d8013004a106c21740258032030c01b82ed0002349c2eb86ef003200942ce80b70626017403085c51ea20ba202ecd27006e0bb400980190002173c2548e2d0152019402e818f036e1ad40be910713f501960e2834901cd017671f805d1c5900de01d8019002600042ce85c9039210b40a28485006e05dc1fb90810dde3fcc030403ba1d2006400980650836114c0e2803b06da063c2ea8a0113e227f436e89f880cb0004034801900c901a669380190026000425485c9039205140bb82cf00da03e40008069019d01b643c887d10f6179c1594069825646441694025a1d2004c017801900020094032c0c31a4e0bb42eb86ef0cb20482014c87305ea3dba012c0a50fae17240e481391f0a051425080ac8027004c00080190bfe12a4896802913d9004e00c84a90026106c01280050d5602ac0da83ce804b0064009802f05d2007420d84a901ea0f1c2c78f508027006400085cf0952004c00380570d560b74055818f022a273c2ff80239bca42746b040138002004c0ab800105da349c00c80a505c217fc03240138002) (ReplayFast.packedGroup 6 0xbe03d8ea500fe0214016c2dd1bd206b488d849720ee01ec17c80108057005c48040278002250a012c00123ba204c002812e804700ac829402183a62eda00fd14d236d007607786771fb9006e0028019800204d2005c00113fa002c476801712860ac43a5801913ee39d44f88529002e00044a182b10e96394c4fa8677140216c42d082f50896006c4f783f907321c1c30880630b8e14f429f81648037394c4fa86771402008c01b89f8803323b400b800112860ac43a58e5313ea0abc4098677140216c42d08e7513e2112c00c89f90a761c1c2968521026100664768d81002f00042ef400b8002250c4fe84550002001409a89ff1026477400c841d082e27bc4f8859f0b6e002c6c089f8801700144098001026a27fc27b80171402002c29a8d708017001440982f50015005e002881309ee17bc29d801680330004002813513fe204c6a88a010b62353c4fc853b09ee005e50080051026000400b86d51a6a23242fb40178a5a41ba00ac1e703f22ee2009c27b05b5004600885730ad63b5426284c70a8e00d400a845b0025005621d8f36802708ec21f825f033a0eb2008c0111f7e125c6ea8de90026151c180839123660e8477c81490252005414c8481002e1064649800e802f402c07840158b3206040418020802737542a3845b072100467df86071baa119c2a3400f80021732006c001012100261708cb88007438c00290028003000c0008009188a014a001c00107a2002400282810526014c171800f0006038417280bf016a3e3c06a8183001a39d4443825f1b4608a4063862f0cd60b12001c0090002014c001800f000a00c4008400380120004029800f0b96132c00181ff00e24392008c1a1002641da007c26f000a0a440d081b10026028a000c0010012003c008826f0029004600480010b92014c008800f04de00f4384828f09950046007800904de0004008800f00021724029800904de0a4424a81a1004e01cc00b8032801f00042e485db005d001e33b800680030024172800100120a3c000800900a6003c72280050032006c053901080371dcc7a384c8803300143558028801f002402980011c8a003c04d883e801f1fcc00682e3000a1dcc26486510646109c00f801900ee10bc0b880d68003002402982e304de0a44722801d0076003c00d81a1036221ac4ff8001225a27b417a88730a66009200dc26f0522001425f80cd107d003e029800904de0a440d081b1003a00ec43582e305ba3914003800507ee003c00d802d0002015c90189e701d900b643586331446073c70f9203009e2bc471b84c50626453c7fb401b84de0a440d881a105c600140e7803f003620fc2c7802c807f015438e400f803a00ec1fb8053001209bc14881a1036221ac17182dd1c8a001c002800f2406279c450804100020092007c053001209bc01d8005052206840d88377107e003c2c7803e8083099402490db00dd00fe6d0802c80773914017c00900570014014401f87fa099402490db19c90076015800900a6391400f801d04de0a440d882dd000a12fc0668df91a8613140038f1d03620b8c341831b1d7200bc00089fe80670b1c262402f9402191479a89fe805700240298e45003e0074210402580ae379200ec26f052206c40d080051a5e34341e4801d019a350a00fc00900a6391400f8eed084a09bc14881a105c6001402381cf004a097c0f94029859227fa012c1710b7e209c0008c88803f09bc0d48290803b00742a940098012021a00ec1010c15006e18d8323001d004e2c984990025003e00781cf0289004e2e590f50c56003a004c013060e004c004808d00a5002600e808f0026014c0d2801f00120a548968c9505da000400d8a2f005228c200dc01300a6069464a808f0036007c0048295003a009489682ed13fa06940048295000232542ea85d70dde1a2c5128a5f03ba0c4c0578a64804b44b417680010bde00945178a310a420262012c9fd00023af4377868b0bc600242cd8025143a077460f83990626132424486e1050623ea012c0011d7a1bd430986ef0d1627bc0ee831304ce27ea00fc01b00ca023a00dc01f14620094000801f1c8a006c78e801300a6325438b8a2f05da00a62f2880a804b007c7228a32803f27f4722801b1e3a007c00980530e2e00042d482f5101627ea00fce4500363c740098053192a069438b801f16da2c5449785e50a42017200fcf1d0b66007c26484891e760bd44888a8f15a2148401d401f9e3a0c4c5478ad107321484034401d80261c5c029401b9c8a004c029808f034a0a5400489fe802f195c2cc40138026017c036808f002e105400d80ab22763b5c049401b811e005c02f841500da173c009819b0036175406c801d00fe27da00ec02501aa1054014801d003e1a2200dc05f002e023c06a8415003600cc00d805f011e005c06a841500da00740128689033602b200fc08b007d006e02f8017011e066c20a80d900a6022c050401780da43a402f801b011e01b400085cf00a61754054807f200e0bb40448009031e06ac435912d002e19142eb8497224637543778e370a2e0c4c6b6868b0a6a01d40628a251a6e22ac2268a14802f44b417680011e6a289400b80a50131006e00f801b04aa11fa00dc01f00be023c00d816f005600bc1c9809e805f00ac2e28053052e01b402f808f003600bc896800105c2))) (q (q (ReplayFast.packedGroup 5 0x460018011000a00aa009c007000a004c4764009802e2382003c8130007002c01382b713fe00240038003004e0ad46c080150eae1d843ac859d05c61ca429880fb1e1d005600481d70bb616442f080150212374414840159b02002400381d70002074c00e82dd04d6005200ec00700b1002601488ec800700a44768003004e0adc4ff4003800e000c0048e75003a280489b89f48007009c15b81d70002000c33d8d810bb60b8c2c684c50ca2097c010401d83ae00046c085db0bc2074c012858f0b1a007407784c5172e007a014c2af004d009601481e703b600946584029998a07c40fc81f519222ef46a68cb6804b1d1c6628d4d00f1008e00080668033122c279806a800700040014015802a2f2c0f28cbc802f27dc009c013002e002c0128009000225842ed85e10cee40cc73a858d07ee25ac4ad89f11f8e135426240138016002400980170bb6178433b858d0b7a0fdc26289f1062607743458a011f8e27d2009c0170562003e3a5800da06627ba004c02500120034007841f13fd003e00780190901003e2308029001e178403f400f801e00a400990070012008c0468219000a00640aa815b02b20ba416d8595005a1312009c00f200e00240468219000a45cc0b4815502b6004c174402d80a2043c0124029805211ec00e4029801e11ec0048461200e15cc12e8219000a01fc80e815502b63b5c76f81fb07be0ba478482da801f00b40078028805b11840048d810aae00b42b64029805200bc6a7825f08f615ca017c029001219dc2734029803200a412f857302b211ec2ad402d8ad611ec2ec823b04bd008e00c838d129600647e7838d003a01fc011838d00123b5c80e402380320e340048039024a3b3200cc16d004900260048fff00120e3424b80190ae2008a00cc0190012125c1c6825f000a13140a0856b02d60c6c23882e9029a05240174019892e00241c68fcf003200b4002825d098a05042b5831b06fa03bc0ad807f02aa11c4174802f8a26004a016c01900120e344a5825f00470a6c00440199ffe002686380088023006441d400f85c6444a004c009092e37a474c80230022147475c8f65046a0b7416b81b3005a16640078e451a5a078c2f0400fa0ca003a016cd2f1c3d00260048011892e37a4262801123663b9c064815302b63be2004cde9092e1474118825f092e37a428e8231000a125c2628de9006a00240c78f65041a0bd4000802510d6394c79d8017183a1eac116884e80473a94016802f1c1615a40fb8022805f00c4017402d805e00b4018cf670252443a016ce99000200bc0168497042a0a646f484c51c3e188401a83f308be189431f80d31a91) (ReplayFast.packedGroup 3 0x240078017188e14d473382df04d5002600b8a00800b005c500800b000e003c00c818f05be00240078e45128600144768c470a6a005c4c0826b1cce1c3c33082e705622f743dc874b012a003200cc009002627dc2ce85ad001e005c26680031026311c72282df003627b429a826b0031006e0048e4504ba090c7cb823906d2376428e40198a5e43fa007c00905ea21cc00989f70b3a122c298801911da17b437e81930cca0434722894304d21e641588287076a003a00cc01313ee21cc17a80050032204a00bc677001100466c08009801227dc01180108013000400880170952090400440178036004200ac005000d)) (q (ReplayFast.packedGroup 1 0x1674000800505ea1a04291801511f9000600282f50b4200043408013030a27da000c0031026000400480170e1e00344fe8f3904d60b7c007400d8002) (ReplayFast.packedGroup 0 0x1113f2002c000870f001a001a000c01313ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25775 : (runProg 6 (evenMask 217) (s25775,get4 s25775 0) p25775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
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
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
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
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h64 h79 h94 h96 h100 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u3 := (R (R (R (R Z4421 u32 32) u36 36) u96 96) u100 100)
  have u5 := (R (R (R (R Z4423 u32 32) u36 36) u96 96) u100 100)
  have good : Claims4 f s25775 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5088,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1008,(R (R (R (R Z5597 u32 32) u36 36) u96 96) u100 100),Z1008,Z1008⟩,⟨Z2249,Z7005,Z2249,Z2249⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u65 Z428 65),(R (R Z5242 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,(R (R Z5663 u36 36) u100 100),Z1288,Z1288⟩,⟨(R (R Z2503 u110 110) u128 128),Z7458,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3672⟩,⟨⟨Z579,(R (R Z5350 u32 32) u96 96),Z579,Z579⟩,⟨(R u65 Z1692 65),Z5761,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2684,(R Z7794 u116 116),Z2684,Z2684⟩,Z3875⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z5509 u32 32) u36 36) u96 96) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1996 7),Z6313,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2942 57),Z4869⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5122 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R (R Z5614 u32 32) u96 96),Z1076,Z1076⟩,⟨(R Z2289 u100 100),Z7103,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3384⟩,⟨⟨Z476,Z5264,Z476,Z476⟩,⟨Z1387,(R (R Z5679 u36 36) u100 100),Z1387,Z1387⟩,⟨(R u121 Z2548 121),Z7535,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3738⟩,⟨⟨(R u79 Z629 79),Z5390,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1756,Z5787,Z1756,Z1756⟩,⟨(R u62 Z2774 62),Z7850,(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R (R Z4755 u32 32) u96 96)⟩,⟨⟨Z899,(R (R Z5525 u36 36) u100 100),Z899,Z899⟩,⟨(R u121 Z2115 121),(R Z6746 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 (R u57 Z2972 57) 62),Z4929⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z5153,(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨(R u94 Z1119 94),(R (R Z5631 u32 32) u96 96),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7198,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3472⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z5284,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R u28 Z1414 28),(R (R Z5695 u36 36) u100 100),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2586,Z7627,Z2586,Z2586⟩,Z3787⟩,⟨⟨(R u94 Z684 94),Z5429,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z5811,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,Z2836,(R (R Z4801 u36 36) u100 100)⟩,⟨⟨(R Z941 u3 3),Z5549,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z2164,Z6835,Z2164,Z2164⟩,(R u121 Z3055 121),(R (R Z4985 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5212,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R Z5647 u32 32) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R u79 Z2437 79),Z7367,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3564⟩,⟨⟨Z546,(R (R Z5315 u36 36) u100 100),Z546,Z546⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5717,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2659,Z7726,Z2659,Z2659⟩,Z3835⟩,⟨⟨Z769,(R (R Z5447 u36 36) u100 100),Z769,Z769⟩,⟨(R Z1948 u46 46),Z5856,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R Z2899 u64 64),(R (R Z4837 u32 32) u96 96)⟩,⟨⟨Z976,Z5579,Z976,Z976⟩,⟨Z2221,Z6928,Z2221,Z2221⟩,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z5019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5097,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R Z5602 u32 32) u96 96),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2258,(R Z7032 u116 116),Z2258,Z2258⟩,(R Z3263 u125 125)⟩,⟨⟨Z440,(R (R Z5246 u32 32) u96 96),Z440,Z440⟩,⟨(R u94 Z1319 94),(R (R Z5667 u36 36) u100 100),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2507,(R Z7484 u116 116),Z2507,Z2507⟩,Z3707⟩,⟨⟨Z587,(R (R Z5354 u36 36) u100 100),Z587,Z587⟩,⟨(R u65 Z1700 65),Z5773,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2740,(R Z7810 u116 116),Z2740,Z2740⟩,Z3879⟩,⟨⟨(R u65 Z854 65),(R (R Z5513 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2044,Z6585,Z2044,Z2044⟩,(R u57 Z2947 57),Z4881⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5126 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,(R (R Z5618 u32 32) u96 96),Z1088,Z1088⟩,⟨(R Z2293 u100 100),Z7137,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3424⟩,⟨⟨Z481,Z5268,Z481,Z481⟩,⟨(R Z1391 u92 92),(R (R Z5683 u36 36) u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2560,Z7560,Z2560,Z2560⟩,Z3757⟩,⟨⟨(R u79 Z641 79),Z5406,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1760 u100 100),Z5793,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u62 Z2783 62),(R (R Z4771 u32 32) u96 96)⟩,⟨⟨Z905,(R (R Z5529 u36 36) u100 100),Z905,Z905⟩,⟨(R u121 Z2123 121),Z6780,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3021 57),(R (R Z4939 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u100 100),Z5180,(R (R (R Z192 u67 67) u72 72) u100 100),(R (R (R Z192 u67 67) u72 72) u100 100)⟩,⟨(R u7 Z1141 7),(R (R Z5635 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2404,Z7261,Z2404,Z2404⟩,Z3501⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z5290,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1461,(R (R Z5699 u36 36) u100 100),Z1461,Z1461⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7641 u116 116),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3803⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5434 u32 32) u96 96),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1902,Z5821,Z1902,Z1902⟩,Z2852,Z4824⟩,⟨⟨Z952,Z5560,Z952,Z952⟩,⟨(R (R Z2185 u110 110) u122 122),Z6853,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u121 Z3059 121),(R (R Z4989 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5229,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),(R (R Z5651 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u79 Z2446 79),Z7402,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3585⟩,⟨⟨(R u28 Z552 28),Z5332,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5742,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R Z2663 u116 116),Z7731,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3841⟩,⟨⟨(R u79 Z785 79),(R (R Z5452 u36 36) u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1954,Z5861,Z1954,Z1954⟩,Z2914,(R (R Z4841 u36 36) u100 100)⟩,⟨⟨Z980,Z5585,Z980,Z980⟩,⟨Z2230,Z6945,Z2230,Z2230⟩,(R u62 (R u57 Z3131 57) 62),Z5040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5114,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1046 u5 5),(R (R Z5606 u32 32) u96 96),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z2272,Z7038,Z2272,Z2272⟩,Z3326⟩,⟨⟨Z456,(R (R Z5252 u36 36) u100 100),Z456,Z456⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z5671 u36 36) u100 100),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u57 Z2521 57),Z7498,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3715⟩,⟨⟨(R Z596 u92 92),(R (R Z5361 u36 36) u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1706,Z5779,Z1706,Z1706⟩,⟨Z2758,Z7814,Z2758,Z2758⟩,Z3883⟩,⟨⟨Z877,(R (R Z5517 u32 32) u96 96),Z877,Z877⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6720,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,(R u121 Z2957 121),Z4892⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5130 u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,(R (R Z5622 u32 32) u96 96),Z1103,Z1103⟩,⟨(R Z2316 u46 46),Z7144,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3430⟩,⟨⟨Z487,Z5274,Z487,Z487⟩,⟨(R u28 Z1397 28),(R (R Z5687 u36 36) u100 100),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2567,(R Z7564 u116 116),Z2567,Z2567⟩,Z3763⟩,⟨⟨Z653,Z5412,Z653,Z653⟩,⟨(R Z1764 u100 100),Z5802,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u62 Z2790 62),Z4778⟩,⟨⟨Z910,Z5538,Z910,Z910⟩,⟨Z2131,(R Z6791 u116 116),Z2131,Z2131⟩,(R u57 Z3031 57),(R (R Z4954 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5197,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1194,(R (R Z5639 u32 32) u96 96),Z1194,Z1194⟩,⟨Z2418,Z7289,Z2418,Z2418⟩,Z3519⟩,⟨⟨(R u79 Z525 79),Z5300,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R Z1471 u30 30),(R (R Z5703 u36 36) u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2619,(R Z7658 u116 116),Z2619,Z2619⟩,Z3824⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5438 u32 32) u96 96),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5832,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R Z2872 u103 103),(R (R Z4829 u32 32) u96 96)⟩,⟨⟨(R Z967 u67 67),Z5570,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z2189,(R Z6879 u116 116),Z2189,Z2189⟩,Z3079,(R (R Z4993 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5234,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R (R Z5655 u36 36) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2461,Z7412,Z2461,Z2461⟩,Z3594⟩,⟨⟨(R u28 Z558 28),(R (R Z5342 u32 32) u96 96),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u79 Z1591 79),Z5748,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2668,(R Z7774 u116 116),Z2668,Z2668⟩,Z3860⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5468,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5868,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R Z2928 u118 118) u128 128),(R (R Z4845 u36 36) u100 100)⟩,⟨⟨(R u28 Z985 28),(R (R (R (R Z5589 u32 32) u36 36) u96 96) u100 100),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2239,Z6960,Z2239,Z2239⟩,Z3228,Z5050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5118 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R Z5610 u32 32) u96 96),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2280,Z7064,Z2280,Z2280⟩,Z3352⟩,⟨⟨Z467,(R (R Z5256 u36 36) u100 100),Z467,Z467⟩,⟨Z1367,(R (R Z5675 u36 36) u100 100),Z1367,Z1367⟩,⟨(R u121 Z2541 121),(R Z7520 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3722⟩,⟨⟨Z605,Z5380,Z605,Z605⟩,⟨Z1743,Z5783,Z1743,Z1743⟩,⟨(R (R Z2767 u118 118) u125 125),Z7827,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R (R Z4738 u32 32) u96 96)⟩,⟨⟨Z891,(R (R Z5521 u36 36) u100 100),Z891,Z891⟩,⟨(R u57 Z2086 57),Z6735,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4909 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R Z5135 u36 36) u100 100),(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u94 Z1110 94),(R (R Z5627 u32 32) u96 96),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2332,Z7169,Z2332,Z2332⟩,Z3454⟩,⟨⟨Z491,Z5279,Z491,Z491⟩,⟨(R u28 Z1404 28),(R (R Z5691 u36 36) u100 100),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2581,(R Z7586 u116 116),Z2581,Z2581⟩,Z3780⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5420,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1805,Z5806,Z1805,Z1805⟩,Z2827,(R (R Z4787 u36 36) u100 100)⟩,⟨⟨Z917,Z5544,Z917,Z917⟩,⟨(R Z2159 u46 46),Z6809,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z3045 121),(R (R (R (R Z4979 u32 32) u36 36) u96 96) u100 100)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5206,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1203 u32 32),(R (R Z5643 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2430,Z7321,Z2430,Z2430⟩,Z3531⟩,⟨⟨(R u79 Z532 79),Z5307,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u94 Z1481 94),(R (R Z5707 u36 36) u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2635,(R Z7683 u116 116),Z2635,Z2635⟩,Z3828⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5442 u32 32) u96 96),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1924,Z5840,Z1924,Z1924⟩,Z2878,(R (R Z4833 u32 32) u96 96)⟩,⟨⟨Z971,Z5575,Z971,Z971⟩,⟨Z2210,Z6903,Z2210,Z2210⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z4999 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R (R Z5238 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R (R Z5659 u36 36) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7440,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3620⟩,⟨⟨(R u28 Z565 28),(R (R Z5346 u32 32) u96 96),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5754,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2675,Z7783,Z2675,Z2675⟩,Z3866⟩,⟨⟨(R u1 Z823 1),Z5496,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1986 7),Z5872,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2938 57),Z4857⟩,⟨⟨(R u28 Z990 28),(R (R (R (R Z5593 u32 32) u36 36) u96 96) u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2243,Z6983,Z2243,Z2243⟩,(R Z3234 u64 64),Z5062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5089 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1017 u92 92),(R (R Z5598 u32 32) u96 96),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2252,(R Z7007 u116 116),Z2252,Z2252⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u65 Z430 65),(R (R Z5243 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1291 28),(R (R Z5664 u36 36) u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7459 u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3675⟩,⟨⟨Z581,(R (R Z5351 u32 32) u96 96),Z581,Z581⟩,⟨(R u65 Z1694 65),Z5766,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2692 u36 36),(R Z7796 u116 116),(R Z2692 u36 36),(R Z2692 u36 36)⟩,Z3876⟩,⟨⟨(R u65 Z849 65),(R (R Z5510 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1997 7),(R Z6395 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2943 57),Z4874⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5123 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,(R (R Z5615 u32 32) u96 96),Z1077,Z1077⟩,⟨(R Z2290 u100 100),(R Z7105 u116 116),(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3388⟩,⟨⟨Z478,Z5265,Z478,Z478⟩,⟨(R Z1388 u92 92),(R (R Z5680 u36 36) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u121 Z2550 121),(R Z7537 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3739⟩,⟨⟨Z632,Z5395,Z632,Z632⟩,⟨Z1757,Z5788,Z1757,Z1757⟩,⟨(R u62 Z2777 62),(R Z7852 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R Z4756 u36 36) u100 100)⟩,⟨⟨Z902,(R (R Z5526 u36 36) u100 100),Z902,Z902⟩,⟨(R u121 Z2117 121),Z6749,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3018,Z4931⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z5156,(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R Z1125 u118 118),(R (R Z5632 u32 32) u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7203,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3489⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z5286,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5696 u36 36) u100 100),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2596,(R Z7628 u116 116),Z2596,Z2596⟩,Z3789⟩,⟨⟨Z689,(R (R (R (R Z5431 u32 32) u36 36) u96 96) u100 100),Z689,Z689⟩,⟨Z1871,Z5814,Z1871,Z1871⟩,Z2842,Z4811⟩,⟨⟨(R Z943 u3 3),Z5550,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z2171,(R Z6837 u116 116),Z2171,Z2171⟩,(R u121 Z3056 121),(R (R Z4986 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5218,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R Z5648 u32 32) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,⟨Z2439,(R Z7375 u116 116),Z2439,Z2439⟩,Z3566⟩,⟨⟨Z547,Z5325,Z547,Z547⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5728,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R Z2660 u116 116),Z7727,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3837⟩,⟨⟨Z771,(R (R Z5448 u36 36) u100 100),Z771,Z771⟩,⟨(R Z1949 u46 46),Z5857,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R Z2900 u64 64),(R (R Z4838 u36 36) u100 100)⟩,⟨⟨Z977,Z5581,Z977,Z977⟩,⟨Z2222,(R Z6930 u116 116),Z2222,Z2222⟩,(R u62 (R u57 Z3125 57) 62),Z5021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5100,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R Z5603 u32 32) u96 96),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2261,Z7033,Z2261,Z2261⟩,Z3317⟩,⟨⟨Z447,(R (R Z5247 u36 36) u100 100),Z447,Z447⟩,⟨(R u94 Z1320 94),(R (R Z5668 u36 36) u100 100),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u57 Z2509 57),(R Z7486 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩,⟨⟨Z590,(R (R Z5357 u36 36) u100 100),Z590,Z590⟩,⟨(R u65 Z1701 65),Z5775,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2741,Z7811,Z2741,Z2741⟩,Z3880⟩,⟨⟨(R u65 Z856 65),(R (R Z5514 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2053 u36 36),Z6597,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z2948 57),Z4882⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5127 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1098 u30 30),(R (R Z5619 u32 32) u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2294 u100 100),Z7141,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3425⟩,⟨⟨Z482,Z5269,Z482,Z482⟩,⟨(R Z1392 u92 92),(R (R Z5684 u36 36) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2561,Z7561,Z2561,Z2561⟩,Z3759⟩,⟨⟨Z644,Z5408,Z644,Z644⟩,⟨(R Z1761 u100 100),Z5794,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u62 Z2786 62),(R (R Z4772 u36 36) u100 100)⟩,⟨⟨Z906,(R (R Z5530 u36 36) u100 100),Z906,Z906⟩,⟨(R u121 Z2125 121),Z6782,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3022 57),(R (R Z4940 u36 36) u100 100)⟩⟩,⟨⟨⟨Z247,Z5184,Z247,Z247⟩,⟨(R u7 Z1143 7),(R (R Z5636 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2407,Z7264,Z2407,Z2407⟩,Z3503⟩,⟨⟨(R u79 Z520 79),Z5292,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1464,(R (R Z5700 u36 36) u100 100),Z1464,Z1464⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7652,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3805⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5435 u32 32) u96 96),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1903,Z5825,Z1903,Z1903⟩,Z2853,(R (R (R (R Z4826 u32 32) u36 36) u96 96) u100 100)⟩,⟨⟨Z958,Z5562,Z958,Z958⟩,⟨(R Z2186 u122 122),(R Z6854 u116 116),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 Z3060 121),(R (R Z4990 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5231,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1242 57),(R (R Z5652 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2448 u103 103),Z7407,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3586⟩,⟨⟨(R u28 Z554 28),Z5338,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1553,Z5743,Z1553,Z1553⟩,⟨(R Z2664 u116 116),(R Z7732 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3854⟩,⟨⟨(R u79 Z788 79),(R (R Z5453 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1957,Z5863,Z1957,Z1957⟩,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R Z4842 u36 36) u100 100)⟩,⟨⟨(R u28 Z981 28),Z5586,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2232,Z6950,Z2232,Z2232⟩,(R u62 Z3181 62),Z5044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5115 u32 32) u36 36) u96 96) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1056,(R (R Z5607 u32 32) u96 96),Z1056,Z1056⟩,⟨Z2274,Z7044,Z2274,Z2274⟩,Z3335⟩,⟨⟨Z458,(R (R Z5253 u36 36) u100 100),Z458,Z458⟩,⟨Z1341,(R (R Z5672 u36 36) u100 100),Z1341,Z1341⟩,⟨(R u57 Z2522 57),Z7508,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3716⟩,⟨⟨(R Z597 u92 92),(R (R Z5362 u36 36) u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1712,Z5780,Z1712,Z1712⟩,⟨Z2761,(R Z7815 u116 116),Z2761,Z2761⟩,Z3884⟩,⟨⟨Z882,(R (R Z5518 u32 32) u96 96),Z882,Z882⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z6729 u116 116),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,(R u121 Z2961 121),Z4897⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5132 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 Z1104 94),(R (R Z5623 u32 32) u96 96),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R Z2318 u46 46),Z7159,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3443⟩,⟨⟨Z488,Z5275,Z488,Z488⟩,⟨(R u28 Z1398 28),(R (R Z5688 u36 36) u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2572,(R Z7566 u116 116),Z2572,Z2572⟩,Z3775⟩,⟨⟨Z654,Z5416,Z654,Z654⟩,⟨Z1765,Z5803,Z1765,Z1765⟩,(R u62 Z2792 62),Z4781⟩,⟨⟨Z911,Z5541,Z911,Z911⟩,⟨Z2136,Z6797,Z2136,Z2136⟩,(R u57 Z3032 57),(R (R Z4967 u36 36) u100 100)⟩⟩,⟨⟨⟨Z292,Z5199,Z292,Z292⟩,⟨Z1195,(R (R Z5640 u32 32) u96 96),Z1195,Z1195⟩,⟨(R Z2423 u15 15),(R Z7290 u116 116),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3521⟩,⟨⟨(R u79 Z526 79),Z5301,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1472 u30 30),(R (R Z5704 u36 36) u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2623,Z7659,Z2623,Z2623⟩,Z3825⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5439 u32 32) u96 96),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R (R Z1920 u69 69) u103 103),Z5833,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R (R Z2874 u87 87) u103 103),(R (R Z4830 u32 32) u96 96)⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z5572,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨Z2194,(R Z6881 u116 116),Z2194,Z2194⟩,(R u28 Z3080 28),(R (R Z4995 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R (R (R Z5235 u32 32) u36 36) u96 96) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R (R Z5656 u36 36) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2463,(R Z7421 u116 116),Z2463,Z2463⟩,Z3595⟩,⟨⟨(R u28 Z560 28),(R (R Z5343 u32 32) u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1592,Z5750,Z1592,Z1592⟩,⟨Z2670,Z7775,Z2670,Z2670⟩,Z3861⟩,⟨⟨Z811,Z5471,Z811,Z811⟩,⟨(R (R Z1975 u110 110) u118 118),Z5869,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R Z4846 u36 36) u100 100)⟩,⟨⟨(R u28 Z987 28),(R (R (R (R Z5590 u32 32) u36 36) u96 96) u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2240,(R Z6969 u116 116),Z2240,Z2240⟩,Z3231,Z5055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5119 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1073 u69 69) u87 87),(R (R Z5611 u32 32) u96 96),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2281,Z7073,Z2281,Z2281⟩,Z3359⟩,⟨⟨Z469,Z5258,Z469,Z469⟩,⟨Z1381,(R (R Z5676 u36 36) u100 100),Z1381,Z1381⟩,⟨(R u121 Z2542 121),Z7531,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3733⟩,⟨⟨Z609,Z5382,Z609,Z609⟩,⟨Z1744,Z5784,Z1744,Z1744⟩,⟨(R (R Z2769 u118 118) u125 125),Z7837,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R Z4739 u36 36) u100 100)⟩,⟨⟨Z892,(R (R Z5522 u36 36) u100 100),Z892,Z892⟩,⟨(R u57 Z2089 57),Z6737,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4924 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R (R Z5136 u36 36) u100 100),(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨(R u94 Z1113 94),(R (R Z5628 u32 32) u96 96),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2336,(R Z7170 u116 116),Z2336,Z2336⟩,Z3456⟩,⟨⟨Z492,Z5280,Z492,Z492⟩,⟨(R u28 Z1408 28),(R (R Z5692 u36 36) u100 100),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2582,Z7602,Z2582,Z2582⟩,Z3782⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5421,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5808,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,Z2830,Z4795⟩,⟨⟨Z926,Z5545,Z926,Z926⟩,⟨Z2160,Z6814,Z2160,Z2160⟩,(R u121 Z3046 121),(R (R Z4980 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5209 u32 32) u96 96),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1207 u32 32),(R (R Z5644 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u79 Z2431 79),Z7332,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3545⟩,⟨⟨Z535,Z5308,Z535,Z535⟩,⟨(R Z1499 u125 125),Z5709,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2637,Z7684,Z2637,Z2637⟩,Z3829⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5444 u36 36) u100 100),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1934,Z5846,Z1934,Z1934⟩,Z2879,(R (R Z4834 u32 32) u96 96)⟩,⟨⟨(R u28 Z972 28),Z5576,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2212,Z6905,Z2212,Z2212⟩,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R Z5000 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R (R Z5239 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R Z5660 u36 36) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2485,(R Z7442 u116 116),Z2485,Z2485⟩,Z3632⟩,⟨⟨(R u28 Z566 28),(R (R Z5347 u32 32) u96 96),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u1 Z1663 1),Z5756,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2677,Z7790,Z2677,Z2677⟩,Z3868⟩,⟨⟨(R u65 Z840 65),Z5497,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1990 7),Z6067,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2939 57),Z4864⟩,⟨⟨Z997,(R (R (R (R Z5594 u32 32) u36 36) u96 96) u100 100),Z997,Z997⟩,⟨Z2245,Z6988,Z2245,Z2245⟩,(R Z3235 u64 64),Z5063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5092,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R Z5599 u32 32) u96 96),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2254,Z7008,Z2254,Z2254⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u65 Z431 65),(R (R Z5244 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1302 28),(R (R Z5665 u36 36) u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2505 u128 128),Z7467,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3677⟩,⟨⟨Z583,(R (R Z5352 u36 36) u100 100),Z583,Z583⟩,⟨(R u65 Z1695 65),Z5767,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2735,(R Z7801 u116 116),Z2735,Z2735⟩,Z3877⟩,⟨⟨(R u65 Z851 65),(R (R Z5511 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2030,Z6405,Z2030,Z2030⟩,(R u57 Z2945 57),Z4875⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5124 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,(R (R Z5616 u32 32) u96 96),Z1079,Z1079⟩,⟨Z2291,Z7114,Z2291,Z2291⟩,Z3413⟩,⟨⟨Z479,Z5266,Z479,Z479⟩,⟨(R Z1389 u92 92),(R (R Z5681 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u121 Z2551 121),Z7538,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3753⟩,⟨⟨(R u79 Z637 79),Z5396,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1758,Z5790,Z1758,Z1758⟩,(R u62 Z2780 62),Z4759⟩,⟨⟨Z903,(R (R Z5527 u36 36) u100 100),Z903,Z903⟩,⟨(R u121 Z2119 121),Z6755,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3019 57),Z4934⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z5158,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u7 Z1132 7),(R (R Z5633 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2401,Z7204,Z2401,Z2401⟩,Z3491⟩,⟨⟨(R Z517 u3 3),Z5288,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R (R u28 Z1417 28) u32 32),(R (R Z5697 u36 36) u100 100),(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7630 u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3800⟩,⟨⟨(R u94 Z692 94),(R (R Z5432 u32 32) u96 96),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1873,Z5815,Z1873,Z1873⟩,Z2843,(R (R Z4813 u32 32) u96 96)⟩,⟨⟨Z945,Z5552,Z945,Z945⟩,⟨Z2177,Z6848,Z2177,Z2177⟩,(R u121 Z3057 121),(R (R Z4987 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5222 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1234 u72 72) u96 96),(R (R Z5649 u32 32) u96 96),(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨(R u79 Z2440 79),Z7392,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3570⟩,⟨⟨(R u28 Z549 28),(R (R Z5327 u32 32) u96 96),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5739,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R Z2661 u116 116),(R Z7728 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3839⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z5449 u36 36) u100 100),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R Z1950 u46 46),Z5858,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R Z2902 u64 64),(R (R Z4839 u36 36) u100 100)⟩,⟨⟨(R u28 Z978 28),Z5582,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2223,Z6937,Z2223,Z2223⟩,(R u62 (R u57 Z3129 57) 62),Z5025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5102 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R (R Z5604 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2269,(R Z7034 u116 116),Z2269,Z2269⟩,Z3319⟩,⟨⟨Z452,(R (R Z5248 u36 36) u100 100),Z452,Z452⟩,⟨Z1322,(R (R Z5669 u36 36) u100 100),Z1322,Z1322⟩,⟨(R u57 Z2512 57),(R Z7488 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3710⟩,⟨⟨(R Z593 u92 92),(R (R Z5358 u36 36) u100 100),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1703 65),Z5776,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2744,Z7812,Z2744,Z2744⟩,Z3881⟩,⟨⟨Z859,(R (R Z5515 u32 32) u96 96),Z859,Z859⟩,⟨Z2070,(R Z6695 u116 116),Z2070,Z2070⟩,(R u121 Z2955 121),Z4888⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5128 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1101 u30 30),(R (R Z5620 u32 32) u96 96),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2295,Z7142,Z2295,Z2295⟩,Z3427⟩,⟨⟨Z484,Z5271,Z484,Z484⟩,⟨Z1393,(R (R Z5685 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2563,(R Z7562 u116 116),Z2563,Z2563⟩,Z3760⟩,⟨⟨(R Z650 u69 69),Z5409,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1762 u100 100),Z5795,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u62 Z2787 62),Z4774⟩,⟨⟨Z908,(R (R Z5531 u36 36) u100 100),Z908,Z908⟩,⟨(R u121 Z2126 121),Z6784,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3029 57),Z4950⟩⟩,⟨⟨⟨Z267,Z5189,Z267,Z267⟩,⟨(R u7 Z1146 7),(R (R Z5637 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2413,(R Z7270 u116 116),Z2413,Z2413⟩,Z3505⟩,⟨⟨Z522,Z5295,Z522,Z522⟩,⟨(R Z1469 u30 30),(R (R Z5701 u36 36) u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2613,Z7656,Z2613,Z2613⟩,Z3806⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5436 u32 32) u96 96),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1905,Z5827,Z1905,Z1905⟩,Z2856,(R (R Z4827 u32 32) u96 96)⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z5564,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6855,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3069,(R (R Z4991 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5232,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),(R (R Z5653 u36 36) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2454,(R Z7409 u116 116),Z2454,Z2454⟩,Z3589⟩,⟨⟨(R u28 Z556 28),(R (R (R (R Z5340 u32 32) u36 36) u96 96) u100 100),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1566,Z5744,Z1566,Z1566⟩,⟨Z2665,Z7772,Z2665,Z2665⟩,Z3858⟩,⟨⟨(R u79 Z791 79),Z5459,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1963,Z5864,Z1963,Z1963⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R Z4843 u36 36) u100 100)⟩,⟨⟨Z982,(R (R (R (R Z5587 u32 32) u36 36) u96 96) u100 100),Z982,Z982⟩,⟨Z2237,Z6955,Z2237,Z2237⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z5045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5116 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1058,(R (R Z5608 u32 32) u96 96),Z1058,Z1058⟩,⟨Z2275,Z7049,Z2275,Z2275⟩,Z3337⟩,⟨⟨Z459,(R (R Z5254 u36 36) u100 100),Z459,Z459⟩,⟨(R u28 Z1346 28),(R (R Z5673 u36 36) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u121 Z2535 121),(R Z7510 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3718⟩,⟨⟨(R Z598 u92 92),Z5369,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1729,Z5781,Z1729,Z1729⟩,⟨Z2764,Z7816,Z2764,Z2764⟩,Z3885⟩,⟨⟨Z885,(R (R Z5519 u32 32) u96 96),Z885,Z885⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6731,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,(R u121 Z2962 121),Z4899⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5133 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 Z1107 94),(R (R Z5624 u32 32) u96 96),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R Z2320 u46 46),Z7167,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3451⟩,⟨⟨Z489,Z5276,Z489,Z489⟩,⟨(R u28 Z1402 28),(R (R Z5689 u36 36) u100 100),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2576,Z7584,Z2576,Z2576⟩,Z3776⟩,⟨⟨Z657,Z5417,Z657,Z657⟩,⟨(R (R Z1787 u3 3) u36 36),Z5804,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,Z2825,Z4782⟩,⟨⟨Z913,Z5542,Z913,Z913⟩,⟨Z2145,Z6802,Z2145,Z2145⟩,(R u57 Z3033 57),Z4975⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5204,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1198,(R (R Z5641 u32 32) u96 96),Z1198,Z1198⟩,⟨(R Z2426 u15 15),Z7298,(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3525⟩,⟨⟨Z529,Z5302,Z529,Z529⟩,⟨(R u94 Z1475 94),(R (R Z5705 u36 36) u100 100),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2632,(R Z7665 u116 116),Z2632,Z2632⟩,Z3826⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5440 u32 32) u96 96),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R (R Z1921 u69 69) u103 103),Z5834,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R (R Z2876 u87 87) u103 103),(R (R Z4831 u32 32) u96 96)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5573,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2196,Z6892,Z2196,Z2196⟩,(R u28 Z3091 28),(R (R Z4996 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z5236 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R (R Z5657 u36 36) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7425,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3596⟩,⟨⟨(R u28 Z562 28),(R (R Z5344 u32 32) u96 96),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u79 Z1595 79),Z5751,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2671,Z7779,Z2671,Z2671⟩,Z3862⟩,⟨⟨(R u1 Z814 1),Z5476,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5870,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u57 Z2933 57),(R (R Z4847 u36 36) u100 100)⟩,⟨⟨(R u28 Z988 28),(R (R (R (R Z5591 u32 32) u36 36) u96 96) u100 100),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2241,Z6978,Z2241,Z2241⟩,(R Z3232 u64 64),(R (R Z5060 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5120 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1074 u69 69),(R (R Z5612 u32 32) u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2284,Z7078,Z2284,Z2284⟩,Z3372⟩,⟨⟨Z470,Z5260,Z470,Z470⟩,⟨Z1384,(R (R Z5677 u36 36) u100 100),Z1384,Z1384⟩,⟨(R u121 Z2544 121),Z7532,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3735⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z5383,(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1746,Z5785,Z1746,Z1746⟩,⟨(R (R Z2770 u118 118) u125 125),Z7839,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4747⟩,⟨⟨Z894,(R (R Z5523 u36 36) u100 100),Z894,Z894⟩,⟨(R u57 Z2095 57),Z6739,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4925 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R (R Z5137 u36 36) u100 100),(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨Z1114,(R (R Z5629 u32 32) u96 96),Z1114,Z1114⟩,⟨(R (R Z2342 u110 110) u125 125),Z7184,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3458⟩,⟨⟨Z493,Z5282,Z493,Z493⟩,⟨(R u28 Z1409 28),(R (R Z5693 u36 36) u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2584,(R Z7603 u116 116),Z2584,Z2584⟩,Z3784⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5424,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5809,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,Z2833,Z4797⟩,⟨⟨(R Z938 u3 3),Z5546,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R Z2161 u46 46),Z6815,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z3047 121),(R (R Z4981 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5210 u36 36) u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1221,(R (R Z5645 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2433,Z7339,Z2433,Z2433⟩,Z3548⟩,⟨⟨(R u79 Z538 79),Z5310,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5711,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2655,(R Z7687 u116 116),Z2655,Z2655⟩,Z3830⟩,⟨⟨(R u79 Z754 79),(R (R Z5445 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1937,Z5851,Z1937,Z1937⟩,Z2884,(R (R Z4835 u32 32) u96 96)⟩,⟨⟨Z973,Z5577,Z973,Z973⟩,⟨Z2217,Z6906,Z2217,Z2217⟩,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R Z5001 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R (R Z5240 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R (R Z5661 u36 36) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2498,Z7453,Z2498,Z2498⟩,Z3642⟩,⟨⟨Z574,(R (R Z5348 u32 32) u96 96),Z574,Z574⟩,⟨(R u1 Z1666 1),Z5759,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2679,Z7791,Z2679,Z2679⟩,Z3873⟩,⟨⟨(R u65 Z843 65),Z5500,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1992 7),(R Z6095 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2940 57),Z4866⟩,⟨⟨Z999,(R (R (R (R Z5595 u32 32) u36 36) u96 96) u100 100),Z999,Z999⟩,⟨Z2246,(R Z6990 u116 116),Z2246,Z2246⟩,Z3255,Z5069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5095,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z5601 u32 32) u96 96),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2255,Z7031,Z2255,Z2255⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z436,(R (R Z5245 u32 32) u96 96),Z436,Z436⟩,⟨(R Z1313 u30 30),(R (R Z5666 u36 36) u100 100),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7483,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3689⟩,⟨⟨Z585,(R (R Z5353 u36 36) u100 100),Z585,Z585⟩,⟨(R u65 Z1698 65),Z5772,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2738,(R Z7806 u116 116),Z2738,Z2738⟩,Z3878⟩,⟨⟨(R u65 Z853 65),(R (R Z5512 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2032,Z6457,Z2032,Z2032⟩,(R u57 Z2946 57),Z4876⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5125 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,(R (R Z5617 u32 32) u96 96),Z1082,Z1082⟩,⟨(R Z2292 u100 100),(R Z7126 u116 116),(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3422⟩,⟨⟨Z480,Z5267,Z480,Z480⟩,⟨(R Z1390 u92 92),(R (R Z5682 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2556,(R Z7559 u116 116),Z2556,Z2556⟩,Z3756⟩,⟨⟨(R u79 Z638 79),Z5402,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R Z1759 u100 100),Z5791,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u62 Z2781 62),Z4761⟩,⟨⟨Z904,(R (R Z5528 u36 36) u100 100),Z904,Z904⟩,⟨(R u121 Z2121 121),Z6760,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3020 57),Z4936⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z5178,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨(R u7 Z1137 7),(R (R Z5634 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2402,Z7227,Z2402,Z2402⟩,Z3500⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z5289,(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1459,(R (R Z5698 u36 36) u100 100),Z1459,Z1459⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7639,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3801⟩,⟨⟨(R Z700 u110 110),(R (R Z5433 u32 32) u96 96),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1879,Z5820,Z1879,Z1879⟩,Z2848,(R (R Z4814 u36 36) u100 100)⟩,⟨⟨Z947,Z5557,Z947,Z947⟩,⟨(R (R Z2183 u110 110) u122 122),Z6852,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u121 Z3058 121),(R (R Z4988 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5227,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,(R (R Z5650 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u79 Z2443 79),Z7394,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3574⟩,⟨⟨Z550,Z5330,Z550,Z550⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5740,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R Z2662 u116 116),(R Z7730 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3840⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5451 u36 36) u100 100),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1951,Z5860,Z1951,Z1951⟩,(R Z2904 u64 64),(R (R Z4840 u36 36) u100 100)⟩,⟨⟨(R u28 Z979 28),Z5583,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2228,Z6942,Z2228,Z2228⟩,(R u62 (R u57 Z3130 57) 62),Z5027⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5113,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1032,(R (R Z5605 u32 32) u96 96),Z1032,Z1032⟩,⟨Z2271,(R Z7036 u116 116),Z2271,Z2271⟩,Z3323⟩,⟨⟨Z453,(R (R Z5249 u36 36) u100 100),Z453,Z453⟩,⟨(R u94 Z1331 94),(R (R Z5670 u36 36) u100 100),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u57 Z2518 57),Z7497,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3713⟩,⟨⟨(R Z595 u92 92),(R (R Z5360 u36 36) u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u65 Z1704 65),Z5777,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2757,(R Z7813 u116 116),Z2757,Z2757⟩,Z3882⟩,⟨⟨Z864,(R (R Z5516 u32 32) u96 96),Z864,Z864⟩,⟨(R (R Z2077 u100 100) u103 103),Z6718,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,(R u121 Z2956 121),Z4891⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5129 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1102 u30 30),(R (R Z5621 u32 32) u96 96),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2310,(R Z7143 u116 116),Z2310,Z2310⟩,Z3428⟩,⟨⟨Z486,Z5273,Z486,Z486⟩,⟨(R u28 Z1396 28),(R (R Z5686 u36 36) u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2566,Z7563,Z2566,Z2566⟩,Z3762⟩,⟨⟨Z652,Z5410,Z652,Z652⟩,⟨Z1763,Z5799,Z1763,Z1763⟩,(R u62 Z2789 62),Z4776⟩,⟨⟨Z909,Z5534,Z909,Z909⟩,⟨(R u121 Z2128 121),Z6789,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3030 57),(R (R Z4953 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5196 u36 36) u100 100),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1182,(R (R Z5638 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2415,Z7287,Z2415,Z2415⟩,Z3506⟩,⟨⟨Z523,Z5299,Z523,Z523⟩,⟨(R Z1470 u30 30),(R (R Z5702 u36 36) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2618,Z7657,Z2618,Z2618⟩,Z3823⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R Z5437 u32 32) u96 96),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1914,Z5831,Z1914,Z1914⟩,Z2862,(R (R Z4828 u32 32) u96 96)⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z5565,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6878,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3071,(R (R Z4992 u36 36) u100 100)⟩⟩,⟨⟨⟨Z387,Z5233,Z387,Z387⟩,⟨(R u121 Z1265 121),(R (R Z5654 u36 36) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2459,Z7410,Z2459,Z2459⟩,Z3591⟩,⟨⟨Z557,(R (R Z5341 u32 32) u96 96),Z557,Z557⟩,⟨Z1568,Z5747,Z1568,Z1568⟩,⟨Z2667,Z7773,Z2667,Z2667⟩,Z3859⟩,⟨⟨Z797,Z5460,Z797,Z797⟩,⟨(R (R Z1971 u110 110) u118 118),Z5866,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R Z2927 u116 116) u118 118),(R (R Z4844 u36 36) u100 100)⟩,⟨⟨(R u28 Z984 28),(R (R (R (R Z5588 u32 32) u36 36) u96 96) u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2238,(R Z6957 u116 116),Z2238,Z2238⟩,Z3211,Z5049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5117 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R Z5609 u32 32) u96 96),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2278,Z7059,Z2278,Z2278⟩,Z3351⟩,⟨⟨Z461,(R (R Z5255 u36 36) u100 100),Z461,Z461⟩,⟨Z1358,(R (R Z5674 u36 36) u100 100),Z1358,Z1358⟩,⟨(R u121 Z2538 121),Z7518,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3719⟩,⟨⟨Z599,Z5370,Z599,Z599⟩,⟨(R Z1735 u36 36),Z5782,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7817 u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3886⟩,⟨⟨Z887,(R (R Z5520 u32 32) u96 96),Z887,Z887⟩,⟨Z2083,Z6733,Z2083,Z2083⟩,(R u121 Z2963 121),(R (R Z4908 u32 32) u96 96)⟩⟩,⟨⟨⟨Z87,(R (R Z5134 u36 36) u100 100),Z87,Z87⟩,⟨Z1108,(R (R Z5626 u32 32) u96 96),Z1108,Z1108⟩,⟨Z2321,(R Z7168 u116 116),Z2321,Z2321⟩,Z3452⟩,⟨⟨Z490,Z5277,Z490,Z490⟩,⟨(R u28 Z1403 28),(R (R Z5690 u36 36) u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2579,Z7585,Z2579,Z2579⟩,Z3778⟩,⟨⟨Z663,(R (R Z5418 u32 32) u96 96),Z663,Z663⟩,⟨(R (R Z1788 u3 3) u36 36),Z5805,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,Z2826,(R (R Z4786 u32 32) u96 96)⟩,⟨⟨Z915,Z5543,Z915,Z915⟩,⟨(R Z2157 u46 46),Z6807,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 Z3034 57),Z4978⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5205,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1201,(R (R Z5642 u32 32) u96 96),Z1201,Z1201⟩,⟨Z2428,Z7303,Z2428,Z2428⟩,Z3527⟩,⟨⟨(R u79 Z531 79),Z5305,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u94 Z1478 94),(R (R Z5706 u36 36) u100 100),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2634,Z7682,Z2634,Z2634⟩,Z3827⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z5441 u32 32) u96 96),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5836,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R (R Z2877 u87 87) u103 103),(R (R Z4832 u32 32) u96 96)⟩,⟨⟨Z970,Z5574,Z970,Z970⟩,⟨Z2198,Z6897,Z2198,Z2198⟩,(R Z3092 u64 64),(R (R Z4997 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R (R Z5237 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R (R Z5658 u36 36) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7430,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3613⟩,⟨⟨(R u28 Z563 28),(R (R Z5345 u32 32) u96 96),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u79 Z1598 79),Z5753,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2673,Z7781,Z2673,Z2673⟩,Z3863⟩,⟨⟨(R u1 Z817 1),Z5494,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1984 7),Z5871,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2935 57),(R (R Z4848 u36 36) u100 100)⟩,⟨⟨Z989,(R (R (R (R Z5592 u32 32) u36 36) u96 96) u100 100),Z989,Z989⟩,⟨Z2242,(R Z6980 u116 116),Z2242,Z2242⟩,(R Z3233 u64 64),(R (R Z5061 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5121 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R Z5613 u32 32) u96 96),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2287,Z7096,Z2287,Z2287⟩,Z3382⟩,⟨⟨Z473,Z5262,Z473,Z473⟩,⟨Z1385,(R (R Z5678 u36 36) u100 100),Z1385,Z1385⟩,⟨(R u121 Z2547 121),Z7534,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3737⟩,⟨⟨(R u79 Z626 79),Z5389,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1755,Z5786,Z1755,Z1755⟩,⟨(R Z2771 u125 125),(R Z7849 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4749⟩,⟨⟨Z897,(R (R Z5524 u36 36) u100 100),Z897,Z897⟩,⟨(R u121 Z2112 121),Z6744,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u62 (R u57 Z2971 57) 62),Z4928⟩⟩,⟨⟨⟨Z181,Z5144,Z181,Z181⟩,⟨(R u94 Z1116 94),(R (R Z5630 u32 32) u96 96),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7193,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3469⟩,⟨⟨Z503,Z5283,Z503,Z503⟩,⟨(R u28 Z1410 28),(R (R Z5694 u36 36) u100 100),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2585,(R Z7610 u116 116),Z2585,Z2585⟩,Z3786⟩,⟨⟨(R u94 Z681 94),Z5425,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R (R Z1815 u67 67) u100 100),Z5810,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z2834,(R (R Z4800 u32 32) u96 96)⟩,⟨⟨(R Z940 u3 3),Z5547,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z2162 u46 46),(R Z6816 u116 116),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 Z3048 121),(R (R Z4982 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15),Z5211,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15)⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R Z5646 u32 32) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨(R u79 Z2434 79),Z7366,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3550⟩,⟨⟨(R Z543 u67 67),(R (R Z5314 u32 32) u96 96),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5713,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2658,Z7700,Z2658,Z2658⟩,Z3833⟩,⟨⟨Z758,(R (R Z5446 u36 36) u100 100),Z758,Z758⟩,⟨(R Z1945 u46 46),Z5854,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2888,(R (R Z4836 u32 32) u96 96)⟩,⟨⟨(R u28 Z975 28),Z5578,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2220,Z6923,Z2220,Z2220⟩,(R (R (R Z3121 u92 92) u116 116) u122 122),Z5017⟩⟩,⟨⟨⟨(R u65 Z424 65),(R (R Z5241 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1282,(R (R Z5662 u36 36) u100 100),Z1282,Z1282⟩,⟨(R (R Z2501 u110 110) u128 128),Z7457,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3649⟩,⟨⟨Z576,(R (R Z5349 u32 32) u96 96),Z576,Z576⟩,⟨(R u65 Z1689 65),Z5760,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2681,Z7793,Z2681,Z2681⟩,Z3874⟩,⟨⟨(R u65 Z845 65),Z5501,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1993 7),Z6217,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2941 57),Z4868⟩,⟨⟨Z1002,(R (R (R (R Z5596 u32 32) u36 36) u96 96) u100 100),Z1002,Z1002⟩,⟨Z2248,Z7001,Z2248,Z2248⟩,Z3257,(R (R Z5075 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25775 ok25775)
