import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s30604 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391789) (lf 155653) (lf 155653)) (node (lf 87971467526284) (lf 8043537106642709839900) (lf 87971467526284) (lf 87971467526284)) (node (lf 104466155454618) (lf 9150611993433217990732) (lf 104466155454618) (lf 104466155454618)) (node (lf 696397) (lf 7969714100451206758426) (lf 696397) (lf 696397))) (node (node (lf 614411) (lf 3408249) (lf 614411) (lf 614411)) (node (lf 125906229436579) (lf 7527082322370501181480) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503843527) (lf 1103492968507588616) (lf 15503843527) (lf 15503843527)) (node (lf 61029808136231) (lf 7969885246033140170794) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7674638256168252833928) (lf 1116991672695062580) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 129205167055019) (lf 8265105209906579554348) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449731143) (lf 1103486373450989606) (lf 7449731143) (lf 7449731143)) (lf 16175194347)) (node (node (lf 7896026202252887867526) (lf 8412490000317058220056) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1080961228892078224) (lf 7896125297933001785398) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48934106488855) (lf 5903633724897170210836) (lf 48934106488855) (lf 48934106488855)) (lf 17249001663))) (node (node (node (lf 1204363) (lf 3195205) (lf 1204363) (lf 1204363)) (node (lf 14966579355) (lf 9150395794262824747036) (lf 14966579355) (lf 14966579355)) (node (lf 401441) (lf 8486511196778003169364) (lf 401441) (lf 401441)) (node (lf 122610245099679) (lf 8781532969282489057306) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 112711552966797) (lf 837753102903230488) (lf 112711552966797) (lf 112711552966797)) (node (lf 56628540153895) (lf 8633895973994342301736) (lf 56628540153895) (lf 56628540153895)) (node (lf 972891882010476680) (lf 1103496267310956556) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16711999717) (lf 7969930285327948841008) (lf 16711999717) (lf 16711999717))) (node (node (lf 46732801122323) (lf 1117004867103031372) (lf 46732801122323) (lf 46732801122323)) (node (lf 130304007577771) (lf 8633895980591412068404) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396644407632502292496) (lf 1103496271471706186) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 202317723467824)) (node (node (lf 5972893705) (lf 7896026202248525037592) (lf 5972893705) (lf 5972893705)) (node (lf 1387137825643986964) (lf 8486466144289054965814) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426882133) (lf 8781559987581718446100) (lf 66526426882133) (lf 66526426882133)) (lf 17249018097))) (node (node (node (lf 11074084997) (lf 3293521) (lf 11074084997) (lf 11074084997)) (node (lf 123705863905425) (lf 8265060165114212745244) (lf 123705863905425) (lf 123705863905425)) (node (lf 55531042021443) (lf 9150639020528540401750) (lf 55531042021443) (lf 55531042021443)) (node (lf 1013431976446263456) (lf 7969786161343779700768) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1433745) (lf 810733704162213916) (lf 1433745) (lf 1433745)) (node (lf 26940786663461) (lf 9150539916047970631720) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478226456714) (lf 1103512760522489876) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1117024664420122792) (lf 7969930296323065118788) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 86321931657349) (lf 1008926172627337306) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449468971) (lf 8265096207105371308084) (lf 7449468971) (lf 7449468971)) (node (lf 16174948497) (lf 7969732104954111623176) (lf 16174948497) (lf 16174948497)) (lf 1859763)) (node (node (lf 1269787) (lf 8265096191712208519192) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 8634103147273783115830) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509721) (lf 7969741119849947774998) (lf 123709622509721) (lf 123709622509721)) (lf 3195149))) (node (node (node (lf 1122313) (lf 3441003) (lf 1122313) (lf 1122313)) (node (lf 15235080355) (lf 8634058096983858167836) (lf 15235080355) (lf 15235080355)) (node (lf 14295801989) (lf 9150666047623862812768) (lf 14295801989) (lf 14295801989)) (node (lf 15504007331) (lf 8781623044573571514400) (lf 15504007331) (lf 15504007331))) (node (node (lf 5435957261) (lf 1116985075893731368) (lf 5435957261) (lf 5435957261)) (node (lf 97318121808009) (lf 8043591158634331406380) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912724033677) (lf 1103490771094913056) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177963) (lf 8191327260602071187536) (lf 16175177963) (lf 16175177963))) (node (node (lf 1237015) (lf 7822122132363240767512) (lf 1237015) (lf 1237015)) (node (lf 62125695688749) (lf 9150566944242804670516) (lf 62125695688749) (lf 62125695688749)) (node (lf 8043744303020015894674) (lf 7674566187574735667212) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712130743)) (node (node (lf 8043618172539944263818) (lf 9150566928849641881624) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 434201) (lf 9150611983537613340730) (lf 434201) (lf 434201)) (node (lf 52232909840411) (lf 7305793441184017317910) (lf 52232909840411) (lf 52232909840411)) (lf 3326231)))) (node (node (node (node (lf 286739) (lf 3375413) (lf 286739) (lf 286739)) (node (lf 4228128799) (lf 6715389547731715719196) (lf 4228128799) (lf 4228128799)) (node (lf 4228341815) (lf 8412679184486756958292) (lf 4228341815) (lf 4228341815)) (node (lf 53332690034775) (lf 7305676349792728727578) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1663115) (lf 3539321) (lf 1663115) (lf 1663115)) (node (lf 125906229469349) (lf 8264952085320225423400) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630405) (lf 1103512759717183496) (lf 1630405) (lf 1630405)) (node (lf 15504007335) (lf 8781623050071129653290) (lf 15504007335) (lf 15504007335))) (node (node (lf 1812127763) (lf 981884783653765174) (lf 1812127763) (lf 1812127763)) (node (lf 8633913991695816810634) (lf 9150566939844758159404) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040730831) (lf 1103496269324222506) (lf 16040730831) (lf 16040730831)) (lf 16175194319)) (node (node (lf 18143619768341) (lf 7527082313574408159256) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959873587) (lf 8633995060882726027318) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881943) (lf 7969687075554907602964) (lf 122610110881943) (lf 122610110881943)) (lf 16577847519))) (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 1318945) (lf 8264961085922410414108) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 8855464092651374805076) (lf 5033730115) (lf 5033730115)) (node (lf 14967038111) (lf 8191246166121964421146) (lf 14967038111) (lf 14967038111))) (node (node (lf 7527046286980976582794) (lf 963853892201398296) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 100616656707747) (lf 9150422822457658785832) (lf 100616656707747) (lf 100616656707747)) (node (lf 99740291179273090748661770) (lf 1103464382010146836) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16711999657) (lf 7674728344649111994430) (lf 16711999657) (lf 16711999657))) (node (node (lf 46731190509573) (lf 981901276328181844) (lf 46731190509573) (lf 46731190509573)) (node (lf 130303739076749) (lf 8264979113515059462196) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573325) (lf 1103500669920936016) (lf 123709085573325) (lf 123709085573325)) (lf 132507191877809)) (node (node (lf 88520954929289) (lf 8486322012608304431128) (lf 88520954929289) (lf 88520954929289)) (node (lf 1098977826827436180) (lf 8265123229802647207990) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426882073) (lf 6493947550754970746902) (lf 66526426882073) (lf 66526426882073)) (lf 3187075))) (node (node (node (lf 11074183301) (lf 3408215) (lf 11074183301) (lf 11074183301)) (node (lf 1008894837821472912) (lf 8043735265026314502172) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 11953940565910645915652) (lf 8634085152666482901082) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1859683) (lf 7969849211738563002400) (lf 1859683) (lf 1859683))) (node (node (lf 1695883) (lf 963856091224653852) (lf 1695883) (lf 1695883)) (node (lf 26940786663433) (lf 8265123222106065813544) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921925) (lf 1103475377260806166) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630363545429098538) (lf 7674755370644922777670) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 117108257235077) (lf 1117012563684425818) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702699) (lf 8855392017465150701620) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 5903633720499123699724) (lf 5839167571) (lf 5839167571)) (lf 2007269)) (node (node (lf 85232590957989897410068490) (lf 8855392002071987912728) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1107989974220161174) (lf 9150620988537844842550) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272277) (lf 7305703369191469744150) (lf 15101272277) (lf 15101272277)) (lf 3211535))) (node (node (node (lf 9740061028098481635332) (lf 3309935) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1351717) (lf 8486511165991677591580) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 9150666053121420951658) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 7969786163542802956324) (lf 1876069) (lf 1876069))) (node (node (lf 3288604689) (lf 819754097288069172) (lf 3288604689) (lf 3288604689)) (node (lf 792726454291169416) (lf 7822239236948668891180) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1062963875027697804) (lf 1103503965234642976) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16175177957)) (node (node (lf 84023517546404981246148614) (lf 9150287705672744402968) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7583703081) (lf 8855446060660679245876) (lf 7583703081) (lf 7583703081)) (node (lf 5704818709) (lf 6494019602851450667020) (lf 5704818709) (lf 5704818709)) (lf 16577781975)) (node (node (lf 18143888236565) (lf 9150593950447406153752) (lf 18143888236565) (lf 18143888236565)) (node (lf 335897) (lf 7896161338824648720460) (lf 335897) (lf 335897)) (node (lf 120410684874907) (lf 7674737329858134196246) (lf 120410684874907) (lf 120410684874907)) (lf 3293467)))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 1138821) (lf 1138821)) (node (lf 4228112407) (lf 6715425576528734748700) (lf 4228112407) (lf 4228112407)) (node (lf 12819325103) (lf 9150548947436481200212) (lf 12819325103) (lf 12819325103)) (node (lf 15101321435) (lf 8781415875692177211418) (lf 15101321435) (lf 15101321435))) (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125906229436549) (lf 8855247895680004816936) (lf 125906229436549) (lf 125906229436549)) (node (lf 1712325) (lf 1103469879031496716) (lf 1712325) (lf 1712325)) (node (lf 16577781959) (lf 8781505959779352690736) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161191059) (lf 1053942377691824182) (lf 14161191059) (lf 14161191059)) (node (lf 26941055131685) (lf 9150666019036560490540) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 1103503966308384816) (lf 14966972615) (lf 14966972615)) (lf 16040943791)) (node (node (lf 1677910025) (lf 8264952076524132401176) (lf 1677910025) (lf 1677910025)) (node (lf 12148170899) (lf 8265096208204882935862) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 7305703368091958116372) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140753999085790))) (node (node (node (lf 1409359877) (lf 3342663) (lf 1409359877) (lf 1409359877)) (node (lf 6509830169) (lf 8855256896282189807644) (lf 6509830169) (lf 6509830169)) (node (lf 15235326147) (lf 9150639019429028773972) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018337) (lf 8191291202118238208026) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 647185) (lf 1008889888743620632) (lf 647185) (lf 647185)) (node (lf 127005875298467) (lf 9150503887250951602216) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206509478091) (lf 1103473178103300116) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175112361) (lf 7969885257028256448574) (lf 16175112361) (lf 16175112361))) (node (node (lf 83418980732527781374738436) (lf 1117009265149542484) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1062944631225090188) (lf 7896125296833490157620) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206733) (lf 1103512765085892696) (lf 15101206733) (lf 15101206733)) (lf 2023669)) (node (node (lf 119307817394325) (lf 7896044216647034552344) (lf 119307817394325) (lf 119307817394325)) (node (lf 4228309031) (lf 8855419040162426601526) (lf 4228309031) (lf 4228309031)) (node (lf 66526963769369) (lf 6272613643467817746454) (lf 66526963769369) (lf 66526963769369)) (lf 3482023))) (node (node (node (lf 73735) (lf 3391845) (lf 73735) (lf 73735)) (node (lf 2885984291) (lf 8634031075386093895708) (lf 2885984291) (lf 2885984291)) (node (lf 15369543875) (lf 9150612001129799385178) (lf 15369543875) (lf 15369543875)) (node (lf 6778806307) (lf 8781532972581023940640) (lf 6778806307) (lf 6778806307))) (node (node (lf 1433759) (lf 1116978478555529244) (lf 1433759) (lf 1433759)) (node (lf 3288670217) (lf 8634085125178692206632) (lf 3288670217) (lf 3288670217)) (node (lf 5436448781) (lf 1103469879971020826) (lf 5436448781) (lf 5436448781)) (node (lf 131407411962027) (lf 8191291226307494019142) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 117110136348821) (lf 1053968765970890854) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 8412679166894570913844) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 7674521151578461880332) (lf 14698586323) (lf 14698586323)) (lf 8121147495)) (node (node (lf 102814874558611) (lf 8412679151501408124952) (lf 102814874558611) (lf 102814874558611)) (node (lf 450613) (lf 7896161328929044070458) (lf 450613) (lf 450613)) (node (lf 14564368537) (lf 8191147084731138834454) (lf 14564368537) (lf 14564368537)) (lf 3178773))) (node (node (node (lf 92919001391241) (lf 3457393) (lf 92919001391241) (lf 92919001391241)) (node (lf 55528894341157) (lf 9150611967044938924060) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027664488512300269574) (lf 1103469878763061256) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 195719848296484) (lf 7231916403891613597738) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 10805715085) (lf 954862086377865268) (lf 10805715085) (lf 10805715085)) (node (lf 96218878664867) (lf 9150404810258172526636) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436465227) (lf 1103486373316771876) (lf 5436465227) (lf 5436465227)) (lf 15906676909)) (node (node (lf 100615985504407) (lf 7895963151853741735960) (lf 100615985504407) (lf 100615985504407)) (node (lf 97318390276241) (lf 9150611980239078457396) (lf 97318390276241) (lf 97318390276241)) (node (lf 119311307415701) (lf 7305703363693911605260) (lf 119311307415701) (lf 119311307415701)) (lf 206716307161176)) (node (node (lf 88521223397525) (lf 9150611964845915668504) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576050203) (lf 8486457149184428113996) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410617757850) (lf 8191291199919214952470) (lf 120410617757850) (lf 120410617757850)) (lf 3195173)))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 1138823) (lf 1138823)) (node (lf 12819112095) (lf 8264952078723155656732) (lf 12819112095) (lf 12819112095)) (node (lf 860289795624386718) (lf 8634058127770183745620) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321423) (lf 7969786158045244817434) (lf 15101321423) (lf 15101321423))) (node (node (lf 112711552868493) (lf 810731504870522904) (lf 112711552868493) (lf 112711552868493)) (node (lf 8412526037914533249156) (lf 7896026211044618059816) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613961) (lf 1103486371706159116) (lf 1613961) (lf 1613961)) (node (lf 135805726941351) (lf 7969885249331675054128) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 12013756563) (lf 954875280517398604) (lf 12013756563) (lf 12013756563)) (node (lf 1351106279510458404) (lf 8043600170231632674868) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1712209) (lf 1103496271069052996) (lf 1712209) (lf 1712209)) (lf 1974385)) (node (node (lf 48929945329673) (lf 8855247886883911794712) (lf 48929945329673) (lf 48929945329673)) (node (lf 12550824099) (lf 8855392018564662329398) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061472918) (lf 7674728321559367811092) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 135255903944894))) (node (node (node (lf 2483200005) (lf 3178833) (lf 2483200005) (lf 2483200005)) (node (lf 123705863954585) (lf 8264979100320919928860) (lf 123705863954585) (lf 123705863954585)) (node (lf 14161633475) (lf 9150566962934502342742) (lf 14161633475) (lf 14161633475)) (node (lf 123710025113761) (lf 7969741125347505913888) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 81605370723245044590002182) (lf 1116976279532273688) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8486322021408760414342) (lf 8412670153098246389800) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129207314800843) (lf 1103492969312894996) (lf 129207314800843) (lf 129207314800843)) (node (lf 2040049) (lf 8781623061066245931070) (lf 2040049) (lf 2040049))) (node (node (lf 117108257235091) (lf 1008923973604081750) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 8633995059783214399540) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 5903633718300100444168) (lf 123709085556881) (lf 123709085556881)) (lf 2023651)) (node (node (lf 972865490711134356) (lf 8043699234030272217112) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105015642841255) (lf 8634085132875273601078) (lf 105015642841255) (lf 105015642841255)) (node (lf 136903762043093) (lf 7674566193072293806102) (lf 136903762043093) (lf 136903762043093)) (lf 3227913))) (node (node (node (lf 1122439) (lf 3424615) (lf 1122439) (lf 1122439)) (node (lf 12013838499) (lf 8486466129995403804700) (lf 12013838499) (lf 12013838499)) (node (lf 14295867589) (lf 9150666044325327929434) (lf 14295867589) (lf 14295867589)) (node (lf 15369789635) (lf 8781559994178788212768) (lf 15369789635) (lf 15369789635))) (node (node (lf 1187857) (lf 819747500218302504) (lf 1187857) (lf 1187857)) (node (lf 11342766245) (lf 9150620980841263448104) (lf 11342766245) (lf 11342766245)) (node (lf 130305886871749) (lf 1103500666297057306) (lf 130305886871749) (lf 130305886871749)) (node (lf 1071986469458690218) (lf 7969930299621600002122) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7822230220957885309074) (lf 6198808653873847435288) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16040452263) (lf 9150548929844295155764) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 7674539165976971395084) (lf 14430134467) (lf 14430134467)) (lf 7986798647)) (node (node (lf 120409073901723) (lf 9150548914451132366872) (lf 120409073901723) (lf 120409073901723)) (node (lf 450585) (lf 9150539925943575281722) (lf 450585) (lf 450585)) (node (lf 136904298930329) (lf 7674701301061115166742) (lf 136904298930329) (lf 136904298930329)) (lf 3211543))) (node (node (node (lf 6198790635083801870468) (lf 3391859) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 99517145063587) (lf 7822194198753371848744) (lf 99517145063587) (lf 99517145063587)) (node (lf 13893165251) (lf 1103478674856214536) (lf 13893165251) (lf 13893165251)) (node (lf 15906676901) (lf 7305793452179133595690) (lf 15906676901) (lf 15906676901))) (node (node (lf 11879456905) (lf 1008905281906409524) (lf 11879456905) (lf 11879456905)) (node (lf 129204227498147) (lf 8043735273822407524396) (lf 129204227498147) (lf 129204227498147)) (node (lf 5302214727) (lf 1103496268921569316) (lf 5302214727) (lf 5302214727)) (lf 62129856929895)) (node (node (lf 118209782145171) (lf 6641602569237720039448) (lf 118209782145171) (lf 118209782145171)) (node (lf 1080961229026328744) (lf 7822257256844736544822) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1098995421161226388) (lf 7969930265536739541004) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2007277)) (node (node (lf 720662262378037388) (lf 6641584557038233780252) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911276699) (lf 8486484170782192386124) (lf 105015911276699) (lf 105015911276699)) (node (lf 745501) (lf 6493974574551758274586) (lf 745501) (lf 745501)) (lf 3309863))))) (node (node (node (node (node (lf 548869) (lf 3440941) (lf 548869) (lf 548869)) (node (lf 1302559) (lf 8264898035527627112476) (lf 1302559) (lf 1302559)) (node (lf 104466155389082) (lf 9150621000632472748108) (lf 104466155389082) (lf 104466155389082)) (node (lf 696349) (lf 8191075029336124031002) (lf 696349) (lf 696349))) (node (node (lf 1155211) (lf 3424633) (lf 1155211) (lf 1155211)) (node (lf 99517413531813) (lf 7822230227550390878248) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503909063) (lf 1103496267042521096) (lf 15503909063) (lf 15503909063)) (node (lf 13208400242012121219110) (lf 8781541985277836836906) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1204243) (lf 1116991672963498036) (lf 1204243) (lf 1204243)) (node (lf 129205167022243) (lf 9150548925446248644652) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449862223) (lf 1103500667102363686) (lf 7449862223) (lf 7449862223)) (lf 132507192090831)) (node (node (lf 7896026205551489900678) (lf 9150359763266782461976) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466419) (lf 8043699250522946633782) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 6493929535256949604372) (lf 52232641372183) (lf 52232641372183)) (lf 17248936159))) (node (node (node (lf 1335435) (lf 3227973) (lf 1335435) (lf 1335435)) (node (lf 12819095703) (lf 7527091322972686172188) (lf 12819095703) (lf 12819095703)) (node (lf 175926021586976) (lf 8634085149367948017748) (lf 175926021586976) (lf 175926021586976)) (node (lf 14967070927) (lf 7453376403172240179226) (lf 14967070927) (lf 14967070927))) (node (node (lf 6346382602072256233604) (lf 918817896196046872) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 88858040197222780681601030) (lf 9150404808059149271080) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 1103500665357533196) (lf 1663051) (lf 1663051)) (node (lf 1892581) (lf 8781587024572645507120) (lf 1892581) (lf 1892581))) (node (node (lf 29139004497941) (lf 963886877550231636) (lf 29139004497941) (lf 29139004497941)) (node (lf 95119232770189) (lf 8855256909476329340980) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716465226540220432) (lf 1103500669518282826) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 16175194349)) (node (node (lf 88520954929301) (lf 8043600154838469885976) (lf 88520954929301) (lf 88520954929301)) (node (lf 99517816152213) (lf 8634040096878999814198) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106603545) (lf 8781587009179482718228) (lf 48934106603545) (lf 48934106603545)) (lf 17249018081))) (node (node (node (lf 10000375941) (lf 3342673) (lf 10000375941) (lf 10000375941)) (node (lf 725166411895472272) (lf 8412634117704157593628) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 55531042086981) (lf 9150666042126304673878) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564909216) (lf 8191147090228696973344) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 1695889) (lf 819740903148535836) (lf 1695889) (lf 1695889)) (node (lf 2751782949) (lf 8043744278822639026216) (lf 2751782949) (lf 2751782949)) (node (lf 8634058123378647646346) (lf 1103469879702585366) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925227) (lf 8191291225207982391364) (lf 1925227) (lf 1925227))) (node (node (lf 99516339658901) (lf 1026940571136852058) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 8412670159695316156468) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353681) (lf 7969741112153366380552) (lf 132506252353681) (lf 132506252353681)) (lf 1728691)) (node (node (lf 50031738724379) (lf 8412670144302153367576) (lf 50031738724379) (lf 50031738724379)) (node (lf 135801968320663) (lf 8855464076158700388406) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885015) (lf 6494019608349008805910) (lf 16711885015) (lf 16711885015)) (lf 3244301))) (node (node (node (lf 79790579942186610048679940) (lf 3457387) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12013887651) (lf 8855419025868775440412) (lf 12013887651) (lf 12013887651)) (node (lf 15369543813) (lf 9150621013826612281444) (lf 15369543813) (lf 15369543813)) (node (lf 15772442819) (lf 8781650066171335786528) (lf 15772442819) (lf 15772442819))) (node (node (lf 2214731785) (lf 810742500255236140) (lf 2214731785) (lf 2214731785)) (node (lf 11879653541) (lf 8264952087519248678956) (lf 11879653541) (lf 11879653541)) (node (lf 130306155323533) (lf 1103492970118201376) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726117) (lf 8781623070961850581072) (lf 15906726117) (lf 15906726117))) (node (node (lf 47832447000599) (lf 8043483061248158040088) (lf 47832447000599) (lf 47832447000599)) (node (lf 3288703017) (lf 8412724202890844700724) (lf 3288703017) (lf 3288703017)) (node (lf 1744981) (lf 7969714092754625363980) (lf 1744981) (lf 1744981)) (lf 2023655)) (node (node (lf 8043618171440365453450) (lf 8412724187497681911832) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 991285) (lf 9150620990736868098106) (lf 991285) (lf 991285)) (node (lf 122610245066955) (lf 7453367393773962166294) (lf 122610245066955) (lf 122610245066955)) (lf 3162395)))) (node (node (node (node (lf 548883) (lf 3473717) (lf 548883) (lf 548883)) (node (lf 2080595991) (lf 7822194192156302082076) (lf 2080595991) (lf 2080595991)) (node (lf 11732412989545260630046) (lf 8486466160781729382484) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690001951) (lf 7674611231267590848538) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 99517413499013) (lf 8412526037910170271784) (lf 99517413499013) (lf 99517413499013)) (node (lf 1712327) (lf 1103463281961631756) (lf 1712327) (lf 1712327)) (node (lf 16577847527) (lf 7231979457584931782704) (lf 16577847527) (lf 16577847527))) (node (node (lf 10134659219) (lf 1008906381149601846) (lf 10134659219) (lf 10134659219)) (node (lf 8633913990596238000266) (lf 8412724198492798189612) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893198023) (lf 1103500667370799146) (lf 13893198023) (lf 13893198023)) (lf 16175194287)) (node (node (lf 1677910037) (lf 7822230218754297856024) (lf 1677910037) (lf 1677910037)) (node (lf 12282405043) (lf 9150503894947532996662) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 7969714097152671875092) (lf 119311441649815) (lf 119311441649815)) (lf 16577847487))) (node (node (node (lf 1597603) (lf 3227975) (lf 1597603) (lf 1597603)) (node (lf 6509830175) (lf 8412535038512355262492) (lf 6509830175) (lf 6509830175)) (node (lf 5033746499) (lf 9150611997831264501844) (lf 5033746499) (lf 5033746499)) (node (lf 8265145767599913156766) (lf 8781541976481743814682) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 7527046286980775231620) (lf 981868290710913048) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 100617059377319) (lf 7822338313941447966760) (lf 100617059377319) (lf 100617059377319)) (node (lf 99740291233317385788735498) (lf 1103466581033435156) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1892521) (lf 7969876249829001691198) (lf 1892521) (lf 1892521))) (node (node (lf 46732801187861) (lf 1008922873824018516) (lf 46732801187861) (lf 46732801187861)) (node (lf 792728653582860428) (lf 8633913994989921583156) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101206735) (lf 1103503968455868496) (lf 15101206735) (lf 15101206735)) (lf 16174948529)) (node (node (lf 119307817394327) (lf 8633895965198249279512) (lf 119307817394327) (lf 119307817394327)) (node (lf 134152566636692) (lf 8412697182392592056374) (lf 134152566636692) (lf 134152566636692)) (node (lf 66526963769429) (lf 7010456384819777716246) (lf 66526963769429) (lf 66526963769429)) (lf 3195139))) (node (node (node (lf 13221666949) (lf 3277145) (lf 13221666949) (lf 13221666949)) (node (lf 1008894837687255184) (lf 8265096193911231774748) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 11953940565911115702276) (lf 8855446081551400173658) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 6913040483) (lf 8191210140623480274976) (lf 6913040483) (lf 6913040483))) (node (node (lf 1302663) (lf 1008892087498440732) (lf 1302663) (lf 1302663)) (node (lf 2751782921) (lf 9150566937645734903848) (lf 2751782921) (lf 2751782921)) (node (lf 44535388921869) (lf 1103478675795738646) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630361895557480490) (lf 8191264204709729747014) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 117110136316053) (lf 1117015861950873696) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 9150539922645040398388) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 7231799293808627335180) (lf 6107603027) (lf 6107603027)) (lf 2007253)) (node (node (lf 87421711769747) (lf 9150539907251877609496) (lf 87421711769747) (lf 87421711769747)) (node (lf 1107986125593821334) (lf 9150639002936354357302) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136904298930389) (lf 7453277321781414592534) (lf 136904298930389) (lf 136904298930389)) (lf 3244303))) (node (node (node (lf 9740061028098951421958) (lf 3375473) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 29140078370853) (lf 8634085118581622439964) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377182341) (lf 1103463281693196296) (lf 125908377182341) (lf 125908377182341)) (node (lf 195719848542276) (lf 7969786164642314584102) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 5436088337) (lf 918833289090400308) (lf 5436088337) (lf 5436088337)) (node (lf 1400875) (lf 7896026213243641315372) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 1103473179177041956) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16175177933)) (node (node (lf 84023517546408279848181766) (lf 6641584554839210524696) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 7583703057) (lf 9150593965840568942644) (lf 7583703057) (lf 7583703057)) (node (lf 12544182333624451366932) (lf 7305676342096147333132) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 16577781943)) (node (node (lf 18143888236557) (lf 8486529178191163850776) (lf 18143888236557) (lf 18143888236557)) (node (lf 991273) (lf 8043735291414593568844) (lf 991273) (lf 991273)) (node (lf 122060489244874) (lf 7969885235038023893014) (lf 122060489244874) (lf 122060489244874)) (lf 3326235)))) (node (node (node (node (lf 1204357) (lf 3309887) (lf 1204357) (lf 1204357)) (node (lf 6375596055) (lf 7527082315773431414812) (lf 6375596055) (lf 6375596055)) (node (lf 12819325087) (lf 8265123246295321624660) (lf 12819325087) (lf 12819325087)) (node (lf 123710025195679) (lf 7231916395095520575514) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 81000834017446539126980612) (lf 702645114081869848) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6641602578041397330052) (lf 9150395800859894513704) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027366537) (lf 1103472078054785036) (lf 14027366537) (lf 14027366537)) (node (lf 16577781927) (lf 7453367408067613327408) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403111059) (lf 1116992772206690358) (lf 10403111059) (lf 10403111059)) (node (lf 26941055131661) (lf 7527091336166825705524) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 1103496270666399806) (lf 16040714439) (lf 16040714439)) (lf 16040911055)) (node (node (lf 5972893719) (lf 8412526029114077249560) (lf 5972893719) (lf 5972893719)) (node (lf 12550856883) (lf 8412670160794827784246) (lf 12550856883) (lf 12550856883)) (node (lf 8191327264458147414166) (lf 7674701299961603538964) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140753999085758))) (node (node (node (lf 2483101701) (lf 3195211) (lf 2483101701) (lf 2483101701)) (node (lf 87046200935750735069642768) (lf 9150404801462079504412) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624729795) (lf 9150666041026793046100) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 8781587012478017601562) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 385055) (lf 1026904287253135384) (lf 385055) (lf 385055)) (node (lf 127005875364007) (lf 7896161319033439420456) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410282221763) (lf 1103475377126588436) (lf 120410282221763) (lf 120410282221763)) (node (lf 2040037) (lf 8781541996272953114686) (lf 2040037) (lf 2040037))) (node (node (lf 83418980840614172431630340) (lf 981902375571374166) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1062946280693858444) (lf 8043699249423435006004) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16174948557) (lf 5534689829625983565832) (lf 16174948557) (lf 16174948557)) (lf 2007267)) (node (node (lf 119307280490633) (lf 8412553050711841521688) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309015) (lf 9150566945342316298294) (lf 4228309015) (lf 4228309015)) (node (lf 12691900407449987481624) (lf 6493974572352735019030) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3383707))) (node (node (node (lf 188423) (lf 3424613) (lf 188423) (lf 188423)) (node (lf 2886000675) (lf 8855392004271011168284) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289283) (lf 8634112174264247173210) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181492323) (lf 7674737335355692335136) (lf 7181492323) (lf 7181492323))) (node (node (lf 1695903) (lf 1116978478823964700) (lf 1695903) (lf 1695903)) (node (lf 10920688686960707141640) (lf 8855446054063609479208) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 114912724082885) (lf 1103472078994309146) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411765419) (lf 8781587036667273412678) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 117110136283269) (lf 1117019160754192486) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819226795) (lf 8486466143189543338036) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 6272586616372495335436) (lf 14295916739) (lf 14295916739)) (lf 8121147479)) (node (node (lf 120407060603027) (lf 8486466127796380549144) (lf 120407060603027) (lf 120407060603027)) (node (lf 3691421737) (lf 8043735281518988918842) (lf 3691421737) (lf 3691421737)) (node (lf 136903762026649) (lf 8781442895090918227990) (lf 136903762026649) (lf 136903762026649)) (lf 3195157))) (node (node (node (lf 10268844169) (lf 3482023) (lf 10268844169) (lf 10268844169)) (node (lf 55528357404677) (lf 9150638988642703196188) (lf 55528357404677) (lf 55528357404677)) (node (lf 12027736546106338197510) (lf 1103472077786349576) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789605) (lf 7305703380186586021930) (lf 15369789605) (lf 15369789605))) (node (node (lf 11879456909) (lf 963869285364187188) (lf 11879456909) (lf 11879456909)) (node (lf 102816082665643) (lf 9150422824656682041388) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 1103489671851704356) (lf 5436465223) (lf 5436465223)) (lf 15906480301)) (node (node (lf 118208171548823) (lf 8264898033328603856920) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030833321) (lf 9150620987438333214772) (lf 132503030833321) (lf 132503030833321)) (node (lf 1098997070630109380) (lf 7969786150348663422988) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1153058410315284696)) (node (node (lf 88521223397517) (lf 9150620972045170425880) (lf 88521223397517) (lf 88521223397517)) (node (lf 1414164371814629418) (lf 9150539935839179931724) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 794715) (lf 8781587010278994346006) (lf 794715) (lf 794715)) (lf 3260709)))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (node (lf 14966595743) (lf 8412526031313100505116) (lf 14966595743) (lf 14966595743)) (node (lf 516145) (lf 8855419056655101018196) (lf 516145) (lf 516145)) (node (lf 15101321375) (lf 7969849208440028119066) (lf 15101321375) (lf 15101321375))) (node (node (lf 95118293049477) (lf 810731505138958360) (lf 95118293049477) (lf 95118293049477)) (node (lf 8412526040113556504708) (lf 8043600163634562908200) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1777873) (lf 1103489670241091596) (lf 1777873) (lf 1777873)) (node (lf 131407143297191) (lf 8191246178216592326704) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161240211) (lf 981896878281670732) (lf 14161240211) (lf 14161240211)) (node (lf 1351106279510409228) (lf 8264961099116549947444) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62128917192781) (lf 1103500669115629636) (lf 62128917192781) (lf 62128917192781)) (lf 62129856716849)) (node (node (lf 5972893717) (lf 9150395792063801491480) (lf 5972893717) (lf 5972893717)) (node (lf 12550824083) (lf 9150539923744552026166) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 8781532965983954173972) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105593))) (node (node (node (lf 4630683653) (lf 3211601) (lf 4630683653) (lf 4630683653)) (node (lf 88521223381137) (lf 9150422815860589019164) (lf 88521223381137) (lf 88521223381137)) (node (lf 15235375299) (lf 8855446079352376918102) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490593) (lf 7231916398394055458848) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1187979) (lf 1116976278524854283) (lf 1187979) (lf 1187979)) (node (lf 8486322024707362447494) (lf 8486457129393218813992) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 129207314768067) (lf 1103496267847827476) (lf 129207314768067) (lf 129207314768067)) (node (lf 16712081577) (lf 7674737355146901635140) (lf 16712081577) (lf 16712081577))) (node (node (lf 99516339626131) (lf 1117010364392734806) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449485359) (lf 9150503893848021368884) (lf 7449485359) (lf 7449485359)) (node (lf 132505178579089) (lf 7969669054559328321544) (lf 132505178579089) (lf 132505178579089)) (lf 2023635)) (node (node (lf 972861642219094152) (lf 9150503878454858579992) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015642841239) (lf 8855446061760190873654) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441764505) (lf 7969714098252183502870) (lf 119311441764505) (lf 119311441764505)) (lf 3260681))) (node (node (node (lf 1237127) (lf 3457383) (lf 1237127) (lf 1237127)) (node (lf 15235063971) (lf 9150548916650155622428) (lf 15235063971) (lf 15235063971)) (node (lf 15369609413) (lf 9150612004428334268512) (lf 15369609413) (lf 15369609413)) (node (lf 15369789603) (lf 7969930276531855818784) (lf 15369789603) (lf 15369789603))) (node (node (lf 1140957193) (lf 1008898684568207400) (lf 1140957193) (lf 1140957193)) (node (lf 97318121824393) (lf 9150638995239772962856) (lf 97318121824393) (lf 97318121824393)) (node (lf 112713566560397) (lf 1103472079396962336) (lf 112713566560397) (lf 112713566560397)) (node (lf 1071986469458493610) (lf 8191291228506517274698) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7822230218758660702340) (lf 6346382606463792283672) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040583343) (lf 8265123228703135580212) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 8781343810401557757964) (lf 14430134419) (lf 14430134419)) (lf 7986667575)) (node (node (lf 120409073868947) (lf 8265123213309972791320) (lf 120409073868947) (lf 120409073868947)) (node (lf 991287) (lf 8265123232001670463546) (lf 991287) (lf 991287)) (node (lf 16711884953) (lf 7969849206241004863510) (lf 16711884953) (lf 16711884953)) (lf 3227927))) (node (node (node (lf 106507) (lf 3539315) (lf 106507) (lf 106507)) (node (lf 125905424130211) (lf 8264916056523206393896) (lf 125905424130211) (lf 125905424130211)) (node (lf 14430036163) (lf 1103486371437723656) (lf 14430036163) (lf 14430036163)) (node (lf 15369543845) (lf 7674728333653995716650) (lf 15369543845) (lf 15369543845))) (node (node (lf 11879587985) (lf 1026919680415924276) (lf 11879587985) (lf 11879587985)) (node (lf 129205167038635) (lf 8265096202707324796972) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989323) (lf 1103500666968145956) (lf 6375989323) (lf 6375989323)) (lf 13503521126143666798638)) (node (node (lf 118209782210711) (lf 7822194189957278826520) (lf 118209782210711) (lf 118209782210711)) (node (lf 8855234388183685070992) (lf 8264979114614571089974) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1098997070629994644) (lf 8191291194421656813580) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 17181868268)) (node (node (lf 87971467575444) (lf 6715371533333206204444) (lf 87971467575444) (lf 87971467575444)) (node (lf 105015911211163) (lf 9150566957436944203852) (lf 105015911211163) (lf 105015911211163)) (node (lf 794709) (lf 7010483408616565243930) (lf 794709) (lf 794709)) (lf 3408169))))) (node (node (node (node (node (lf 155659) (lf 3457325) (lf 155659) (lf 155659)) (node (lf 2214846491) (lf 9150341751067296202780) (lf 2214846491) (lf 2214846491)) (node (lf 102816283967642) (lf 8043744303011894837332) (lf 102816283967642) (lf 102816283967642)) (node (lf 630813) (lf 8781370839695903424538) (lf 630813) (lf 630813))) (node (node (lf 1269899) (lf 3449251) (lf 1269899) (lf 1269899)) (node (lf 95119098552453) (lf 7896017203845363302440) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486466157489704943750) (lf 1103500665089097736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911075) (lf 7969903260431649685546) (lf 16040911075) (lf 16040911075))) (node (node (lf 1543675923) (lf 954863185621057590) (lf 1543675923) (lf 1543675923)) (node (lf 6862972516324592599178) (lf 8265123224305089069100) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448523) (lf 1103489672254357546) (lf 14027448523) (lf 14027448523)) (lf 132507192090799)) (node (node (lf 7896026205551422750854) (lf 6715425574329711493144) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691421747) (lf 8265060179407863906358) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 7010438369321756573716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17248936127))) (node (node (node (lf 1597579) (lf 3260741) (lf 1597579) (lf 1597579)) (node (lf 14966579351) (lf 7822239228152575868956) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 8855446078252865290324) (lf 1597507) (lf 1597507)) (node (lf 14967070879) (lf 7674737332057157451802) (lf 14967070879) (lf 14967070879))) (node (node (lf 7526974222789667537028) (lf 954846692946640920) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 88859811120685952419553286) (lf 7822257249148155150376) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979623499) (lf 1103503963892465676) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974503) (lf 8191327243009885143088) (lf 1974503) (lf 1974503))) (node (node (lf 46731190542357) (lf 963886877818667092) (lf 46731190542357) (lf 46731190542357)) (node (lf 130303739125925) (lf 9150404814656219037748) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396716473473078771728) (lf 1103503968053215306) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 132507192107217)) (node (node (lf 84122774184073) (lf 8264961083723387158552) (lf 84122774184073) (lf 84122774184073)) (node (lf 134152566751396) (lf 8855401025763917086774) (lf 134152566751396) (lf 134152566751396)) (node (lf 66526963769431) (lf 8781623037976501747732) (lf 66526963769431) (lf 66526963769431)) (lf 17248952545))) (node (node (node (lf 11074117765) (lf 3375445) (lf 11074117765) (lf 11074117765)) (node (lf 1008894837821505688) (lf 8486421093999130017820) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 11953868503918561476612) (lf 8412724223781565628506) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1153045214564843680) (lf 8781442900588476366880) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1302667) (lf 819740903416971292) (lf 1302667) (lf 1302667)) (node (lf 22542605918217) (lf 8265105207707556298792) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478159274122) (lf 1103472078725873686) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030076604459) (lf 8781587035567761784900) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117108525703317) (lf 1035947770391609434) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468967) (lf 8486457135990288580660) (lf 7449468967) (lf 7449468967)) (node (lf 8855446076609906966672) (lf 7969759126551875895304) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1108019663920054450)) (node (node (lf 85231410240267290920763402) (lf 8486457120597125791768) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855784546461073558) (lf 9150611981338590085174) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564384921) (lf 7010555464011580047382) (lf 14564384921) (lf 14564384921)) (lf 3326221))) (node (node (node (lf 9739988966106397196292) (lf 3162479) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15235113123) (lf 9150566931048665137180) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 9150639028225121796196) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772442787) (lf 7969741127546529169444) (lf 15772442787) (lf 15772442787))) (node (node (lf 3288473609) (lf 1116987274648551468) (lf 3288473609) (lf 3288473609)) (node (lf 11342749833) (lf 8412526040109193527340) (lf 11342749833) (lf 11342749833)) (node (lf 1062963875027697860) (lf 1103496268653133856) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906726093) (lf 8781650092559614853200) (lf 15906726093) (lf 15906726093))) (node (node (lf 84022336846697872777953286) (lf 8264843990133075312664) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695672361) (lf 8486511179185817124916) (lf 62125695672361) (lf 62125695672361)) (node (lf 5973385237) (lf 8781370831999322030092) (lf 5973385237) (lf 5973385237)) (lf 2023639)) (node (node (lf 8043618172539877081226) (lf 8634085116382599184408) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3557105689) (lf 9150639005135377612858) (lf 3557105689) (lf 3557105689)) (node (lf 122610245066907) (lf 7674728322658879438870) (lf 122610245066907) (lf 122610245066907)) (lf 3195163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228112411) (lf 8043555121041219354652) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309471) (lf 8634040113371674230868) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025195735) (lf 7969759136447480545306) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (node (lf 125906229502117) (lf 8486313014205142695976) (lf 125906229502117) (lf 125906229502117)) (node (lf 1777863) (lf 1103464381473275916) (lf 1777863) (lf 1777863)) (node (lf 16040911047) (lf 7305766433879904206896) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403094675) (lf 1008906381418037302) (lf 10403094675) (lf 10403094675)) (node (lf 8633913991695749628042) (lf 9150593961442522431532) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966972619) (lf 1103496269726875696) (lf 14966972619) (lf 14966972619)) (lf 16040943847)) (node (node (lf 2214797335) (lf 7896017195049270280216) (lf 2214797335) (lf 2214797335)) (node (lf 12550840499) (lf 7896161326730020814902) (lf 12550840499) (lf 12550840499)) (node (lf 118211661586583) (lf 7010555462912068419604) (lf 118211661586583) (lf 118211661586583)) (lf 16577716415))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2214830105) (lf 8486322014807327686684) (lf 2214830105) (lf 2214830105)) (node (lf 13624713411) (lf 8634112170965712289876) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 7674755346455666966554) (lf 1843297) (lf 1843297))) (node (node (lf 139275) (lf 981868290979348504) (lf 139275) (lf 139275)) (node (lf 127005875314855) (lf 8043699242826365239336) (lf 127005875314855) (lf 127005875314855)) (node (lf 113813212455107) (lf 1103469879568367636) (lf 113813212455107) (lf 113813212455107)) (node (lf 16712081637) (lf 8781532989073698357310) (lf 16712081637) (lf 16712081637))) (node (node (lf 46732801122309) (lf 1008922874092453972) (lf 46732801122309) (lf 46732801122309)) (node (lf 1062946280693907620) (lf 9150422829054728552500) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16174948559) (lf 1103512764549021776) (lf 16174948559) (lf 16174948559)) (lf 9445818464107209818288)) (node (node (lf 119307280507017) (lf 9150404799263056248856) (lf 119307280507017) (lf 119307280507017)) (node (lf 1499191) (lf 8486484158687564480566) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 7674539171474529533974) (lf 53332287332377) (lf 53332287332377)) (lf 3252619))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 1335331) (lf 8412670146501176623132) (lf 1335331) (lf 1335331)) (node (lf 13758931139) (lf 9150593986731289870426) (lf 13758931139) (lf 13758931139)) (node (lf 7181475939) (lf 7453367399271520305184) (lf 7181475939) (lf 7181475939))) (node (node (lf 1433735) (lf 1026906486276390940) (lf 1433735) (lf 1433735)) (node (lf 26940786647049) (lf 8412724196293774934056) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 1103486372377247766) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900137643) (lf 8781560015069509140550) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 99516339626117) (lf 1117015862219309152) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819243183) (lf 8043744285419708792884) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 7305586270103599759372) (lf 6107619411) (lf 6107619411)) (lf 2007221)) (node (node (lf 102815008792731) (lf 8043744270026546003992) (lf 102815008792731) (lf 102815008792731)) (node (lf 1107989974220062870) (lf 9150666024534118629430) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622493337) (lf 7674638250666331865110) (lf 123709622493337) (lf 123709622493337)) (lf 3260687))) (node (node (node (lf 10268778629) (lf 3408241) (lf 10268778629) (lf 10268778629)) (node (lf 55528357437477) (lf 8855446047466539712540) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172895966150788) (lf 1103464381204840456) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 195719848542244) (lf 8781442903887011250214) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 5436219409) (lf 918833289358835764) (lf 5436219409) (lf 5436219409)) (node (lf 58827831877675) (lf 8264961094718503436332) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062963875027648652) (lf 1103475378200330276) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 16175177901)) (node (node (lf 84023517546408279781031942) (lf 6715371531134182948888) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 97318524526761) (lf 8486529193584326639668) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311307530389) (lf 7453250294686092181516) (lf 119311307530389) (lf 119311307530389)) (lf 16577650871)) (node (node (lf 15944730714125) (lf 8634103130781108699160) (lf 15944730714125) (lf 15944730714125)) (node (lf 991257) (lf 8265096220299510841420) (lf 991257) (lf 991257)) (node (lf 122060489244826) (lf 7674755344256643710998) (lf 122060489244826) (lf 122060489244826)) (lf 3244321)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 10805829787) (lf 7822230220953321111580) (lf 10805829787) (lf 10805829787)) (node (lf 12819292335) (lf 8412697198885266473044) (lf 12819292335) (lf 12819292335)) (node (lf 123710025162959) (lf 7305703371390492999706) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 95118293082253) (lf 756688309341978648) (lf 95118293082253) (lf 95118293082253)) (node (lf 8412526040113757855906) (lf 7527091329569755938856) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1777861) (lf 1103473177566429196) (lf 1777861) (lf 1777861)) (node (lf 15503777959) (lf 8781532981377116962864) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013723795) (lf 1053944576715079738) (lf 12013723795) (lf 12013723795)) (node (lf 24741897609229) (lf 7822239241346715402292) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 1103500668712976446) (lf 16040845519) (lf 16040845519)) (lf 16040911023)) (node (node (lf 2214797333) (lf 8486313005409049673752) (lf 2214797333) (lf 2214797333)) (node (lf 12282388643) (lf 8486457137089800208438) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571222) (lf 7969849205141493235732) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140753998954686))) (node (node (node (lf 4630585349) (lf 3244363) (lf 4630585349) (lf 4630585349)) (node (lf 88521357631641) (lf 7822257242551085383708) (lf 88521357631641) (lf 88521357631641)) (node (lf 14161600707) (lf 8265123247394833252438) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 8191327230915257237530) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 647199) (lf 1053925885017407512) (lf 647199) (lf 647199)) (node (lf 6715398561535624495238) (lf 8043735271623384268840) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129206375243971) (lf 1103486372243030036) (lf 129206375243971) (lf 129206375243971)) (node (lf 16711983273) (lf 7969903271426765963326) (lf 16711983273) (lf 16711983273))) (node (node (lf 86321931657363) (lf 981902375839809622) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 8265060178308352278580) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 5903624711100845686792) (lf 14027432081) (lf 14027432081)) (lf 2007251)) (node (node (lf 720660063086346376) (lf 9150422813661565763608) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3691307031) (lf 8412724203990356328502) (lf 3691307031) (lf 3691307031)) (node (lf 123709622509781) (lf 7010483406417541988374) (lf 123709622509781) (lf 123709622509781)) (lf 3178761))) (node (node (node (lf 319495) (lf 3457381) (lf 319495) (lf 319495)) (node (lf 11208532131) (lf 9150539909450900865052) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 9150621008329054142554) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023779) (lf 8781541979780278698016) (lf 15504023779) (lf 15504023779))) (node (node (lf 1695919) (lf 810740300963545128) (lf 1695919) (lf 1695919)) (node (lf 97318121824421) (lf 9150593959243499175976) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306155323595) (lf 1103475377529241626) (lf 130306155323595) (lf 130306155323595)) (node (lf 129207851638955) (lf 8781623065464292442182) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 6641530511650192507012) (lf 1117021359777448042) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 8634040095779488186420) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 7305604284502109274124) (lf 14295916691) (lf 14295916691)) (lf 8121147447)) (node (node (lf 120409073885339) (lf 8634040080386325397528) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120623157) (lf 8265096210403906191418) (lf 8120623157) (lf 8120623157)) (node (lf 16711950553) (lf 7231979443291280621590) (lf 16711950553) (lf 16711950553)) (lf 3277077))) (node (node (node (lf 11342585993) (lf 3539313) (lf 11342585993) (lf 11342585993)) (node (lf 88253503491431971867082756) (lf 9150666010240467468316) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027736550504384708614) (lf 1103473177297993736) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 130307497681061) (lf 7969786166841337839658) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 14026940557) (lf 963869285632622644) (lf 14026940557) (lf 14026940557)) (node (lf 129204361732267) (lf 9150503889449974857772) (lf 129204361732267) (lf 129204361732267)) (node (lf 6376005711) (lf 1103490771363348516) (lf 6376005711) (lf 6376005711)) (lf 8855504637150434525356)) (node (node (lf 118209782161559) (lf 8412471985918548705304) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030833297) (lf 9150639001836842729524) (lf 132503030833297) (lf 132503030833297)) (node (lf 1098997070630109332) (lf 7674737324360576057356) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 2105589)) (node (node (lf 86322065875085) (lf 9150638986443679940632) (lf 86322065875085) (lf 86322065875085)) (node (lf 1414162721943142426) (lf 8265123241897275113548) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 745557) (lf 8191327228716233981974) (lf 745557) (lf 745557)) (lf 3162407)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 10671579287) (lf 8486313007608072929308) (lf 10671579287) (lf 10671579287)) (node (lf 516129) (lf 9150566961834990714964) (lf 516129) (lf 516129)) (node (lf 122610245099727) (lf 7305793443383040573466) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 112710479093893) (lf 819738704125280280) (lf 112710479093893) (lf 112710479093893)) (node (lf 8412526040113757855876) (lf 8264961092519480180776) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1712265) (lf 1103490769752735756) (lf 1712265) (lf 1712265)) (node (lf 9076870067985174806694) (lf 8781541988576371720240) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7748434236364146507923) (lf 1008918476045942860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318390292645) (lf 8412535051706494795828) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843418129) (lf 1103512763743715396) (lf 62127843418129) (lf 62127843418129)) (lf 202317723713616)) (node (node (lf 2214797321) (lf 7527091320773662916632) (lf 2214797321) (lf 2214797321)) (node (lf 1482805) (lf 8043744286519220420662) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 7674737328758622568468) (lf 1777753) (lf 1777753)) (lf 2105585))) (node (node (node (lf 9463472261) (lf 3244369) (lf 9463472261) (lf 9463472261)) (node (lf 123705863938201) (lf 7822338307344378200092) (lf 123705863938201) (lf 123705863938201)) (node (lf 8338874188302428700867) (lf 9150593984532266614870) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709622460577) (lf 7305703374689027883040) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1187975) (lf 1116976279800709144) (lf 1187975) (lf 1187975)) (node (lf 8486322024707295297670) (lf 8634031081983163662376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043708269824413548682) (lf 1103500665894404116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974441) (lf 8781541999571487998020) (lf 1974441) (lf 1974441))) (node (node (lf 117108525670547) (lf 1117010363385823243) (lf 117108525670547) (lf 117108525670547)) (node (lf 3154468903) (lf 7896161325630509187124) (lf 3154468903) (lf 3154468903)) (node (lf 16175079633) (lf 8191029983444245594120) (lf 16175079633) (lf 16175079633)) (lf 2023603)) (node (node (lf 972865490711134344) (lf 7896161310237346398232) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 100617327796375) (lf 9150593966940080570422) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272279) (lf 8191075027137100775446) (lf 15101272279) (lf 15101272279)) (lf 3326217))) (node (node (node (lf 1368199) (lf 3359083) (lf 1368199) (lf 1368199)) (node (lf 11476983971) (lf 8265123215508996046876) (lf 11476983971) (lf 11476983971)) (node (lf 13758931077) (lf 9150621011627589025888) (lf 13758931077) (lf 13758931077)) (node (lf 15772475619) (lf 8191291205416773091360) (lf 15772475619) (lf 15772475619))) (node (node (lf 2214731789) (lf 1026913083346157608) (lf 2214731789) (lf 2214731789)) (node (lf 11879653543) (lf 9150666016837537234984) (lf 11879653543) (lf 11879653543)) (node (lf 130305886871693) (lf 1103475377931894816) (lf 130305886871693) (lf 130305886871693)) (node (lf 1062978719843958954) (lf 8781587038866296668234) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 7822230220957683957892) (lf 6641530511643681980440) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8781505959783715651750) (lf 8486484157588052852788) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 7231844329804901122060) (lf 14698569923) (lf 14698569923)) (lf 2040055)) (node (node (lf 6862900449933387776138) (lf 8412697165899917639704) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120623145) (lf 8412697184591615311930) (lf 8120623145) (lf 8120623145)) (node (lf 9150593986187843240088) (lf 8191210135125922136086) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3277079))) (node (node (node (lf 221195) (lf 3252619) (lf 221195) (lf 221195)) (node (lf 99517413499043) (lf 9150359772062875484200) (lf 99517413499043) (lf 99517413499043)) (node (lf 15503777987) (lf 1103489669972656136) (lf 15503777987) (lf 15503777987)) (node (lf 9003074083391570215076) (lf 8781532978078582079530) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14027071633) (lf 1053941277911760948) (lf 14027071633) (lf 14027071633)) (node (lf 102816082649251) (lf 8412670155297269645356) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449731147) (lf 1103503965503078436) (lf 7449731147) (lf 7449731147)) (lf 13503521126143398363182)) (node (node (lf 6715326495144419672198) (lf 7895981166252251250712) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1080961229026328720) (lf 9150422830154240180278) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232775721031) (lf 8781587004781436207116) (lf 52232775721031) (lf 52232775721031)) (lf 17249001711)) (node (node (lf 87971467575436) (lf 7527028272577902870556) (lf 87971467575436) (lf 87971467575436)) (node (lf 102816351084699) (lf 8412724216084984234060) (lf 102816351084699) (lf 102816351084699)) (node (lf 794701) (lf 7305631313796454940698) (lf 794701) (lf 794701)) (lf 3162411))))) (node (node (node (node (node (lf 548875) (lf 3522861) (lf 548875) (lf 548875)) (node (lf 2214846487) (lf 6641602571436743295004) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 8265105231896812109908) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 6494019610548032061466) (lf 1826911) (lf 1826911))) (node (node (lf 1400971) (lf 3473785) (lf 1400971) (lf 1400971)) (node (lf 99517145063557) (lf 8043591156435308150824) (lf 99517145063557) (lf 99517145063557)) (node (lf 14027382981) (lf 1103503963624030216) (lf 14027382981) (lf 14027382981)) (node (lf 15504007367) (lf 7969930282029413957674) (lf 15504007367) (lf 15504007367))) (node (node (lf 1812111379) (lf 981884783385329718) (lf 1812111379) (lf 1812111379)) (node (lf 8633859947400709554314) (lf 8412697176895033917484) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966989007) (lf 1103492970789290026) (lf 14966989007) (lf 14966989007)) (lf 16175194343)) (node (node (lf 1253401) (lf 6862999526919656341528) (lf 1253401) (lf 1253401)) (node (lf 3959857203) (lf 8412634131997808754742) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748119) (lf 7969669061156398088212) (lf 119311441748119) (lf 119311441748119)) (lf 17248805055))) (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (node (lf 14966841503) (lf 8043600157037493141532) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 9150593983432754987092) (lf 4765294659) (lf 4765294659)) (node (lf 14967038159) (lf 7969885237237047148570) (lf 14967038159) (lf 14967038159))) (node (node (lf 7527046280383705464964) (lf 954846693215076376) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 88859811120685952352403462) (lf 8264979106917989695528) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 1103512759985618956) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040039) (lf 8781623053369664536624) (lf 2040039) (lf 2040039))) (node (node (lf 46732801155093) (lf 981901276059746388) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318390243469) (lf 7822257255745224917044) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448525) (lf 1103512764146368586) (lf 14027448525) (lf 14027448525)) (lf 16175194289)) (node (node (lf 119307280507029) (lf 8412535036313332006936) (lf 119307280507029) (lf 119307280507029)) (node (lf 134152566751380) (lf 9150548930943806783542) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332287348761) (lf 5903651740395191353366) (lf 53332287348761) (lf 53332287348761)) (lf 3162371))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (node (lf 1008894837821505680) (lf 9150503880653881835548) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 11953940561512599404548) (lf 8486511200076538052698) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1153045214162190496) (lf 7674701306558673305632) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 1433739) (lf 954848892238331932) (lf 1433739) (lf 1433739)) (node (lf 3288670247) (lf 9150548923247225389096) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 1103473178237517846) (lf 1679437) (lf 1679437)) (node (lf 1630363545429098570) (lf 8781623064364780814404) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 99516071190661) (lf 1117012563415990362) (lf 99516071190661) (lf 99516071190661)) (node (lf 7449600047) (lf 8634031088580233429044) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 7969786148149640167432) (lf 1728595) (lf 1728595)) (lf 2040053)) (node (node (lf 85232590831888008332066826) (lf 8634031073187070640152) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1107989974220161190) (lf 8634112154473037873206) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136903762043033) (lf 7231916392896497319958) (lf 136903762043033) (lf 136903762043033)) (lf 3162383))) (node (node (node (lf 9740061023700435124228) (lf 3285391) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8338730055520019054755) (lf 8412724189696705167388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289221) (lf 9150666049822886068324) (lf 117111747289221) (lf 117111747289221)) (node (lf 8634112179769926238370) (lf 7969759141945038684196) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 5435957257) (lf 1116987274916986924) (lf 5435957257) (lf 5435957257)) (node (lf 11879653513) (lf 9150395803058917769260) (lf 11879653513) (lf 11879653513)) (node (lf 936861435992506508) (lf 1103500666699710496) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15906726061) (lf 8781650096957661364312) (lf 15906726061) (lf 15906726061))) (node (node (lf 84023517438318590189256710) (lf 8412417942723020161048) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7583703085) (lf 8634085131775761973300) (lf 7583703085) (lf 7583703085)) (node (lf 48933972254741) (lf 7969732107153134878732) (lf 48933972254741) (lf 48933972254741)) (lf 2023607)) (node (node (lf 1286173) (lf 8855446045267516456984) (lf 1286173) (lf 1286173)) (node (lf 8120606761) (lf 9150666026733141884986) (lf 8120606761) (lf 8120606761)) (node (lf 122610245001371) (lf 7453376400973216923670) (lf 122610245001371) (lf 122610245001371)) (lf 3244315)))) (node (node (node (node (lf 1106053) (lf 3473723) (lf 1106053) (lf 1106053)) (node (lf 6375596059) (lf 9150359765465805717532) (lf 6375596059) (lf 6375596059)) (node (lf 12819325111) (lf 8855401042256591503444) (lf 12819325111) (lf 12819325111)) (node (lf 123710025195727) (lf 8191120065332397817882) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125905692565637) (lf 8633886966795087544360) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630345) (lf 1103466580496564236) (lf 1630345) (lf 1630345)) (node (lf 16040911015) (lf 7674701315354766327856) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 1053942377423388726) (lf 12013707411) (lf 12013707411)) (node (lf 1417261) (lf 9150611975841031946284) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 1103500667773452336) (lf 16040714443) (lf 16040714443)) (lf 16040943823)) (node (node (lf 48930482233367) (lf 8043591147639215128600) (lf 48930482233367) (lf 48930482233367)) (node (lf 12148170915) (lf 8043735279319965663286) (lf 12148170915) (lf 12148170915)) (node (lf 122609976533143) (lf 7231916391796985692180) (lf 122609976533143) (lf 122609976533143)) (lf 16040845503))) (node (node (node (lf 872488965) (lf 3293511) (lf 872488965) (lf 872488965)) (node (lf 6509830173) (lf 8633895967397272535068) (lf 6509830173) (lf 6509830173)) (node (lf 14161584323) (lf 9150621005030519259220) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018385) (lf 7969930273233320935450) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 385041) (lf 1008889888475185176) (lf 385041) (lf 385041)) (node (lf 100617059360931) (lf 8265060171711282511912) (lf 100617059360931) (lf 100617059360931)) (node (lf 120410416455883) (lf 1103472078591655956) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974501) (lf 7674737351848366751806) (lf 1974501) (lf 1974501))) (node (node (lf 83417800140907063963435012) (lf 1117009264881107028) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1062946280693907596) (lf 7822338320538517733428) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132506252353743) (lf 1103503968992739416) (lf 132506252353743) (lf 132506252353743)) (lf 1666396739890462770)) (node (node (lf 88520954912905) (lf 7822257240352062128152) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691405351) (lf 8634058111277509328950) (lf 3691405351) (lf 3691405351)) (node (lf 66526426865689) (lf 8781343815899115896854) (lf 66526426865689) (lf 66526426865689)) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 3375461) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2617548835) (lf 8486457122796149047324) (lf 2617548835) (lf 2617548835)) (node (lf 14295802051) (lf 8855464095949909688410) (lf 14295802051) (lf 14295802051)) (node (lf 6778806339) (lf 7674728328156437577760) (lf 6778806339) (lf 6778806339))) (node (node (lf 1695879) (lf 1035913685531148316) (lf 1695879) (lf 1695879)) (node (lf 2751766537) (lf 8486511172588747358248) (lf 2751766537) (lf 2751766537)) (node (lf 44535388872717) (lf 1103500666028621846) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962059) (lf 7969930297422576746566) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117108525670533) (lf 1117018061242564708) (lf 117108525670533) (lf 117108525670533)) (node (lf 16040468655) (lf 8265105214304626065460) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 7453160222693544607756) (lf 14430150867) (lf 14430150867)) (lf 2023543)) (node (node (lf 120407194837147) (lf 8265105198911463276568) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653868811560468630) (lf 9150503897146556252218) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885013) (lf 7969786155846221561878) (lf 16711885013) (lf 16711885013)) (lf 3326223))) (node (node (node (lf 11342520453) (lf 3441009) (lf 11342520453) (lf 11342520453)) (node (lf 55528894308389) (lf 9150593952646429409308) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 1103466580228128776) (lf 1630279) (lf 1630279)) (node (lf 1603336999258325028) (lf 7969849215037097885734) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 9731940489) (lf 954862086109429812) (lf 9731940489) (lf 9731940489)) (node (lf 90068884478223274941366282) (lf 8412535047308448284716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1103478676735262756) (lf 1695823) (lf 1695823)) (lf 15906676941)) (node (node (lf 100615582834835) (lf 7822176175558769311768) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030849709) (lf 8855464075059188760628) (lf 132503030849709) (lf 132503030849709)) (node (lf 117112149942421) (lf 7969759128750899150860) (lf 117112149942421) (lf 117112149942421)) (lf 2039929)) (node (node (lf 18143888187405) (lf 8855464059666025971736) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 8412670172889455689804) (lf 1531963) (lf 1531963)) (node (lf 122060489179290) (lf 7969903249436533407766) (lf 122060489179290) (lf 122060489179290)) (lf 3277089)))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 1597573) (lf 1597573)) (node (lf 10805829783) (lf 8043591149838238384156) (lf 10805829783) (lf 10805829783)) (node (lf 12819292319) (lf 8486484175180238897236) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 7674638252865355120666) (lf 15101321431) (lf 15101321431))) (node (node (lf 112710479126669) (lf 774702708119928856) (lf 112710479126669) (lf 112710479126669)) (node (lf 8412490009117514285188) (lf 7822239234749645635624) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564237449) (lf 1103475376589717516) (lf 14564237449) (lf 14564237449)) (node (lf 131407143526567) (lf 7674737344151785357360) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14161207443) (lf 1116994971498381370) (lf 14161207443) (lf 14161207443)) (node (lf 26941055082509) (lf 7896026217641687826484) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297862) (lf 1103492972534120516) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8855513644349823500462)) (node (node (lf 1677893641) (lf 8633886957998994522136) (lf 1677893641) (lf 1677893641)) (node (lf 12282388627) (lf 8634031089679745056822) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 8781505944386189901844) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140753462083774))) (node (node (node (lf 4630618117) (lf 3342667) (lf 4630618117) (lf 4630618117)) (node (lf 123705863954589) (lf 8043618171436002656284) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235342531) (lf 8486484176279750525014) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179297) (lf 8781623041275036631066) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 647215) (lf 1116976278524854279) (lf 647215) (lf 647215)) (node (lf 8486285992611741450374) (lf 8265096200508301541416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129207314784459) (lf 1103489670777962516) (lf 129207314784459) (lf 129207314784459)) (node (lf 1876137) (lf 8781587032269226901566) (lf 1876137) (lf 1876137))) (node (node (lf 99516071190675) (lf 1008923973335646294) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 8412634130898297126964) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353741) (lf 7969660047360073564168) (lf 132506252353741) (lf 132506252353741)) (lf 2007219)) (node (node (lf 7969714099905612644488) (lf 7822338305145354944536) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 7986405399) (lf 8486511180285328752694) (lf 7986405399) (lf 7986405399)) (node (lf 14564384981) (lf 7305631311597431685142) (lf 14564384981) (lf 14564384981)) (lf 3211529))) (node (node (node (lf 581639) (lf 3539301) (lf 581639) (lf 581639)) (node (lf 11476967587) (lf 8043744272225569259548) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182403) (lf 9150639022727563657306) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772459235) (lf 7674755349754201849888) (lf 15772459235) (lf 15772459235))) (node (node (lf 7600842271574581133446) (lf 810740301231980584) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 92919941079177) (lf 9150611973642008690728) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082829) (lf 1103496268250480666) (lf 114912724082829) (lf 114912724082829)) (node (lf 1071986469458690250) (lf 8781650087062056714310) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 7822122132367603810436) (lf 1117024658312331376) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226791) (lf 8855401024664405458996) (lf 12819226791) (lf 12819226791)) (node (lf 14698602707) (lf 7453178237092054122508) (lf 14698602707) (lf 14698602707)) (lf 7986798679)) (node (node (lf 102815008776339) (lf 8855401009271242670104) (lf 102815008776339) (lf 102815008776339)) (node (lf 450601) (lf 8412670162993851039802) (lf 450601) (lf 450601)) (node (lf 15101272217) (lf 7305766419586253045782) (lf 15101272217) (lf 15101272217)) (lf 3162391))) (node (node (node (lf 11342651529) (lf 3359091) (lf 11342651529) (lf 11342651529)) (node (lf 95119098552483) (lf 6641602578033813061672) (lf 95119098552483) (lf 95119098552483)) (node (lf 12027736550504854511622) (lf 1103475376321282056) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 125909316706469) (lf 7969849217236121141290) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10805715081) (lf 1008905281637974068) (lf 10805715081) (lf 10805715081)) (node (lf 102815948431523) (lf 7896161321232462676012) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 1103492970386636836) (lf 7449747535) (lf 7449747535)) (lf 1957999)) (node (node (lf 100615985488019) (lf 9150341748868272947224) (lf 100615985488019) (lf 100615985488019)) (node (lf 797232803100295312) (lf 9150666023434607001652) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9002984002601856041108) (lf 8781541968785162420236) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2105581)) (node (node (lf 88521223348365) (lf 9150666008041444212760) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911276715) (lf 8412697194487219961932) (lf 105015911276715) (lf 105015911276715)) (node (lf 745549) (lf 8781650060673777647638) (lf 745549) (lf 745549)) (lf 3260711)))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 1597575) (lf 1597575)) (node (lf 12819095707) (lf 8633886960198017777692) (lf 12819095707) (lf 12819095707)) (node (lf 4228259873) (lf 8412724220483030745172) (lf 4228259873) (lf 4228259873)) (node (lf 14967070935) (lf 7674728324857902694426) (lf 14967070935) (lf 14967070935))) (node (node (lf 112711552835717) (lf 819738704393715736) (lf 112711552835717) (lf 112711552835717)) (node (lf 1368103) (lf 8412535045109425029160) (lf 1368103) (lf 1368103)) (node (lf 1777801) (lf 1103492968776024076) (lf 1777801) (lf 1777801)) (node (lf 16175128805) (lf 7969903263730184568880) (lf 16175128805) (lf 16175128805))) (node (node (lf 1220629) (lf 1117004866834595916) (lf 1220629) (lf 1220629)) (node (lf 97318390292621) (lf 8486322028001467220020) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192721) (lf 1103500669249847366) (lf 62128917192721) (lf 62128917192721)) (lf 202317723713584)) (node (node (lf 5972959257) (lf 7822239225953552613400) (lf 5972959257) (lf 5972959257)) (node (lf 3557072917) (lf 8265105215404137693238) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348821) (lf 8781541973183208931348) (lf 53332287348821) (lf 53332287348821)) (lf 2105569))) (node (node (node (lf 10000343173) (lf 3260753) (lf 10000343173) (lf 10000343173)) (node (lf 123705863938193) (lf 8043699236229295472668) (lf 123705863938193) (lf 123705863938193)) (node (lf 1613893) (lf 8486529212276024311894) (lf 1613893) (lf 1613893)) (node (lf 1153045214564909264) (lf 7674638256163890004000) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1302673) (lf 810733703893778460) (lf 1302673) (lf 1302673)) (node (lf 1384489) (lf 8855392010868080934952) (lf 1384489) (lf 1384489)) (node (lf 8634004080183119200394) (lf 1103503964429336596) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2039977) (lf 7969903274725300846660) (lf 2039977) (lf 2039977))) (node (node (lf 117110136283283) (lf 1117010364661170262) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243499) (lf 8043735278220454035508) (lf 4228243499) (lf 4228243499)) (node (lf 15101206673) (lf 7969714090555602108424) (lf 15101206673) (lf 15101206673)) (lf 1859795)) (node (node (lf 972865490711117960) (lf 8043735262827291246616) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015642742935) (lf 8486529194683838267446) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930391) (lf 8781370837496880168982) (lf 136904298930391) (lf 136904298930391)) (lf 3178765))) (node (node (node (lf 1630343) (lf 3391851) (lf 1630343) (lf 1630343)) (node (lf 12013854883) (lf 8412697168098940895260) (lf 12013854883) (lf 12013854883)) (node (lf 15369674949) (lf 9150639026026098540640) (lf 15369674949) (lf 15369674949)) (node (lf 15504007363) (lf 8781587015776552484896) (lf 15504007363) (lf 15504007363))) (node (node (lf 3288473613) (lf 1080956277062172683) (lf 3288473613) (lf 3288473613)) (node (lf 11342766217) (lf 7822230229749414133804) (lf 11342766217) (lf 11342766217)) (node (lf 130306155323589) (lf 1103489671583268896) (lf 130306155323589) (lf 130306155323589)) (node (lf 1071985919098699946) (lf 8781623067663315697738) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7822230220957885309060) (lf 6715317487938654404632) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1450033) (lf 8634058110177997701172) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 7453205258689818394636) (lf 14698569875) (lf 14698569875)) (lf 16712130775)) (node (node (lf 8043492070650799079562) (lf 8855419023669752184856) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 434217) (lf 9150593969139103825978) (lf 434217) (lf 434217)) (node (lf 1794139) (lf 8781505945485701529622) (lf 1794139) (lf 1794139)) (lf 3293463))) (node (node (node (lf 352267) (lf 3375481) (lf 352267) (lf 352267)) (node (lf 125905692565667) (lf 6715425583125804515368) (lf 125905692565667) (lf 125905692565667)) (node (lf 14430101703) (lf 1103490769484300296) (lf 14430101703) (lf 14430101703)) (node (lf 1892455) (lf 7674737340853250474026) (lf 1892455) (lf 1892455))) (node (node (lf 14027202705) (lf 1053941278180196404) (lf 14027202705) (lf 14027202705)) (node (lf 129204361715875) (lf 9150539918246993887276) (lf 129204361715875) (lf 129204361715875)) (node (lf 6375989319) (lf 1103512761596231716) (lf 6375989319) (lf 6375989319)) (lf 132507192090855)) (node (node (lf 7895918115861830975622) (lf 8264916047727113371672) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1080961229026295952) (lf 7822338321638029361206) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52232775720983) (lf 8781623033578455236620) (lf 52232775720983) (lf 52232775720983)) (lf 17249001695)) (node (node (lf 86321998758028) (lf 7822176177757792567324) (lf 86321998758028) (lf 86321998758028)) (node (lf 104466155454634) (lf 9150593979034708475980) (lf 104466155454634) (lf 104466155454634)) (node (lf 794653) (lf 7674566195271317061658) (lf 794653) (lf 794653)) (lf 3375405))))))
set_option maxRecDepth 524288 in
private def p30604 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x219240dc81d1035204640e8810900f2074403485d90e6218a42dc87310b5215643988548f5722443d548439122217240ac8151085213642688689097219c42547ef90ce1fba006c88d0019208644688208fe322343f8472f90f61cba3d5c8770e5d00363d5800c8f4f1e9c0064f6b80aa3daa7bcc10900a63de27f3c2051fcd3fbe077803d104d16e63af85b89e67021c7994f2f810e3cba798c0871e6112f604484bc8157020c05540a78106029a1d4c74d07510ad602e82b4897f022425f44c38112130a15ec05d05790ae602e82b8856f017415b42bb80ba0aea186c08706190c160438304860f021c1834309810e0c22781c0871e050c2e043830a8aeb1d2c2ba417d80b605f20c1c05b0305061602d8184814b020c05240a38106028a054c0830151060602d818082ff016c0bf467d8e9219f22bdc74b0af515de3a585768ae71d2c2b945798e9615e21d3c74d074d0eae3a683aa874b1d341d24ef5810a3bd20efc08503bd077604281dc83c702140f14f218e9a3c82776c05d1dd93fb63cf877a9fd70d6c7c94fe98d6e0a4a3fbc21700b6068c3fb4fe780fa041c0f481c49fcb198c016435d8e220d72402c87310093f8e0788242890b017c2424fe18e021e743cb4813909a204a41bc815106d3c9e0208f2680f300fc03c47e391161f8a7efc105031205927eec10d00592b8657083e316113f6e02e83590d1e0aea7ecc21701ad3f5e015846c9fab05bc08e4fd384aa0a5a7e8c4830b2d3f3e07c82db06960dfa782c0871e093e563558f949f9b175c3234fcb81fe3f2628380d68f7f1efc0494fc78a7a191a7e2c5bd049101e60d280788fab219c3ea4fc38e36148a7e0c7ad0f693efe2eb863e895710ac2554f6b867a3daa419c88d10653ef6043834901ad130604484c09ee70dd406b40b981723dcc0b344c5811213127ddc05d0696035a7dcc53501ad019603284c49f6f00bc0494f8189e201447c04fb580a211ca3e3c0b90f8e222c41c852280cb007c06b400380a2000c03247cf8f9e02e2255c6c509553c363198f0c9f671f1c05c406b80a201aa7d8c0b90f8e222c3da806690f3223c43c872e9f5f0144162803300c53eb602880649f57014401a806490fb18cc29247e78fb61f9a411c87d10453ea612b832e9063205441847e9902621343f447bf8f7e02e23e4c3f101721f240e24f0d8172149478687c69f4f03cc1bb4fa5809209541494fa180a2036c7d04fa3817e0dda7d0c08f00ca3e7e3dc87c29ec701747b14f9d81e60c9c1bb4f89810603cc1938f889f37166c0d585909efb02fc0658f7c9f33120c2cd4f6386963d8a441c88511053e5e15583c6902f0ab41e3480d902e20327b3c0f11ecd3e5607b81a900f13e4e28480d69f0b03bc7c247fd91161ff27c8c22701ad3e3e1298681054d1ee643e87b89f1b22444064f8b81fa18f412447c1911a1f027b8c72f1ee2213a7c4c04501453e1e10281eb017202443dfc7c711161efa7c2c083007a028a3e5c7cb01713e0e05c84730f9620ae43e882a9f0310ac2394f7f82121f327bec03f00f13dee28280d68f9b1f3405c47db90fa1f6a7b9c7db10fa1f2a3e6c7cd0d2205927b3c08303ee3d9a3ebc88b0fad3da605c8f690f691fd67b987f49ef3082c0b24f7791161fd2413c05900f11f9644687e48f5b222c41347a989e6015c10780b90f8e1f2c3d487ad107220ac290860908e11f263f2888d0f91078604281e08fef042c0be47dd8fba219c3fb4f758fae3dce44587b48fa722343e94f71912221da14ec08705393c6e0448f1a9edf09443fcc39f007209d23d7c7af0ff13db61ab83ca90bf223c42f429d86a60c2214ac295002a0a727b5c25305453da644587c69ecf010c0514f6580ba0d5c7b1c255056921c602e835704aa0ada3d8c7b110e13d8600b802b05253d7e28c84e483cb02140f24f5d8f3a1c1c3c947738e9611642b945b98e9616e43b9425f84be09843a24f5b8e961dea7acc17507953d5e04b84ec9eab050c423c74d1ea91ece42387b310fe1dc27aac38b074d3d4e0dd848f0b2d2b961f18ae49ea33c7401648178f66205a7a7c045052d3d360a18747071a0e9a7a5c23b1e9305140fd4f478e96153c2dd81450ae93d163a5838d02960e9a7a1c7470ee53d063ae87929e7f03ec1bb4f3d9122211a79dc40108060e641834f398e8a3cde01380290ccd3cd604b823f03f93cce1328355060d3cc61a983049e5f0d441834f2d8dde11942724f2b8dca12dc272425984b2095c2024f2988021014043825706a60c1a793c05901f20b8403c459988661662792c0890a1610cc2624f23905a1a4643387dc8d0f1a1c34887449e430e341d24f1f8192033c0164f1d84b2096c3a24f1b8a1a131278cc51501ad3c5e08885609e2b086c3154f138216055a125c0bd0196091a122c24b017e0912788c7470eba1dca787c0fb06f93c3644588389e1704dc13e802c8b33022428584bc8b27166439d85929e1315642ad87430e6a0e94783c291050200b2782c35506113c0e12e83049e032204428c88f10a13bfe39a8efd8de61dea77dc7430e760ab41e54ef98e861cec10e821f07913bde295853f01ad3bd608d81de98773bd461285a118753bd62d285ab181d3bce2a9855500593bc61b387209ddf0e2420483f29ddb09741a882bc9dd70f6c1f58a9d0b4a2a62774c3670631) (ReplayFast.packedGroup 6 0x4546374877aa29f17442ba514d80ee06f28a3c6eb228d452e29884e89017215440551498b6a42b28a3c089010614dc27451458c9a19b289dc089010a18442f748c7811202143fb48c19182231c44d812b114d231e092812311e1230644988c1024e231a3fbc5510be1171e89d87f7004203140be85c703091a1634287448b8f171c46985f9227225228a1c6ed065d450642e880ea04302240439020a27f0a0c198513d8c2e190a89dc0c50042061489c913b0fee0f6c2fc88c4a2770f6c4845139811202142ab85f0a26f00bc7d68f9f10c93e3e0628f8ea26b1d343bd51338106021411e81fc8fef020c04291310fee07fa898c083010a07f22e3c75f0b8e1e6c7a1512f86a2097415b512d8696095416a82b6a257011c053426384c609943a251298eea0e64893c74504ca1012892c25505b20ada891c2c5049e09d2890c1470755447e079831f014d447610f83fb03b9446e07d91198432035a88bc0fb222b086c06b511384ae0c1287dc21921f5444601490ef1de6055a887c0f70082209a886c47b0059440e02d9102a217155c84b506d8b6a153c83651098c9a19ba883d0f901ae021420251058dbe1b9425e510380be164a880c5130f213f062798fc108ed43fe024815aa1fb1b1425450fb869a1062047cf9f011d04c601d81308df71b1437d50f9810e0d4c06b50f78dca1b6287ac00d0f6d02e602980b8a1e7013401650f18f3e1e42877c65f21db1dac3a250eb81320cba874c21d022606121c0c21f07f60d4c20c4379870203041bc50e781420802872c03d014d37061d98dc0a1c7192c33650e182860e9a86fc5570bd9057e08681dc82b3057c0098158a1bb11642bd50db8aa21dca86cc5510ae5435e370877aa1ab03d42a250d38ae61cec7a150d190a62182867c7a10ef5433607a80a6a1971d0433e50c98ebe3d0a863c7a31e8543162a88574a18711642bc50c1871a101285fc5510af142f614683a8a1770e341d350b98eda166a85bc76d079142d622f90b38a9e15da858c45f0af53f1e3d28fc6a15f01dc0df50ad8a9e15d2855c8430ffd42a62e48572a14f119433e50a58eda05d41e450a3851a3c82850c2fb0809427e3d2877aa13b12dc2f5509b896617aa84cc76d02ea17142ca509783aa17b284ac14f0af1424e32d8659005942462a885eaa11f422c3c8508d8e7617aa7b9c36f1ee5422e398877aa1131cd43bd50878e161c2406b90830a861912842c70b01ad420e11f823701ad42060a883a8a0ff05142ba507d86b61c5a83dc5c90c7d121e2438572a0f30bec36c507786aa41d612b8306a0e705441d5507191062182837c78d08011b2e32686caa0db05442ba506b8a1e1c5a834c08109fa218a833c08301e2035a832c0130525418e02380a4a0c30fc4205505f8982131421684ec8c7303f431c505d8f8220a27e0cfc100cd3f2610d80fd1f91416e3a687490531037e32e86d68127037c266803701251efe06f84cd006e1efa726c03508e63f047d64d5f9abe133c7265059807a029282bc5090e2d187630e90558aae17aa829c21d02260772828c6f309d53bd62f28ef4a09f0ecc0b2504d8e4e0df2825c5d70c81412633d846d092a15d2823c5570c1a17aa822c10d042a07c40ee5043852a0a5c1c783a6a083038401b84cf01251f7637187dca07307740f0811b0bd53f963cf90389db719947f24ecb9d9613d427f8ec89d973b6c2798ecaa07f199c3a2503d869a0df281dc7670f2140e62de84378c2e18fa21ac437086a1d123e4c07f067e1f2281bc7090f2140d635e83768feb093c7d787f5054540ce1c583a4a063041c803502f8a221212816c05b0446035a035c2cb00d540ae3b2879f0c2e1e52814c22502f9409e37286dca04b1c3c3c850238dc2408638086da9fb3016c7ec501f805e3eb231cc639048d4076375877aa037089c20c41c587e208340e250198726101280bc6ed066140561d382989e33089c78c501385ce3fba808c15702be043c1d2500f8cba1b72806c5b70a9e1dca805c42708e1402608581849fd7088c02d8feaa00f00e41cf812e9e330d6c78c47dd8cae1b72152c3b51ef21f7415250058c6a08ca801c3290ef5400678e82969fff20443974ffd827609e401641318ace04c27fbcff708313fee78e829a9ff310643b28ff786b61e427fac42708e53fce3b287909fe3088c085817c9fc7144c06b4fdf8dca1dea7dbc027022a0e9c14d4fb586b6035a7d9c7d71ef1138607a84e1014d3e86373832e9f2b065c0314f8f818e1062218c431085e1d127c3c0631eea3de2785c79b1e2122463cf87650c2e1e42447c0f7035e00fc41343cd83ee3f8a1e2c3c50e7a0f32446c7b900cd1ea603e87a88f7f01ec3df488b81ba3e1a442c1471e1521f602d8f9490f713d443e44ab810212aa43bc0571f1d21ce03d8fa090d3081c7ef486789e63ed2432c07b1f6d019e028806680c70144031406980a201a20e2c07d03890a8e02a82a2812701ec04942ef80fe0bba0e3c07d038d072603e81c888eb015c23a447380ae11ca047c07b011d12a604084a888e3015c238447780ae11da153c055054d0a9602a82a482db014c0b6416780a6059a0b4c05302d105ae029816a82cb014c0b244a78102129a048c07b012101e602d807890b3221442c4853910a214a400c88f1001218e4458fb28f4f222c3d3481d9116)) (q (ReplayFast.packedGroup 6 0x441c04c853b09d94a360138029061a0354262528b87be2b72944c3eb15054a1e00b8298a50b009c0f240cf803e033a941c7470f461dea940c559005949fe0ba91eca4fb2d2c93dc3db162949e61ed8b18a4ef08d406b52758476056a067c0cf098949ce21d84c4a4d7103c93552718f3e45fa937c23d24db0fb44cb526b8ece1e62934c7630d39499e2ad802ca4cb1cfc39c8590a4c70f24930c21d0226077a92fc3d1179949761ed8b1aa4b70f6c59152598b3a459e298863ea0e341c48b3525790be21b438e525581fe0dfa929c40d079149462ad8744a49f1d7481b508ba06e1e74845524d82160f2a925ca8907d62daa924c55b02f242e2923c3d1172d49162099208a48703b43e3524187be0f8c56d523f87d62a2a867c747219d48f63d28644a4131e74904518786a6461c87c523b8906479a909d21316e9434632690d0a473060c0de523787a2244a7ffc6531ffd48d612b867ca46742242f65231819a00b2917c3d1177148b61f183d117890a3e234828f0cf948ae1f58a90a453085406b522787c6309a912c45b0cf941c6838917ca1a34344336522387b62842910c25d06a20c3290fc75d0f2948761ed8b20937b16944de43d594aa0f54512521b88ba13b2697cd2f0c5e18d4674521993360f6c4c252178b56167c5ac4d2f99ce18cc6975215842a091a909c3eb151d48263bd87310f29129e07384a6a09301348244ffd850e3ff23e4c20d0f913ede0858fb6a397039c8ee51a78ef2469a84cc55721313f060738fc0a0c30cfc8304f9580623e523d0c6e72395003602a800c8e471e84391519187da46428bdc74b22f5448e0199122a2370d3488d513d8f3e44f2827c211209d21ee075887a895713e42554877868221da439c02f10e5471e11091c6a2df1b9c8b744878eca121a31cc21b0c7121a6029886890cb036c432519d871a0ffa8c0c221233916fe3d185be9e671e748c04ef584423bd2368c6d11e653d063cd8f409e070d4478151ffa3fe48240535211808a0a6a907c4c1097e1544906c42d0af1482e26084bf005610e484b830aa413005400b830701aa12fa903c7770f221e5c39d83fb0bd948160ea85eea4070754900c5ed0e8610128ffc0c101860c1c01584bea3fb1af414a51fb84e219b28fcc50f0f2147de39e83fea3eb07548ec51f387260f1a869c77721a547c62e58f42a3df16dc2b951ed8b8a164a8f5c26d21c51fee42887faa3d3009c0098298a20b095415c4f63a20a1b6223ac74307950b561c6840085870b547b142a7884e11d20c1c183201206fa151c50f06aa1b4c38b424f849e0b0c151425384a60a9a8f3c7650aae187c2c851e58c3e437a8f1c79f0f293606024815c930f0fb41f189869a6f360469d818b1a6d47864df85f912c134ce0cd8d3281f30b8407c837e980730bc2218c02811f00bc04751dfa2be1c7a8cec11b2339477631a85248687093c1a182a2a0b303bc82c51db84ae0a5a8ecc5510bd9475e110815ea3ab1d1421891d38cc200b2797c25d1e5d023e06d808f00c547460ce80e300c540ee81d8418a39f1b9433184b50dad47363d291baa3970bec1964d879a6e06446c345a78b46169c2d48c26926f24dc49585a5124524de2d585a1126d47262ef862aa38f179c0ef51c58ac21d128e1c79d0ef547062e68242a37f1e6c3bd505b80be003c00e905b19e9003603f8253001946f639f85788feb0bb477742c5858a1fd28ddc6ed0ef522360ea888ca3731eac43f4005905a20ac34887cb000a059a8dbc73f0e72165a445c33b00fa222a8dac64b0cd546ce25b86d691b31bcc05084ec912b09c433848459e16211446c91b30bb61afc1eb889491b33c2c8d785db0d7e46a2422cf0b019602f400d800f030e092469a8845235e173c0ad48458d7e0f641f488d88ad71d6c2a488450ad546ce2ed889ca363131c2364d3580b6016469a4091a0ba02428d7c761235539362138e4c85830b041628d469a73064c69c4d359b0234d40ca818d1a6534d602d8d8100b234e40c58d349b0306740cb81911b0146b60ea81faa1971bc414690cb074946ae02e805b07160f2a8d4d1a907d20f8446a51a991320f7c44a51a7a0b60cc28d2c73f0e86099a446c3930801129e290888d107911162538445104620d2892c695224940de3ce903692bb25a41f1895ca34710b425e51a181f6091c12186370375467e3b38792a33b17940f2519b84be0ad28ccc0f103e6028a8cbc559232b10ec3a242a7867a0a9a8c9c1f502bd46461f483e11525463e024867ca31b16f431f91031ded462e0fe8201021a07928c4c50f0d9e10ec25f44878c2e1e7c2da863f0a9e121c2c851878a7246168418644a307017415b802301ad1c8e3918f40a3031c1c8bfc7630f2145f63a88770a2f7153c8bcc76d0e8945de2e78772a2eb19343355173843243e28b8c4b709d545be32b82f50db145b63b68590a2d70e4409f83a8a2d3193442788430d8d459e37c86530d8d459637980a1065d458e2288463005945862e690c4a01f0224043900ea2bf214c437515d8106021c378828d0661456e2e98f42908b211479e85849ebb1d8c7ae5159920604ac4695157811202142f751558bb63d0a6a5d1551aa213246a55155899613346f24d3d82c636f40ce8d3ca19317547a145bf8b7e43228a9c5310c8d452e04480830dca452a810c6e12041) (ReplayFast.packedGroup 6 0x5c21c842d241a15e40f8877b0dda4c4439e903693733f7498c89b926414c8e1f089e0a6434c842fb85f317fd4c8662685fd17f54b9697283fea63f1dac8e0c6610e8946668cc8c4d0bf229ba8ccc5f30bfe29924dccfdd07aa0f8c98c84c1098614140158439085a40dc39e89b9247a47042bc81f123324c424dcc4c3085a10e49878579028a4c742f985fd07da26e298ecb350bee2d6a98dc3ed13294c661ea874b262f1bac8e14f2f9e5e0ffa94fc73f0e764a7a98ac3eb15094c4e0449297005a10b427681f50af14c46202840106a60c1a987d30f143217e45ad530f8be617fc50b530d9e021dc2984c6eb0e96427a94fc2b10d394a4694f92a0a383034c8e04fdd87aa15442f681d9258a47d498492911fba4c12984c3e326114c2e3b48744a6130f542a885ed03b24b148fa92911fba49ea948c6eb08b24a442998579008613b27eed1c1097e00ac00f8017241a17347ee51c18f4a030c282923d238218fa983cb6b0bfe2882982d305148e17f453753058c0a17fc5ff528fa51e17f42ff8a42a51f2ff43028a66a4f749ec59a8605143149ee2fe85ff1425286e59b86051435493e2a8804d009215e291ac3e3168d482660b85f717e10f5635c83d4a30f48d41834ab9971e17cc5c84a4b95f217cc57d486184d62ae21eac86107aa1e7496092bc949329242f985f91495292660985ff149145461e88b9090c30f545a5879d258249ea1eac3d510c1423e3a4915087ab0f5492784c121171bac867486187aa423c868879d24121bac845923d10c2461a904c3d5241149162a58549187148263ce92c10bea18045c183db17f546ee1148422a3331e7481b87312375423e1ea93052116218406784c5005610b4847870b060e43ac375879d0ef647dc39b9245220e14ec7ab50eb8c064662845c6eb0f3a0f5406780890ef6422c90492450e62104494790eaa11f1bac84748618dd61e74430530587aa4802981d25d16d549062fa860117ed48d632d9234a427490490952eb8bea17ec62451998bea17ec52e50d18a0a4342430c0d5018621828c3c0cf0112131482f801701e21dec8cc80a30e6e10142008237230d4b861f6898ea573214c40c524787be2b2a905c5f50bf62d6a900c5f50c0217ec5fa50d18a6e130281ac0f10145218681a92c687ab21843bb87790dda1bac90092c121a2480c90583d51429482e93e83e325c1480643086ed0dd6480c3bb877921a2180c90086eb07c6481e3008a46a407480c905850f240d48063bb87790dd6434496092010c022cea900c601259d43463ae921f249e1e4425f9189087217b41fc8744940f15243d548618d5e1e744308a0725824804923879d211e1bdc96083d109462ba48688b92a3f7076420985ed0e761e52868c64d04e243443634861940e423c37b8f332402128c56f8b47168a194c363886110a647ec3578b42a3f71e749608b151e662d148f58a8307b61aec5a54a078d5e281a58fc5fb145128761f18a32940f4ae43ce9233258248043018a0725d6287a503d08f0dee1e7491992c10946281c50e864d0d8e218442991fb07a2282250ec3d11455281e79984a31436281c50e864d0d8e2184441885323d627e4799879d0bf6286429b863f0b3a2c7c35d8a20a11f1e748474b1f87b62c7a980d2c5095e075490185ed0e7e1d0c79484010cfa0d4c26d8469060e07f493a801d22e54bfe3b583caa5fb17a43a252fb81a2090a919c1d5246549d604b81fd24ea07fa97cc55725ef1db40ba8594a5eb14dc32252f38bae49b2976c5370c7d4b9679791f2a57348043ce92c125724b949768a2507a22852978c75d0f214bb697292ed0f3a4b0430283d116fd4bbe3028beea5db4b94974c605165d4b96900860325d24b92975c3d1145d4ba63ce92c1257218041e88a22a5cf180452152e5a5724b7e3008a12a573480c845920aa3f719348fd519588724652954c50f01ad480686792010f3a4b0490492450ef61cd439885ed0f220fec0ea92b925be4aa447752df8c0623441ed88c2a44f489c5a04a3da5be4b9451e85fd14954b962ff860517d94b7e30085fb0c062902965c0450149480690090cf25964b7c971ca5525c318145f952dfa5be0f8c50a52df8c0a0f8c59752cba19e180430192cb14254b7696c92dba56e2d2a96cc3e324f5202e40583a0a5670f8c95952d787a22ef258fd17d163d4ad6282863ea497492c1f192b4a5ab4aac51052d38876199a968c3d117154b3e1ed8b12a59b0f7c55852cb87c6291a964c3eb15014b1e282850f0e594b162af81db0bd94b0e28284bea583103c3b38794a57f10cc28584bea40307542f692010e6a157c21c82f70ef612fc3d280c301a63c7c04d81ff03fa050412452bd87a24aee1f18b9aa5730224287835b21d54ade1e88b9aa56b0f7c56a52b387a228ca958c3d117654abe54983d7164947de8fb8794a55b175c12152ab87be2812954c3e3125d43ae7b990eb01ad4a9e3a48fec89a7134c28285730aa6154426252a58eca1d12951c49b11b14a860448ef30ae615d4216813d00594a7e044842d0ae200b40e881fea53b0fb44f6529b898a1414276520d811200b40aa920ca5330f844f84fdd811215cc2ba842d1fb94a5e2339094a52b41143215291a522043486152938f36487a948c4590ee615e42e88154a51f0bcc06790370f2a13141fb8413085a))) (q (q (ReplayFast.packedGroup 6 0x14343154fb98a1e465426245278a4e3ee29c3c02b0ac14e069c084e6a70b10447a0835523391fde0ea87f6a6df09a47904c4d81961ae4626510ba6221014013910aa6db10d4242510b805615841314c4d8e8e1e6c37a877a8c133d041aa83068197032c3048c1383aa4d92304cc13265e1e6c8858609189a4db42f98c1d07d64ddc55a536d98264cbc3cd910b189a3c84609932f0f36442c3048c2705124dba626c5f50bf6304c997879b22163c84609932f0f36442c626828926d94e0e1ed890aa70307d41d3537f8ab23c1a9bec2571e414dee5d483d913b54de63b18792a6ef0a247905375880e0bac8ce53738ab24a927afc4a31ebd4dc62ac8744a6df0fac55b536d87d62b229b5c4a3087e13929b2c38d26bb3ca47905341829a0a441d4533183aa4cc299dcbed266f011c0ff518f802a009c8c753318e86157c9888015231d4c9e207932681971acc06550ed88b61392065c609019643b49988b3b0c022d2a998d10b21da075499586b725c12cbe2fe85fb165d43b688581d50c120f8c876932b0bf64ada876c3e32216075487653018a1a12fa90cc51b1de1480637b8790a217032c60950eda6564b5a609c60917d748045f54bed83f607fc07880a697d72fb42fe85f317d52fb65f685f7182503363a4865521d9032e06580cd1a7b187c88540cd8dde116c69e8609243249ac04180cd26521adc98092af23fe4ada980c6ef08b634f490c926b0106033435b932926014c2622a867ca6034cf4970c3db07d629fa8dcc7510ca646e48be52318eaa1d445ca427b8cb609ec33e52198dde005c04e846924d548361cc83fea3ff17ec2fa8c4c9e9710042018f4b07322dca8c7c15b26bd44a61ef89769fd34d2c90c40cba65e1bbc30480cb03aa3fa43c3840108061d0c3a0839b010e17c4894809d08d2463c0ff51c3818a4cc28c3c4af09c93fa637793012409032e22d80ca9e97021400c93589e7b4d441ff4d358be630725b9d36526a922ae02d80590375229604280232621033e07e8f5681971bbc3048d3d24d62dcc04e80970036032c067815b049234d445585f51149033e37780cf09ca016c02c8d3d24d63cf47b3849b03752dce99786ef24d62dcc041809d0e7a1e0406683fe9e7b126c0de4d3d8056005c32c8fe896e71bbc9358b730106027499d9354819b461c06682fd26a92dce39f87430ac219f40e88f288c13117c3044883828a3d2c89581fe8c131acc9b486e9268218242a888c723ea0754312861f0ae615e42f8932b201204f40a2814f225247fc3c7930309361a8c4418b75164a2ddc59d8b5913362dcc37c851b02c637ca441c5fd259d18269a08609241a4d6c981487f8ca61be43644609a01a182240cc99b07b22c92304c81926ba4cdc30448198ae64a5c8e14609a41a4ce437786e92682151c39f87430aa61554984935d214e49ac0c0857b26be09a424f849b03e6139406788190c1221fc4cd8b251a7a2d6243fc8830ea61dc443f8f3d0be6161458c8163131d18269188b610c122d62918c8830c124b82441c3ed131920669a08ae316d62da49188771110620629b4c38d26cf05441d35365819a0c1a9b1c3ed13214d869b089910b522d3a9b0c5b10b4a26329afd349080208640fd535d8dde1cfc3a18553214e3ca40fa926aa6b717f42f98b32a6b31004201808726a14d5e0428087080544c605d80c5049244c29aad351005a4d4e0e893109e5f4cac0e8932b1e5e07340bf534188be4d029a8c399073600b29a7c085010607fa9a6c23b040203bc0db52e58726103c3b392e4a6834d042a881d50af24cac0a2934d07a20f841ef86b512d947fe79d8403018247fc12481fca69b4cac9a553418d664d029a2c14526954d069a09344a6970f8c1e883e113593fa67f4867ca68b48341f183d126894d260fd81ff01e209229a3c14503fe4c447a58015014d4d165d985f717154d0e2fe85f317054d06906932f0f361adc99ec3e325370f441ef8aa2a4d74a6c275520d8e920e4c207876726560ffc0e6926b060e4834131526b881e0e4c1ff8f2f01aa0d54935933d0c5616242b9533d8a9e4cf299fc3550f2548c63a98755173d44a60ea932f09661dfc3c3912924623cea797c393081e1d9c79783cea67b1d0c39d83ff0802088431580d50a2a461c989c7770f254c263a1873f0dde4cbc85387871e520ffc110918701aa18aa906c7430e76103c97246d187fe1b443a251c3a386126c79651c38dde48349899309214d1ba63a486e923854cee3a483990cb61d128f7c54f23dd3dfe0298f7ea67305142e8857aa66f16742bd533587a22ea2999c3e325ad4cc606882271e754cbe3a486ef0ef54a862e792a0a65b2ea42fb8b84a5230e4c97251bb87a20f844d2481986ce200c40c831b0e860e64045857908d64a4240cc36710062064774831b05d6022c1ff8201080e46ea995c393081e1002994c393081e0ffa993c3930ec24b92992c3670e3d30662fd85f3183147563b191d4a6330b648f952f18f364bc2989c5790e96022406a80c3095a141427680430ef6028c09e81f51e3e44a43c08f3aa61313140158fe8a41b11942bc86ef019e1d0432d843b2622131408680d30a0a4c4c0ef50d18086028a530c5ff0be629824dcc6b913713f76138826f14f526e61ea874b1fba033c4dc87a521a248f431f85cd26121304261802b0052) (ReplayFast.packedGroup 6 0x1e7c864533f8f3e1e4432287132105152e2a5854d18214c0e218843b1e9d4b5e0a683a6a41f1d343a2920f003a003c00f8667074a1aa414b46d18da21e4a967cf551e5d483e0e688a501964e141d385290f3e07c42ea8646a40707343cf873b0ac2007c21884391e9e104499f83fe9e9f1e7c29484e703e6025c322861901ad14a629c852901ad39b6065879f114a07543088401262247ec9029233082200749018f351cda035a26ec74309b9058e12b8f4e8197032c96b839302c64ccc96b8393071a058c0659302a29f17d45d45109828a453a405c27110164422065c0cb268a4b5c1c9838d057717cc9c040cba5ae0e4c3a1816303aa032c84b85f10c46483c0a2934b25ae0e4c1c680cb268a17f4967874303aa425c31185f1241e0514463838d0e7a1cdc15d83ed11314d160b193b325ae0e4c2f992b125ae1d0c0658163072647d40ea85f10c464d14907c57903fe136c90753b381964b5c1c6873d0e6e058c48189010be62d8415d85fd16754b5e9d992d6a74b0f844f453678ed21d148e9c65f23a54b5e0b193a526ce4b9496b53b387c64d9a9d8d31f00594ebe0ea8400a75b0e94134915e93b70fb44ed536781964e940b1936725ca4c0a9d4c4530af14e962f993a4a74f16942d58af6a74b4b9406593a9274a4e9c9c04819a69620629d4c5f327514eae9b29320a7534b949d293a90196058c9d392b0a753032c0b18b61274f07549d35323a6462d829d3c4010e9615448fa878d224d4e969b380caa7471d4c3aa8b9ca74316dc856539f84f20a1c016532787b64c9a9cecf29273707c41d3536f87b62a5a503ca07109d312e3b68f589827156432f930a870b156487740cb870a032c6258c1326de4e661f18b62a6df0e3406590e107da278a625cc1301960e142fd8c4a963b0f6c1f18b1ca6a70f8c5a14c4b87b64b945c94c13870a058c0658c2b0196058c2fd8c5a870b304c9cd9399070a34f41f1920a9827304c1c2876518964d4c3ad8aeca6a70f6c9cc4c4ba7364e641c28d3d18264d4c975919d05d61d342fa8beb262e312c9b7938ea6a734f42079352a71f4e3c774539b98264e641c2876527360f6c9488b90a737103c1ed8b90a7330e1469e8c1302c647fc6135397a5ae2daa9c0c3e324f1304e2fd8c12a4bf497c5bb52d1a5a22cea95dd2b116c12ec65d89317170549d662c931717f5304e1c28163182649d49c0876525224aea9c0c40f25770f6c95d8b14a4eb304c1c287650eb60e34913c3db07da43844cf4c13870a34f40b18d348eb7103c9484569a1c248ba1c2cc1324ea058c913838507c64b940b18c1324ea489c92e838582c6317c5868c3d16d609c41c292e517790e161c2875b0ad149d62fd9274a6f71c24315527582c6304c93a92e525b14cd61f18adea4eb2d2c93a81d51a6949d699592b6a2bf1dc4780914498270e348708c1324ea457c99a8f2f26a717d49a949cf8b5e16844e7535387b62ea299ad15f1826058c8ff532787da268a950c3db171d49d62fd915f871a4384797816322be48be1ed83d91395457e5cd8f4d87da267a15dc1d50aa249d42f8929722bd058e15d80cb02c63d349938bb49e9b058c15d80cb245e3d341ec89e2a45f0f445b141638576058c9508b67264e48ba950c2bb02c63d344f2932707b22ee22e1c5c31e1546ee1b491df228915a632685490f56213c40491090ad20e828a8c02726a5058e0b18f3b8b9e3c2a626caaf0bee2b221fbc79b243e4e04315416387ee0aec0b19327189a482c2fa9334989b45445a04b05960a17d457d4927813a08021fbc2bb02c63d3499383f70bea4dea1fbcf4d27310196044806482c734f40b1874701961e6c3bd892707ee2cd635c86f4924f4c9c15d91ba82c707543a381630aa2231c2f893970eba3cec4229127029e0e6495041638576058c7a683f710932d043008b3482c74c9c0ea864d05764e646098c4d169e249c58d8991212e1d6c0b185490b460e0c3038879109216129cccb9107b227022b5c1630ad54dd613483a890eb21b443a880110360d9c211937526de3ba2525c5fb14954e5e0a285d30ae93cee0fd934901a2086479d539587c20f441ef896ca7231934364538fa6624512893d12726214cc64038856a2bf12cc9a85155828202740ff4c4d8aa24cc22dcc79b0b71137694b845326a10fde7a6879b0e8e1dec3ae81d51cda49d43a183f70be2425c201808909ba189420881fd108a08ec06b4609a2be1c821fbc39907ee182215dc79b0eba455415d93271e16173c2fd83e107a2267a15dcc4d05764e3c9c89365272717ec5a3539185764e3c9938b2107b2265a9c7cc4d182630642e7815121b94d760ea935ca717176c78542a18ca61d6437c82a10d05463e2fd918ea7031e6c7a08515243d0aee3cd875d22aa0aea9b2c459267149d673688a5262210142008015003a009c1a982630826035c2a892749cdb188c25785ee85770aec9938f0b0b9e39b28c7c5f3167d39b62fd898b07b22c52493d18f26210aee626879b0e8e1dec3759327071a3d3445293850bf617cc9b281d503a207340be8927270240342e18ab915f2306c35386bf271a0d9c15d8c1706f22ad438b8e6ca70317cc2fd938b2702116455c83d9137d249e29a84e30a4e0924493815104014e2e3ae8747271539b615086f91cd94e36313847f0b254e2e7dc92f12713)) (q (ReplayFast.packedGroup 6 0x8fc39885370dd64eec30c806510ea07cc274401f875e007c2ce80cb05fa137c2ce80cb1016185c815913d2206104c208823d24b6008496b480b8f3e4ecc40548e591ca16842d7897c91cb2bdc2d4897a901723944054bb1981a16a44e3480b90162c0e1f18b3c91cb1dbc2d78fe8901716a41f1898a89bf16741c693bf01961e7c298863f0c8e186411f939b10e9137626a877a85fb436c96c401f803e0ebc2ce80cb1016137c47288e716060bf426e87430ae52c0e47388e50f3e16745818fe30c2e224489e8437276a14248414b03a7661b42405c01f075e137c065859d10164b6c5818743256e4ac2581c59d10164b6c73692b090eb10049888f4b0809202e17e8743070615d42b991c3023e10fc26e89551016240a17ed0d305f91c9687481b689bf032c3cf83af0b3a3c4200fc0cb0a620e3445293690e9a0ebc2ce879f086e191c114823d0e4a007c36884df186231042d189f48da32bfc58185a31305007e1c693bf0e9a1d749c286a70e8a496c00e801f0ccd137e9b483af18720e3473684df0bea0e34619836710ea1c7c36886f9176130e63a6838d0e4a39b43ae920f22152ec63b18c2e8e4b39b48a888a501961cec901910a89bf307461c85a313c10ebe1d784df17621d0c1c987250aea051493e4f2f8b2e40a42c84bb1875e3d3c26f8bb10e96032c3d2901d090e4b9489590e5019608f4797512ba256032a7a7c3af0e96032c9a58725075e032c7a792d988b214c43b9857b0aa61e7c323863f03ee4a8678d84e6a4fb2ec4872512b8b9a43963b783ed1fd13f1e0ea85f09e9f032c0ea91f508024c442028f351e9e183c7a5c01d21f13cbe0a293470af60804874934d22552dce8c8899a8e4b0ebc2e480ca8e4709c41378a7c89bf2ec41d7874b01961e7c3bd8f2f09be3d2c39187430e7a0e642ba93bb0f260c1c3928b7308051c8e065874b0f3e1dec7a5872325ca3f1c39d8575028a20627e3c3ff114a032c3cf93bb0f2a1e4c18386190e4a00749db4f4b8e96032c3cf901d081e49f47a5874307f215cc44188189e97032c3a58f4b0aea43940f88fc6a1cb104c20880cb0f3e4c44893801d0f1a48cc31f4f4b9e96032c243840f082645440c2874b24fa1e7c80e856f103208f40db934d21ca080293ec79f1e2149e611e86469e97032c207879f0ae615ec39d81451e86206226fcf2f01960ebc3a5879f0ef61bd493c82fd0e8615d42b9929708a6137c7a58b7383e2191a17ec0cb0f3e22949df83ff16ba0bf41aa87930e7615cc94b845316e52d765ae925aa4f3032c1d7874b0f3e1dec37a8f2f1762103c86987430aea051440c873d1e85434e2098411081e032c3a5879f0ef6229492d801d2622434c0f885750e763d0c8e150d38f3e191c26f90d32385496e3cf8529246b18fc323861921053cbe06583af090e2ec42e585cd1e5e2062919c52f0a86441a913c64d0d8d2ec69b483ae96bb007418345698bea18045c143af96ba15a41c9838d075e2ec42b48743256e032a5aec3af0ad20e341c992d88eb7103488345698eb60ebc2b48b5c9ebb0f8c5904569a5ca15a47368bb18bea4e025aed2e5075e1d6c2b492d895c3103c7ae45699cda48cc2b485f50e9a1c6430083db176115a606592331cda1e943a6901d0ede4a842fb856916fd1d6e91383af0eb60f8c972925a8eb739b491383af246a1d6c1ed83e325ca2c823adc76f0bea2b841b383e30bea032c3cf875b0c2e4b0493c475b969a1d4c3b888870f621c7c37c8b5d0ec61d6c93c5235a46a4cd41b383e301961e7c3b7933f0c2e4b0493e533f8ede2cf43a98771110e1ec438f86f9168a1d8c3ad927ca6070f8c5a45227875e032c3a6935d244e4d2a967d39f0749489e913923307b60fb487089aaa44f48cc0659227114a17d49df879f07b6241c9d6874f0ea24e8c5d68617276a14a499f5227a44e48ce065840f20564b3a1d7c3af24664ef498153c38bae3f1a9dec0cb0e6e1e9480e874301964adc2b553b98c2e3cca981c3af24661cdc065930326971bd47f651538b7a454a958d34b0bea4ac27f1c393071a0e6c39e87430c2e2244815841108260fe479a8fe326ab170411e913c9fc74b5c0be859b23863f8a9a5c5f516c14c0e1c9838d0e86032c3cf92b726064ecc9a5530396c217d45a552d78022056c9a752b78c22425a919c0cb0e7a432221bc79f086d0ebe91983aea4eb0f845a5527384da46ea919c8a501961e7c30b93bf276a46328e1d23712013d3e0e691c298af4cc418d4c558dd6032c3d281d518aa00749884c5583aa48cc20084051e6a183c30990f8966b1e8c584c5d91e85251e3b090c8875f39b41d78b350ad715ac2fa85f717e515ae60e860117f50ebe9dc83af0bea1b443b38b9b07a215aa368c75b256e2e6c2b5c56916950ebe2638e6d18ae30745848c390c9a15242b587310e9e1d9c3b19275176631541b386f90e3e21b4437887910b20ebc341456b9cda251c9df80cb0f3e4544452875b25622d843a692d72216480c3688745277a104498186070c324d549398f1d1e9e0ea421f811f0286307461c8bb30ad627829e0cf7121c54efe20981cd08014ef63cf93b50a524e6c32253bb88221c2c3c952b78eb64ada9dcc0cb250717547854b3581962cd494153b7a106191a843c79f210e1e429dac41107fe0d543cb53b3847a4d162988fcca193) (ReplayFast.packedGroup 6 0x425c1ed938b120123be4a5805d00b60f2c3a1909721ea23bc125c5d1049543d62fd88ae8497016c02c81bd20fe092a84bd1a9212e22641f686bf1201425e1f083e30d7e22e2837c65d20f124de416869102cd22a645785b10b4a167449b907f11513c0639e873b03aa41bc84b494b929621144808767246d252e1f183db0ece23a2495c5d12189236e0ae81ba8f570e1c3d548cb80ba016c1c58767079522be46d894b119622ba47bd0e31e0245f2465c8db129623dc87a88db1296232c0d8921f2705232e02d8059036a050c0a588cb0c0624aa90fc05b00b206d47aa824aa1eb236c4a590f5115f0fb445750f580b601640de81bb21ea050c12550f591b6252c47bc3e311ed242e87a806691b7242c35f88daa35f1e748cf50798dce41e2485c3eb07be0f5c4a588f7235e242a8d0c69b21a54186423829897470834830418983122e8a27dc60709f51bfe37086fea2e31e749dd50eb81424142524d0eb14910a3e379828ea14f1bbc85351118dca45c2488c79b12212cd63b08b34a09b00ac8884f5d843246823e6c0530f993b2e1a7904c800b014c002434387620d0a5d7c56708912e8e1038eca93571e7c9ee49118eba1e441ad921e8307060c94193e4921f0a0c1d244df8ec61c543c941839356243c5e583e307d62ebc5908aa10bae2e8c28489ab09be244429e80771eba06f43b187650306034438b4f5d80ee14fc0de81bf1fd604dc81591e30c360612487c79f121d2ebe44889ab09be1e7c1f58aa10bae01dc91c81bd0c36088c3cb4ba39356137c3cf8fcc961306141c883a6921f1d7458444df8f3e24444878ba3175e1e448f1821906b63d745e590c70c7e137c2ec89aaa18f03f47c944df830e3d745e58ba3175e478c10c879f0f220d6c20c93e3218e030c12183e107d22c84550838d1e420a0c26f50c786b61c5c35483e915413d765d18baf23c608643cf879106b61064488890f07da26ac12080d70a1218fc0d890bb1eb92ebe8638bcb0c220fb44d5823d145e17e45d750c78c6e2e8c86353e3a7c62e5c9f586110bea2eba9f5cba30f3e2444487879123c640dc1ad821901ae09044d583ed07d22f2c35d8aa0a7c72e8c3cf8911121e4f8c3c891e3206e0d6c10c80d7048203f44d5863f0b964f929f1cba30f3e18dc9f183eb0d7a2a825e3c3ed13552f062e6857497471cec3a787650eba2f2c3b18bc717462204428873d07d60f8c5508b21074a09a414490e317812e8e1f68771135616745d183e30aea052c59053e986ce108a842c70921094f9e1418f20a7cb0fb45e553e39e862f2a9f0c4af0bd54f7e1a79116a7bb18443224ba3972e16845d153db80ee05d42e281baa7b3020c04484eaa7af021404485f0a2a3442c8a853d582de0f2a9adc8bd07c2240a44dc3ed07c6226a077c0ef014d4c769ad931ca7a717d4300891aa4bb4ccc92e4819a1ca20629e8c7410e720f229e7c2a904cd4f363f287b68d331a643a2411da6a20472814c46b20514f2e9a7814522610476779811d00594f2610a81e4a78f012c0ad53c5872e07929dec02d03a24d629b8c559087931063b6937096e72dcc1f18c40a3170a448c552cda59a2cea9dbc293276b095462552e1840207f409d92e0a1df0e2c87753ad85da0c629cec60d21bd4e6e22b85530af11bfe37f86d8a4a31da492852e1810a00b2942c3d715e1399e0428087080935ce6b98c270bfa2fca6b9c5fb1acf18045ff4317a50a0c1218ac08925c10c4e113840086230c4473a8d73062a39a2188c31306220c5c6b743139ace0c4c73353858276074c0ff49bf83a626fa8bcc55722f10dde06a8376a6ff0d241a786d8a6bb0d24182534785da0fca99fc21d02fd3e8e0688fa286ef030c1bb4d879b0e065c0c58d3aa66b0874089817ca62b087c0f25065804e4192970c42d00593b2e082816689f713ec76552db887212f296cc743074d4b5e1e583c7044605fa94dc74925361d248a8937ea56305d462590b7255f0d5c15b47e9820e07143f49060a5370e2c8bc52898966139293ec55f03a649f498085f0a4fb17ac2f684bf03a63c7a93bc1cf0bd904767f1813d03a204740fd81ab26bd462e78391292315496e3b5910b0e891b2642186c8a45f0f7c563520f87c64a22901c3cb022e1d128e1cb2d05da2dd28c5c13b074d45463b6925094ef0f8c53b47058dba1c14182512b827600b2894c38f072200b2814c4572051442e1ca910a89c3011c270510b872e00b2869c359056d42e60f981f5037d417e1f19314a05305448b583a9071e00b280ec1cf046a07ea7f4c76d0ab60e5c3a24fe39de600b409e85749e9f02842744f4b82ea0f12788c143075539b63a183c698ab08f43204b7396e646448944c41a3220fac4b5497798820f5c1ec8976988326b41f48aa2987348bc5cd496d87da0f6c1f5896c981b2b041ef8b4a82f705ec85c4a7fa72a29fc1ec896a9763043c088874496bb030c069824895ef08ec93b49d5a106035c04a918a937f157c2f6497d914a4a6c95748a587c64b8226fd39d07490ebe26f85a10b5e2732032c55d097d007e1d7859d00ca007a43acbb10b4216bc4ea480b8b52272226fc9bf0b523012256c4ad09d101961c988a501961e7c994840f233e4efc1aa8b5c803f0ebc2ce80cb003e1e9429b864700ca18fa256d05f095a3c6a032c0cb0f4a407439b8c55046e)))) (q (q (q (ReplayFast.packedGroup 6 0xf4e30a8b03030e03ec0cd87490e9a0f4c0d581a9042e34a464280e711520e7c67d82e328ea0a54095830f064e21cc65148a99a2a1d2439887370e9a23d44548b17078e0b741a58fbb150a13bc1678cfb225a449412a82990cfe347c0268e4d1a3522a63a3874d16b20f741d88a8505ba340a1e9c7310e6e1d1c3a683c907a62d6458b83dd11520b7454243d38e6e1cc41e4874707c62e9c45483d305ba2b1a581c19b0e8e1d345b982e31182065c581839f07da2d62460c7470e9a26341f189d88c2b066c39887370e8e1d3466382bf05ce0b8c16e8ccd0c2a23041e38818918303ec10c8fc48c2b230407d8d2928a2516c6818c8519f6065c0738faf073e1ed43db8f770fe20d0c8918d15061e0d3488d837d0c2a0922666ccc705ba0b8c17382bf01f6066c08f87310e6e061c62585c51a52514468181bb190a33ec2e380e71f5e0e7c3da87b71eee1fc41a191231a2a0c3c1a6911b28c20df2454c8a91a020ed46664cc7823e1d1c3a68b730b8a2c2e39887470e9a2dcc39b897d1eb20174a318b0a960731cc24f8cfa91530ecc1d88cc68337047c2ce819b28d22d8c90b88a916062c2e585945b0e8e1d344be824702ea03dc0dd4b0b8e621cdc3a3874d0e6a4d3c11d897d02ea42947ac92f70b2e0d5c288945c91931d34a3a8b0b249616ac91748a9a42e16743a3873528a22324454893a96171d1c3a5874d16162cf2072c0e701ca3432a3cc10502d133be67c872b19dd485ea34819b0b3a1d1c3a6921728c625f2a39cc2b04de2b0290bcb6328d208f40cd874d20be296a7eec7470e9a25f25b1d4690b3a047ca3981be9617485c5a74acd95122d8c1368ae284d73f74585826b159951de3a5874d167a05d458a5473a8d2066c2ce811f0e8e1d340dc947328ea05d44be54758e8e1d2c3a68ab318220f9c59e54738ace1274a3a819b0b3a1dd432387470e9a51caa3ac49919bd51ce24c8d1928e318d4925546f8c6a33e2a35c7490e961d3460f8ab704de2d02a34c19b0acb1d1c3a68b7283371594a34874b0e9a51aca3487470e96066c1f189ca9ee33dc433554598eea516406b546b8336262a318c59d1a5e18c46724ce3808e1d243a58ce118e200c403487b50f5a252ca35946d19c518c631886351a5551b626d846ca8d7252c212842d08e213cc6905469823e2c0c9ed87470e961d342b292dca4bf1d1c3a6925e96071d1c3a5874d0aca2c0a52dc7470e9a296aa33cc7b083631e2581cb03182118563ba86150a5e18faa32c3e311e9518e39a861725ed296e5ac87470e9630440958a5aa8c3189c81b545f8a8623caa2ecaf701ae08840fd545b8e621cd410d82170b29516630a918ca8af1d1c3a5874d1696272c0918a54a8ab29540938a209183047c3a5874d269e2302a29c5ab0b5e279a8acc11f0e8e1d2c3a6934f22b224c2a28c7310e6a016c02f859693a316bc4e849f7824e27daa27c47f0a2a1642a26caf701ae03cc100492387be2dc2479c2410c8d23263a5874d1246232409588f2a89716dc2ca54498dce197436c544785f60c0c14b54458e1a1b62a21c3710665466e34e919b07721d12a1cc2ed271d466e1ab919aa86350c4a1c54418872178c262543f976200b2a1ec74b078e0f2c111920322f605faa1dc3830749205e1c58816a3af17c48eb85eaa8731a9c4f45437850e0e92a1ac2f7080950ce09f83a6a8630fac35589728157010c05553df88ca15ca8a8d151005919c628a93de8c1318243384dbd896e4812189c2210625083e1058205041e36f2a17c54f01df1db40ba8596807b00f407750cd808a4332a16d1490b6a50ae0258572a85305d40dd52fda5fa101237fc65d0dfd509e08681110bd950964b483db12bd508e259843c9cdb1cec736542185ae09541df83570569507e38b85150f2950761aa830ca8370bac0e083f108062f6269dc63f01fa190a0cfc94f11ce09c4481418d831a06740cf8d3aa833098c1825417843e0fec81c51a38a1a468aa0ac68f056d504e1318f309b5708246d55411885613e4239540f8b9215d2a06c1170309502e11081dca81301fc03e8d52a80f13dc2808d74a00b03ac8024f899f120c7c133435184ba0d4415a5405a77601040608826a8074d2410b81faa67f044c99f5401807e056a9ffc0f7049110ce2858433090922be37188aea7fb12dc2f853fb8c2217b29fcc10b03014ad630792b50bd52c4e1ed83e316254fde3b484830d394fd60ba81bca7e713c429153f1a25200b409b83a6a76b0e2c9da92b0a7df052c2e88576a7db054442353eb84d240ca21dc73f0bda17c421d930092f7143425e48e591ca25fc2d5897aa58f2bfc58685ad130523962d885af15f51b4647286d0a1df1d348774f919de615ca381d2c70e061b5a29dc53b1f214f961449032a4af12ec2f54c558bae3152363d2570d8d4f8e0268314a1ab135c86a50558c3e41529eec30105e6032a7bdc215010a03f47bd53cd842a07727e1c0ed1f853ec60288fb0a7770b5c12a82b483d300c408381e901c6071c9e68faca70713fc805521f89e616048055097810e0d4406b494b89f210ac23848ef86120c1413286d6915f195c36c424ba70623bc90f88af212e252c02e805b07a2092c489538387c623ba125c3cb0e86092a91bc7010db122be90f88ef115e0f8c2fd892ea43f4e2c84b51a98ba63c2a477c8ef11d2) (ReplayFast.packedGroup 6 0xefc7d88cfd19d63c641a28cfe824303dc033811f011e03641ef80e5024205a63a3874b0e9a30440948c0c8243047c095812702420802093c11f0e8e296c0948a0482431d243a6812081ef023c033819b0e8e1d2c09385c50bae22a460840e581b20f440478067023e1d1c3a68ba701ee25f206cc08f00ce1d1c3a680e501b22d62094c7310e6e3d640ba82db0369049e687842119cd036608f87470e9a036407bc5c5215d03960478067023e03940df85c507b61d34033808f023e03940da9477037e175c2fd8b4e81cb0fac03b811f0e8e1d3454280d992fa05d42e281b8811f023c1f6808f07c6019c06c860701c9036603380d90e9a023c46080f7131e187c67484211a2103de3a6874b0bea262a072c7750e9a1d2c4c586451a0103663a3874d16e61d3406c835f011e019c0cd87310e6e1d1c072803105c60b7407b83cb103103de15f874d131a1dd407b8d2919ce191c67d8d0323a226443da8d2f1eee163c1a18d1f1a2a3f04340878f1a6103de3a687310eea162435e86ab133226548be88870f62480438f40e58e9a03644c6806703361d1c40c87310e6e1dd43a682e705ba31c46428c83079616243228c870c66264206cc3e3011f019c08f87490e8e1d34047899b073e036410080e52026049c07b812119f1049e08f874d0e8e266c06c82010e9231cc090c32705c60a5207bc067011e1d343a3899b073e1d2c4e5812d0242047c06c820101ca03dc5b980eb023e1d343a3899b01b208043a589cb024204b445b88bb0e9227c44ec819b0eea0afc03187b50fae062409384410886242c4dd824d21ce454c90889e919f63314319858919f9049e08f874d0e8e266c06c8129057e0d7c100808b0e96272c090812d116e22ec3a489f112161944093898306e6439c193866b19f616f40b4412986be080404587470e9227c43a584250c9e049c4c190e7064e026c2368cf2824f0c6c998866e81ef0d7c0458747116e22ec3a489f10e96272c3a68ce519b63c9c193829518e2260c90882bf01ce0c6c12688031216214c32784410cdd0396033811f0e9a1d1c047899b01b208043a589cb025a27640cd8b7310320afc1d680f7024e039403187b50f5a1f5ca3c812919ce3394661858b19c213cc2388ce3084e337a094c7750e8e10846878d0d199616243228d110c6627a2093cc71084231e207bc0f70842127c68740f7893e339a047c067032e06540cd8ce7093e31c2033c19b0e8e1d2c3a6808f0c2a45644fb8b2300ce19ac07b8b4b1336062c0cb81251442049c694849f1905049e3a3874d024e2dac28f851b0252516c9ff8c8482531d1c3a68b3b0ef21cd4246849f092a31e46368c7f18fa23642768589084e2b9c0f98c8706c231bc2f687a916c1049e3a3874d046e08fc5b9881905be16f409440f78c2a2c8c033866b13ee4564047819b01b2049c1f0886501ee08dc11f94590b7a23d459840f783ce1d1c3bc83d302d203dc07880cf092a3332432c7470e96272c69485bd0bf627a2093c7470e9622e4093892e82d327a428d89ba82531cc439a8d0f28a223d438d8b1701ad03663a39457024e04ac4b44067964627dc30a808f0336047c3a3806701b24a2c9ed925e81b327dc2e2819b011e34a4687871b1a6227dca28945b0336023c30a8b2300ce456408f874707a22cc40b48a81025608ec07b94291465019e8ac87470e961d345a58b7716ae0364120823b01ee03c45b58a210b8a04a46948d0f190a328c28d836706d2019c7cf886496af1d343a38b77120217146948d0f28b62cc438d8a811a6123d606a80d11a52343c38d88f495030d6c78c80d70a262a02591c9f71646047c2e286bd16152cc6687841b1a290b7e3988737078e0b7ca334169830e0e7c4fb8615011e1cc439b87470e961d3496e83d107be05a46064b238e8e1d3435e8b7282d33d640ba82d905be05a24fbc7470c2a1d345ac874b1822049c52d89d9047a22a62fd8c3c8cd71d1c3a5874d16ee27dc619416998e603946398169198918561f18ecb023e1d1c3a683eb07b6185433586bd12fa3d4c542466b96ae2a449ed8b228c2b0f8c765808f03361d2439887750e961de43a6861520be2cf45a880770d562d4c3a8864b22fa2204443885110b6438c3358269087e110c1748b31053e139434184330dee1be42508b550bae1e4479584b11e2918561ed83eb023e1dd43a685c51a52343ca2d86150e36106c1b3836b035205d42e38d311a2a32143c7835b1f2a463445487b7163603c43e0851b10ca328a7a9c1750b8a1852765c3e30e9a23043a583ed13163f94680c5fb132133366878c8519460d9c43948c187da2302663c3ed07c6264a58bd44f1a612c0e25886d695031cc439a8f9a91eb51447da8d3091531cc439a8d310f1e16542c885c70a263f6230ac7310e6a3d4a1e9c7310e6e1d1c3a688190492086410b83c882d33e540828f7502d10b162218a80811f1d1c30a808f058a0f4c1f1922e87a70e7c39887370e8e0b8c16e8cc5079633ac1f183b5174d0b1639887370e8e1d345ac905f07b60b741e58b16811f0f4c30a8b03030e03ec0cd87470e9a06ac0d48d29190a039c018808f16b2417c1f583db05c60b740318cfb1a061edc16287f1068a448c698830f1d95023e1a6819b0e921d1c3a6839f19f60b8c7ce9475052a25f4651812b061e0efc04782cb1a05)) (q (ReplayFast.packedGroup 6 0xdbc3768719020e32bc018815b002a027c0238cf30332144c33891a120ce33f46758983040613d419e8f68833333b439986d919fe4afc27b8cf708520bba0adc00d00be02d428c801d064e0c7c676807f000201441ba836f0dda1c6405284c70e4e122467f84e509ee0d0428587c70406419a006c7270019041e021815c801b02d41938cf509e6007418f8ced00020dcc1ba836f0e3233fc0ce815b19ee1b14215800d098e07a4291400d9502418c24a86a503e607dc67d82b719a632bc0cc8ceb0062041c7d6800d0f6d056e02387490e96056a0cec327063e33b467f80b519ea13cc00e808300021d1c1b9836f0e3233cc21382ef19ee067402e8ceb0d0224a4726419d833a143488b42ef89922cc436281e9907620cc254419d8e621dd43c840b5864e00d61af8cee803b0c9c1af80e719dd00061b9836f0002038c06d8cdb1f3a3242000c0350e561d243a5837306de0c3c0008cf91a323e7418e804d127a32844a091b1226d000601a872b146e1d2c3a68373061e00040ce801d19be326c49e887303ce07bc6c08cb6803b0dcc18e89410e921d1c3a5874d0dda0c3c026846d098e13a400e8c9100d7464489b401d8e921d341b9804d05320954126801d0e960c744a0846d098e28dc1878719127a01ac6c09137192e3254645833d00623eb43da87bd0ffa2054177887b0a461f243618ca5016a323c78d85df03d101ae3a4874b06e6250423684c7061e079c0fe8873192a1f2441e87b900d51f2638c887b0a463294277822114c106763a5874d19b633cc649819d10e6079c0f78caf0bc3012c0ae4001806a1d243a5832719e6011c000815b885a51b2000c035064e33cc023831f19da01fc66d819d00a228dc3a5874d0e3233dc27887e31f5a00040188caf02ba07d40f38cd30f920814678815b0fd61f3c0e383410bc233fc3c78cfc82b713c40ad47e389e21ef40adc8152396125467d40358e560dcc1b7830f0e3210fc01a8a85162e0c9c67c819d1f5a1ee43de883d02b62cc467b415b864e06747d687b50fc633e418f8ced146e1d2c3a686ed0e32205443d8cfd0a1a056c5ab84c711b2027c291815d238e13dc6578cd319fe3f9c3c783f119e12d5e39984c10f771c9c36c415b8bbe179c66982050e961d347d681e90f6a1eec65787e30fde010c0ae815b03ce40140e38cfb0212069c6624b17861e0dbc1b9872b150a00d421f8a370e961d34376871909da2c5c6508c93063a24f44a08fad0f7a205443d8ca5164614545988c9f097a177c2f38c8f03fa08140f48d8119152cc626493f296471ccc65386d909ee4c0429184c9193d2c5e51b8373061e00d458b8cf920821f0c3dc819d1f592c5e01a874b0e9a24f47d688730f6e079c0f787c11b02410465d4a85806a1d1c3a68cdb19ca3e7464890410f861ee48c88fac95031d243a580151fad29863a4874d06ea1bb47b98fbd010619441984a5b8d221eec0344a378e9a0dcc013874706de159435282b7146e24b24cac7470e961d3452d89950b3e16945a5499594b61d1c3a6899528d5296e3a4874714b651ac2d08c5b04de2b5252dc7490e8e1d2c2cf85a528e524b639887370e8e1d344964631947218c49254a398e8e1d346948d2f249528de0b7897c946b446c1e449f7879225f24cac5a116d5260e0cb8fac92b344bc8968330928300ac00b91a6927b1d1c494493b875a25f249cc1ad125b0f2c4be49298e9a464237dc3410df507660ec82d4817302e4002800b08e12496202821f07fd247611c8640923308e432149159232245248dc5fb0bfe27fa48cc231045a280a48ac973045e2562485c4b70db5046608c81dc91f3180c3028bf091eb153c98548ed87c623b2471c3e311e1238611e93c291af05449a748c182864d3a45ec3e311c522ee1f188f8916f22dc2d085ab127122de49285a5125922a61f188d690cb031405d82468fff1bbc3ff485387da22b2252c2ed0949200e0418087227d12960448083010e02140468d6d1aa612940e189148fff11949ec47a988be47ba3d0c5c921611de63bc891d0be6246a3bcc5f70bfa2502364c083010e405a328c0110046194414c466f8ede2dca335d3d3125217dc48c4019917a253446389310b5a031400c80bb01060094010801100460924118866b02ae4b840ad466b810602140fc8d8b024a234a328c37305350cfe19f87cc888318042fb84408c9f1b9c8074615a75a0bb436487fe8c1f020c04391428b1f1bbc22d93d88b17162c4704441888224c22c5c3df1205147e0438085203112be0f582328887021c04290c08883231c4a443d385063c421b0c465237a429a1a1c76323810c6e18d8a390bf628d218dc5ff0c062f52173c0290aba0b8e2f8940b0bd50b7e9869174846f29542fd8a6e832b17fc2fd8a4c8317062c5ed85ff146d062e2fc85f3147106260c482f71e79062601681db26b105a6257860f0bd504b604380890fb904a617d87a1024f0cc407980a48243196c13f90a6823f298453585f9189103de141832c81cb187c7f940d99e4242ec0249446811f16945b1406781b20f8c06c839f011e066c3a383df024233ec03385c5158d019e033811f011e03641ef80e501ee05a4095812703f604841cf8cdb083a33c410f834d19f203ac0cd8cfb040203cc09691590e8e04a449e893b289a13bc2eb8077187a06d4639822b0c66) (ReplayFast.packedGroup 6 0x2dca023c2070b0205aa01ac4f323b900ce1b9892c801301fc19f40038c3240da000c3730aca1d343a58a3700060024018831f010600043a3837306ea0dbc187818712fa0b3c02381ab1fb2085c0ba803303ce07cc11e800d1a1632f466c82510ff240c43ea87f2806713bc16780330eea091c316852f0c7e14440289063098e01a425387b70fe200d2028c0610941011e3a6874712fa1d2c018808300c21cc439b83c9079608647dd80471eba40da023c74d0e8e25f41d682cf030e00cc0f986a5056e01a412687b50f6e1f5c3f887f919523de4655403183ee041a004c00927861d1c3a6837316e50026001831f000200cc0308a370e8e1d2c3a6837306ea0c3c38c8b7312fa0b3c92581870012041c03581b500b605c453084ef0a5a01a43db87bd0fa61fc440a803501ce148c2639063045e32b40238cde80130dcc3a6874712fa0eb45b9818700020b3c001831f0066018418781e7014200c400481b503ea0144128805f19a2330c52d8f7880bf0b3c01987470e9647443db87f104ea0f8c6b9405199aa332466e80e31f0d00260c382cf0066069c03487b50f6e3ddc3e987f100a232cc3fc8009200d01461d682cf04a23dac3fc8cb1195a0efc20e8cb4806b34247b78cba80630dcc3a6874716e6061c9258001059e25f4001831f010600cc03087370eea0dbc85c81bd080a016c0b8817514c200346738d0b006210746948d150e523f2c81d4031875a1cc43ba80e71a5e018c28a85110f6a3ddc3c983bf1a0634c443b8d1e801b1d1c4ca88c88007000401982690eea1d1c3a6837306ea1bb419880030a32039c0068fad0f6a1f5c0188565006a0b3c02f8ca300d60144648864728e101462b2823d00a101ae3a3874d13f20f8c50240518e9a1d1c4be83ad0aca146492589950c5e019c6528c8b0436068c1238c8d03e2014202fc0e700663eb43de88150f6e1f4c3a685d70496017c64881b10356322c6468105200d017e073871910f610746528c99044e43e4277850d092a148c64f84c9193501467bc8c8e806b079c1b980310aca000c0738001006600347d687bd102a1edc3f887d30a321bb40308a370e621cdc3a3874b0e9a0c3c38c897d059e00d421f8b3109da327c0238c8b02ba00543528959256210cc1e581a70941011e3a4874d0ff20e7c0048a8b058a04ca01ac1e70e961d3464d85e119161fe41cf80090c0604ca018c00301ce003418784d1226d00363a3874d06e64642001c7470e9a0dcc8c887470e9a0dcc5b986ed000209a41988a370e961d341b98375061e000c006804702ba005c02580b501b644dc439901f0f6a00c488e872b19ca07ac66b4031898e036c03d80510e961d3439a872b1a2633940ad820903d600c466b86d3238e34b469583470a06218a006c1b1034600d4006804783ce21cc05a400d8e961d340ae800f0096003201ac7310e6e1d1c3a689f6801b1dd410c90f9048e14bc650863f01b644dc286815a80071bb400082690662014451b87310eea0c3c0018cbb19161ca406d8873203e33040f387b5001a32b431c8790801b079c03d81eb1956447465a8209068e218c83485031972471c65f40038dda0004134833106e60dd4187800d000500762c0819a801b021c03087310e6e1d1c3a6897d073e0b3c29688d51f7a05c451a81b480071d1c3a5874d194221cc0f381ef03da339466b9215073e019c1678a931506175c2d08d28800300d40738373001a007418e89410e921d34328800106de1bb438c80470aca061c02f800319363eac3de88150a4613bc27a84f3194a416c88b40038dda003400e831d06e6250401a80470aca017c0c380e70e921d3438c804d0532095464a8727194e13dc2448523193a20f4340882b0f72000c433405f8e921d2c263805f009a11b202fc4c7030e039c0288719193613247d58c9f0f6a1ef440a87270f5a325c03f87330db2329c59192bf09ee0d046528c9d0a4a218c213860b08e1011e01a851906e6003400e831d12821d3451b87330e961cd4376830f008e13b402f84cb099e345c2b2818710e6079c3dd803080bf039c3a3874d00d5011e07387490e8e1d2c3a6804d08da131c035403586e6003400e831d12821d243a5830f127a00d4026846d098e14cc65080db226d00d63a4874d003a1944006800106e60dbc02f803519421ca465385030a02329482d8fc8806b017c0588373146e000400e893d001a0c744a0830f006a44dc43984c703ce011c0ad87290c72065c69385031a49065e27e84cd1a39056e68c84cd1a41017e00680b506e624f418780db226e003402f80b58e56328202fc4c706e6003400e831d1282000451b87470e9a0dd41878719006a011c02f84cd1a3234143948d1d232200bc7d687b5103a1bea02fc02f00f601446908d070e52349c1a08565030e3eb443987b503ce218c101853d048d011e3a5874d0e6a4c0426192c300620f542f681e7208a21cc0cb8cba806b0c7439986ed0f7500c625f93010986034c1ea81dd0bd9007601a800d192600bc06d83730aca061c7d687bd102a0c3c43981e7226e131c00087490e960dd438c84cb099e33dc679842d091211b467a804b09e632bc29281ed0c5a4854669400d801a02d400e8327063e1bb438c803101421c9c244819919e500c6006805f016a0074193831f19da01fc041800100a228dc3a5874d06e6))) (q (q (ReplayFast.packedGroup 6 0x185c3cf918c82f718a40bd45a78052005c0aa45658b4e15942d785b1180d182e044805d06b24aa22f0c0890a1a44522d6c2d7221d15962d385651879161629884ec8acb169c2d68c108a17142c4f489cb0b3e2762297c221271114461c993c48a17142c4e789c08a1716ac4de44d18e761d0c1e444c381a20ada0c6c79f0006517c06b4051831a0142254c5bb2159129e1c8813b217911fe378867c88e3004c09d8bec88571b9c17d86dc87ab054c9278274877f12dc813439f8516054c1d4437b8146030407a8f2b060d08de11b86030bfe309a05ec0bd019e03f49f184e886eb1b9437980ca86e747fc69a8c2686df1ddc1a3c4e509d60d1607a80a2867f1bcc7a7433d8e821ce41e341a18df2194c30a41939b0e064c0d08d32863b0d6c88c425181d20942167c42921f90b16041809d277909d61c683a883d707ac91041ab835605fa0cec3490339097e373877a84a7097c15b425186761f2a127c4f3040e063c2c0824f000e02e2127c18f040e09362c08004846713cc7fa422b8cae19f2104c34d1e7d07ae373833281ff03fc0f5416d82da3c8c4a542038d2e1a620f7c7910e721b5a0f6c395253e4c7a0f5c34f1f250016002847083d3160405c41b384c60c320d6c7e1106211da0d4cf2302d5068e2c18476833b0c741bd419b8a2612120ccc581032605aa0cbc71b2485064627a8f0c82b710c48794133844a05fa097c25505ae0ada073c40f2441038e286944081b705c41e440b58d161a12058c0950401023e1d2884700f301240ab406987da27aa006c00d07c20fb459d40678a9e512a031c5af0b62307a02fc5c5229901460288d3f032236ea028c1a11a7100e649281e2806723949634031a21642da00ec76d0b2900364dd83e3131100061b98001003a3f741d6803318e21cc439b8039001a0f2c63a805b042e2984277852d0e4e32241a280310a22143463f8c810d0210ac239882f0f5e093c1298c73063a31da018cc83190a1dd43a3874d0c7e321c317924a801b1cac01c8033000200746388373146e0dd41b786ed0d4a32147ee85650e661cdc3ba874b0e9a1cd44ac912f225a020c0188c7718e606ec6358b0b001a0e7c10b8fd9077e18fc11e92b518f60ffc28a850d03be322436c8c8118de1b141f88b2a8073007400083730aca061c0198c711fba1cc439b836f036206ac63583cb0792017410c8a610a5a019c2468c7f007231cc352912c807331ac1cf803918da04140298583190e3d7428681e719021a94097808108560adc3e8824d0f4d00763a3874d06e625f402880330e8e1d341b98b73093e00740d4805f195a018c673401d893e123c1b9874d0e8e2dcc02887310e6e1cd40dc83cb0792165c047801d00b208645308373075a01441ba86ed0a5a1264352895900d201e200eccfb198a33d400e8cae80d31d343a38b73047a003465e8069199d01e63ba9059048e4bb428684e480d304141cf80390e9a1d1c5b9818703ce07cc11e812f001a1f447d98cd880a301640198a370e621cdc3a3874b0e9a1cd41b99401035e06940d993c319ce25f41e583c9011e336c00685950b2e11fc1138a6080671d1c3a68373127608a41b98051016215940da8373000202c42b2818700a231b43958c831fba01a4019805d146e1cc439b837506de1bb41e480790d2a256415b80b5005613bc2e2848480f31cc439b805106e600040588fdd0aca0f240c38c6d0e56320c019805d146e0dd463f84f3016a01e401940b5840e03ac3a5874d01060c7c08381f518ee079c637807f02123de43e687db06821fb464482331e3218cc64340b1893e01a2047c04100a90146034803300020dcc0288fdd077e107463d406986e6159439587750452191c034803300ba0dcc04780b11fba0efc05a40b18e8e1d34036805512fa05d405840b58eea08a4323806906e61c647ee8d151a5228e40b8820901d6298427785110a2a143468f84991a62348c02b8d1b068e020426487c6811f08a40348033146e1cc439b87470e961d341b9837506de1bb40dc803f02ba01543648079063e02844fb8229037200fc02a87750c8e1ccc39887350e321a9415b802b15021c9c36c848f0b2e023c11393011f7613bc0588d291a3e342c68d8d311a4603ac21382ee81631d1c3a6924b001a51ba047c7750452191c3a3874d0c6101e61b986ed0d4a2562034c22906e6159404781bc80ab1d243a68255053100ce114803306e6000463a80551a061cc439b87470e9a0dd44be83cb00f2017c658806380c6492a02ac7310e6e1d1c3a6893916e500ce11480010e621cdc1b983750066016c03485651fba05c4530808f078e4f0c27780c900aa1d1c3a68719249614b464180eb0c66321c2868f19092a32046448c7d010213241a2822b0f8d023e02d8373000215947ee817114c208a43a3874d190a017c2969471190501a6019805b04521d1c3a6837306ea01e4028856500be01a465e897d249605c431a8a610a5a32ea034c22900661bb41b9837500a2017c2b2805b02c21d1c3a6897d249605c4530806300d214b403340698e621d2c3a68069241e1d4c2a490370c0e01ae3d9858480d303243a487330e621d1c3a59085206e34c4283850d0a2212642728d1f24d2346c3408c0318c5018e3a3874b0e9a066c047859f1819017e02d87750c8e190c297822514c101463a3874d035a) (ReplayFast.packedGroup 6 0x266e2a78572825734ec1218642824b0fb44c54123825651540928123169504ae4e589690256266a4dacb2d07c226d2602d3a516d528662fd8a189807046479c81dc97e30f8c91f4bad893613924aec95d175a0fb45104bad87c22572491c92315ad2ea61f192c8966f0f8c59b437b88b60dea5cec6b712f92dde2ab861f23ca1d94829859496eb027c0aa4b67843e1f425b1cb1325a108be630822f14e92d7e8c485ea96b70f7c554499987da2662545d39d0c1a4f34322499393262a2c1f0897493270fa41ef899281cb1c040724b59998e27c41f08b7096af1cf439b87430365273e313910091cb1c347b147698272052401644af840a12ba3a7c65d11c9142607e850889ff3f7c4e7424f8ed21d3a0d1c4ff0345063e075824e808f063c023403581d600d247ac74b11e90b9e25982e696ab13dc7e147038dc21c0a547c027151d007e334801e85fb172417e49398ba224e25a6c4f320150eee31683ba968f1bcc89a46958f3a1a5216dc34b05b5058e19181628357085c0d54b398b7650ba282c50521a915f62be938296631b8491b4b2b80ba425a3f8c5b7216907de3cf87f0814b07dc0524b238eca5182590c07b28112c5e2a7942c961700948264ac3872e480a382c6e10e092a3e009927c8fd308343f44a8580263eda44dc89b26b5292e3168a4a950318948fd4a61872a4c7a52dd381257514be2f3852e94af01247a844af81ba12ba15cc2b9056e0eb419a87cc9473191c3bb84e4862f0fec05f80c1262a0c5c08680b0946f179c78d44758e7611d251ac6ef0a6243b250fc49d093223624fbc14b095125660a285d1216101ae0358b6712b24e4a4edc61f23ce4afc848495980d62d9c4ed89f712b2287a4fbc06b0bfe2d9a4acc95916ea4d9493649eb86be146439049598f3601ac5b3895913b717f459c49978dda3d6a4acc06b12b22d9c35f8a8f27264d941f48996939f3bf40654959a716265c4ac8a1f0b9e180c5a349cd8b8a48ea4cac551221124e60a484610aed24d6158826680d701ac5ba90c900d61d745ba48ff82fe2cd40c248fda81a40242ba43c5889e15ca035c76f127223f447f861b0c32484c1f683db132e2c844ca926f00d6105406b8071078a2d1c2e6854d828a06fa1e2c9390c2217d45af406b932a0f6c59083ed132e1dbc90989390c222d7c30b8b550a9a1d4c30c879f0c0e24d48cf82ad1cda0f140b089bd168e168403549bd8b9a41fa156c2ab055a1c5a4cac9390c222d7c2fc8a1e93071d9c9958393081e498a49cc79f127125661ec8f430ec22c824a5c5d722cd24e649c894b0baa2dd24a5d2f3127324e431f86431a7623f447f850912964bc45ba494b91fe23f469d86430c7e252c284c509063924e6949879512722dd24a5c9390f21250649d87a50472090484287910e621a6249ec5c10b2524ee3d292f492731d9c90e49358d721af4909493395a20fac62f492d8aa2493c800486790ce3bb41ff47e78c8e124c0db41c5a09e1f9c0e2492985ae5012484d3f1028e211a483c4b70eee1b7436d873f0f0617aa310c62124ed239638680df0dbe1b9c78148d58ece4b5a464c4b723ae157c0ab804b0086444243dc59702163cba43bc30304cd0e861c383a090e70754988425387920f2c1ab825290cf0d5c15e4853807a06d241dc38b253520be9da9032903b0f7c53e48178c3e4be2115c6e3045520360ba8f610c5e442c9db47fd8c3e42623fdc61f0aae42723fcc8472066051c7e947f38b4a457a397c64b0eae1cba1bdc657077e1bbc115911104ae0114191837a8fe31d8c30c87130f21007600e916d02f24432167c4fd059d02466a58de2805f038401780911f011fae00a802702ad1f8e1ab901a8faf030497d40f1829a04ec8e940a981e202a216dc2db056d1f563b187948fa33fdc3ca47c98a0a12f23e3c049008a07fa3dec2ed10fd1eee08892808f730e2c87793b08f6f424c146847e8f6b04340ef47b39cae13346b040a581e2010c05247af8abe157478347a78e9a44a43a2474f8b8a3f42395c7010eca1e743c94729a4ba4e5a204c4091dde203421146138c2649da393c6e523650c2e015830506160d548e74719896e408a37dc02700260a5a369cc570cd91b2637382fb06611a66375909e8c6705343194697829a09d234ac7010f25044e08983c88d1705c41c992528d0b44a41d4468188ce15e2338c38b028e0ea2329c38b074a42dc1458179005919461dd875517521d446238753186a0fac56482ad07c60fb45ad861528610eee1f583bb11221d4c3aa8b9d0e9e1e7c3c987910c3624d44998619082a035c56183e3169a0fb44e68f55048201c452b86510c063012328c5cd029606fa31cc7fb228918be0248041037518561c58c4a877718541dd862f0f1e1d545d48753186a0f8c5ad838b07da4294a184633851609d2317c7530c2a0eec61a84830eaa2ea493f89da87771c4c38a87550e9e0eec48489072746185c81584830b7a164c2c88223205a156c77b863302f90eee38a87130f3e18bc30b84872056120c2de92490b26440c0ba83bb0d5618e4429902c8c731dbc05d853f230a023c5b9462f8e2a1c4c3a98933126a18bc3c7841701ae3bdc31983ed139918ce120904a8c630e2c487462f8eaa1d4c5ce874f07c60fac5a68817158518563a987510eaa25145d68c47186e40ac1ad902b082e)) (q (ReplayFast.packedGroup 6 0x46618b82d7006e441402082550126418435790d3225e22bc33492af056e0b6c24f848f093a061c24c8c470aee32cc08c8dc91b9e360c6e38dd30076109c2b38449103e20943d6884b046616cc1f58abf0df22af208cc0ed0232208c41e8cad0836377a08cc41b023118d62b3803b089104666c28dd71bb6375401d8427175d024e16b8255006e4abc16d8317111e06940498115883a10846e240939b66106c6da40378232045416b825500821a8c14c83170d2641840a5888f05663f4c34786890d4e1a9424f848f093a126402a8059006e024c04183270646242454f94490f4e18d231dc7530fe518d631d86c51b9a36cc6e7863512651b162108db91b7632bc6df463b8c761bf436284211b7d1b163628def195e37b237ec4211b6118ee6e18dd30d8a372a049c25505ae010402a8499062e1274247849f0d261a9435186890d1e3f4c14c811502320acc830888f029600dc7aa80930a431bcc51e409384aa0b5c02083170d460a6408c80590126037e04487a71211024e08c811505ae095402086a305321a4c1c583c905663f4c34786a501be103c07c8091a4420cba01bc38b07923d54039904b044e1d1477a80f9061e00dc0438083065e1ddc32340378c5a3d5433f818700b2242406b84250f4e13bc51c90590122024c6dc8df31b9a37a46f28dad1aa2015c01b888a8127024c07080eb1a91024e3e18521107a20fc41587ef08e612bc6f08d4d0126379a08cc11500820b5c351825505321a3c34486a7062e1a94349849f093a126402a805905860ad47b280c701a2035454f863b02320e8c37e855f09be21f208cc2d70d1e3d9434981190dfb181c3cc411980b2010412a8499062e0b5c3518299056a031c08c863b9de64fba08cc05900820c5c08a82d70d463f4c347835128921a2433f849f091e127424c8cb9023218ea26fc79f09bd18ee3168255056a0cd406a80c705320b0c7e98055037232d49f88743087a130465f90030c7637c46e886fd1bed046665c825505ae0ad406880c71eca0104351829906a24674344869300aa01643e283290e8a04649fd46fd81da13dc38d8cad1082213437e4cb984aa0c5c08a82d7056a0344039849f0f8a091c0dc455f8e8a0ca62af8328953f093c2ac926690fb18ac6fa8df11ba232bc6fb47c584aa0b5c15a80c71eca0104351829906a20b0c08a868f0d121a9c18b86a5093e123c24e849900b206e465c823d27e21d0c21e824f0f8a14bc43e8a1f9bb237146ed8caf1bbd21f620d8dcf1b52360c6e18dc71dd6159ca0d47c59bba106c6e843298aba00b208ac2d704aa010435182991fa61a3c34486a7062e1a4c24f848f093a126402c887d284206948308cb506a20b0c15a85c70e860454894944901a203549f7818526e216443e28329143e13042f381fa86530ca482c9289102a180c2fc8ab507ae2e3a4fdc9fb178a0fac54f49fb87b60f5c56b4815902a0f5c1f58a32902b27ec1ed8a048f8b0cbc1c2c77709bd0c5e16b804100aa0954494882701760304097876b062e0ef43518689196a329c1c28c908f4f10e487745ad8052046c3d340919a9602443e28d4e862f24a402082d7104e0304097876b017e02ec2d6805504aa016440a848f0d461a243478299071633041e4810d233600b4585855d062e4ca40f248159252010416b8827018204bc7f785ad00aa095402c86a305320e2c4238cc303fa2c2a3e2c4cf1bd91f0e3e187c51056205423985211bd618d46db4cc39252010416b8827018204bc3b580bb00aa09543448c9099831a8c65a4cbf8de61612107c161040e083c1098e02997b108472a4cbb8f3e1e4a654cca902c912be74c8e3d1c2a35c431a84ae99730b5c020888f196913c627984f709e23b3265bc18f1d3932d612a90149967373420d8dd899632b741b38a7c995f1c6c61d4cad89ee1c6c2924cab8a0206b2004c211001132a62c081ac994f06940858f7d02fd3296323821b0c7d328e2b78f168a131e7c8f186430a1218fa4a5c77308b214c44a58553205e1282621c0d309790406120810093330f8c4cc4c3b98763184621859f1865328677682e8993f1b9c33282f90db108360c78e18840b08141058207042237ea102cc9f040a08346da4c9f9b56369a64ecc9d1b7e08146d74c9d8416081c7024c9b85f63e8264cc2830755202e2d0880a969b2d3464bd05d20810fe610f83f90231325633186650ed1324e4dc90909923016401f943e991f155c2ca49ada5c6180c90345a3991e168c4d685a11341168e2d185af174d323e4cf8b8d0b522e6a646c5510abe055a0cbc4f7032d322e226928899132a7455185ab152d321e3bb9278990b1d0c2a98555273e4202641c36304da1b4a640c0a10de649aa63fc2f90cca4f3a63ec7670c22478a63dc2f904cd31e62aa815496eb15545ba4c77a7be1cfc8534c758ba24372639c2f90cca099a638c5d121b526d62ce81b88a37146c390410f8b8a05d40dc93f5136a01dc013855b021e093c958405f82ea017a637c70d01bd31b63b286170f2a44f4635c2190fa131262418b3891b700a400b815c80371db4624400f801e006c02c88da936b05d40dc93f5007e05724c3c9871369315e70c83f11ce931262cb8c4789a20d5c23a4031818e442c0184c379c321c6c71b4a1d943a284261ac6171ff1301e13b8285005900c63b68f6d0061) (q (ReplayFast.packedGroup 6 0x387c2c085010e8a11dc0718829035a38b20b2c05300fa04241288e7f1d76394c3a280e31d9213f41678835106e1f6c3e7816501d20eb41618e9684a314040b385811d823a1c3a2842701c611cc76c8829035b20cc1674167835a059a106ced11dc23b0c718820f0b020a9c084893682630b5c01b816104aa010488292af02621abc14c87670785045602981970229072603f807d1c1d04c6020825505ae00dc0b08317220a4abc0f9800927a2223c16d849f091e0adc00d8c4701aa034406383ad225e1bdc24e81870932015436086790ece1e641e18c91089210f494485df0bce072409892cc8393058410281c5039210846ff41f38ec20ef20e4c05300fa04247bc87d90fc21f6c3f28831039207cc28081c704a2396a0f9ce7f07e23aba0e3c0530a02160480582511c9d071671f841d1d1d04c69578161040a014c27b813102da01f40848f7905721f8407588311c8238f490f8e3a82db38541068df88263065c38d83eb11bd045674d8ea5031e390a082c8310af901863bb917e8077014c74b8d751d92394c19d84fd040e1efa004c49f091e00dc12a82d70082015424c806105b6441495790d3056e031c0608f41233e1e7c3ce857b001205b4108912f0eee209c0b0876707860a4c19790610cd2061c19a83ad038a00ec6cd8d9f0fde146428287f309f2368201dc211020a05943ec88210fa600ec20d8e948077159c01d8131022a112a0e2c2b701aa030486987ad1daa3b1c6d28545084e041401d84c70dfa05920b6c1610082016475c8d971d223ab42b3816d0f8a30ea0b6ceb902c2010402c848f0f863acc2c083691565002616b806104aa4abc16d8009038a05b42478e8c82db07140b6800909320b5c030910504aa4abc869919f0af61e743cf8f4100820adc063803702c2015402c849d091e3abc3e18cae838b07140b6800904aa018416d82d7225e441495790d3233e1ddc02082b70182209c01b81610ece0f0c149832f093215ec3ce879f1e82034406383ad00aa01640dc849d091e091c3e181e703e630ec38d8e251b3a1fa473f41c5806e002412a806105b60b5c8979105255e434c8cf877700820adc060882702c21d9c1e18293065e1e7c0c380d10372123c1238d911ce6079c0f98105038a38520b6c00904aa018416d82d7255e123c74c841b1d61002612a806105b60b5c8979105255e434c8cf877700820adc0608827006e05843b383c305260cbc24c857b0f3a1e7c3cc8f4120c2061c06a80d1018e0eb402a805908de1f0c2248329001205b47bc81c7042205940818105212600b46c485e70879071e6ca8e1b10d239240f9824682db0b5c24c803704aa018416d912f056e4abc88283ad008241848698f410ece1e648cf87770f3e1e740b083c3052615ec197805900aa031c23787c301a2035422480090bbe19a43ec87e5106620840b68eab1b2a39dc2138105007612ac2238eb5098e179c82c8e1b03ce082c0e3416d8fbe204c3ec883305ae126401b825500c20b6c89782b7255e44141d6804120c2434c7a087670f32467c3cf879d02c215ec02c8055018e11bc3e180d101aa112400485df066a0844205841b1cea315c25585e71d3d0026280866900820304413818718761604004816d084e402c414882d10421a4431a816b042236320b6ce8b1b1e39c4108810528f205b43ef8e931026179c5d18e128013140402080c1104e061c38d87f3093a366473d8ea9020a0dac00447f38b0219a4213900b105220b441086910c6a05ac108849d1b251fbe2c087f30fde3ab474a8e7d1d8a0844076807f09e602e23f9d47902d608446cb47ef884e1f643f08821106218d490f8da28f8b123c3e1c76d0b2e46dc3a1850a8f5b434c957912f1dc63a9c75c8da51d123b5427980ed0422041403f82b88dfb1f64410844683333c8c0cc46c586c60da4588463980fe01ec0408d6c849f157c12740e181c203ac6b145ad8b9215ea2bfcef30af1159621380568a1731048a844238aca142a1d9ccb71c89093e2d681e480c30b5c12a80410d460a6465a8061071624a2030c04105ae1a8c65a874304aa0a647e9868f006e058424c8269053e1a9c24f86a520c20d44a24824f27de0182169c2d30b0230ec2bf8e9b1da21c6c76b42d380a60ecc2c18ee11c6a3b9c1698ea487673b3c7138ed51d320b4e03e819680c305840dc8229070601844fd82d307660ede37e83db07ae2b1a1d9c3b30d8a2a8c5e58bcd06d2451495c842287670edc1ed83d715b62b043268a0722890b4e1d986fd08361b145518bcb0c720b4a362c7530d8a0fac2d0915f15411bf654c83eb174d1b161f58a96823316045a64115898e079c82c405780ae14047c140938ed60f0a01bc2d7006e44143b3811901260b5c12a8037056e434c957912f220a0b6c24f848f093a126402083bd07860a4c14c86f10ce61abc362862d01aa034406383ad00b2311c00d83c90c56442c86c9289087a14bc197905903ce287c08a841b1b8636a43f48db3111e360a362c2d704aa00dc95790d30f310f0e1c583c8877b1acc1e4838b0531046616b8255006e0adc06a80d1018e434c9579105062e010402a8059034a0f0c1de816f02ea418484985b281270b5c12a8037056e035406880c721a64abc88283170082015402c809320c219cc08c83c3077a05d42d9c55f0aef1e64224ccbb0c55) (ReplayFast.packedGroup 6 0xb5c12a80410d460a6402c80de800b0b5c12a8005255e1a947e7800b062e002416b82550082001495786a30532050c09b814b1fa61a3c34486a50d4e19fc7b283ad07720f0424e888f000e181c825848f006e05848f68213030e127c24c805500b2466c0c7825100722214212803b20b2131c169816b0fb21f844198831034600d4764820b1d760b3c73f403b84aa1a8c14c814b0d1e1a2435286a70cfe0eb4303904b02c247b4109818700aa18e401d80f9006a065c02b851d1876038201dc4fb0d463f4c187867f0426061c029820b02ca00ec084858302cd00e601285ef0ac1002e00482d704aa010400292af0d463f4c34786890d4a3d941dc83c106ae001c303848f093a0c5c039805500b2058c0ce8325031e024428b875a800b00dc0b082d704aa0104002912f06a21a8c0498298800b001c30380050d261a3c3cc4005862e123c01b8007042612740048187093e0b5c447849904aa010402c82db220a0adc86983ad018e034403d800b09ea00d42c1800502d603b407587e11c82041471d4035806a03b4106403589ea084c029807d1c5605b46fe8e090e3601fc0c8400b830e083c0e2800b0842394a005c5030426160c002816b015a03a43f087db1cb620c40e34007891e12740048317030e127c16b888f006e058424c804100aa095401c84c7008e002c16d9105225e0adc95781f3006a001c0e280e90836391a03dc07b03ea050c14982990de20cba003c08101ba02e400384211d4102e620e8eae800f14042c080058172001c00240dd9cb6393c7298501084e0932040c2070422391a01ac161188e0344063888f006a081c10882050262392c08685e7035900d61d6888f006a03b40758e411c7a38ec0cc921e806b13dc44781610036311c06a80d1018e0eb437b8187008201f4098803502860514149829922de1bc435784c1065e07d40b6871b010226ac61d40818842380201ac18709ee0eb403e816100a6010402c905900f62c840b688630f9a1c6c41c81030a4a18b401a862b0ece43641e18d80806b380c71a80351c5101ee08681ad02be00b486c919d11b5002e004831705ae010402a825500b21a4c3518689053204dc0a183a30e8a002c04282510abe0d447b283ff03c5002e01c84c7008e1bdc16b804100aa126401b8009111e127c18b8187093a123c33f86930d120954351829902860e8c82c80dd09ee045410381c901d63f4c00583ad06a20b0c15a8f65080a0e14048400b80a601f403d87cf0f9a20c400584731c46132c6aa407b80f602046ab407d80fa3dfa0e4c00905ae095402086a305320e8c344869300aa063a08ac1151abe063e04487450872324208ac4cb0992357206ec4c701ba393c72e874501ce1eca06ec20701ba35d4a038d7b1af216040b3874502123bd46ac40dd840e01ec06e81151d823aec28081e8822b01ec26384cd0aca3b44764874501cf178c28692da808f00e4263848f093a0c5c0c3849f05ae002444780370932010402a8255008e1a4c35186890d1e0a640a183a320b2039c7728ee31da6397c7628d7d0e8a1604103842701ba13340028edd09de178c96d40e781ce04540c78ec7099e35fa08acebd099e35da073ce51099e3592023c48f093a002418b849f05ae223c01b81610932010402a825505b6441489782b7255e434c06380d1188e011c1074039891e12740048317093e0b5c44780370932095402080590072039c0e4811504164abc869820f9d6e107472f420b830e0954351868f05323b8c7698e5f1d463b1406f8581040e03a42138edd09f200120e4c009062e0b5c01b81610082015412a80591fb60ad47b29105018e034406a86930d461a2454f8299074616ca08ac03901ce123c0048317093e0b5c447803702c21264020805504aa016407c912f056e4abc86980c701a2311c023c115008e3ae420f8e60808f0eb40c38131008e04340d685e71cc6063c76b41ad8a220ffc0f2404781da058410281ad008e13cc65e404780a61f343e581090fb638ac0238e04835b01fc03e8e10826305849e8843d0ece324207cc3ad030e058402a82550cfe1a4c35186890d1e0a640a183a30e8a037c12884f1193a045407680f91dbe3b340c78e58822b0ecc75340f98102014c3e787cd10620424a088e2a81231b5c04840e7a25a0d2c35280f88073123c0048317093e0b5c44780370932010412a805902621a4c35186a50d120a6401c80e71f9e0e8c37b816100aa09540cb82b51eca031c06880d5233a2a7c2af8449049e07241078114832f13dc0a1867f030e0eb43a280df04a206b40cb8477282208cc2c08ebe832f065c7118e1d0852082a128c0851df2157c3da420b89ee05b47048e231c3a1c6c07682ee832f13dc029807d041604240cb87cd041b03ac71e40e785ae095402086a305320c5c7e986890dee00dc0b0805906a20c9404980df0dae039a0d6c82d10561a4441e8f7916aa05b201cc00905ae095402081310d460a641d18317028604dc7e9830f0d121a94349867f0dee123c24e8073030e127c447803702c2126402a80590072021c0ce8351064a058c64883ad0126037c36b8425223a48842068b2b09de00ec239882d0d223de471780471bfd00ee01d8eba82cb387c70b8d590f7e38b201cc67f0dee0954a248165010a157c01c81de82cb08340d6820b02c906b67178e0b1c4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54496c462d855200b2309c511077a035c07a82008c1f26f40a285cd047a190c8c081fa8c0f152412645e78fd60ea22f1c1df0f6a1bec13a407f8c960234641400f801e01fa2bfc00f0afd002600780088abf003c2af4329801e0ca2284c00f0a11142e007850a8bc3003c54f45b3801e32522c1c00f14ad16060078c848afb003c6034567801e1da2018c00f00611596007880c8a77003c4a04529801e1a12293c00f0f5d149600787b68a47003c2f0451d801e194a28bc00f0f75144600791848a0b003c8e94503801e4d9a078c00f01e10076007801c8a03003c3dc418d801e0632162c00f0589056e007815a89f7003c9f140ff801e03fa18ec00f06390626007818889f3003c92d44f7801e424a27ac00f1f2113ce00790c689e3003c7bd44ef801e4fc2267c00f2109133600793bc8993003c57b411d801e047218ac00f0629131e007918a895f003c41d44ab801e3f8a24fc00f210d11de007912888e7003c814446f801e14a2225c00f2465111e007910a8873003c4ea4427801e149a212c00f273d10860079350883f003c8ea441d801e458a206c00f22e5102e0078b0a87e3003c88b43c1801e446a1dfc00f20cd0ef600790828773003c7e443b3801e3ff21c2c00f11090dae0078f0686af003c78440d7801e035a1a0c00f1ded00b6007802c8677003c77943378f3a1d9c20792c1111a4dec3c943358e9a1a62193c40f20550c96007838d0eca2c8c30b902b0b8245c42099233220e090432043238cc64dca18bc40f05df4cac16dd33f07910b5e1c9840f21490b4e0c89078859f0bec48342cd8c224272161c00f0f3e48d215ccefd1fbe007a032c61127f601942f742b58dd61c0425b87190e4e23bc39c82a786a61a52149c00f0ece478c20b908684d7155c8158613186909463a690d6849f1c04308816503463f8439d876716620e049fd424d8c961d5c9e0424ba07217ba119c73d0e820e3c34a8f31166100063ce8efd0e62000402d916504ae08cc186941d06a61e4a119c00f0f3a3bf4000860f22ca1ccc39886eb0e021a5438182f50e5a14ec3c842138dca5112108c6e518dd001e0039144841f1bcc0508330841b47ac1368363000f001c42b41f386a623bc0f994128233408c08c8b3084171ce434a42078e824382102c027270d07ce39d92db01ce40920f5c65d0e1a1b7a0f4c7630e1a4c4c63741c9a6fe03cc1be41c78dca12dc3c786da838b42746de873f036b12dc1df94170bdd06b63b2818e8353003c19492570059068e308873f0e7217ac3678164833b06443a2419987c601aa0cbc75d0b96063a0c8c00f1db5063e0078611227614240b2416d826e05820b5c2411355059e386906e82cb18448784161801e4b3a098c00f04f24e7c331855e825f14bc36b41198cc625ea08ac70d22fd0426308879f0c85018632e870d00c21b62082d3c90401040e229857281f3003c0a6912a81db03ec1a4837e81d7042c0bf40e98dd63d6a02ec05d075103860a8805d2101037e1d487430ae902de0a8857881271be4992405d8e8615e202dc0a10de60cca02cc79f26f1003e02d8059016e024c1ed83e3001e23a402e890501be230c0a181b5047a43d206fc00f01260f6c05b83e311d20174301890480bb17440a588aa801f02dc00785d71196092a007c0b700b6017423a809307c601640de87672356092c007823d0ee622fc30288ea812702dc049805d00b6037c48083d1122611d412585d7001e1dcc4de891f0c0a234206fc093016e037c2e885d721ea24ba06fc093016e22ac0a58143125e180c46840b7812602dc06f83ed07c2232c48040df812602dc45c83e311962262007c05b00b2003c0de40dd8f4a02ba05cc15125b215e2007c23d001d02de05b83db07da227205bc91307b222e2049c0931e1502cea23919c815f1bb489a40ad8df21c72049c5d5108902461668d4281031544861407f8e860ca403ec303080901ee025933680af1b5c36e83552831015610090e910a5014e89791f2808f046c5f640418ec2456a01cc767007100ee1cb90a48073032c2078694806f4e9c58085a115f500d60f5832a801709ac5664009810a48a2003c8072759001616b804100aa095402c8499006e0584004849f062e061c039849d091e001419a80b3016e04bc9dd867f0d261a8c35286890d1e0eb47e9829902860e8c049800b008e001c04183270646416444284c7084a1e9c01a80390b0206a4239403980723a741a08e7280730cdc19d8e82806b02dc057803500723a6419b8e80806b20b44158691107a3de461b8522800f0164020825505ae01540048317091e001419a812f27761a4c344868f0d460a640a183a3006e05840498047093e061c039849d0d4a002c7e9830f075a19fc05b80b3111e1264003803500763b547638d7f192e00e201dc03b02123de465487d91d7a35dc3e09040807738ac71081191ab500d605b80b306820cec01d805300ae160401a40579c2a0674704405382123de465487d90fb61f043f684af033a35ac8208e78807700ec7bc87e10fb620c43f68039095e0674740404784a2466a01dce19033a383201cc23328223afa01accab02d5002e1d6867f016e02cc02a82552336094401c8341067600d40ce8e971d42002c70b40399c663b8c0058ed2806b3a1c7058e7f001704246544007862e001419a812f2776) (ReplayFast.packedGroup 6 0x221455b85fd15552d965b285fb16892e5e4db85a917d12e462a9836a89df13bc0138160971b052c8a44ad382a203842bc829115a52d760ff8b5d00112e0e30881f70f3e49c438a85108c8316f4416452b8b7a185c5fb852b0c8122362e490d921b6154495a888d089e12fa55fc029097d05b60b690ba9487290c3028abe93af1844848480b9016303c2d789d694d31d8c0c7499f970616ac2d8899e8b27164c5cb8b908b2716ac2d28b8c8a5714ac2c98bf6945b28b42fd860314d128b661085ff149d23e62f98a4091d728b447c88ea9813302496f8a149813180c9744b4f8b5616845a74c07976a17fc5154bfd970e18145154a6d94da294c2ff8c2494db17ec3018a6c97ef40ac83e88908b2714fc241902b0c2e22442de8feb0b252fbe0df810b03792f6e2db90b2975f20ac1d34bab88b213b25d1c461009215ea1e2c5d10aea17441e2856685ab0b548ce81cd27ba035a5cbc5a1173d2e160d890ba8fd30e343f490ba953f49045f785f71829293654f8b928c43188430f87d0848f091c52647558ea21d525c1c9a50b5e2e4244ec1512741204e409889d17f929369778a4c945b23e452748cb972a180c516406380c6232a1fcc3f9043e057c1d34b7f82a202e41d38461089e11da5b7d0e500ee3d1c0a285d1221215543484849965e21225b6c3db16a72d4c5c2860117212d7e595828704f22c8a5aacbb90bf62e5a5a9c5fd0bf62dfa5a6d2dd0bf61ca2595c3a50756053423b4227844e088c2c94b2388ee03e41d34a29945217fc3028b8496430f6c3f74b1f87da0f6c4cf860312bd2c2e1ed8aa195422e442ff8a2493fb17fc2fe89fc848f180c973421780ee052c2e881bf0376085c1234b05871a3c8483a83fe9257052c4954079874a0e9c37d80788bcf0e3c2f34b018c0a488a514ca230bfa28a257dc62f05352bde2e890d88fdf1fbc5bf860514491fbe3018601144506560ca87ef183d2a8e2e490da92372a8c48d8ab68eab1d4c3aa8ba0921324241964a1f8e72287a569c28106752b3e2aa836a911b22348624acd8c220fe48f14ac78b76153c08184a98ace12a2561c6050bf22e0a521ca5f0bee290a55fc5f917ed2aee3a486ef1fd9073e38e81cf0c221f42559cb8f0bee2dfa551c6030bf6280a550c603163d09ae3cf8d3d04d52a7e2fa8baa9533012485d4a5784aa0ada525c3e324f529164e1879d0ece23bc2e6818c947318440b2832920d617aa320c75b0c81287e39f861116be05920bbc1770791286601e8200940f292c58240db882e036a4f5c70f097921a63b3840f265244bc43449e39762055a4eac6f1254d27460228049040127263df86190a1120ee41d8a150bfe2d021acc7670f821e4c1ac83ce938b1d04129493d82ea24f24e1c4150e1646ba4ded453184a16c44e4499b836218fa4a0c1a508e924de0868f289267196432d882a92271ce43a0873f0e92094c085817f01a2088c489492f959e17ec55d492995a617ec55f412587c6049248fd12f21a61b6248cc17904a5244e32d82b7067906e60dc81bb00e24852484d2cb065d24161b58659095d240606180d3048d23ce79b8bb091df1d9c20b861b0f2920a641489d1181123ae3008a4491d317cc2fd8c1691bf0e2c04788d19e6e3fa2413c5d1218a209c86c48cb93c616ac4e148c3889e12aa45fc3e3263522e61f689c4915f0f8c5a948ab8056005c14b489d8c02307a310c5570c41226647786da911b15448eb488b86761d12442c5fb0c022aba2a0c74b0aa21d12296c52d0a82035a43ec41501ad102e00b840a90d30e2c1e7933f05a920ae0a9882a90c7214c2ba857308a6159a429c5530676159c233857a909b025c06b42ef87260bba425c5f50bf62f6a34dc69b0b25211607c8200908303e4423483fa85615d241ec83d131616a459e483d8b4216bc4c6483b8c0628622a6c23d0a9920e67e987f2906f07dc26f87be906b1d0c2238461212920ce120831c906316f403b823d27e920b630b8508905704fc01647bf8bae1e7c3e183410f7d20a62d485a11385209e2278566872f0e5c9ea45098f3e1422161c79f0bae0b0c3e18340904b103c44648238e2a1c4c06b4821827a00b240fc13d0afd204e2fe85fb17dd1ee63b3840f0f72260a406c55d21351fde1f18b6e8fe72b0c96b4671850e19c23f7c1950c06299a3f6c38b108e1fa61c283a48fcb0f8c5b645598ab2140a3f0c10d02ad1f7e19d81028fb712d41b747d9871a18cc85081d105a516d62da899a8c1b183464747d38946411a3e7c4bb0dad18d60a886350ae91f3605081fc8f971bac89a47c58296458208cc79d0e021b8408c8694825f1c04370872b0d2a3f8439e8739025e10023e1c61b123107ce1278611192504660f981188f83507c3c947bf91e6035a284c5090f211eee3cf8551218a4fec30892948f7304c494847b78ec614143a247b38c92157a3d7c36d06e2035a3d6c797043240ea3b4c7630e1a1e623adc0c301a6090a399c62701ad1cc686285750aaa041238ed31503ca186c8f14105820a07fa38dc70f0c250cae1bf832a89c305143cf823d0b9a080432384e10af51c6625b87f68e0727ac46c46fd8b963c2a26fc41509bd1bb63ae850925e11b3e28c84e8842312dc10846939e0a0a743cc4691837e06ec11a81848d0b0cb4198865381e60dfa321d33f280518e602690428c6b)) (q (ReplayFast.packedGroup 6 0x281c1ed826b118a2a845da8f1104d2457c3a887550bf62edc1f586ab15391d561f58754918b281c23983db04d627dc0a583b7125a284c60388c522be1a049ba4a0788e60f6c135876f169a1ca42ff9365143924761f58a9c9197113423d942288e70f6c135891d16a628a44658779028a2a3c9cd84730ede1ca42fe8b128eab0f6c54b86ab24610ede3a9876f076e1aac3aa491d87b609ac5a98a291e8e051459987531196431485f859d087e0b7c50348cba6864cb23e5c76f16de25f23d2ca510bf6180c53545a38ffe052c2d14621829631d2294c37f065d1496043808306610a3e8ae828d051e051c09b852508aa1f2a147c28d0de60ea4147874126110a3e146915d075214a43a0828e88ff10fc23f40b1847602c229ec7650c4105ce3b2874d0b2a05cc93087d1071a449a192c7a50b82185c192853d12390c963b28617064a1f42392c76f173906de11e814303f643a40db41af8a621e7c9a2863f1ece06bc30888cb09cd11a63cf81ce81bf1d041c8838f0cfa1154234802c807b17340a588d7047a08040fd80df007a1c923bcc8c70ef1288e62285f914cd284e46b814b141324b434090e08b0b1bbc2eb86a308b628d4298858508663e1425049c195be17ec57149a9942617dc50b49a5969e2cf42d28b40809f117402749a3964e17ec594499f828a399c253856688a30a348ae90cb074a11442318476933b1d8c4afcacd0e8909ee37787ff08ca4f7c13d885291eb10cc25048cb9e4a128244fc61124e118d623290be8b471194499892d159e15e2253c39905ee107620289250f6908963b7897d047a175c5b7807725ba06f491c8225209618042988b62836f050c11e82010bae10740db8abb0079037e2d68be904fa037a23fc269066910768ae828d094e42f43a0838f083a11fa239c36b08e50f363cf90dd21b61dcc22c85310aa618fc6528647079a4a82135c3ed07b609ac31a899f0ede168c44f86408c6b0f6c1f6826b0b3a18d44af86050bf2267486d89a28c6b09ac2ce863521c922762ff8603138121e6146845f17051f4e4168443182d16d605c85b484d709ac4b647cb88ee0e9222bc65511e903b602d80ed041d02e605c88d708ae131a3d4c45708ed1c0e39d91e28d633d941a8919c8c73236418a833e8b6b41cc0a88639017109ae1ed826b178d0cd6381805a84d70f6c43c826b0b6a0cd44d486ab0f96221c3d487b11412232c7a680930c0628c219ac6b107b62274135887921ca1aac3e5888110a2269419a87ee8b6b0f6c35e90e50d5621e44d4889d04d616d44658a3f0c062e643e98a248b6b45742da8b1708ae11dc48749a987b61aac44e826b10f21f2c4408851163e26962da843f22ea40345fe489d84d624323e5d17d155509ae43c90e50d56227435e826b05121f2a135c3db0d7a288c43c90e5113a41b43558f4d0bea26943b8826b07752696440888710a21ec44d4914504d21f2a44ec3db113a3d341f685fb1349288e44e83db21ca4f9c7a683ed061a18044ce489da1ca227443c49a79e6e4a92479c8f302ad1f4e3e990708f971d943cf861717ee034c79087d08e671e743e5452b8e6614aa4d0c5bd134102be3ce80ae934320b4399c0c917ed18a6314873290f321e41ed8bc690f31af44d390e50d561d543b888870f6222041ed89a11446152435b89a922be1934134943b10f1288e5d28ba101262baa4d4cbc315de024c5df49a1a1ca269c35583db07da243c4d089a9070615248dc49a787b63d3435587550ee222041ed86b7178e43945bf8a3f10a20fb44d39175087e24342fc85c921b2268a2c0cac3144617dc51340b78b0202da5cfc33b05ee46924cbc79d132d28fe3b783ed284924ce85387ff12660d8247cc8f9147d2e0e8b5852508fe1d041cf46818e861a02569d13b170519063b2864082db0e340b647d988861f623e1c79f0f8515362e6854c905b1d94416447388e62b4a566c73d15992b4e46b8ad2904f231c413442f885e328a2c0c8d70b0103963ce80e4939f1d944e74a8f80522a3a477c79f11dd24b62a993a8817b025c05e45018e9a1402047c38b011d132e3a5892c805f132c01741298dce04a25c0c38b256114968ae852483134d5c0c444c7898e2caa599cb810bfa2e7a4d8c5f9166526be025901088e7235c23945af935e16842d789b0935f26bc2d48bd098431bcc04c9442861b1bcc1418c99121e0e3c6109011013e0ccc18683309843083c02d830d86da0c3260fc21f0bdd2b363a18acd27f511b6218804b08d9222e3b1888a86fb02ec063837c98331d0c2aa8553084a0ea25ddcbe92151279e5dd85fb1731277e4ef85f313cd222e282888a8a0744e42ab850294a3308c2ff8a50971f04fc0b04a5f8be617fc52f4a25944a180c2fa8a26944b2e3c2fc8a24982b235c5af845301712d9e3cf85510c224fec5b391e2976b2e4c2fd8bb497ab4bac60a4bd3905610941d54a07970e17f45da4681871e20ac34084769097281c5e992eb05da212a5e9cc1505da2f4c2f98bd495732ae42fd914e982f1e7c2de8c6c982b3064611431388260c4c3ea4a0995d2180c5044c0f98d6478a277c47709dd2dfe46b8b7e97d31184227882b0676503a486c3db07da257c2ff89a4918b23142ff890c976343643bc85730af6154c41540478e8a2ec40234aab87da26a232fc65f08fa11342ae9422910b) (ReplayFast.packedGroup 6 0xf43b7817d14de085c0a89073016e235c1d3804b1555085e48689f7017f17440a58077042e02fc1684a6f96fe24ac4864a6b8b6e2dda3ddc5c90f75283601e876f0e9a0ec40be41198f3a1c043b280e50231282e3ce8701023304643c8495b941617d450641b58c22068c16681b50e05219e30892c503510ec63728fec82fb0e34221874d12b64efc87093691e422d7c13c817d0646108c2ee8a6b17d62ae47ef91cf0e1a1e1443383b094bb07449af497f850e09e422180b7089e047216ac0bd05a9003e78081d5001e1d123edc44302a620ac37287da92b70e34221874d1e4242ec143890d02da3d1409b8a4914ba28f4098877d239d08c64bf85ff12b507160e287871fbd08b6116823114dd2c8e2a78103105642b2132c41d04ca1ed698883070f692c7e0c88540962f1bac2998baa92d317fc5de492592d217fc4f4430781a20c1c4924b09866a2bbe21f91b4892f02842268cbe857b30c457f8bd90fea2e6a07bc6e701ed01d603a8495057a124e248864680eb01d424b849315db3294121864695d7054c3f747a982a613d2235c46b0f512ba660c8578959f2f141ec89f095872f841768b0e868b44441a28f2a956710d478f936c955f455c19485ec814f029c082456987b615a2555c3a305060e440828a3117da029e0538a8f817e0792535c1d50aba12ec2f8443d8e8610f2460c8c12261285e5af86638cc60c2e1858a1680e301c40df41bd80e209040de4a6787b6289252ac301142d049e093832c94a7299c19c914b14a613bc13c866305911f2e3e58c1d0bf22952533c28722411c1639c870494a70eac1d281470e861cf43a08a5285931b9481382c90dad29767ef8a3c862b08ac371831500ad294e3a683390dca015a528c8c7145e2f4a15ec7d71e1e0ba435582bc949b14c437284ec854b380471c8dbb054a39024b0c5fb12c11fbe19d8bba82fb2a140be445388a61fba520c5ff17e928d62fc8bfa94630e3423b830b144d1f6e22987db1eb51c1637087050dad28be01484bb05c528ae99a8ff1080128a61ec8a329377272c30089ba890b12142504a278e82285c23b459f916e24c44a6859f127d258e619860314e921368f086030bea258a23cc44d084e0b942198479109a139a172c2e50941229e2d885ab114d285e25a9026942b359c613461d985217d462744b989721872503c19522be1e924ffc4810cba3d8a4dacb2b04fa0a2c59145918b36069c2c844db89b60cbc36a928c8ab349442ac802c9363032c181919c935f1bbc89a49a9818e295a36dc477175d0ce604484b509dd0a9619c82a4876b476c16042c986aa0c12160c6d90db602240c8409181220b046a082c91cd1024673580911cc90b4642389888597012478e87450b06196414b42c785a20b1c1658d4685a3350c1688e6a876326a41da83b11bb526a66e08e6e93132c240dd49438052005c0ab48cd81aa1122465d1692289012e025804d07551fbe3408160887b1d0421e47d384da001a3e5c6030bea29923e2c3a5074e012478946cba1960a344d783aa8c1b1db42e081750c19168e30b829288cb306c2fc8a5286c31d9c0c740f581ea0d82090c5fd0bee181452e40f58ffe1194377939b24d601142bf81210146030c07a84c51e5911ce4c485f7131d0f3603b853108e506be3cf84590ee60f3486e8eff035d06364778767228e270c0c644bf935218144d841dd91de1d9c27e861102ca092c28784bf00ca00a40ee45818b02285c2fa8a148b03180c2fc8b3e8a7b28042fa89fe89fb103c63e44e38ece059226ac85110be45d49b59226888b2f742fa8bd682d723bc0fb84df08de05ac06b4429918e23342fc8942876f17e42fb8a4086af2abc3028a0284f7280c2fc8ac884d71b2c9c8842909fa1112112d05523ca12cc0e9802c836f016c8b288d9067e095c043804d085a13ec26689bf251900f601e83db030600f41ed81ad145e17fc5dc41ad807a0f6c0c1803d07b606b45c4826b26ca2d520d6c3db007a17f45dc41739a7a14f201ec225035a06dc01e827b04d611442e0879f0eca40ac30b818f02e60d5c2218f8e844b09ac0db935504f506de112803d04f60f6c13581ad036e1fbc2c2828f0fdd06de0d6803d04f606dc1354225807a09ec13581ad02961e8201ec27b035a09ac01e85c10fa500f613583db04f606b401e8225076e2e4c3018a2a876f09ac1ed827b035a00f411283b7144a1fbc3cf8acd0c22138c26a83a904d249648af44d58c221e7c3a681b1031e18fc39d85eb09aa3fb2271c79f2689089613583db04f606b401e874d047a050c1008225172629343008b871356138c7f64225835a09ec13583b70b4500f63e2814b007a31d42c0403d971a0bf401e41ad84f60f6c135876f044a17043e592dd0bea06b49c045698ad22aca3e5c76f1e8e2874302900d1625089613d83db04d61dbc3e592dd0c06089450e47cb8ede1f2c50e86050bf22c4c6389380918b3d9c05185390c8d168e11e81431e2207ec13490e9136a457a21bc531086d164e0a592d9178111ce25086f30d5610cc272427b87b609ac3b784730b261bbc13d8aa1169a2ae40a18f1121c24d3c14885270e8211dc22a84b32512122c21e427b8b4625f42e8827a8eab2ba42fd8aec8b2711cc1ed826b0ede281c3aa862115422ae42c98143269e43842ab83eb0e8232244658b5e8eab))) (q (q (ReplayFast.packedGroup 6 0x13bc53384bb23ad167e2cf801d0c6224322cfc74d003a18c401e86e71fd915a63129276825304a402186c88a17406c3c844cf8f921912222c431238910b63cf87430e7a015c2168acd097a468c06987d0803b1adc00e44298f1225ec36b430b8e9a237a172c1530fbe20aa16dc8ef099d092e3b388d51e6e1fca111c50f049505ee0c8830b0059047e4cd923c816f0b0404381910f9e00b2034c6e10f3a1c040348a0b0e5a1ce49ae8b3080d3282c3e48704803b1af4355811f016e0074034859d07161d343b38223090e0b6c13c828705ca2c8c0bd88d102b62ec2172c487201a1de2111c0b707161d9c08f801d04460b6c17282d928790b963b38f37037108c609f81530e9a00b421887a88447047c05b801d0ece0e2c16d8279050e05ec01081b985b24b5a0bdc38b0e9a0a7c01486da823f02dc328801d8d56047c05b92e5016e0e2ca1b81b9023e01a405b838b04620e941348223003a03244538bf707da22c200ec76f016e01a41c583a504f20074423813b075e1d9c2ce874d16be056c2858517086a49940bd86170c4e035c172853517d508c60dc80b70ece047c3a688f3108d088e3b785af10ea20a43689439101506e605b876700d216747aa867103720d1405b80690b3a1d9c0dc8f550716047c3a682310446008c01280c90cce1d142b08bf710ca01dc9fa4223816e19c4111802b09dd088e11880b71eaa01a42ce8767037219c41c583af0e9a00b4218843505b60b641e583c71492088c1a082e483730e2c09b81b907510ebe3b384151f2d08c605b8f55023e01a42ce876f147e205c2cf82310ce23d5417384ee84633d5451e411f816e047c7908767081e4c6208fc069016e0e2c3b7874d023e0b6c13c8287003a08c419183af0f7219ac5af43af816e0ebc010808e875f1dbc05b806904f20a1c00e87670b3a0e2c3a6850b084a1cfc0bc85950c2e2922118c76f016e01a408f82db04f20a1c00e83af07da17d42fb884d0f722e5a00ec7670b3a063c211861f0aae44e400e411f816e40cc08f82d90c29047e05b80690ce21dbc08f903304f2211c09b8f5507161d3411888b714a619aa118c7670b3a00b40c8919505b20f1c79886df0f1e142452441b982de0e5c00281ba8263064401691950dae1b743888304823f19c47aa87670b3a0e2c3a68569141a167c819827902620ca409b816f03723f52034c6ab00d202dc1c5874d023e110c85d8f4504522e3a08fc0b70ece01a49f6838b0e9a111416d826904f20a1c328880108520cec3a286490cda0eec243811f03160fb4118943913bd10a6012866722f610a440d864b077520062a8854110024b4c8eb4801918e150485f8f3702b5111622282db04d202dc03493ed100210a447b881b919e17e44a24801816e0b6c400828700d20e2c3a69433053d19b61f689dd0bf2259a1ddc3bb0cd9200605b80690ca3052c423461d8ea61d4461f444585b60a1c05b876700d24fb41c588c70aa2068c517813f15d2020482443bb90aa221c1dd877085b740cc05b429f8ece06443a2943d05520cea0d1c8c7163d01a635580b70716068c1d282791eaa1d340348443108208a63b392e52656103c19182da80d308a405b838b03460e941348f55053e1ee43288445103618748be80688c3b2204400861d06ce4eb494e481b95fa17d4583465190361d4447486510bea22e240dc77122be220442890e318a617d4616429f853e23dc54f47b98e9a0ec450b429fa41217d43008bf8845302dc3b3838b03460e9413c8847029a04ec7aa874d04521ecc1dd829e8f6745e4969905487771d443a983ed13a50a7e3b382690ee2220442f829f07da27bc1dd8068844b44e41124683a27628e21ddc9b313021ef44f6429f8ee22204428915f0cda438c4a887b284530e943a68b0b226204c20e3c38b0e9a232425b83a904f20b2439f873927fa427482981c727a1068e35580b70452068c4c1932b03b6023a0d1c22903460fb442641a3845202dc0d1861f108e509c04741a383461d4c3a88a590c06302a0d1c229016e1dc4440888710a2216c0d18a3f27d6281a123c0ad1ebe41c20d1c1a3032a06d412341a38ece0e2c3a683bb09c6068c0da86f70fe623ac14f864b0d050eee5168a3d21c623249ba4229816e19c411490bb026e0d16790844307161d343dc42298d5608a41a28a4922fa1dc41dd85f90bea293a232c5c1105908a61a28a49016e222440d88870f621e7c4ad8465264a3bc437b8519233e101c9f482291f990d1605b8671068a15a62b48a3e868b02dc1a28195145a1e943a893eb22bd0d1605b8671147a0654516917d110221441a291b488cb119430185f514c5256e4ad86030bf22be251fcc7d11de1844271841520d6092a0e3d413038d2836338838b0e9a0c8c89c84ee8ad31d9c1c5874d11de1844271913b0346092c2af82a304f24f3a1a2c43f068902de01e8a3f08862aac790936904f202dc1438867141a15a2555ca3f1e4209e405b844321762bac5554a3f816e00f43a68a3f07622c2c5bf85689617184489d89bf16be00ac00b81a891eb23d42724a3f816e2aac2c98a3f0f7617e49934aab816e299c01e81b516410b465668109031e0ea40bec73b208a4fea05bc03d0ede05f405b82d116da285e4608a1694df197438687631e06018436c87e326250b4605b8b0a842f126c24a8f2a816f) (ReplayFast.packedGroup 6 0xdca112c38d12fe420206fc01d0e9a00fc1d882370e9a00fc00c838d1fbe116411280df05f60b3c20e4225888609d449685790aaa109206fc74d1fbe0e340a987db06de0c0c25b841c80bb4ddc00cc01d0506017401f873306161d3400c838b27ca40cc13c87b313420dca00cc30b007e0064399805d0506034c00e8225075605341d2838f01bd0896185803f00321ccc02e828301a6007413c828701bf08941b9405d8616006401f828300ba0f4c186405d8e9a006402e838b20663d5414193e50459017600e803f00320c2c02e814318720af406f85fb177a0f644f442bd987217d45d983d913c1037e298854a80bb007401f80190e660a0c185934f01be0e9c1d58383072209a402e8289057a17ec17243898bf63182172cc5d0c0e30f215ec2e52282108a144c62117b10176134873d07061e7c36f81cf057a491402e81fb047a0a241ec89f3049a2762144cbc9049a2e9a06fc2890dde037c1d44283803200fc3a683b10f72230414183d3184216ba185c03f182a006206dc76701b506e68ca84ea80bb2f846318c2b178a0b9463292450eb20e247ff40198d7a00643a6803f0de63fb464c890f071e007411b801d007e1bcc401882b05ce466200cc1b904d2017435b803f003a006411b81b5061618843018a7114ea283ca1c8a728c432bfc6158c33287230c2185ca3b038f180c5ec4019925600620dcc05d003200fc310801d046e175c168405d803a1f2c00c8621007d006601f805d00321adc0dc81c70ff60c2a0e3c1b9003a1f2a0dcc7bb003301743b3838b007e00743a687c904f20a2414381b90f96071c1738a3f0cce177400c855e83731f2402e838b0ece211c09f81b88f9340cc02e47bba01a00fa02ec01d00ba01d64928a2907b225a202ec01d007e1e7c02e85310f9618440da807480bb00fc02e82870f1f17243c790dc80bb00fc02e87ad82a61e3e3cf84590b9206bc4628a4c8e5f155c33392a48aef0ec406942a78f3a19c415380be80eb26ac3ad87d70e2e1eb201fc6bf007e01d41c690e10e9a243c2218b5f045200749b489bb07b230e43008b8a80eb1afc01f8075121e0e4414190730c6200746b9873d0e8615dc2b540758d7e01d22e5c9110e2d01d603a801d007e2dfc6b9454b8a9626aa03ac6bd0b9601d237ed34f0c3e06a22e5c6fd0b96007435f8d728dfb00fc585872f0b972dfc01f43f78b9e08c208fc79d21760e34308811f07ee104422543fb880a0fec1ff450ba32e41521fbcb050e161e5a01fc6bf07ee007401f8f2104f20a1c22187ef2609068e1a084a0807f1afc0d1803f090e00742df89ac807f1afc01f40bf8f3a1c042858694807f00fc05f814b07ed108e6328c6718c6108c43f44ef8bae2722211cac318c90fde00e89ac85cb2f146328be10fea2c3a05fc847017e28f401f82e500ee42bc11c898885cb175c01f40bf807e164c05f42e38dba1b5c388911283470074982403f8d7e007498281a3007e00743cf888d135904ce3b383c902661e52170c95511a6245c4738921094a2522116c2d90495068e0d186bf05c1068e35f801d0ad61af437e801d0346243c3a1838f0b962eea0d1c03f00eb1adc3a6934a80bb1e7c1d4805d071e01d20c0c6e700df1d347f6403f80de068c1c8822d02ae00fc1c58181003a0fdc56682450d7e177402889ba80df08b40d18391071606041c78743003a0fdc56682e3011212ec01686bf00de0b921fbc72f045b068c1c8838f0e86294435f822c85c30074990422d845a00740d18429071e1e3a116c01d03461d0ca07932083471afc0d183f7074e1af4487801d12c60e941438c8d0fc21f149fd8245084617744dd822d09de01441b382e11c811ea650f913b0abd068e1fb801d0f5204fc0a981a30eba1eec98247a987ee154451783a9209242fa1fbc72f074e00743a6813f02a60fdc14f86bf0b97234c302892087ef0e9c0a9813f0e9a1ea4785875d0ada172c3a28191018a3e3c1fb47a9874e0e9413c801d08521e3e57593048efb27ac36e472f8d7e00742b540d38f3e034a368c7eb0f69077e18380cb1e52077c336c55b134d10ee78081d5080a10ec17b855e8a9718443cf81f10da219b215ecb9b183a30446178c2b17b20af42a5838910221cba36fc611137e1d0c39e857687f70fec3c586de8e0b2afc9e646d18e764fea364c61b083119c6782829d0f2519b63e882190f291026176840881a72fdc815861701a63fe2324c7390efa1b5a2cfc79d21ad15de3cf81cf27f513be57a860115fd114e1828f3101a2035438885768853234c2fc89488673005c39c8429067207bc36c80f70f2d0ce600b80150e221c3c18284bd0db90b9612284231376177469b41e183c2087c110879481ef3cc41a984190056310a00ec6ab003a18c401e86e710060a0c2cf83a519320b940a384ef0672289c07b831f089a10f424584e681ef0b9403b80f685cb00742cf864905063264790874d0c6200f43738fed05ca232452442e58b3e007414183a507220e3c64c8631007a1b9c4018bd305ca114c25a8bac8c931d3400e8631007a1b9c7f682831842200c2d7c0a100b6083c1b682f90b5e03e425a8645889a43aa2d7cb5d040103de00e8631007a0a0c65080f68b3f0074318874d007a1b9c2cf8fed050641cc5b6459f803a18c401e86e7050632641d287431e42200c2cf81470296)) (q (ReplayFast.packedGroup 6 0x16400e879f168e1d340c18551143e26720c1c18314ca17dc52341838c0a28d200ec03d003a01fc152870d0cba07840c142a5803a0784524401d80b201fc00e803c83c3016403f803d0ec6003c32e86e70c9e1c3463786d9193e0d4434e8489091a11f486c882b21ba16620e1c30b07ba2892048c48d0d39016603f86a50122016403f8237007a1c3401e865d1492060e3938a3c8123003c03f87630122060c2eb818e83071d8c3cf82b50ce200f41bc81e1054e070c40a928506ca0f5c0c18b7d054a2eca0e1cb1117ce29d46348c5905da070c1b18e0681230ad40b5405980fe1a94048800f00b224ac4bb41e3918e1954235854080b30164048919880b301fc3b181e30f3e19c40fb8091001e2d9c0f082a7059e25dc2e6814b0f8623f42ba857b0fa21cfc3f3824105c201643f184890d390b8637b871501ae255c4aa88e724e6253a0d7c5c9035d0b3e351807e854f0de453e8adb155228146588acb054b0bb40e18e0683c701fc04887630e1a19740078a6f0d3a11f42448481091a4364472845304ae0e3c10583a8812300f403f876301220a9c37f409180fe1c343b1865d14de1a74167867f001e0de423e84890902123424790d911ca114c12b8027071e078c1d482a51dd60242152c00f02964fe412289150706014415242cf807a0ad63cf81150c361d8c386816500b2197453784190d3a0d4c23e89fe80ff01fc05782b4851f0a3c365411385ce1a0408942bd93fa0d5a15ac07f001e08a622886c082f712dc9fe85ef0e7e1e0c3934113873e0e9413e86da81eb003c1ed891d07d617cc54d40e9802e40ba03fc1130e8601fc0bd822901d20b9c9eb868104f103a600780f500fe08a4143879d01d20c32114c07f0e9a1a6407a828680ff01fc0bd83388417052c4bb407f81ea044c0078acd02f600f403f8a4282f7044c07a800f04661b0207ac113001e05ec105826907460a4455d82b5007a03d4357822881eb18d407a42b5825a28c2105c6ef0e8248920bdc17b04160ce2114c2cf0449082e105817b02260e443a0812d0dc60b8c1b584bb17d6044c3a086e304160e441c782e309f604b414883a30afd082e0bd811306720e441c787410e7a1d0c3a6822b08c60c520bdc11307222b340bd83a300de00f4170836b27360ed20bdc74d0226082c566817b0769082e3a086e3085a08aa0bdc38f0e8605ec01e82e1177505ee096846b0455044e114800f02f6044c1058237007a0ad41f5936f07b6180454a420b850e044c0bd8229046e00f41bd8a3c82270e9c0a5800f12ee052c089417b8452003c3a6817b07120c3407b803d057a082a1c4c17b04520e9c007874d02960e24132816a871303dc19cc03d260905ee0bd8229149105ee00786c1074e052c0a9813f001e0ce449987ff050205ec0b543398452003c98283eb067105f6084817d031d08a61c483a7001e1d340b0814702960e948ed829704b6108c34c8b31076901fe105822906c609b403f80070459108e1c4828687a70fac9b7438987a616141c443d3874e0e240a5806f07690b4689d810905a2411429393fa876b00f44d643b395621814502438982da01be371806e87070e0c2d885a512e10e0e56285a912e50d162f98a00867309ec191c5f30bfa2ab2186c26504f101fe5f18a3b00fe2f3a185c53d0bf2180c55a42a186ca1be438f886d10de217c42c87bd05422df217ac60517150b3e16782e5871230ca167c36907ae2bc45e48b7d03422f2a15ec3d7177a17cc5d94287801e1b02112c22515b908361068b0c85072b542ff8a04841b083462f4279807a08da106cc5d041a316a132c6eb0f3a1c04299872d06ee3e8c3158fe1069a40ea07bc6e10e02282c39c8b310dae03dc7f0850d12f618ac01580d10609082e56585f9140908263ce800f20421b8438082650a6e1cb41bb93450f7e0824105937e84cb1b843ce800f0e9a282c39c83391662476c1d4422d87ae2f2a114d28514f9089656d8ad914fa2aa465881a083bf1bec1da41d994be288a0b6c00f02d700f44bb4161801e25dc089c00f12d9037e20981d880eb40ac3cf939d043e30d201fd13b09c605ac38681dc803b1e7c3869449022a016417a86c8801f1aac0074019945a1be43d2400f8d7e00640078631071a110c3a6801d21c208a45af401d8032003c81982870c620e343b3840f2656044c1a2400f807e1d3498b8019071a243c01f801d001e006403a89a1019501d61c690e108861d3437283b106463f7c02e84250766297202ec44304ea1a5c09d80f913620c0c3c282c0803b00649f3800f0eca00641c684430e9a00740b683a706464dcc8cb905504c9007602e800f003201d400e8765071a110c3a6866d0a56037c13c84250a16077a06fc38d0e9a09d42f389430e5e1b4200ec74d00ea007401f83b1046d01d63dd800f80320e344878019071a01d4870805d003a003c01f801f159d01d600c838d121e007403a8237001e00641c68443007e037c0b683a700561ed4308880c81bf01d40078019071a110c11689430fd61b4498881db02c101d600e80191e8a01d40078019071a110c01f80df04f208b441587b50966275a06fc019007e1eb413a400f80320e3406f90e10e9a00fc1d882250bba4efc221800f050e08b409d83b30322295423c422da1760062007c38d044a110c00e874d04ea1a5c09d8191001e) (ReplayFast.packedGroup 6 0x1dfc962406f803a003c00b838d074a01bc07a80b3007a044c02540b384fa005c319838d0886003c3a690a10fb202cc0e8878b005a06448ca842a81eb03d4037800f002e0e3400e83a508861d34455812f0096054407c8f1706861b02097c0cb071a4efc221800f0e9a4c5c3ce86e10e0204bc208852d0e5a0ddc31584bd03dd046632e870d0d0e49a207ac06f001e005c1c6801d074a4efc221874d0f3e03d48e6825111563ca40258151029a03e478b81f123b63c741ff878d0822112c91e40f5802e1d3400e879f00de003c07a82b913f503d600b874d003a3fb400780f50dce00f485d8113828625da07ac0170e9a00747f6879f00de003c1c683a508861bec45586f5009605440a680f91e2e476c0c882591e3a0ffc1fd81f10f1a133a037c6af00dd024679f81f880df003c00b838d003a0e9414686b1277e110c1bc806f1576032c048841106020d72048c6ef08b6109c2728f570962035a037c01d009605445f5800f003a012c0a1874d1fda1b8c0b5401d803a1ccc0374075826e051c016406f801e005c1c6804b083a0d4400e84430e9a01d40488763009e059c25382f300aa01240b1816b026e0e14282815b086a465434e84e700de0c4c213409180ea0a1a027c075002e0e34025841d01224df40274091801e036400b407f86de1dea03ac01700960074089838d083a3c8412b87b515761f6c524406f8de61e147dc840120a213a40ad81d7084d013e1c6800f26220c1c2f1401d803a012c027818280ab3c8400b404f82960fac007830a809742ec00b401d802e003c85d838d083a007417d816a803b003c00e897707d60af200ec017071a003c85d841d1e4201248ed825700de1ed200bc04b00aa005c4e6805500fe005c00e861f137e415425991390e66003c116836b0d81005e00e807f0e66015400780170096050c9a7804f00ea439c076827d0516197c016404f803a01540258143203a005c3b1807f001e013c04881c30df6061407a862f208503d63b184950936410c8aa809d09ce13b429787770fa102463518016809f007403f80550096005c1d28143269e197c23b809d00da013a025c00f0352024200bc01d00fe1ccc02a800f00962d1c050879f270a230400b814321ce03b413e828b005a12cc3224017802e012e00e809102864d3c025807f0e66003c0b6826902e603d4504803d0232089414485fb041905ce148801d00fe015433d817321c2050c9a7839108ee1a44259848f087905ce3778143269e126c64584c682db0074788809081a73c7481f409182da012e03f801d00aa1d341d88fdf1182241c331800f03022cac8ed81630096444203fc07f00aa058482a8091257e17148f3409180aa007403f861f137e05840b987770aae1d940a1934f203a1d3425c822d1e3a1bf44e8823b0992073c3cc8353040e1b6203fc07f035a02440fd80d2845b0074788816083f700740b0814300aa1d343cf823d0dbe080480183a480eb050c9a78074812301fc00e805502c2050c9a78f1100ea1d3413e828b012106b600e8055132a0582048c6e7016e1dea03fc1fb012201fc069c03d1ae5024602a801d02c2050c80e81e1030a4d3c007874d0b3e06b4048934d039e0a1c32e80d324d2123c34842098f8e2fb2048c1ad0e9a167c00782870ec6197438680d3012107ee00e81610286015411e86df1356080486683a4835b007402a81ad02c107860e98470839f1c4438780d6835b050c9a78180802f005c0b641a982d6005e00e80550e9a1b9c7f6877b226226d40158029002e02de0d48783016d06063a686e30cae131c3bd84bb0aba192402b411995522bcc5f38be305422f92070cbed2676011407040f78646313202ac055015e007407b81ad00aa1ccc990801d00aa23840b040f78232007402a873302c2050c3a680f70466082208cc6e900a903de08c80f680eb00a44da4055839e00740b080750ec606040e1805526ca0dca0e7c055030200740b080750ec6070c990407f80fe00720e1c143001e1d343cf823d040207ec0e783910752400c37d41818d4601d602a801d02c201d407a8a1306e503d600e80bf8f3e4eca03ac075050d01fe00785b480eb007402a80b90ad5015607a803d003a05840a1874d1fda08f41d88c1703f61b9c02a4059886243aa00ec01d0eca01643ce80750c3e1e543e8821f21bd01d602c801d00fe0c9403a803d233101fe02c879d003a01fc3b2861f0f2a0fe486f407f801e05ac03ac0590f3a00743b286e1017e1cac3808075069a14cc39640758eca1d340578a0a80b3016400e807500fe08da02cc059003a003c01e865d0e1a4fdc069c70d06a251245374059803a01643a680d30aee08dc5359198822721e414740d380b2034c1eb82f51465034e02c800f076501661f58059007a007400780d30ff625b44fb8a4881a7003c15e805980b2060401e4059803a003c02c80d3007a044c5888bcd17ce2b741178c6906c61022089c00f003a0164069803d050600f4942822d07ae0a845e4407f801e27dc4bb405980b201fc00e81130ff64662089c07f00b24c1203fc3eb00b20074007807f14d6246a03fc00f0616016400e89f71219016602c8075803a121c03a87ca80b3003c00e8075090e070a00ec01d00fe08dc02c801d00fe078446381132609078600e919900ff1e7c02c8b4700fe00744d6407f80fe)))) (q (q (q (ReplayFast.packedGroup 6 0x12c0d281a7028e0e5c3a6804f05a2047c1408ab301b10136371804c81b30a0400b876707161d34339867b0abe128405d80c90b1e1512027c74d000a012c0a380170ece0e5c1c5811f05022acc0a5804f078e10541e581a5034e036c3398745094200941a08a48811f13dc2af404f8cee1112026c12d02610016047874d002e0014027804d023e0a2c025876701b21a244f140d987161a248bd408f809e1a9402780170716023c3e292fe811f003c002804f023e013413e874d002e0e2c6098487009620ac04380830176031c1bf832f0de61de2026c11f001e001402780d90df60134047801681b31a8c027404d802e1d9c1c584570a9e03740a9804c80f3197438693f6809f001400b87670716003c073804f023e095452b8871018e036403c804b1286147206cc38b120a05e41e4404f801e039c8978005002e1d9c1c5917b0a9e098402782b7255e031c060834b0f261ddc08580d9201a242206cc017000a0e2c8bd8261001e03647e981532741036600b8005071645ec32c882b01b1042e00b8767071600148bd8261001e0adc06383ab0b6e08c2073c005002e1d9c1c5804b01ce047c1e587c522f602bc12d8049001e19cc14b40e7801e08a40258005002e1d9c1c5811f00920f2c3e2917b0a9e19cc06e404d809a2f6a06cc7f1000b005c3b3800507160c5a002c04b002e1d9c1c5800f0e9a001408f804901b2055c4f187c502220f2c344825281b301244e187670716003c09f92d714ae095434f80af052d01fe03f874481671e7412840058096005c3b3838b0e9a0014059811f0092278c3e2868925fd018603081188167005c02580050fd61d9c1c5800f01660adc95780d101d60f22059c04b001e005c3b3838b0e9a02cc088810b04a502ce00b876707164b5a002c04b002e0e2c007874d027e054c05980d908160014379811f04fa235436d82b3010e014604180bb0a5100163a680170716012c06c840b0166054c09f80e7023e09f446a86db000a02ec062817f048601444518605112503d604380830176031c19540e781b2012c09f80170ece0e2c3a6856d0e8a1a2446a40d9816621e414340b38096054c00b87670716003c3a680d90166039c3b9873f1072047a073c74d002e0e2c02580e701ea03643b381290e7e15bc5d882b10fe504ae7828309053a1a4c06888cc8253039c07a80170096054c09f838b0e9a1de43db40e7850e02ce00b80f5048a0364025813f0ece0e2c3a681290166102c06686550aa215bc073811f06d61fcc062800502fe01444518897116a224c45684a5114104a69ef8c770ffe2e42059c04b027e005c3b3838b001e1d3405987450aa6047c1b589a90fe5047e81980168167005c059804a81eb012c0a9878f01b2005c025838b01ea1d3405b811f0e7e4d2c00b83610e9a0e2c025840b0f3e23bc0958619097a1d9c3a787f2823f054c3cf813f0e9a15cc20f80bb09222bb205bc017016e40ca07ac00f0d82005c3b3874d0f3e23bc06c838b009604fc0bf8361001e047c39f842f0aa6039c1ac80f52065047e22f857281eb21c43f940e7825a0dac11540d9802e012c0a9813f07161d342b8856d0b9203641a1888b010602243bc80df8936139a06cc00f01b21b0206ec00f0e9a400206cc0170e9a0e2c3b3804b0ada1d14059c00f1225009601080250ac101fe133833a80c3018407381ea80df04b40e740698e7e0e2c007874d0fe6311c15b4055801e1d34455866700d21b02027c00f0e9a080c869404b908e005e00b838d003a43840b0401d80aa1d9400b838d08861d34025801d0aae187c027840503b601bc85d8591086a1fa2037c38d08861d3499a8f212176166c21a8582809f005c02a8765003a187c2ab804b071a110c3a682f7009e42ec2c8843500e9013e17d874d071a3c8485d828d1456166c21a8f9901a5012e02a8765002e0e34221800f0e9a01bc202804f0aae076c02582cb1e4101be02a8765002e0e34221800f0e9a3c8485d804904ae145c8ed87450596195c49b4055802e0e34221874d00de01541d293af03aa3c0420282590f8e157c1948aaf256e3f1c3c386d509fe10ec43940558166015406c827880ab005c22180df00aa0a2c037827d0652003c03f838d0e9a037430892c50f6e1b0206fc0b3007a01fc0378017071a03d408f807900aa08dc06f84430f3e1844094841108de26ac5c2863e8253467483b8796823f03d4059803d00fe005c037838d001e3c841ea85510996476c1ff87810f1a3d6c84884d9041615e207ac07f016600f40378017071a003c06c807901ea20542ff8a1481eb037c3a68fed023e1bd203cc00f00f1036600b800f016600f47a28976816701fc0378017071a1d3406c82fb21421b9c1ff81db038a03d414580b281eb04a413a40d9801e005c03f806f071a1d34097865d01b203d2097c00f00fe04bc37086c0825f005c037807f001e015437d8a990165044e380879d0a5a1cb2059c017071a110c007874d288e064405940f58ec64bf40f540b387fe1b74160878b25f901fe0378017071a110c3a68055051a0a440598f2903b60dac07a86ef0966115403f40f581ea02cc19c40f580aa02de3a686791fd902ce00b844300de0154293838d0e9a1b8c32b874501663f7c25b86488167015400b8291050201bc22188670dc61d341c685270cae1d1451e8f5b016e) (ReplayFast.packedGroup 6 0xce11080d6805f1c9400bc76f00271d3400b838b000a011c01b801308864cac99481d1005e18cc17b85050ab21d9c2078f5505dd00be99581d12652209420784430ece032c4d8870d03d21da43c987a70d9a14344bd82c5108a0b5402e4013806e005c0028f55226200140268733008e005c3b3838b001e1d3400980a1005e04ec0a687b7008a03b402d820f006607f41a4837f0a062a3a022c13b07161d3413e80f902b61e9c8754033814203b402d820f03fa0d2492a88d9067e17a4217402f809a001400980a10de6005c01b8f550ece0e2c3a683ab217a439c0ff827d042a092406080bd01f64e1408d916500aa06ca009c037000a01343998017008e19fc7aa81e70ece0e2c007874d008a304c009804b02a2053407880f90a061edc158811f04d224148ed93f700f20f1c1e587130e2a3ee420b9315205a161c2c6809703fa109c447802f00660dcc03189bd10964e3c5ea402f90963a146a28e811ade00bc7434045808e005c0028f550ece0e2c022804b0276053408882b125ad01160028017008e0e2c007874d008a04ec0a8804e808b005c00280371eaa1d9c1c5800f0756190c03a86fb020a01a402284171fa60f3a026c037002e00147aa9131002e011c002804d00c2012c09d814d07161d343db855d1369018601b806117d5023e1f5897480c3005c9f68004809b001402681e100c20014023801707161d34281814d108d018600280171eaa00dc026913103c2011c1c5800f011e047c025814d00c1023e1c580cd0aba131a03ac6a3008d004e00b8047000a1d9c1c580130276156c09783aa809b00dc00b838b000a01345f5404f829a1edc102811f0d460a5a026c00f02a2420405c86fb00a100de00b80051eaa0e2c3cf8037081e4cac19381d1026500de3cf80170ece0e2c3a68037168e0134145827d0f52001401b804703ee005c47784df08721e7c46b8b470cd501363a68005006e473402381f7002e137c477800f01ea0ef421c8341135500de05b804703ee005c26f88ef000a003c01b811f0df6013404281e508de2b4a026c7c71e6a0a5c01180d6806f1d347f68767001e40cc02788ab0df600dc37a8f33277218442b0871d0f8e0372023c0170ece0e2c0078047081e4ca489783c6808f013400780470e661b02030cfd311a901360028047023e005c7aa858f009604ec0304047808e02bc025800502a2005c3b3838b011e047c00780471386295c09d8f5525ae0534026807501ba155c5f5408f8d5e011a03ac00f1386295c3ce8f550ece0e2c3a688ef239a423c45586fb01a601d40a682970496008c2d14075a69e082402885e5093d011e00780470d8101a60f29348808f047c00b80051eaa011c025813b22620186140828d0ece0e2c007874d120a0b2c46a84c300d1011e08f8281051a001400b876707164d040268f550e9a3fb447786750e8a011c03089a100d303ac034406180a24d3c047404d823e005c0028f550ece003c0268443081e4cac434869503a22414360404d816600140078017023e013436040558e9a3f7c372804f1eaa1d9c1c5800f00aa439c050810503fe072c08d82490e8a033c07d80fd09b60cfa02ad1310dca1d9c37d8105012e01147e981df0f0a073c1e7821d280501461048105008a029a026c04f1eaa1d9c1c5800f0e9a4d0414682810dc6195c026891f0e8a04ec08b83cf0236105c9a4404f9eaa1d9c1c5800f0e9a3fb41d886e70dc61bec027814d052e3f4c06e802307964b5c2c3882c809f23bc3cf8767269e082438e861109c61c4438d4037801e1bec0a884cb020a1c74070402594f617ec53c4005802e1d9c0078005004a110c207932b1e4242ec4c1932923e6076c12a8147022244ba012c0250d4a001400b8037001e20ba01bc0250d4a0094057811f002e1d9c01b838b001e009402786fb1386295c1e58051099608dc1f5891a80a31d9c308824f031e07740d5893a809f00dc0128017000a1d9c1c5800f0e9a047c37d88ab009e01442b087451e3a034c132805480a300143288016809f003c45586fb002e0e2c3b3874d0bae063450580d30b26158201bc6af004b005c002838b0e9a013c01286510c2a05d4609803700a21fb489c8a4880a300140278025002e18540ba82b1001e046408f82970b8a18ba01bc8910c2e170434d4025809e005c002800f023e009401f8037108e09f4145814b026e044404380c70a42014201bc0170ece0014027811f004a01d40078379007e09a41c5874d0232012c0a38fd323b64bfc03081a7034a08dc53687a50636246c0ca9439006e0b1a085c6c51961018632e821300c101d6007814b0996078c85f4025800a005c423814b009e00940858a48804b001400b88470296292408f812904fa005c3b3838b000a0f1c3a688470296013c97f81a5034e1054146828b01b61e7c5a3846d004a19ac09b874d0a0a01d421a9268804b02d43468025034504a608f804f000a005c3b3804b0296051c09881291e2d04c61c5812f819a0372094c04f023e003c35188aa82331a8c027411186521402085c0170ece0e2c3a686890e8a009441b40e7884e13b206ccf851ece4fd2027c00f002e0014417800f0d82013c00b838b000a036c3b3800f0e9a047c438828114ae0a441e190d3018e03540b7879906d613dc224855d0e89013e00786c1002e1d9c1c580050796)) (q (ReplayFast.packedGroup 6 0x329c21380990356035a03fc0f9006219a43b786c102d63d5402a874b0ba2051403f9339269e12642448461016e06ec0f681711045058e48d83e71075052e0118011053103e6018876f01f2004c08c41318bf6483a07cc0310cd21dbc36080f904d231d40a5814920be492c14c863b04ae04c490940f98ede03e4009805481f319443b781010bfa492a058c76d0b8205d477d86170b2901fe0a280b080f303440b88b57079500c60b1807900fe003c3b780f90062049444d85fb0c82046a018c6f327b6017c09a8141046a08ec018802327b2124431c40f9801e1dbc07c800f27b6017c0a08235047600c447683e30c0223c2018c5c502ea00c49c680d6806300c423d801a82c701e403f86ab0d7a003c0b1876f00c204944cc88bf015e18043b8864b07760034440888704d221443d88b0882c701dc03c807f0d561af400781e70de602840d481e3226608f42988497079a13a45f781a502c5078e03080cd0ee2220444388510f620f8c5b281e321c646d42fd8269087e0cd45b441e7801e01e403f804501f9078e5a48b4521c611fc8da416383fa18e462a81e9088e31fc51b404580ee175c11e8bef22661e7c161816306c2074c02280d502ce0ebc260848b087a15f2083c89d12c2259201dc107007501e603c81e303ce041e2de843680771bcc007810f27b62194480819105ba0b64199832d1842041c206803a8323003c087807703223d2c1e082e883d71bcc0f582ab03f501e60f3800f03c601fc0f782ab0de61dbc03c81fb8f3e1d9c29885d709de0d8431f8083229612b20f7c1e703c601fc0f741f987c616020f7c00f0ede01e40f5c8ef0f3e1d9c29886f30bae01dc1cb9345079a18fc120844d0c3207a40b38523077e13a20f4c6f304ee13ec2be808309d1079e03f800f03cb0f8c41d41e380fe003c02e41918eda003c9ed83971b0103361f189a480ff01fc06686f30352116408190db27b2064464040cd80fe03340bc800f0ede00342fe811a83c3009c1ca82a925ad072e46184f482f301dc99c85d122120514230844f0e7e1d0c2aa934f095615f4154826705d22e7c88f81ca82ef1dcc63c90dc813f116457b809e816f0cec1e2407f8d561af400781e10de64034030807f18e2436c4cc88bf0b3a085c24d87710332220437c84d480ff01fc0f0409f8de611649ec80770ba231d42b9810302721cfc3a188530afa0aa405b82e91f1249aa03fc6f308b24f643a586ab0d7a003c3b3807f133222fc0bc859d0936139427684a30132027c8388199096212d422383af053e035c20b817682f301fc3b386f308b24f64806874b001e15cc08190dd0e7e1d0c2aa87f302aa15f416e817880ff1d9c379845927b21d2c03b85d118ea15cc081813902921cfc3a188530afa02dc154807f24d60c7c17441e1801e033452541df87c64d82066c5c90d561af4007876f019a075c44d8999117e076c21f849908c2113c41a84ab055209dc1748c7306be066437c91df2369076e0eb90a90b5a1cec39f87430aaa154c0a7862d2879075e03b854c819b17240eb83610199075e2e4800f201a11643b990dd197e0f345ba40cd801e03320e9c23d1f99072e2e881450e61071604e921a83470a6c10280dc8323040c22c877321ba06440a7820f05f20cea0c8c277050a207c2be40578e961b942a88719096e4a5c9fe909d03a60644393878900ad05ee372817b2112068a0bdc1d502f5070e37293d921d612d44da41b38c464f820d6c52323f106ae3608481094106060c085828353125495141a781ae109c8c341a58282249a0d1c4b71f8d06060159286803b00740d181810ede004c39490e518e20aea0d1c76f00262d340c0c3db003a00f40da876f002606020c2c6e5039e2c0a0c0c3e30301060e2e68646830328442fc8b1881c714c422c907b0b9242a42d6864701c63d9c2734179813e0cca0b9c27b0bfe0d120b7c3e31435023e1f6808e82db0aa4625416b82d640cc00e416b82d600743b7800d02da292a0b5c16b149617f4302800f07d6280a0b5c01d0ede1814009816b02db017406685cd06c105ae3b7801712b9059e20a82ab233e0d3c17441638f3e1d9c27780c102c323bc3b381cf0f22467c30c887c82b71d2c2a88a61104d054e3a58551143e257a0a8c65d09f100760a888a50ede00720a8c3e30ede003c5808b62828f199443b4143824223e2099c00f1701011e330804682631974109412f8be60eda081c553020504a62e6894a823f451c29d40dd81ba3fea080cba92599013e29f8073020100be00b876f005e013a08dc3e326c500be08d8959005d046e35b801700a904663b78104822f0f8c5a2405580aa483a082d20f0bf6492a07ec3e3109103e60928601001903d620a82ab1e9503b6463855109c631f430880e10bd6105428783bc81c3138c63e89ab082a415a069d13b0c22127a017c02f002e02ce3b7804e805f005c52580b3005e005c3b3845f0f421adc8548149019e0cec2778415055e39b2067c3eb115103361f184be81731d9c1c9840f233e1f041aa83fe816f0aa463d40538ece103c02993288167005c02e40af87c620f203cc12500eb180c4ae406985b62242031c79f17ee185c4e7893c80c31d4c3a888ae80bb0f8c60440558c022ea2027c6b716e5013690785a120bd012e39f89c4808f0e5449a4045892a124a01bc3030239) (ReplayFast.packedGroup 6 0x2bfc6178271009a438a04fc6bf00e2006c007801701ba1aac0778017046e0dcc2fd8b6b18ba192c8da884f013e30f42a487570f5620945ef40ef985e46d4026c84f10ae2144403886d0c96003c5a5823706e603bc57f80f3009a3042079c8431f1a003c5a58757104a2f641c387ab0a8e06cc2b487af22ca0bac1fa887f03824ff461840ef84e20d9c0498319264a30c417586f70dca242a06ec01b016f005c172409f8ffa0dca01ac2d905ae00d2038c01b0d7e005c6b9401b803601c40a48099072a02da038c5cd17821cec3a188ef0a120ebc30c80d7048201c200dc01b01ba027c00b86bf260903a6131812681bb006c06e87670ba201dc63a8c710ee61164806810310c605244c187430552036c1d783c7084e1284355819b086640bc1b7903a81bb006c00b91a9260900de090803680374d9400b91a9132a4c8200bc6690036005c008802301d20a5c81980e901ba19ba074c0dd002e1dbc007889a81bb005c0088023003619a406e82972066033a06ec6690036005c0088023001e0a6c01080dd01d2238c07785a128ca20c40ae93da81df22f4334801100460a6c0418087226605ac8a3837d0bae0c42074d13302d64034899816b00ee1aac22c806081bb005c00788bb01ba17ec47140dd802e231c9e583e3261d025e680898a80af05cc1f3930e806f050c0978a40802f005c01b40518a861bac04b84ac806f0fb41f180370ede01444ae805716e619a430286030bf20034092898f0e961544057c1690ece23bc56684fd036a138c9fd8c0320a61c1c15692fe80a3015c01b80510c82049400d83e307da25e4057898d0ea617d43b8898f110e1ec43b388ef09c6034c37b93251331014602b848707c600dc1f680570ede2dcc028859d03b611641b0847280a30f8c1f68037131a1d4c02b87711102214402881af006e1e7c3b78b730d561b940b088bf0a722bbc7ab405187c60fb401b898d0ea61dc444088510e96006c4bc80570ede2dcc23985510b92076c41f843f089e46d40288151117d015e01b811b01ba00dc02b811b0ede039e80685fd0019015e01b805702361dbc2ff895c80af00dc08d805701bb17ec09240638ece0e4c18b4057806e046c1f183ed00ae17cc4c74057806e1dbc08d83e307da006c4bc81df131a1d4c3b888810bfa003442f85630bbe209402b8987033201448af82ed04e609aa02ec16100c500de01b801b0cd20174066c615001e1fe202ec05d08ca00da02ec05d0ede492c334801b006e011c098805d806e119402e8669003600dc02381e4814f05d43b693db0b8a04d40a0802d0a2e11ec2cb40a3872a05b202ec037009b05d407a805f0b8a4e342644047a01a153c2dd8f470e9605d43b6816b0c5e037201bc017008e00dc02e905f009a028c907875307c61dc444387b1110221441f5883701de46d421f85310bae1dbc30185f513f22a1c4708c871e562a44123921281470174023811881331d9c1d784ee80c314c42eb88f509421ddc6438433268a18fc27380e92069017602380370ece01742eb85310f3e063c0e981f880bb1af43558061008e03343b888870f6222041f180370036029c02e806b0bf62d94571809316d1017600d80470d560f8c06680610ee2220442880a3006e221c3d880a700ba10fc134920b0dca1d9c03b84b71e56444429a809905560aa40d38171082e1a2c9e882c88133026417440a790a20f8c08b8b4115be4c0c8da80931de210fc03585191e56463a051d0e316c9026607981c9207a0cf202ec851236a2d92028c7711102214416f889500d5011e01b801b00a2011c2e88c75162e11640818f8521a21a9402a40478ede19a402e86c1006e31c402e8051106e011a02ec01b00a200dc2e88c7518e2116403b886302061dcc0a483950552151c39f8e6d08ea05c4355806100aa40f405182e904d2095c02e926b0eee107409481990c9a4514427930f0f56062a02ec6e521ee0d6c0734055818614d42424051a6ca00de00b803700ba00dc02a8051003619a411e85d700ee06fc0a087670f3e0b0c0c78167075e1cdc0d14051802e03f201bc037003601440b585cd174602dc1ca82550131014611e81451432153201bc651003619a401b91fd003600dc0b58145267244244ca84611106155477c8337014d00de01b876f003619a40ad805102d61aac0a293392212492c82f843f08c2220c3a1855506761d4c2d282df014e0ac40a3921280a31aac14a403780361dbc33486c100a205ac0a293392212265499d844f08c21cfc3a185550676029c1548267006e032a028c6690ede1b0403b85d100360b6407c81bb218a2a14525910900a2103c73640f9828a292a077c3e307d62a3204cc76709de10541e340798ae625042bd404787d605ca018d36502f1006e00b8047002e00c403c8099019e20dc00d40998062483c00d86690ede00c42eb86c1031a01fe300810080f300c4067801b106e006c01880cf0ede19a452286c080db04ec31c401b802e006c3b780310209006e4cb80170036011e018866e803700c4334876f0d82011c62484830b8a05d4077801b09a211d411382b100f201fc37985250bc2109c036845d094101fe819805480f318bc0098298808f03e481986690ede00c407c807f02321bcc360876b0ba231d4081845918e21dcc9ec874310a6267c023825d05e20be497f807901ce))) (q (q (ReplayFast.packedGroup 6 0x34000939880a74a3c03681d880231af435b8053001a00046638ae50022028c0ba80f500be17149ed80a705ae16ac1828f0f15f6036418840538d6e00340008ae50d5600043fb8cc70c3a1f941f18b5106ce16943b888870f62024c28d806b166e014c038c5fb26a501b66388194801b000c000800d0d6e316a006c6b70002000c00680598bf630aa006c5630bfe17f400640538ba201dc22c88630dca23d41ca8070808f0f8c915404187d629da00bc81d15cd00460008cc7008e4d4a006c00300022dc45388c2b18020f849b289f080074e2c35980010d7e264a000c00d0026003400180170b16003400080110bae0d8400b804116c21e7c00180530bf22882020c0110002175c1b0879f001a000c00b92470082014e11e93450bee0402020c0170006003400880012556175c1b085f9248d00e6120804f00e6001e05581be8003003400180170082001c01c8001002e0034983800700060034020801700720164000c997000235ca01ccae100a5001e001800d24960104008801700ea4c1c01c8a9315ce0d8c1369307165a001c035806d016d01d60208059007201040088003001a016400b881d0e4601d4909806d00f603941b9407b93861b8438088990f3a1d9c3c8850d09921a5420b852f02263e9c0fe406d9e8e05140364075801a000c00b9145109e3e341ef8aa9070e001c176841b07e501b64e1879d0ece1b8438086950f22226420b81130a5e3e9c0484059801a000c00b924b0bfe4aaa020c041001a005c001924b0bf63032028cad50bf62b02020c00d002e19a400180110d82056c9d59198804746646389304802300340018b72801b3c2c2ed800d018e03140418021002202143b080030cd201041c584430046211c0ab80510f4616fc47f8f4325ae00641e481fd0d1e18dc81d40518046008400888472262055a011c76100461e8c8f84023918e16e4011838b0192031c06280210ec24b5c315941525e101063b090c900f500363b090c9001900661c58081108e014413e9032801b1ae4068804100ea40cc13e8269108e01241c587610e8e000c0068f550fda04dc5368a4912361574088819d003246ec3d2400d81a2010403a903304fa09a4423804907161d843a38003001a157c02c806d136a03c48ca905500a101b61f4810680b3246c44289b509660162006ca4917d601b428c80d307d2277c1b487210c1221b421f88510386451400640d381a62adc2fa8ac881a717cc2fd8ab481a3010403a903304fa211c1c5876107ed010603a804101a203041ef884881831d1c06040d18e8e000c44280c18de646fa020c07b00ea1d843a380030cd2174c0208777018203442a890c512720f1483f8139030245dc07440d180f603440a28c7507be4c72068c3df261d03062e980c10aa241fc8bb82bc818305cc9b280f680f70304001807a81833c2c2ed85fb0bfa01d43a380030f363c2c77e85cf110a2cbc1f289b680eb4e2c03a40af96d217ec5a4401b8cd2002c2fd80af04da006a057c02504de270203acf3b0d4e1d8403a80030cd2170c040c38b0102018c1d486fb013b4b5c4388a57079203440bf4081871640cc423814d02763f4c96b4075800601ec03a83e907be025a03ac08107c201d2040c5fb12dd01ee03d83e907be264203dc97307c22a2203ac5fb1505018e3f5805180a24abc92692d680a30f241e384c301d5006e1388a828007003c00d80030d7e226a026c14f00f615e2006c9c70bf62792001c6bf009a190435e8017001e006c00180dd009a1aac028807500361d9c0f0806311de1e7c00b800f01ba0d842718c7d01c228fc20a823f1f160c743008683035a003422e809d09cd014600b800f0036000c06e804d0f3e23bc0b080c10682014403ac5f5264501463cf81610186030400b800f00360374308851100e9000e02684870036018c00b800f00360134334876711de078435580e70102270c00180d7015e4c8c2fc85f712ba00340288292815f23bc3b3874b0aa2034c05781dc810302040768a3e81cf006c007801701ce4c8c2fc85f712ba00342e480ee81cf006c0078551059a0034302895d01bf172441f81ca81034c8c2fc85f712ba0bf4006404d802e003c00d804d0102005c007801b01ce3012040c01b00c6005c007801b180a17f42ff85f3001a257499184590102154486d814f027a1d9c2b481e1005a12cc2f8919301bd03be08184ab08ce053c2bd40dda4ea272a026c04d07c2036e5b580b78bf62d2a026c9e90bf6272a00dc04d166a006c00b86ab001e240c28f8917070e036c3068949106202da06dc9530c96003c334893f0eae175c06d89310a9209347b88441033e10fc1e6892081b7231c0eb8428816f17e4469404d8d7e006c00b894d0be6252446385fb1261006e0268b350036005c2eb87670f3e063c056409f813e0262056c56b27661f2a026c6bd0099027e226845d088d01c606d83af084d013635f801b002e013405180a7046d013600d8071013e1aac21f8017016e013405685fb18ba192c11b8373014243ac46c91110946146462f86f90d8d02b621f8017182230bc325823706e6028446c80f32222146443580ad18610136007801b00e21aac05b8017009a03745b58c5d187a2c3432585490eae09c4871884f10ae1eac4038bdf1dd20bac99440dd802e006c03886ab016e17ec026c00f1696) (ReplayFast.packedGroup 6 0x1a2027c001009d01b67f089b8806b010c08681f502a9006e01a86bf003625aa020cf0b0081013e9ca804e80a30ef4024c61102ca0d6c8f1403b8bbe1312015c15902ae012479040258296060200dc3df00020f5c4c2400b803600ac00586eb00e60e741eb90cf00a1002e0368025061e00ec065802b00ea0f5c1e88051134602bc03583670fea203c402885d275a1ef45b286a10d52002a03ac00f073a01b4012830f0076032c01583d70102023402889290fea203c42e87bd0d4e24ba028c02b075a00ec01e80db001e014201dc01b0dca00ec039c02b07b60f641e880db2716025a01dc08b226900ae00d8025061e01b40008ab900fe01ec03989e706ce00ac047800f00f202445da826d0fa601d45aa821100750246000802b011e006c4d7808b8f36004a015c00107c60f7c015807901161ad45da408b80020f7c03c83e30056009413880750d5200ea03ac025000201cc4f3836700da006c1878ab900fe01ec871864b034221443698b5510da022c37284b70d9e1c82039c001003601cc03c908b07d600aa039c001001e023c1f186bb005500ee0008b950bf62eda00dc073110a01d41f58d7280170094187801b001617ec01d408f963617ec58a408d95a217ec55e4081954e17ec552407b96f217ec5bd40718a460ee419f4025804a01ec2fd800125ba020403d85fb004a00040388b9a810301ec2fd802500024b7400783d280f7009400080130e5101c600783d700a10096000802500f6003c03889c0804b01ec012800107ae1d5203fc17b019501ee060807480f32a5c2fd8a9c80eb01d40008b5280eb1afc1eb888480e700040078b5307a22122038c3d10ea901b60008aa100da0f4441d406d80022a8400783d7123501a6009803480c31bcc21381c50c71017e00089fa80b3016435c801280bb000496e40598d7a1ae402340578baa1bb202ac0011639014e2b893c6809f26141eb896a809700044524047800225f2022c0010083004c4be403b95fa21845a140398002007201ac001103100c6000803c805f0bb49d690ab272100ae5cd85fb1779008e850874108550086846818e8033172486e40178a622eaa008c21904364a4a006c637279a17b2003d1952585000e07d837e8003001c000938b002500060018001001a004435980cf0b15004647d83df11b9003635b8003000223ec1f186bf129d001e003800d0d460e2c0078003000e04b406480c7018a02ec010918300261d9c78588d50d5a0f2c2c48038801b000c44d86b3000f000c00088b307c20fa447d800f11b9000e00b8003001a001c0088847001e01241408023095d00360038003001a04cc01587ed019900360008003001e00342e18007800e005e00186a70025001e00180130d66000c0038012802340cc001400780064e2c0078001000e00360478ad707d227c2003c38b001e1d8400c8847027e02748194003800e003401a8b35000600044ea8bf112450036003800d0d66492c01a801112b217ec0184011800600340038011002e1acc22f845b005d00e62e592f08063483c6064011800e00343598011006100be0178c0d0c064b52008c007006a00343598827002100d60038b730d660032011c7490e7e1964011403182c608da011c76d088e246401640178de2196c13f867c8023015c8cc400d800e00045f8800d000e0004491400d800e00049c58992800f1af435b8007001a16fc000801716b1003635b80070006000400686bf16b2028c9ed805f014e0294480801103220b7401a4011967211ec2b3400d800e000435f8b590146029c00086bf000e2d640518ac70076000a003c6b7000e000c000800d0022175c1b0804514850046008800d0002204a008c007000600c40068001251d0036003800303d6001c35f800100224d9400680710002001c35f8011001a4d9402c4011800e0004029400da732316a003c6b700021afc5ac40038002001c00680110006012c5f84003801a00440ba80030b8206f403480030022003400bc1750b8206f4058879f00b90046000800700222fc4017800d0006001c008800117e214c42c2879f03a5004635b8011001a000c0038001166e005c0eb860126a5005e003800102dd00460068003013e01dc3558060801b001c00080b3198d001e006800300222cd400384e1181a01fc0018007017e004600680230005001e0068003000e16fc2438617205622445b9893d0a2620cc087400780221abc00188ef002200341bc8023000e137c0fb80d71576175c01c4007801a000c0088023166a042c96a801706f21e7c3b38585020202342eb8361000e013c0b09213017204ac6b491c305da2d6a011c94716e50046001800d0002264c59a8922801b1adc0008003001a1afc5b89299047a175c03b81bf02821e7c161809902ce0e5414d400d8006000435f8a710c0617e43028c2b18a22a8c6004003800200340118bf10d5e003401180032496011c0988023001a000c9258b7300022fc4025905f0b4a1d4c3b888870f62010400892190201012e017845b0d461bbc3a4876d02ea171402585650cf9008e00680030002248c9258b73004617ec4ac8c0c800f3e140548006802317444ac845f0dde31dc63a86a3020641945d18fa5068e004403c84d311e9008e01182368023174463a857310c6052403c8e6d08ea095c16080551fd623d2006c6b70022)) (q (ReplayFast.packedGroup 6 0x445e5405380222df2020c011144100f60088ada806b0044560401f803e4cbc01a4039937e00aa012c5510055004601c8001002200f43cf8024806f07340e880a10de6459401b80608073004401c876f00d21384020404b80d2175c0188069000208f49aa87c300ee48e201ac05f001e00d2021c0070055009e037804a804b01bc12f401980de009200bc06f1fd9005679d801500ce009c0089198802b006400a801680331ddc37986e501c5005622c90a90e7e005200bc019002e010c2e48067002605da00ac1af00ae0052013c08121b500562e688630cca009c00a86e50f3e1f0c0328185039e014c06b406f80de1d2c02087750e8e01cc00380ac80e71d2c005406f8e8e01a202bc0870112409a023c39900f9008e2648068803b0bec37380570662326c1b88285008e008c044801c808f0bec373805706620a1464d8371010a011a02bc083012a026c00e804783a2073404540418022001c00980470bea010202ac00b000e17d4015405385fe0b02027c7950a2a1e4a025c4310371012600d805680830124007805280370f5c00983df057e000402a801b00962c942ed804080970afc025402b802600ac00980551e161afc00985db009d00ce283803280931dbc02e401da1420bec1cd84030826022a008c76f0026000400e8069002201bc024860100ba17cc4ca802a80df000400e800b0ede019e9b280688023004c008405580aa1afc03940558002061c03a403580aa00d45b840379f520cca004c037001201a201bd1ef001216dc000854f0ebe4e84244887a801347bc9d081390e9600dc12f86e7089e153c49c8f470b6e403400485b309520be464f80670f0a06245bb40098dce000404382c10b8e1e0c00440379e8e40342db89db090e00da016c02d084250d2036c3f103f9019e3be86d880cb090429c81828027004c941801300ca173c00540659e16004a031c00114390106000804080af000453f405380020f4a028c001102901260008b12808f00049c0403f80024cca01ac001245900c6000933c805f1de4005402b8002296a010c00d2716006c00083d9163500463b7800d80021ca2004c76500cd001e0048a690042001c2e68068800f18443cf8009022a00c400880210012227c38a86110f3e1f540fb913b000e4fec10f800c800f001c3cf8eff0021001e00880210012227c38a86110f3e1f540fb913b000e2a04006c46f0019001e39a80070042004c00886110f3e00243ea8407113e1bdc08a81f70ec63ccc89d932f005600bc0918833007e26ac3e884dd183d00be01a802f0c062bfa01ac603169500be0e3802f04e2180c615402f870e0e844048f8d268e180c618402b947629d45108a7314e2283c1b38271005d004600481f70c221e7c08a80650faa087c89d889f0e2a00841a0800d808e26aa003c00700121d8c89d81f700a22b4c006801109ae0802008c009000e227c38a86110f3e04543ea81f72276019410f8612801b001c0048763227607dc02891ad0c2226fc00885ee800f00840098009113e00ac0038acd02b21d2c2a880b4800f00d400086110f3e002408a876315a6003439a87430a62001a01ac02b00021844a138021002600243b190910bde05640ea8468805700242eb8a68801b00840098009113e1c54308879f022a1f54534876322764fec10f87d108de4adc0064021801217545344011800211a2004c01100121754084401180120234084400da586169c2e688da801344ec308879f0012003411f81f127f617bc39d8049035a0142006c6110012509c3cf80210022303c0be873b0019004600480210022004c308879f00561cec2f593fb006a18fc27884110f2e01b415191f6806b00240108011036201a2015c009004200440098611284e063c024816503621d6c0ac805303e6054c01a871680231844a13913b0f3e1d7437681970bb2004401587d080432b343088009284e1e7c47783610ece4b04010815f0c7a2a2c8ec8159001e018a010cc7d09c618443cf92c111de44ec11e822310650026000913b0c22015c010800900f20024037802080f30864009824f0c22059439d85eb27f626e420c80d500d226e408f823d0e0901be89d8709008f20cc0344009804218443cf91e30f2e1cec384870b27f601e40044021804244ec308879f00de011c94991e30f2e40ac39d86f70bd64fec25190e9042a01fc0e7860b011e18f401e86c1093a0ba40dd819304d227d446589f0811f1e7c308863f252602362eb806880ff011c308929300f1011e308879f008e09040484047843244ec3088047063a0d6c3c5850f00fe1062023c61125e201a444881650e764fec874861125e2004c0468077008d0236046863d037502363cf8fbe80df44ec3cf80fb00de43ec10c83c1069a02340b2873b1e024ab495a408d843244ec308878b0a1e01fe90284ef048501be07d86110f3e478c3cb873b069e17ac287808e80431abc308879f00de00842f785eb042a1cec3ca87d1009205941c081d50fba1c5c2eb875a80df184403792f100fd01be35786110f3e143c046871700de023c048cd3b0baa01a2047d13b0c22002418e870327f501be120823900dd0236308891100ff004c03f408b839e0b4a040c5cf0ba201a201ad1110aa242fc01a93fc80ff1adc023407b80022d8a03cc24100d101d61f48a7e80c30bcc0304073830e) (q (ReplayFast.packedGroup 5 0x6009800d00d2010c3cf800107de00142fb85f50c1e0042000c003002601840008052800700140038003000e0022001c00b0006032c033802f001d00261ba8008800f004c00480170096001a00bc77700061b9400f400f80a200940268051001e011c4108bec801f010403780768013002400b800a8013002400b80030196003c2f9803e801f4f2c028802500ee011c026806f02390026009801700423d6c00487870be6015a004c0170026008400484010e86442403440098be60142001c00100060054001806b0015000e00d800300123d24034400980320022001c01b0032003c001801d00ce018a00ed3cb0822008a00dc00b0033004c01c400f802600d4025800b00ce015a001c003003a0c8400b935705e60c7c00d8019001e019c028806300d90066001801d0642006c00980350e7a100400c8050801f000c00e832100361e5400787988037005c00d401d80060bdc1799357003a1b0c01586f30142016c01680330eca009c0188627005218a2013c0a10de60bdc9ab87cd13a20ff401384cc80530ee405e84e9005200ea019c05b005a01ac1799357003a1b0c019803100e2086c06191c8806300c40db4033806e1f32018c05b01420bcc9ab8037002610040ff873d07361e642798235002a43fa016c6f305ee0bcc9ab805108021f343e3839b017a01c4016402b80060bcc9ab8013006a006402884010e8600ac031806501ae025401181fc8033012c033400f8f3e1e0c00784010e86019c015400f8f3e0026033805080074d5c20183ff241a073402887430e7a000c8b280090f3e019a004c795009e17dc2fa80110012037c8e4400388060144009803500061bcc2fb80728007005c1ff873d0e86100c02881cd26ae00c400780030f5e0dc401987990a1e03fc00c40338066143400cc33f00cd000e02c80130ca61a1400180190401007601e801d008900e60258034805b00e40158041005900c685180350d6e00c2033c5f30bee019a015c5ed005501de2f8802a80df12ec01540658c4a00aa031c623005501460ea802a808315740154037810a00da019c085006500668f48018806b001c035801a800f001c037401b802a002a003c5f70bfa00ac0038020801f0db40224005803600140078034800b1814002807a801f003c028403580820f44031401b802a000401a92bd003500d600d86032565006e00d8035001e0104301805e806b0194301803480e70f440394075802601ea035c6f3002d014e1e8805280af47d4015403d8002015c00d83d1007a003c035401180222fca039c011171501be0088b3a80cf00445ff406580222812030c0111659017e0088b4a80af) (ReplayFast.packedGroup 1 0x30002004c002804880033c2c00040058bb60002001c6bf0003000c00a80008007000c1ce805500b9000e009805500bd000600085fd00e9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30604 : (runProg 6 (evenMask 217) (s30604,get4 s30604 0) p30604).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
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
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h64 h94 h96 h100 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30604 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z704 u94 94) u110 110),Z4913,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5741,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7303,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z899,Z5077,Z899,Z899⟩,⟨(R u100 Z1797 100),Z6006,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2632,Z7669,Z2632,Z2632⟩⟩,⟨⟨Z386,Z4306,Z386,Z386⟩,⟨Z1064,Z5278,Z1064,Z1064⟩,⟨(R u7 Z1996 7),Z6414,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 Z2853 127)⟩,⟨⟨Z543,Z4778,Z543,Z543⟩,⟨(R Z1234 u96 96),Z5455,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2198,Z7038,Z2198,Z2198⟩,(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z746 71),Z4950,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5769,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2440,Z7376,Z2440,Z2440⟩⟩,⟨⟨Z293,Z3996,Z293,Z293⟩,⟨Z926,Z5098,Z926,Z926⟩,⟨(R u100 Z1866 100),Z6082,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u116 Z2694 116),Z7723,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z450,Z4548,Z450,Z450⟩,⟨Z1106,Z5323,Z1106,Z1106⟩,⟨(R Z2052 u36 36),Z6654,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u28 Z566 28),Z4804,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5476,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2245,Z7162,Z2245,Z2245⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3694,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z802,Z5005,Z802,Z802⟩,⟨Z1720,Z5812,Z1720,Z1720⟩,⟨(R Z2502 u110 110),Z7440,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u71 Z321 71),Z4060,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z971,Z5155,Z971,Z971⟩,⟨Z1921,Z6166,Z1921,Z1921⟩,⟨(R u116 Z2714 116),Z7808,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨Z477,Z4624,Z477,Z477⟩,⟨(R u7 Z1145 7),Z5375,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2075 100),Z6802,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u121 Z2962 121)⟩,⟨⟨Z599,Z4861,Z599,Z599⟩,⟨Z1385,Z5495,Z1385,Z1385⟩,⟨Z2275,Z7223,Z2275,Z2275⟩,Z3373⟩⟩,⟨⟨⟨Z141,Z3805,Z141,Z141⟩,⟨(R u65 Z853 65),Z5032,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1753 100),Z5850,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2548 121),Z7485,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4184,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1008,Z5200,Z1008,Z1008⟩,⟨Z1963,Z6322,Z1963,Z1963⟩,⟨(R u126 Z2800 126),Z7843,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z493,Z4741,Z493,Z493⟩,⟨Z1186,Z5395,Z1186,Z1186⟩,⟨Z2131,Z6941,Z2131,Z2131⟩,(R u121 Z3048 121)⟩,⟨⟨Z649,Z4881,Z649,Z649⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5575,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2310,Z7265,Z2310,Z2310⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3563,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z713 7),Z4922,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 Z1554 32),Z5755,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2402,Z7336,Z2402,Z2402⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3864,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z905,Z5081,Z905,Z905⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6026,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 Z2643 116),Z7684,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4340,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1073,Z5290,Z1073,Z1073⟩,⟨(R u71 Z2013 71),Z6474,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 Z2859 127)⟩,⟨⟨Z547,Z4788,Z547,Z547⟩,⟨(R u57 Z1248 57),Z5460,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2222,Z7064,Z2222,Z2222⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z758,Z4959,Z758,Z758⟩,⟨(R u1 Z1666 1),Z5776,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2446 127),Z7380,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨Z297,Z4014,Z297,Z297⟩,⟨Z945,Z5113,Z945,Z945⟩,⟨Z1894,Z6102,Z1894,Z1894⟩,⟨(R u116 Z2701 116),Z7771,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨Z458,Z4560,Z458,Z458⟩,⟨Z1121,Z5333,Z1121,Z1121⟩,⟨Z2058,Z6674,Z2058,Z2058⟩,Z2914⟩,⟨⟨Z577,Z4808,Z577,Z577⟩,⟨(R Z1339 u94 94),Z5481,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2252,Z7177,Z2252,Z2252⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z809 u96 96),Z5013,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1736 u36 36),Z5819,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2507,Z7457,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z326 71),Z4086,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z976,Z5165,Z976,Z976⟩,⟨Z1925,Z6186,Z1925,Z1925⟩,⟨(R (R Z2741 u54 54) u61 61),Z7818,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z481,Z4644,Z481,Z481⟩,⟨(R u71 Z1158 71),Z5379,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z6902,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z625,Z4865,Z625,Z625⟩,⟨(R Z1390 u92 92),Z5501,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u100 Z2279 100),Z7241,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3384⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3824,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z864,Z5037,Z864,Z864⟩,⟨Z1757,Z5869,Z1757,Z1757⟩,⟨Z2560,Z7518,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z342 7),Z4254,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1017 u92 92),Z5212,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1974 u110 110),Z6338,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u126 Z2809 126)⟩,⟨⟨Z517,Z4749,Z517,Z517⟩,⟨(R u32 Z1200 32),Z5400,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u46 Z2154 46),Z6971,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u121 Z3058 121)⟩,⟨⟨Z653,Z4887,Z653,Z653⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5708,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2339,Z7273,Z2339,Z2339⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z722 7),Z4937,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1594 127),Z5759,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2430 127),Z7342,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨Z269,Z3881,Z269,Z269⟩,⟨Z910,Z5085,Z910,Z910⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6042,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 Z2647 116),Z7704,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4356,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1077,Z5310,Z1077,Z1077⟩,⟨(R u71 Z2021 71),Z6522,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 Z2866 127)⟩,⟨⟨(R u28 Z554 28),Z4792,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 Z1271 121),Z5466,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2236,Z7121,Z2236,Z2236⟩,(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u32 Z777 32),Z4963,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u65 Z1695 65),Z5784,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2461,Z7389,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z306 7),Z4024,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z958,Z5146,Z958,Z958⟩,⟨Z1900,Z6118,Z1900,Z1900⟩,⟨(R u116 Z2705 116),Z7778,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨Z462,Z4584,Z462,Z462⟩,⟨(R Z1127 u94 94),Z5364,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2067 100),Z6698,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u121 Z2949 121)⟩,⟨⟨Z585,Z4817,Z585,Z585⟩,⟨(R u28 Z1346 28),Z5485,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2261,Z7190,Z2261,Z2261⟩,Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3776,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z817 1),Z5017,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1741 100),Z5826,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2516 57),Z7467,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4114,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 Z987 28),Z5174,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u46 Z1939 46),Z6234,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2758,Z7824,Z2758,Z2758⟩⟩,⟨⟨Z485,Z4696,Z485,Z485⟩,⟨(R u71 Z1167 71),Z5384,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z6912,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3020 57)⟩,⟨⟨Z631,Z4870,Z631,Z631⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5542,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u100 Z2283 100),Z7245,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3412⟩⟩,⟨⟨⟨Z184,Z3829,Z184,Z184⟩,⟨Z882,Z5045,Z882,Z882⟩,⟨(R Z1787 u36 36),Z5970,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7635,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z362 71),Z4276,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1050,Z5220,Z1050,Z1050⟩,⟨(R u7 Z1981 7),Z6366,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z2816 126)⟩,⟨⟨Z525,Z4759,Z525,Z525⟩,⟨Z1220,Z5406,Z1220,Z1220⟩,⟨Z2177,Z6985,Z2177,Z2177⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z679,Z4892,Z679,Z679⟩,⟨Z1461,Z5712,Z1461,Z1461⟩,⟨(R (R Z2346 u110 110) u125 125),Z7284,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z739 71),Z4945,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1600 u96 96),Z5764,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u127 Z2435 127),Z7349,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨Z289,Z3986,Z289,Z289⟩,⟨Z914,Z5093,Z914,Z914⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6066,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2657,Z7714,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z430 65),Z4516,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5319,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2030,Z6610,Z2030,Z2030⟩,Z2878⟩,⟨⟨Z561,Z4796,Z561,Z561⟩,⟨(R u121 Z1279 121),Z5470,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2240,Z7147,Z2240,Z2240⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z791,Z4972,Z791,Z791⟩,⟨(R u65 Z1703 65),Z5794,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2489,Z7419,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z317 7),Z4042,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z967,Z5151,Z967,Z967⟩,⟨Z1911,Z6146,Z1911,Z1911⟩,⟨(R u116 (R u100 Z2709 100) 116),Z7793,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨Z470,Z4596,Z470,Z470⟩,⟨(R u7 Z1135 7),Z5369,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,Z6749,Z2071,Z2071⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z595 u92 92),Z4851,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1378,Z5490,Z1378,Z1378⟩,⟨Z2271,Z7197,Z2271,Z2271⟩,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3787,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z845 65),Z5024,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1749 100),Z5835,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2541 121),Z7478,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z334,Z4130,Z334,Z334⟩,⟨(R u116 Z1000 116),Z5185,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1956,Z6278,Z1956,Z1956⟩,⟨(R Z2767 u125 125),Z7833,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z489,Z4733,Z489,Z489⟩,⟨(R u71 Z1174 71),Z5388,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),Z6927,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3033 57)⟩,⟨⟨Z641,Z4874,Z641,Z641⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5549,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2287,Z7260,Z2287,Z2287⟩,Z3424⟩⟩,⟨⟨⟨Z188,Z3835,Z188,Z188⟩,⟨Z892,Z5063,Z892,Z892⟩,⟨(R u100 Z1792 100),Z5986,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u116 Z2599 116),Z7660,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4288,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1056,Z5269,Z1056,Z1056⟩,⟨(R u7 Z1990 7),Z6382,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2826⟩,⟨⟨Z535,Z4768,Z535,Z535⟩,⟨(R Z1230 u96 96),Z5421,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2187 u110 110),Z7027,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z699 u94 94),Z4905,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1485,Z5727,Z1485,Z1485⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7296,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3530,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z705,Z4914,Z705,Z705⟩,⟨(R (R Z1497 u94 94) u125 125),Z5745,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z7304,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3860,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z901,Z5078,Z901,Z901⟩,⟨(R u100 Z1799 100),Z6010,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2635 u52 52),Z7672,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z387,Z4308,Z387,Z387⟩,⟨Z1067,Z5283,Z1067,Z1067⟩,⟨(R u7 Z1997 7),Z6434,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2854⟩,⟨⟨Z544,Z4782,Z544,Z544⟩,⟨Z1235,Z5456,Z1235,Z1235⟩,⟨Z2207,Z7042,Z2207,Z2207⟩,(R u127 Z3245 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z748 71),Z4955,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5770,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u127 Z2441 127),Z7377,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z294,Z4008,Z294,Z294⟩,⟨Z938,Z5100,Z938,Z938⟩,⟨Z1871,Z6086,Z1871,Z1871⟩,⟨(R u116 (R u100 Z2695 100) 116),Z7726,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨Z452,Z4554,Z452,Z452⟩,⟨Z1108,Z5324,Z1108,Z1108⟩,⟨(R Z2053 u36 36),Z6658,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u116 Z2905 116)⟩,⟨⟨Z573,Z4805,Z573,Z573⟩,⟨Z1322,Z5477,Z1322,Z1322⟩,⟨Z2246,Z7166,Z2246,Z2246⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3696,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z805 u96 96),Z5006,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1729,Z5814,Z1729,Z1729⟩,⟨(R Z2503 u110 110),Z7441,(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨(R u71 Z322 71),Z4062,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z972 28),Z5157,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1922,Z6174,Z1922,Z1922⟩,⟨Z2719,Z7809,Z2719,Z2719⟩⟩,⟨⟨Z478,Z4628,Z478,Z478⟩,⟨(R u7 Z1146 7),Z5376,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2076,Z6814,Z2076,Z2076⟩,(R u121 Z2963 121)⟩,⟨⟨Z609,Z4862,Z609,Z609⟩,⟨Z1387,Z5496,Z1387,Z1387⟩,⟨(R u100 Z2276 100),Z7227,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3375⟩⟩,⟨⟨⟨Z162,Z3806,Z162,Z162⟩,⟨(R u65 Z854 65),Z5033,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1754 100),Z5855,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2550 121),Z7487,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4192,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u116 Z1009 116),Z5201,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1966,Z6326,Z1966,Z1966⟩,⟨(R u126 Z2803 126),Z7845,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z503,Z4743,Z503,Z503⟩,⟨(R u32 Z1193 32),Z5397,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2136,Z6942,Z2136,Z2136⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z650,Z4883,Z650,Z650⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5579,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2332,Z7266,Z2332,Z2332⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3568,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z716 7),Z4927,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1579 u63 63),Z5756,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2408,Z7338,Z2408,Z2408⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z907,Z5082,Z907,Z907⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6030,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u116 Z2644 116),Z7697,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4342,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1074,Z5292,Z1074,Z1074⟩,⟨(R u71 Z2016 71),Z6478,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 Z2860 127)⟩,⟨⟨(R u28 Z549 28),Z4789,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u121 Z1265 121),Z5462,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2224,Z7078,Z2224,Z2224⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u32 Z768 32),Z4960,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u1 Z1672 1),Z5777,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2449,Z7382,Z2449,Z2449⟩⟩,⟨⟨Z298,Z4018,Z298,Z298⟩,⟨Z948,Z5138,Z948,Z948⟩,⟨Z1897,Z6106,Z1897,Z1897⟩,⟨(R u116 (R u100 Z2702 100) 116),Z7772,(R u116 (R u100 Z2702 100) 116),(R u116 (R u100 Z2702 100) 116)⟩⟩,⟨⟨Z459,Z4562,Z459,Z459⟩,⟨(R Z1123 u94 94),Z5336,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u100 Z2061 100),Z6678,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u116 Z2923 116)⟩,⟨⟨Z579,Z4809,Z579,Z579⟩,⟨(R (R Z1340 u92 92) u94 94),Z5482,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2254,Z7179,Z2254,Z2254⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3729,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z810 u96 96),Z5014,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1738 u36 36),Z5820,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u57 Z2509 57),Z7458,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4094,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 Z978 28),Z5170,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1928,Z6190,Z1928,Z1928⟩,⟨(R (R Z2744 u54 54) u61 61),Z7820,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z482,Z4666,Z482,Z482⟩,⟨(R u71 Z1161 71),Z5380,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z6909,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z626,Z4866,Z626,Z626⟩,⟨(R Z1391 u92 92),Z5504,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2280,Z7242,Z2280,Z2280⟩,Z3385⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3826,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z875,Z5038,Z875,Z875⟩,⟨Z1758,Z5958,Z1758,Z1758⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7584,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z343 7),Z4270,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1023,Z5213,Z1023,Z1023⟩,⟨(R Z1975 u110 110),Z6350,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 Z2812 126)⟩,⟨⟨Z518,Z4752,Z518,Z518⟩,⟨(R u32 Z1202 32),Z5401,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2160 u58 58),Z6975,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u121 Z3059 121)⟩,⟨⟨Z654,Z4889,Z654,Z654⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5709,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7274,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3611,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z723 7),Z4941,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1595 127),Z5761,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2431,Z7345,Z2431,Z2431⟩⟩,⟨⟨Z270,Z3976,Z270,Z270⟩,⟨Z911,Z5086,Z911,Z911⟩,⟨(R u100 Z1857 100),Z6046,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u116 Z2648 116),Z7706,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4362,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1079,Z5316,Z1079,Z1079⟩,⟨(R u71 Z2022 71),Z6582,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 Z2868 127)⟩,⟨⟨(R u28 Z556 28),Z4793,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u121 Z1274 121),Z5467,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2237,Z7140,Z2237,Z2237⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z780,Z4964,Z780,Z780⟩,⟨(R u65 Z1698 65),Z5786,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,Z7391,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z314 7),Z4028,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z961,Z5148,Z961,Z961⟩,⟨Z1902,Z6122,Z1902,Z1902⟩,⟨(R u116 (R u100 Z2706 100) 116),Z7781,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨Z464,Z4590,Z464,Z464⟩,⟨(R Z1128 u94 94),Z5365,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u100 Z2068 100),Z6731,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u121 Z2951 121)⟩,⟨⟨Z587,Z4820,Z587,Z587⟩,⟨(R u28 Z1347 28),Z5486,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2268 u36 36),Z7191,(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3778,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z823 1),Z5018,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1743,Z5828,Z1743,Z1743⟩,⟨(R u57 Z2518 57),Z7469,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4116,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z993 u52 52),Z5175,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1951,Z6238,Z1951,Z1951⟩,⟨Z2761,Z7826,Z2761,Z2761⟩⟩,⟨⟨Z486,Z4704,Z486,Z486⟩,⟨(R u71 Z1169 71),Z5385,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z6920,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3021 57)⟩,⟨⟨Z632,Z4871,Z632,Z632⟩,⟨(R u28 Z1396 28),Z5543,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2284,Z7247,Z2284,Z2284⟩,Z3413⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3830,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z883,Z5052,Z883,Z883⟩,⟨(R Z1788 u36 36),Z5974,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 Z2590 116),Z7636,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4278,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1051,Z5233,Z1051,Z1051⟩,⟨(R u7 Z1984 7),Z6370,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z2818 126)⟩,⟨⟨Z526,Z4761,Z526,Z526⟩,⟨Z1221,Z5410,Z1221,Z1221⟩,⟨(R Z2183 u110 110),Z6988,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R Z3120 u92 92)⟩,⟨⟨Z680,Z4896,Z680,Z680⟩,⟨(R (R Z1469 u30 30) u61 61),Z5715,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7286,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z740 71),Z4946,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5765,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u127 Z2437 127),Z7366,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨Z290,Z3988,Z290,Z290⟩,⟨Z915,Z5094,Z915,Z915⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6070,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2658,Z7715,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z431 65),Z4524,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5320,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2044,Z6614,Z2044,Z2044⟩,Z2888⟩,⟨⟨(R u28 Z562 28),Z4797,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u121 Z1280 121),Z5471,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2241,Z7151,Z2241,Z2241⟩,(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z795,Z4977,Z795,Z795⟩,⟨(R u65 Z1704 65),Z5799,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2490,Z7436,Z2490,Z2490⟩⟩,⟨⟨(R u71 Z318 71),Z4043,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z968,Z5152,Z968,Z968⟩,⟨Z1914,Z6150,Z1914,Z1914⟩,⟨(R u116 Z2710 116),Z7798,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨Z472,Z4614,Z472,Z472⟩,⟨(R u7 Z1139 7),Z5371,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2072,Z6760,Z2072,Z2072⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z596 u92 92),Z4857,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1379,Z5491,Z1379,Z1379⟩,⟨Z2272,Z7198,Z2272,Z2272⟩,Z3355⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3789,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z847 65),Z5027,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1750 100),Z5841,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2542 121),Z7479,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4162,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1002,Z5188,Z1002,Z1002⟩,⟨Z1957,Z6294,Z1957,Z1957⟩,⟨(R Z2769 u125 125),Z7834,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z490,Z4734,Z490,Z490⟩,⟨(R u71 Z1175 71),Z5390,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2125 121),Z6931,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3034 57)⟩,⟨⟨Z644,Z4876,Z644,Z644⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5559,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u100 Z2288 100),Z7261,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3841,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z894,Z5066,Z894,Z894⟩,⟨(R u100 Z1793 100),Z5994,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u116 Z2602 116),Z7662,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4292,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1058,Z5270,Z1058,Z1058⟩,⟨(R u7 Z1992 7),Z6386,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2849 u63 63)⟩,⟨⟨Z538,Z4774,Z538,Z538⟩,⟨Z1231,Z5424,Z1231,Z1231⟩,⟨(R Z2188 u110 110),Z7028,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4906,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1487,Z5730,Z1487,Z1487⟩,⟨(R u62 (R u46 Z2360 46) 62),Z7298,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3531,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z707 7),Z4919,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5753,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7306,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3861,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z902,Z5079,Z902,Z902⟩,⟨Z1817,Z6014,Z1817,Z1817⟩,⟨(R u116 Z2640 116),Z7674,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4330,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1070,Z5285,Z1070,Z1070⟩,⟨(R u71 Z2007 71),Z6462,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2855⟩,⟨⟨Z545,Z4784,Z545,Z545⟩,⟨(R u57 Z1239 57),Z5457,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,Z7044,Z2212,Z2212⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z749 71),Z4956,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,Z5771,Z1659,Z1659⟩,⟨(R u127 Z2443 127),Z7378,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z295,Z4010,Z295,Z295⟩,⟨Z942,Z5105,Z942,Z942⟩,⟨Z1879,Z6090,Z1879,Z1879⟩,⟨(R u116 (R u100 Z2698 100) 116),Z7727,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨Z453,Z4556,Z453,Z453⟩,⟨Z1109,Z5325,Z1109,Z1109⟩,⟨(R Z2055 u36 36),Z6662,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2907⟩,⟨⟨Z574,Z4806,Z574,Z574⟩,⟨(R (R Z1336 u92 92) u94 94),Z5478,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2248,Z7169,Z2248,Z2248⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z807 u96 96),Z5007,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R Z1734 u36 36),Z5817,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2504 u110 110),Z7443,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u71 Z324 71),Z4064,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z973,Z5158,Z973,Z973⟩,⟨Z1923,Z6178,Z1923,Z1923⟩,⟨Z2735,Z7811,Z2735,Z2735⟩⟩,⟨⟨Z479,Z4632,Z479,Z479⟩,⟨(R u7 Z1148 7),Z5377,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2080,Z6825,Z2080,Z2080⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z620,Z4863,Z620,Z620⟩,⟨(R Z1388 u92 92),Z5497,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u100 Z2277 100),Z7239,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3380⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3818,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u65 Z856 65),Z5034,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,Z5858,Z1755,Z1755⟩,⟨(R u121 Z2551 121),Z7497,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4246,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u116 Z1012 116),Z5202,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R Z1971 u110 110),Z6330,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z2806 126),Z7847,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z514,Z4744,Z514,Z514⟩,⟨Z1195,Z5398,Z1195,Z1195⟩,⟨(R u46 Z2149 46),Z6945,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z651,Z4885,Z651,Z651⟩,⟨(R u28 Z1408 28),Z5582,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2334,Z7267,Z2334,Z2334⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z719 7),Z4929,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1591,Z5757,Z1591,Z1591⟩,⟨Z2428,Z7339,Z2428,Z2428⟩⟩,⟨⟨Z267,Z3868,Z267,Z267⟩,⟨Z908,Z5083,Z908,Z908⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6034,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u116 Z2645 116),Z7698,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4344,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1075,Z5296,Z1075,Z1075⟩,⟨(R u71 Z2018 71),Z6514,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 Z2862 127)⟩,⟨⟨(R u28 Z552 28),Z4790,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 Z1268 121),Z5464,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2230,Z7119,Z2230,Z2230⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u32 Z770 32),Z4961,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u65 Z1692 65),Z5779,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z7383,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z302 7),Z4020,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z952,Z5140,Z952,Z952⟩,⟨Z1898,Z6110,Z1898,Z1898⟩,⟨(R u116 Z2703 116),Z7775,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z460,Z4564,Z460,Z460⟩,⟨(R Z1124 u94 94),Z5338,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2062 100),Z6686,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z2928⟩,⟨⟨Z581,Z4811,Z581,Z581⟩,⟨Z1341,Z5483,Z1341,Z1341⟩,⟨Z2255,Z7183,Z2255,Z2255⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z811,Z5015,Z811,Z811⟩,⟨(R u100 Z1739 100),Z5821,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u57 Z2512 57),Z7462,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4100,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z982,Z5172,Z982,Z982⟩,⟨Z1931,Z6198,Z1931,Z1931⟩,⟨Z2755,Z7822,Z2755,Z2755⟩⟩,⟨⟨Z483,Z4668,Z483,Z483⟩,⟨(R u71 Z1163 71),Z5382,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),Z6910,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z628,Z4868,Z628,Z628⟩,⟨(R Z1392 u92 92),Z5506,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2281,Z7243,Z2281,Z2281⟩,Z3386⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3827,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z877,Z5039,Z877,Z877⟩,⟨Z1763,Z5962,Z1763,Z1763⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7587,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z344 7),Z4272,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1032,Z5215,Z1032,Z1032⟩,⟨(R Z1976 u110 110),Z6354,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u126 Z2813 126)⟩,⟨⟨Z519,Z4753,Z519,Z519⟩,⟨Z1209,Z5403,Z1209,Z1209⟩,⟨Z2166,Z6976,Z2166,Z2166⟩,(R u121 Z3060 121)⟩,⟨⟨Z657,Z4890,Z657,Z657⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5710,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7278,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z733 71),Z4942,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1597 127),Z5762,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2432,Z7346,Z2432,Z2432⟩⟩,⟨⟨Z287,Z3978,Z287,Z287⟩,⟨Z912,Z5091,Z912,Z912⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6050,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u116 Z2649 116),Z7711,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4408,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1082,Z5317,Z1082,Z1082⟩,⟨(R u71 Z2023 71),Z6586,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 Z2869 127)⟩,⟨⟨(R u28 Z558 28),Z4794,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 Z1276 121),Z5468,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2238,Z7141,Z2238,Z2238⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z785,Z4969,Z785,Z785⟩,⟨(R u65 Z1700 65),Z5789,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,Z7392,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z315 7),Z4036,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z964,Z5149,Z964,Z964⟩,⟨Z1903,Z6134,Z1903,Z1903⟩,⟨(R u116 Z2707 116),Z7783,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨Z467,Z4592,Z467,Z467⟩,⟨Z1129,Z5366,Z1129,Z1129⟩,⟨(R u100 Z2069 100),Z6733,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u121 Z2952 121)⟩,⟨⟨(R Z593 u92 92),Z4824,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1349 28),Z5488,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2269,Z7193,Z2269,Z2269⟩,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3780,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z840 65),Z5019,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,Z5830,Z1744,Z1744⟩,⟨(R u121 Z2535 121),Z7473,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4126,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z997,Z5176,Z997,Z997⟩,⟨Z1953,Z6246,Z1953,Z1953⟩,⟨Z2764,Z7829,Z2764,Z2764⟩⟩,⟨⟨Z487,Z4716,Z487,Z487⟩,⟨(R u71 Z1171 71),Z5386,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z6925,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3022 57)⟩,⟨⟨Z635,Z4872,Z635,Z635⟩,⟨(R u28 Z1398 28),Z5544,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u100 Z2285 100),Z7257,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3417⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3832,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z885,Z5054,Z885,Z885⟩,⟨(R Z1789 u36 36),Z5978,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2593,Z7639,Z2593,Z2593⟩⟩,⟨⟨(R u71 Z364 71),Z4280,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1053,Z5266,Z1053,Z1053⟩,⟨(R u7 Z1986 7),Z6374,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2821⟩,⟨⟨Z529,Z4762,Z529,Z529⟩,⟨Z1224,Z5413,Z1224,Z1224⟩,⟨(R Z2185 u110 110),Z7017,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u126 Z3200 126)⟩,⟨⟨Z683,Z4899,Z683,Z683⟩,⟨(R (R Z1472 u30 30) u61 61),Z5725,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7287,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z742 71),Z4947,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5766,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2438,Z7370,Z2438,Z2438⟩⟩,⟨⟨Z291,Z3990,Z291,Z291⟩,⟨Z916,Z5095,Z916,Z916⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6074,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2665,Z7717,Z2665,Z2665⟩⟩,⟨⟨Z436,Z4528,Z436,Z436⟩,⟨Z1103,Z5321,Z1103,Z1103⟩,⟨Z2046,Z6626,Z2046,Z2046⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u28 Z563 28),Z4802,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1288,Z5473,Z1288,Z1288⟩,⟨Z2242,Z7153,Z2242,Z2242⟩,(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z797,Z5002,Z797,Z797⟩,⟨Z1706,Z5800,Z1706,Z1706⟩,⟨Z2498,Z7437,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z319 71),Z4044,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z969,Z5153,Z969,Z969⟩,⟨Z1919,Z6154,Z1919,Z1919⟩,⟨(R u116 (R u100 Z2711 100) 116),Z7802,(R u116 (R u100 Z2711 100) 116),(R u116 (R u100 Z2711 100) 116)⟩⟩,⟨⟨Z473,Z4615,Z473,Z473⟩,⟨(R u7 Z1141 7),Z5373,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2073 100),Z6761,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z597 u92 92),Z4859,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1381,Z5492,Z1381,Z1381⟩,⟨(R u100 Z2273 100),Z7199,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3359⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3801,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z849 65),Z5029,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1751 100),Z5845,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2544 121),Z7480,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4168,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u116 Z1003 116),Z5190,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1960,Z6302,Z1960,Z1960⟩,⟨(R Z2770 u125 125),Z7836,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z491,Z4735,Z491,Z491⟩,⟨Z1177,Z5392,Z1177,Z1177⟩,⟨(R u121 Z2126 121),Z6938,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z646,Z4877,Z646,Z646⟩,⟨(R u28 Z1403 28),Z5560,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2291,Z7262,Z2291,Z2291⟩,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z895,Z5071,Z895,Z895⟩,⟨(R u100 Z1794 100),Z5998,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2611,Z7666,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z369 71),Z4298,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1060,Z5271,Z1060,Z1060⟩,⟨(R u7 Z1993 7),Z6390,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2850 u63 63)⟩,⟨⟨Z540,Z4775,Z540,Z540⟩,⟨(R Z1232 u96 96),Z5429,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2194,Z7030,Z2194,Z2194⟩,(R u127 Z3242 127)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4910,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1490,Z5732,Z1490,Z1490⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7300,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3534,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z710 7),Z4921,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1553,Z5754,Z1553,Z1553⟩,⟨Z2401,Z7332,Z2401,Z2401⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3862,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z904,Z5080,Z904,Z904⟩,⟨(R u100 Z1845 100),Z6018,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u116 Z2642 116),Z7678,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4338,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1072,Z5286,Z1072,Z1072⟩,⟨(R u71 Z2012 71),Z6470,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 Z2856 127)⟩,⟨⟨Z546,Z4785,Z546,Z546⟩,⟨(R u57 Z1242 57),Z5458,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2219,Z7049,Z2219,Z2219⟩,(R u127 Z3247 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z751 71),Z4958,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),Z5772,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2444 127),Z7379,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨Z296,Z4012,Z296,Z296⟩,⟨Z943,Z5108,Z943,Z943⟩,⟨Z1893,Z6098,Z1893,Z1893⟩,⟨(R u116 (R u100 Z2700 100) 116),Z7729,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨Z456,Z4558,Z456,Z456⟩,⟨Z1114,Z5330,Z1114,Z1114⟩,⟨(R u100 Z2057 100),Z6670,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u116 Z2911 116)⟩,⟨⟨Z576,Z4807,Z576,Z576⟩,⟨(R (R Z1337 u92 92) u94 94),Z5479,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2249,Z7173,Z2249,Z2249⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z808 u96 96),Z5010,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1735 u36 36),Z5818,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2506 u110 110),Z7456,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u71 Z325 71),Z4084,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 Z975 28),Z5163,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1924,Z6182,Z1924,Z1924⟩,⟨(R (R Z2740 u54 54) u61 61),Z7814,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z480,Z4642,Z480,Z480⟩,⟨(R u7 Z1149 7),Z5378,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z6835,Z2083,Z2083⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z621,Z4864,Z621,Z621⟩,⟨(R Z1389 u92 92),Z5499,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2278,Z7240,Z2278,Z2278⟩,Z3382⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3823,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z859,Z5036,Z859,Z859⟩,⟨Z1756,Z5860,Z1756,Z1756⟩,⟨Z2556,Z7508,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z341 7),Z4248,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u116 Z1015 116),Z5206,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R Z1972 u110 110),Z6334,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z2807 126),Z7850,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z515,Z4745,Z515,Z515⟩,⟨(R u32 Z1197 32),Z5399,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2151,Z6955,Z2151,Z2151⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z652,Z4886,Z652,Z652⟩,⟨(R u28 Z1409 28),Z5584,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2336,Z7272,Z2336,Z2336⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3594,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z720 7),Z4935,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1592 127),Z5758,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2429,Z7340,Z2429,Z2429⟩⟩,⟨⟨Z268,Z3875,Z268,Z268⟩,⟨Z909,Z5084,Z909,Z909⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6038,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 Z2646 116),Z7700,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4354,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1076,Z5301,Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z6518,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 Z2865 127)⟩,⟨⟨Z553,Z4791,Z553,Z553⟩,⟨(R u121 Z1270 121),Z5465,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2233,Z7120,Z2233,Z2233⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z774 32),Z4962,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u65 Z1694 65),Z5781,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2459,Z7388,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z305 7),Z4022,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z954,Z5141,Z954,Z954⟩,⟨Z1899,Z6114,Z1899,Z1899⟩,⟨(R u116 (R u100 Z2704 100) 116),Z7777,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨Z461,Z4582,Z461,Z461⟩,⟨(R Z1126 u94 94),Z5363,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2064,Z6690,Z2064,Z2064⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z583,Z4816,Z583,Z583⟩,⟨(R u28 Z1343 28),Z5484,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2258,Z7187,Z2258,Z2258⟩,Z3326⟩⟩,⟨⟨⟨Z87,Z3775,Z87,Z87⟩,⟨(R u1 Z814 1),Z5016,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1740 100),Z5825,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2515 57),Z7463,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4104,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z984 28),Z5173,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1937,Z6218,Z1937,Z1937⟩,⟨Z2757,Z7823,Z2757,Z2757⟩⟩,⟨⟨Z484,Z4688,Z484,Z484⟩,⟨(R u71 Z1165 71),Z5383,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),Z6911,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3018⟩,⟨⟨Z629,Z4869,Z629,Z629⟩,⟨Z1393,Z5540,Z1393,Z1393⟩,⟨(R u100 Z2282 100),Z7244,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3390⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3828,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z879,Z5040,Z879,Z879⟩,⟨Z1765,Z5966,Z1765,Z1765⟩,⟨(R (R Z2585 u54 54) u58 58),Z7601,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z361 71),Z4274,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1046,Z5216,Z1046,Z1046⟩,⟨Z1977,Z6358,Z1977,Z1977⟩,(R u126 Z2815 126)⟩,⟨⟨Z522,Z4758,Z522,Z522⟩,⟨Z1212,Z5405,Z1212,Z1212⟩,⟨Z2171,Z6978,Z2171,Z2171⟩,Z3071⟩,⟨⟨Z663,Z4891,Z663,Z663⟩,⟨Z1447,Z5711,Z1447,Z1447⟩,⟨(R (R Z2345 u110 110) u125 125),Z7279,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z736 71),Z4944,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1598 127),Z5763,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2433 127),Z7348,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨Z288,Z3984,Z288,Z288⟩,⟨Z913,Z5092,Z913,Z913⟩,⟨(R u100 Z1859 100),Z6054,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2652,Z7713,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z428 65),Z4416,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1088,Z5318,Z1088,Z1088⟩,⟨Z2024,Z6606,Z2024,Z2024⟩,Z2874⟩,⟨⟨(R u28 Z560 28),Z4795,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 Z1277 121),Z5469,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2239,Z7144,Z2239,Z2239⟩,(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z788,Z4971,Z788,Z788⟩,⟨(R u65 Z1701 65),Z5791,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2487,Z7394,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z316 7),Z4041,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z966,Z5150,Z966,Z966⟩,⟨Z1905,Z6138,Z1905,Z1905⟩,⟨(R u116 (R u100 Z2708 100) 116),Z7790,(R u116 (R u100 Z2708 100) 116),(R u116 (R u100 Z2708 100) 116)⟩⟩,⟨⟨Z469,Z4594,Z469,Z469⟩,⟨(R u7 Z1132 7),Z5367,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2070,Z6744,Z2070,Z2070⟩,(R u121 Z2953 121)⟩,⟨⟨Z594,Z4849,Z594,Z594⟩,⟨(R u28 Z1351 28),Z5489,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u100 Z2270 100),Z7195,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3783,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z843 65),Z5021,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1746,Z5833,Z1746,Z1746⟩,⟨(R u121 Z2538 121),Z7474,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4128,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z999,Z5181,Z999,Z999⟩,⟨Z1954,Z6274,Z1954,Z1954⟩,⟨(R Z2766 u125 125),Z7831,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z488,Z4724,Z488,Z488⟩,⟨(R u71 Z1172 71),Z5387,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2121 121),Z6926,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3032 57)⟩,⟨⟨Z637,Z4873,Z637,Z637⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5545,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u100 Z2286 100),Z7258,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3422⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3833,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z891,Z5057,Z891,Z891⟩,⟨(R Z1790 u36 36),Z5982,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2596,Z7656,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z365 71),Z4286,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1054,Z5268,Z1054,Z1054⟩,⟨(R u7 Z1987 7),Z6378,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2825⟩,⟨⟨Z531,Z4766,Z531,Z531⟩,⟨(R Z1229 u96 96),Z5415,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2186,Z7021,Z2186,Z2186⟩,(R u126 Z3201 126)⟩,⟨⟨Z689,Z4901,Z689,Z689⟩,⟨Z1484,Z5726,Z1484,Z1484⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7291,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z745 71),Z4948,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u32 Z1614 32),Z5768,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u127 Z2439 127),Z7372,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨Z292,Z3992,Z292,Z292⟩,⟨Z917,Z5096,Z917,Z917⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6078,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 Z2693 116),Z7719,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z440,Z4546,Z440,Z440⟩,⟨Z1105,Z5322,Z1105,Z1105⟩,⟨Z2050,Z6638,Z2050,Z2050⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u28 Z565 28),Z4803,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1302 28),Z5474,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2243,Z7157,Z2243,Z2243⟩,(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3692,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z799,Z5004,Z799,Z799⟩,⟨Z1712,Z5802,Z1712,Z1712⟩,⟨(R Z2501 u110 110),Z7439,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u71 Z320 71),Z4058,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z970,Z5154,Z970,Z970⟩,⟨Z1920,Z6158,Z1920,Z1920⟩,⟨(R u116 (R u100 Z2712 100) 116),Z7804,(R u116 (R u100 Z2712 100) 116),(R u116 (R u100 Z2712 100) 116)⟩⟩,⟨⟨Z476,Z4616,Z476,Z476⟩,⟨(R u7 Z1143 7),Z5374,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2074 100),Z6789,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z598 u92 92),Z4860,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1384,Z5494,Z1384,Z1384⟩,⟨Z2274,Z7201,Z2274,Z2274⟩,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3803,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z851 65),Z5030,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1752 100),Z5848,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2547 121),Z7482,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4179,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u116 Z1006 116),Z5198,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1962,Z6318,Z1962,Z1962⟩,⟨(R Z2771 u125 125),Z7839,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z492,Z4736,Z492,Z492⟩,⟨Z1182,Z5393,Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z6940,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3047 121)⟩,⟨⟨Z647,Z4880,Z647,Z647⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5570,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2295,Z7264,Z2295,Z2295⟩,Z3428⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3858,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z897,Z5073,Z897,Z897⟩,⟨(R u100 Z1796 100),Z6002,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2613,Z7668,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z370 71),Z4300,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1062,Z5275,Z1062,Z1062⟩,⟨(R u7 Z1995 7),Z6398,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2852⟩,⟨⟨Z541,Z4777,Z541,Z541⟩,⟨(R Z1233 u96 96),Z5454,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2196,Z7033,Z2196,Z2196⟩,(R u127 Z3243 127)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4911,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5736,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7302,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3527⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30604 ok30604)
