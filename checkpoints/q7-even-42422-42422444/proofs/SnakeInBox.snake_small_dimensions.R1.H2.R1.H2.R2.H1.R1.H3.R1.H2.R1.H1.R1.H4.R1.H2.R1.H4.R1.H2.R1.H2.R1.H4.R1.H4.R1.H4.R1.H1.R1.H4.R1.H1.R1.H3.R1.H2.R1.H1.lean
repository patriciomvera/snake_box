import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s40389 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 936839987327189024) (lf 57349)) (node (lf 14966841503) (lf 8456634379) (lf 14966841503) (lf 14966841503)) (node (lf 35738356211759) (lf 9150593972437638709312) (lf 35738356211759) (lf 35738356211759)) (node (lf 66526426882133) (lf 134703731114058) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 1188989884648439812) (lf 3522869) (lf 891803991590617126) (lf 1188989884648439812)) (node (lf 11208532105) (lf 117657945636950) (lf 11208532105) (lf 11208532105)) (node (lf 125908377182341) (lf 9150639015030982262860) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690018385) (lf 7674593206973476683784) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 5435957261) (lf 3506533) (lf 1071964470836396100) (lf 5435957261)) (node (lf 4228243495) (lf 864785694911365164) (lf 4228243495) (lf 4228243495)) (node (lf 8634004080183119200394) (lf 1117015860944175200) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1892581) (lf 6789095450437302304780) (lf 1892581) (lf 1892581))) (node (node (lf 118207768879251) (lf 94567060602924) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107859607) (lf 1026919679543509044) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912858317001) (lf 134701314785312) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023651) (lf 936830092259754004) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1204357) (lf 3227925) (lf 107758045659168) (lf 1204357)) (node (lf 11208532131) (lf 954857689203769388) (lf 11208532131) (lf 11208532131)) (node (lf 35738356228129) (lf 8486421118188385828936) (lf 35738356228129) (lf 35738356228129)) (node (lf 1558295504352788506) (lf 5682263782215928414216) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 1269899) (lf 3227975) (lf 828759094365454384) (lf 1269899)) (node (lf 1450121) (lf 136349643374704) (lf 1450121) (lf 1450121)) (node (lf 98531217821735768226848774) (lf 9150593983432754987092) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504023779) (lf 8781478916191355863048) (lf 15504023779) (lf 15504023779))) (node (node (lf 1812111379) (lf 3473779) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446957) (lf 9150593961442522431532) (lf 62126769446957) (lf 62126769446957)) (node (lf 121509793849541) (lf 1117019159881777254) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407411962059) (lf 6789149493632830849036) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 101165338640532) (lf 963875882433953856) (lf 101165338640532) (lf 101165338640532)) (node (lf 1515577) (lf 900819989488533558) (lf 1515577) (lf 1515577)) (node (lf 6107619411) (lf 134701180977188) (lf 6107619411) (lf 6107619411)) (node (lf 8523800679) (lf 6494019608349008805910) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1409359877) (lf 3244321) (lf 765702102512386084) (lf 1409359877)) (node (lf 12148056227) (lf 1116992773347541046) (lf 12148056227) (lf 12148056227)) (node (lf 5033746499) (lf 8265123239698251857992) (lf 5033746499) (lf 5033746499)) (node (lf 14832853149) (lf 7231799291609604079624) (lf 14832853149) (lf 14832853149))) (node (node (lf 7526974222789667537028) (lf 3244369) (lf 7674728341350577111096) (lf 7526974222789667537028)) (node (lf 15771984035) (lf 900805695837372444) (lf 15771984035) (lf 15771984035)) (node (lf 48933703852101) (lf 9150566962934502342742) (lf 48933703852101) (lf 48933703852101)) (node (lf 195719848296484) (lf 909801897425715208) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 10182981046450943836164) (lf 85771235328007) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499315) (lf 819754096684089396) (lf 1499315) (lf 1499315)) (node (lf 1695823) (lf 1103490769484300296) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 7305793435686459179020) (lf 1957999) (lf 1957999))) (node (node (lf 18143888236565) (lf 1008916274136809479) (lf 18143888236565) (lf 18143888236565)) (node (lf 136902151184565) (lf 1026920778115612726) (lf 136902151184565) (lf 136902151184565)) (node (lf 1531272257522515988) (lf 1103492970789290026) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136905708437688) (lf 891795195497594902) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 13221666949) (lf 3260715) (lf 7010555472807673069606) (lf 13221666949)) (node (lf 30239724199971) (lf 109961364242504) (lf 30239724199971) (lf 30239724199971)) (node (lf 55531042054213) (lf 1117002666804641864) (lf 55531042054213) (lf 55531042054213)) (node (lf 105785658228184424395685918) (lf 909801896485847048) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 1433745) (lf 3359067) (lf 7674728344649111994430) (lf 1433745)) (node (lf 97318390243469) (lf 1035913683719208988) (lf 97318390243469) (lf 97318390243469)) (node (lf 936859236700815496) (lf 1026940570264436826) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577847527) (lf 7231790286609372577804) (lf 16577847527) (lf 16577847527))) (node (node (lf 6641530511650192507012) (lf 119856969080922) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915996881045) (lf 9150503893848021368884) (lf 103915996881045) (lf 103915996881045)) (node (lf 14966972619) (lf 1103478675661520916) (lf 14966972619) (lf 14966972619)) (node (lf 131407076245678) (lf 882786895388737556) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302559) (lf 1008923973335646294) (lf 1302559) (lf 1302559)) (node (lf 104466222563498) (lf 9150485886046581620800) (lf 104466222563498) (lf 104466222563498)) (node (lf 52232641372183) (lf 1103496270263746616) (lf 52232641372183) (lf 52232641372183)) (node (lf 991297) (lf 7305658335394219212826) (lf 991297) (lf 991297))))) (node (node (node (node (lf 548869) (lf 3260685) (lf 891809487940616224) (lf 548869)) (node (lf 10625612834976808796176) (lf 136348771008632) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 11732417495893667069982) (lf 1026926276613275712) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332287332425) (lf 134706147213400) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 110511187370117) (lf 3277119) (lf 936839987864404006) (lf 110511187370117)) (node (lf 1450151) (lf 119856968892506) (lf 1450151) (lf 1450151)) (node (lf 8412670170696942895236) (lf 8043744303011894837332) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 53332287299617) (lf 765686709349597192) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 3288604689) (lf 3457383) (lf 8191291226307494019142) (lf 3288604689)) (node (lf 11879702695) (lf 900814490990870572) (lf 11879702695) (lf 11879702695)) (node (lf 1679437) (lf 1035953266137808996) (lf 1679437) (lf 1679437)) (node (lf 2040037) (lf 747674506507845644) (lf 2040037) (lf 2040037))) (node (node (lf 118209782145171) (lf 918833289358835764) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841239) (lf 1053941276368257076) (lf 105015642841239) (lf 105015642841239)) (node (lf 114912724066449) (lf 134703328296992) (lf 114912724066449) (lf 114912724066449)) (node (lf 1859763) (lf 792716001010778134) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1204359) (lf 3211543) (lf 1071965570347876384) (lf 1204359)) (node (lf 11476983971) (lf 864790094702706740) (lf 11476983971) (lf 11476983971)) (node (lf 4362477601) (lf 7896161336625625464904) (lf 4362477601) (lf 4362477601)) (node (lf 122610245066955) (lf 6493920521460625080328) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 42334217805837) (lf 3408201) (lf 7305793455477668479024) (lf 42334217805837)) (node (lf 10994466657705893576714) (lf 7379508363183486566428) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7896134315035445444742) (lf 1026937271729553492) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772475619) (lf 7305793433487435923464) (lf 15772475619) (lf 15772475619))) (node (node (lf 10403094675) (lf 3375481) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 1035922480751755308) (lf 12953460911) (lf 12953460911)) (node (lf 130306155323589) (lf 136347898544240) (lf 130306155323589) (lf 130306155323589)) (node (lf 1071986469458690250) (lf 7305676342096147333132) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1269787) (lf 1035933476472012864) (lf 1269787) (lf 1269787)) (node (lf 66524816023605) (lf 8412670160794827784246) (lf 66524816023605) (lf 66524816023605)) (node (lf 14295916739) (lf 1103483074916057126) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 792716003695263766) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 2483134469) (lf 3195173) (lf 792723700276658212) (lf 2483134469)) (node (lf 125906229436579) (lf 954868684320047168) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161584323) (lf 8486511190180933402696) (lf 14161584323) (lf 14161584323)) (node (lf 14832804045) (lf 8191029983444245594120) (lf 14832804045) (lf 14832804045))) (node (node (lf 253969) (lf 3375445) (lf 891813887195267128) (lf 253969)) (node (lf 26941055131661) (lf 9150539909450900865052) (lf 26941055131661) (lf 26941055131661)) (node (lf 12101460473106039095364) (lf 9150593984532266614870) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 130307497435301) (lf 8781587002582412951560) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 99516339626131) (lf 123154362793995) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466515) (lf 8265006135112823734324) (lf 1466515) (lf 1466515)) (node (lf 7449747535) (lf 1103503963624030216) (lf 7449747535) (lf 7449747535)) (node (lf 62129856897071) (lf 7674737324360576057356) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 86322065875085) (lf 1035937874518523976) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526425) (lf 9150620988537844842550) (lf 12953526425) (lf 12953526425)) (node (lf 121510330671253) (lf 1103512761998884906) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941725) (lf 8191291199919214952470) (lf 1941725) (lf 1941725)))) (node (node (node (lf 73735) (lf 3457325) (lf 7305739406784581795878) (lf 73735)) (node (lf 10847144912192639614982) (lf 1008918476918358092) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681079912863791333380) (lf 954875278705459276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025195679) (lf 6125057697579801018376) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1695883) (lf 3490139) (lf 8191246185913173721150) (lf 1695883)) (node (lf 8707709976289488486564) (lf 1116978477548830748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 58829979623499) (lf 1053962168028708954) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781927) (lf 666609716570521612) (lf 16577781927) (lf 16577781927))) (node (node (lf 7822230220957683957892) (lf 136349643497592) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424645268) (lf 9150539922645040398388) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16040845519) (lf 1103490770289606676) (lf 16040845519) (lf 16040845519)) (node (lf 7583965233) (lf 6789149498030877360148) (lf 7583965233) (lf 7583965233))) (node (node (lf 6375612447) (lf 117656200593419) (lf 6375612447) (lf 6375612447)) (node (lf 104465551409306) (lf 7896161332227578953792) (lf 104465551409306) (lf 104465551409306)) (node (lf 118211661586583) (lf 1103489673596534846) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162371) (lf 7305739400187512029210) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 286731) (lf 3211535) (lf 909828284765110304) (lf 286731)) (node (lf 10625756967207516225552) (lf 963856092365504540) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953575583) (lf 1053947873438023744) (lf 12953575583) (lf 12953575583)) (node (lf 12691792317210438565960) (lf 630578716770140168) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 13490069641) (lf 3457347) (lf 792726998811541546) (lf 13490069641)) (node (lf 12416589989) (lf 1117015863091724384) (lf 12416589989) (lf 12416589989)) (node (lf 47833655337027) (lf 9150548947436481200212) (lf 47833655337027) (lf 47833655337027)) (node (lf 15101313244) (lf 7453277314084833198088) (lf 15101313244) (lf 15101313244))) (node (node (lf 11879456909) (lf 3162479) (lf 8781650087062056714310) (lf 11879456909)) (node (lf 12819226795) (lf 918828890439909420) (lf 12819226795) (lf 12819226795)) (node (lf 44535388872717) (lf 1117018059967430756) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 891789696731185164) (lf 1925227) (lf 1925227))) (node (node (lf 7896026202252887867526) (lf 954863185621057590) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505322647) (lf 1116991672091082804) (lf 135802505322647) (lf 135802505322647)) (node (lf 8265082710607389065360) (lf 1103473179177041956) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007269) (lf 1071939182068498454) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1335435) (lf 3326231) (lf 1071971067906097184) (lf 1335435)) (node (lf 15235113123) (lf 1035926880543096884) (lf 15235113123) (lf 15235113123)) (node (lf 869299194305118384) (lf 954873079682203720) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 999920078253867210) (lf 7453151213295266594824) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 81000834017453136398098442) (lf 3195211) (lf 936845485422542896) (lf 81000834017453136398098442)) (node (lf 10994736874783047434250) (lf 9150404801462079504412) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8486466157489704943750) (lf 1053958868554301524) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772442787) (lf 8191237149027105013768) (lf 15772442787) (lf 15772442787))) (node (node (lf 12013723795) (lf 3539321) (lf 12013723795) (lf 12013723795)) (node (lf 864788446912544912) (lf 1116987274044571692) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121509793800333) (lf 134699301470216) (lf 121509793800333) (lf 121509793800333)) (node (lf 1071985919098699946) (lf 7010591487311040937996) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10671595675) (lf 1116998270033264704) (lf 10671595675) (lf 10671595675)) (node (lf 12953526455) (lf 8486466144289054965814) (lf 12953526455) (lf 12953526455)) (node (lf 14430134419) (lf 1103492970520854566) (lf 14430134419) (lf 14430134419)) (node (lf 16712130743) (lf 828744800714293270) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 9463472261) (lf 3211559) (lf 7305793448880598712356) (lf 9463472261)) (node (lf 12148056197) (lf 105563317731392) (lf 12148056197) (lf 12148056197)) (node (lf 15235342531) (lf 1026930673720262728) (lf 15235342531) (lf 15235342531)) (node (lf 53332690034775) (lf 7305604282303086018568) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 385031) (lf 3490133) (lf 909828285704781880) (lf 385031)) (node (lf 1351104630041640972) (lf 963856090620674076) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 110514274869385) (lf 1035945570495938646) (lf 110514274869385) (lf 110514274869385)) (node (lf 56631493189671) (lf 5682263784414951669772) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 117108525703317) (lf 98966248153140) (lf 117108525703317) (lf 117108525703317)) (node (lf 1387139475112869924) (lf 864790092957876276) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 6375989319) (lf 1103478675124649996) (lf 6375989319) (lf 6375989319)) (node (lf 110620845065368920025317422) (lf 999876089399148556) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 103914386137229) (lf 1117004867103031372) (lf 103914386137229) (lf 103914386137229)) (node (lf 9150449853405433594008) (lf 1116992771199991862) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 9003002017000365523092) (lf 1103490772168654896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438225983) (lf 8781650060673777647638) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1122439) (lf 3244337) (lf 8191183122324250886182) (lf 1122439)) (node (lf 12282290339) (lf 1008922874964869204) (lf 12282290339) (lf 12282290339)) (node (lf 117111747289283) (lf 1008918474234003532) (lf 117111747289283) (lf 117111747289283)) (node (lf 122610245099679) (lf 7305649318299359805448) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1433759) (lf 3277151) (lf 7674737355146901635140) (lf 1433759)) (node (lf 1433647) (lf 9150395803058917769260) (lf 1433647) (lf 1433647)) (node (lf 99740291233317385788735498) (lf 1026943867859796064) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 127008828350631) (lf 6051207673089068548108) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 47832446984211) (lf 1116978478823964700) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339772698647) (lf 963869284760207412) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750395977) (lf 1103478675795738646) (lf 53331750395977) (lf 53331750395977)) (node (lf 811091) (lf 7674674278363839266836) (lf 811091) (lf 811091))) (node (node (lf 4228112407) (lf 123154363039840) (lf 4228112407) (lf 4228112407)) (node (lf 1548445) (lf 963875880890449984) (lf 1548445) (lf 1548445)) (node (lf 135804116066455) (lf 1103512763341062206) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260675) (lf 891797394520850458) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 548899) (lf 3326223) (lf 891817184522125344) (lf 548899)) (node (lf 2885984291) (lf 85772108431388) (lf 2885984291) (lf 2885984291)) (node (lf 12819292319) (lf 105561572900928) (lf 12819292319) (lf 12819292319)) (node (lf 1794139) (lf 7305541231908302716936) (lf 1794139) (lf 1794139))) (node (node (lf 221195) (lf 3260741) (lf 7674737340853250474026) (lf 221195)) (node (lf 1515685) (lf 125354527146084) (lf 1515685) (lf 1515685)) (node (lf 56630687948871) (lf 9150566961834990714964) (lf 56630687948871) (lf 56630687948871)) (node (lf 6913040483) (lf 7305739390291907379208) (lf 6913040483) (lf 6913040483))) (node (node (lf 14027202705) (lf 3482023) (lf 999913472794493008) (lf 14027202705)) (node (lf 16040583343) (lf 954857687458938924) (lf 16040583343) (lf 16040583343)) (node (lf 114912724082885) (lf 9150639029324633423974) (lf 114912724082885) (lf 114912724082885)) (node (lf 1630361895557480490) (lf 1071933684510359564) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 101715094462613) (lf 100064887291958) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925142) (lf 8486367065097252634678) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008921229187940496) (lf 1103489671851704356) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523817079) (lf 738672808166719510) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597603) (lf 3277083) (lf 747687704002871332) (lf 1597603)) (node (lf 10773132750418740527108) (lf 864791194214334518) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115490054320) (lf 8265105225299742343240) (lf 106115490054320) (lf 106115490054320)) (node (lf 999919527894007962) (lf 675614713043927048) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 95118293049477) (lf 3440973) (lf 7674701319752812838968) (lf 95118293049477)) (node (lf 129204227498147) (lf 8412616103305648078876) (lf 129204227498147) (lf 129204227498147)) (node (lf 40136939708425) (lf 116556689178708) (lf 40136939708425) (lf 40136939708425)) (node (lf 195719848542276) (lf 891787498916200456) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 8264961099116549947444) (lf 12282405043) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 1103478674856214536) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676941) (lf 7674674273965792755724) (lf 15906676941) (lf 15906676941))) (node (node (lf 14698127515) (lf 918844280247222279) (lf 14698127515) (lf 14698127515)) (node (lf 16711622839) (lf 8412724203990356328502) (lf 16711622839) (lf 16711622839)) (node (lf 1744981) (lf 1103512761730449446) (lf 1744981) (lf 1744981)) (node (lf 1117028512710705334) (lf 882787996242837526) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 936838888352776228) (lf 10000375941)) (node (lf 125905692565637) (lf 954873082366558280) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613893) (lf 1035937872975020104) (lf 1613893) (lf 1613893)) (node (lf 69825364418591) (lf 792708304429383688) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 81605370723245044590002182) (lf 3211609) (lf 999900278654959672) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 1008892086894460956) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399365) (lf 1117010363788755030) (lf 14027399365) (lf 14027399365)) (node (lf 13208400238163494748198) (lf 6272559594774731063308) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 99516339626117) (lf 109961364430920) (lf 99516339626117) (lf 99516339626117)) (node (lf 1387139475112755220) (lf 900818889037381684) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14027448519) (lf 134699570364428) (lf 14027448519) (lf 14027448519)) (node (lf 131407344877774) (lf 7305604288900155785236) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 990895282651873428) (lf 116555749425159) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819259563) (lf 7896107289032050409536) (lf 12819259563) (lf 12819259563)) (node (lf 52232775721031) (lf 1103486374658949176) (lf 52232775721031) (lf 52232775721031)) (node (lf 1040481) (lf 891797393312579610) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1122313) (lf 3375413) (lf 7305793449980110340134) (lf 1122313)) (node (lf 127005875298467) (lf 1117009266021957716) (lf 127005875298467) (lf 127005875298467)) (node (lf 125908377215173) (lf 1026932872743518284) (lf 125908377215173) (lf 125908377215173)) (node (lf 1008928926708908190) (lf 6789149491433807593480) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1187857) (lf 3375461) (lf 909834882774548548) (lf 1187857)) (node (lf 7449485359) (lf 7379562415175108132908) (lf 7449485359) (lf 7449485359)) (node (lf 129206375243971) (lf 1035951068054077536) (lf 129206375243971) (lf 129206375243971)) (node (lf 135805189808295) (lf 7305586270103599759372) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10256777044238822162438) (lf 918828891312324652) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107957927) (lf 1008905280094470196) (lf 101717107957927) (lf 101717107957927)) (node (lf 101553310987325458780586000) (lf 134700241453078) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023669) (lf 7674737328758622568468) (lf 2023669) (lf 2023669))) (node (node (lf 12819095707) (lf 136348502524016) (lf 12819095707) (lf 12819095707)) (node (lf 12685058221) (lf 9150566950839874437184) (lf 12685058221) (lf 12685058221)) (node (lf 1108003719927611542) (lf 1103496271203270726) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211529) (lf 828753594659684384) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90117) (lf 3178765) (lf 91265370996768) (lf 90117)) (node (lf 35736342749213) (lf 9329164400) (lf 35736342749213) (lf 35736342749213)) (node (lf 69823350956087) (lf 1008911878103760960) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332287348809) (lf 134704133767248) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 1188989885118226438) (lf 3277113) (lf 8191246172719034187814) (lf 1188989885118226438)) (node (lf 1368229) (lf 1117010365533585494) (lf 1368229) (lf 1368229)) (node (lf 8412670172896167502018) (lf 1117004865827897420) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 53332690018337) (lf 747672310840082440) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 2214731785) (lf 3539301) (lf 7674755370644922777670) (lf 2214731785)) (node (lf 7449468967) (lf 7822320301741961707564) (lf 7449468967) (lf 7449468967)) (node (lf 8634058124478226456714) (lf 123153758945376) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2040039) (lf 7231817308207136849932) (lf 2040039) (lf 2040039))) (node (node (lf 100615985504407) (lf 1116987274648551468) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669479) (lf 1035926877858742324) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085573325) (lf 134701985955872) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023635) (lf 999880487445659668) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1335429) (lf 3277077) (lf 909835981346619424) (lf 1335429)) (node (lf 11476967587) (lf 94568201453612) (lf 11476967587) (lf 11476967587)) (node (lf 35738356162593) (lf 918844282663174216) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610379350219) (lf 666607513789169672) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 1400971) (lf 3260743) (lf 8781478938181588418608) (lf 1400971)) (node (lf 1515657) (lf 10201579632) (lf 1515657) (lf 1515657)) (node (lf 98531217821735768159698950) (lf 1008922873220038740) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772459235) (lf 7231979435594699227144) (lf 15772459235) (lf 15772459235))) (node (node (lf 1812127763) (lf 3506547) (lf 1812127763) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 1008900882987483180) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 112713566560397) (lf 1117021358502314090) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411962027) (lf 7305658327697637818380) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 828746454143238280) (lf 1008911876090232839) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953558581) (lf 918834387058524214) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839151171) (lf 1103503965503078436) (lf 5839151171) (lf 5839151171)) (node (lf 8523800663) (lf 6789194535126662774806) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 2483101701) (lf 3277089) (lf 7231916400593078714404) (lf 2483101701)) (node (lf 15369281699) (lf 100065759707190) (lf 15369281699) (lf 15369281699)) (node (lf 97322144410151951708749891) (lf 8634058121173113978952) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101305045) (lf 7305586267904576503816) (lf 15101305045) (lf 15101305045))) (node (node (lf 7527046280383705464964) (lf 3260753) (lf 882806687940509752) (lf 7527046280383705464964)) (node (lf 8633859947400709554314) (lf 9150503880653881835548) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 981902374967394390) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369789637) (lf 8781559980984648679432) (lf 15369789637) (lf 15369789637))) (node (node (lf 10182981059645083369476) (lf 94567060045835) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12282388643) (lf 7379562419573154644020) (lf 12282388643) (lf 12282388643)) (node (lf 5436465227) (lf 1103492968507588616) (lf 5436465227) (lf 5436465227)) (node (lf 62129856929895) (lf 882782498684698636) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 18143888236557) (lf 1008916276754251848) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622745) (lf 9150611981338590085174) (lf 12416622745) (lf 12416622745)) (node (lf 1531270608053633044) (lf 1103496269324222506) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007277) (lf 8191246163922941165590) (lf 2007277) (lf 2007277)))) (node (node (node (lf 13221798021) (lf 3309867) (lf 792724799788285990) (lf 13221798021)) (node (lf 56628540203047) (lf 1117002668952191048) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042086981) (lf 109959619412040) (lf 55531042086981) (lf 55531042086981)) (node (lf 105785658223678075989245982) (lf 936823494652723208) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 1695889) (lf 3391835) (lf 882809986475393086) (lf 1695889)) (node (lf 130304007577741) (lf 1035913684658733084) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 8634112174264247173210) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 7305577262904345001996) (lf 16040911047) (lf 16040911047))) (node (node (lf 7822122132367603810436) (lf 123155503964256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857885867424759972) (lf 918833288486420532) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16040714443) (lf 1103483073708097556) (lf 16040714443) (lf 16040714443)) (node (lf 1076488969238724782) (lf 891794094777696276) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2214846491) (lf 117656804786262) (lf 2214846491) (lf 2214846491)) (node (lf 104466222563482) (lf 900825487046672448) (lf 104466222563482) (lf 104466222563482)) (node (lf 103367511432038939215151174) (lf 134702523154488) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 925793) (lf 747682206444732442) (lf 925793) (lf 925793))))) (node (node (node (node (lf 155655) (lf 3293453) (lf 96762929217568) (lf 155655)) (node (lf 10625756950164884652048) (lf 774704908015599644) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 96114251527134608588390430) (lf 1035933474928508992) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 66526963769429) (lf 5460866824533992112136) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 13490004101) (lf 3309887) (lf 8191291208715307974694) (lf 13490004101)) (node (lf 12416508041) (lf 119856969007194) (lf 12416508041) (lf 12416508041)) (node (lf 8412670172895966150788) (lf 8265105231896812109908) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510288929) (lf 7010555456314998652936) (lf 6510288929) (lf 6510288929))) (node (node (lf 5436088337) (lf 3359083) (lf 8781587036667273412678) (lf 5436088337)) (node (lf 12819243183) (lf 9150485875051465343020) (lf 12819243183) (lf 12819243183)) (node (lf 44535388921925) (lf 1035953267077333092) (lf 44535388921925) (lf 44535388921925)) (node (lf 1876169) (lf 765688905285763084) (lf 1876169) (lf 1876169))) (node (node (lf 118209782210711) (lf 98965107114036) (lf 118209782210711) (lf 118209782210711)) (node (lf 100617327796375) (lf 1053941277307781172) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709085556881) (lf 134703462531104) (lf 123709085556881) (lf 123709085556881)) (node (lf 1728691) (lf 855766396733489174) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1335431) (lf 3227927) (lf 936859778536783904) (lf 1335431)) (node (lf 12013854883) (lf 900818891721736244) (lf 12013854883) (lf 12013854883)) (node (lf 106115691421881) (lf 8043735289215570313288) (lf 106115691421881) (lf 106115691421881)) (node (lf 122610245066907) (lf 6789068426640514777096) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 80999653353768227677749252) (lf 3457353) (lf 882802289893998640) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 8412526031313100505116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486430125394151096454) (lf 8634112170965712289876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504007363) (lf 7453367386077380771848) (lf 15504007363) (lf 15504007363))) (node (node (lf 12013707411) (lf 3408249) (lf 12013707411) (lf 12013707411)) (node (lf 12953460909) (lf 9150638997438796218412) (lf 12953460909) (lf 12953460909)) (node (lf 114912724033677) (lf 1103458883646619656) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071986469458690218) (lf 765688908372852748) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10404098780955983101962) (lf 105562176880704) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1405189058732695606) (lf 954863184077553718) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 14295916691) (lf 1103486373450989606) (lf 14295916691) (lf 14295916691)) (node (lf 7986667575) (lf 7010591492808599076886) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630618117) (lf 3227941) (lf 7674674287159932289060) (lf 4630618117)) (node (lf 12148121765) (lf 963875883574804544) (lf 12148121765) (lf 12148121765)) (node (lf 15235326147) (lf 1008916275210747976) (lf 15235326147) (lf 15235326147)) (node (lf 14832803997) (lf 693629111553441800) (lf 14832803997) (lf 14832803997))) (node (node (lf 385041) (lf 3391829) (lf 8191246182614638837816) (lf 385041)) (node (lf 24741897609229) (lf 8265105201110486532124) (lf 24741897609229) (lf 24741897609229)) (node (lf 12101424440460528091144) (lf 1008923972731666518) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 9003074083391570215076) (lf 999873890375893000) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 117108525670547) (lf 85772108619804) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 8486367063997741006900) (lf 1482805) (lf 1482805)) (node (lf 5302214727) (lf 1103512759717183496) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574767) (lf 891789697939456012) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 103914386186389) (lf 109960223391816) (lf 103914386186389) (lf 103914386186389)) (node (lf 16711688377) (lf 1035927978309894198) (lf 16711688377) (lf 16711688377)) (node (lf 1098999269653364932) (lf 1103483075587145776) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1941693) (lf 8781587010278994346006) (lf 1941693) (lf 1941693)))) (node (node (node (lf 188423) (lf 3522861) (lf 7453313359374526644262) (lf 188423)) (node (lf 10847144912193109417990) (lf 112160387498060) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 97926681115943859833552900) (lf 9150539935839179931724) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123710025162959) (lf 6272631650169745866760) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1302663) (lf 3162463) (lf 936853182003937342) (lf 1302663)) (node (lf 8707655931444491223180) (lf 85770363600924) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 58829174300739) (lf 1117012562409291866) (lf 58829174300739) (lf 58829174300739)) (node (lf 15503777959) (lf 8191020978444014092300) (lf 15503777959) (lf 15503777959))) (node (node (lf 7822230220957885309060) (lf 10201653374) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1499191) (lf 954862085505450036) (lf 1499191) (lf 1499191)) (node (lf 1712209) (lf 1103492969312894996) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 747678907909849108) (lf 974947) (lf 974947))) (node (node (lf 2080595991) (lf 123152819290119) (lf 2080595991) (lf 2080595991)) (node (lf 1581245) (lf 954868681635692608) (lf 1581245) (lf 1581245)) (node (lf 135804653068487) (lf 1103490773108179006) (lf 135804653068487) (lf 135804653068487)) (node (lf 3187075) (lf 7305793443383040573466) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548875) (lf 3244303) (lf 936849882931986464) (lf 548875)) (node (lf 10625756967207516209168) (lf 1008892088639291420) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115691372719) (lf 9150639008433912496192) (lf 106115691372719) (lf 106115691372719)) (node (lf 12691900403601495457864) (lf 6493884492663606050824) (lf 12691900403601495457864) (lf 12691900403601495457864))) (node (node (lf 13490135177) (lf 3178821) (lf 8781478934883053535274) (lf 13490135177)) (node (lf 11879620745) (lf 123155503890528) (lf 11879620745) (lf 11879620745)) (node (lf 47834058006599) (lf 963886876946251860) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709958095056) (lf 792708307113869320) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 14026940557) (lf 3260783) (lf 8781587038866296668234) (lf 14026940557)) (node (lf 16040452267) (lf 8265096202707324796972) (lf 16040452267) (lf 16040452267)) (node (lf 1495239061920104516) (lf 125352782200932) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 61030076604459) (lf 909804095509102604) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7896026205551489900678) (lf 963870384875814966) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968320663) (lf 7527136373262611120182) (lf 135801968320663) (lf 135801968320663)) (node (lf 941365585509941392) (lf 1103478676735262756) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007253) (lf 6125057705276382412822) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1597579) (lf 3162395) (lf 6789149506826970382372) (lf 1597579)) (node (lf 8338730055520019054755) (lf 98966247964724) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115624304824) (lf 9150539933640156676168) (lf 106115624304824) (lf 106115624304824)) (node (lf 999920078253867162) (lf 7674512142180183867400) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 95118293082253) (lf 3244363) (lf 999895880608448560) (lf 95118293082253)) (node (lf 11745468587) (lf 819740902544556060) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 9150639019429028773972) (lf 1646665) (lf 1646665)) (node (lf 8634112179769926238370) (lf 8781532959386884407304) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 7527091336166825705524) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 1103472077786349576) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726117) (lf 7231952416195958210572) (lf 15906726117) (lf 15906726117))) (node (node (lf 120407194837147) (lf 105562176995392) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115288719513) (lf 963870383332311094) (lf 106115288719513) (lf 106115288719513)) (node (lf 14698569923) (lf 1103496269055787046) (lf 14698569923) (lf 14698569923)) (node (lf 16577781975) (lf 7305766419586253045782) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 10000343173) (lf 3227943) (lf 882795692824231972) (lf 10000343173)) (node (lf 15369412773) (lf 1116998270905679936) (lf 15369412773) (lf 15369412773)) (node (lf 14161633475) (lf 9150611991234194735176) (lf 14161633475) (lf 14161633475)) (node (lf 69825498701915) (lf 693629115311538184) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 385055) (lf 3539285) (lf 936849883469054008) (lf 385055)) (node (lf 1351106279510409228) (lf 8486511165991677591580) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027399367) (lf 9150639020528540401750) (lf 14027399367) (lf 14027399367)) (node (lf 61029808136231) (lf 666609712812425228) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 99516071190661) (lf 100065759780918) (lf 99516071190661) (lf 99516071190661)) (node (lf 1387139475112869908) (lf 7822320306140008218676) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 7449731143) (lf 1103489670241091596) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332299202606) (lf 6272586620770541846548) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 121506572181645) (lf 963886877550231636) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819341483) (lf 100064014762038) (lf 12819341483) (lf 12819341483)) (node (lf 1098999269653250196) (lf 1103496269726875696) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 14093884494345342271550) (lf 765696601867157530) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1237127) (lf 3260721) (lf 8781478932684030279718) (lf 1237127)) (node (lf 12282355879) (lf 1026937273474383956) (lf 12282355879) (lf 12282355879)) (node (lf 125908377182403) (lf 9150593979034708475980) (lf 125908377182403) (lf 125908377182403)) (node (lf 1008928926708973774) (lf 7674584199774221926408) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 1695903) (lf 3318163) (lf 891820484265033796) (lf 1695903)) (node (lf 3288719403) (lf 819749697698054188) (lf 3288719403) (lf 3288719403)) (node (lf 120410416455883) (lf 9150612004428334268512) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805726941383) (lf 6124994649384040972300) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 47832447049751) (lf 85771236130844) (lf 47832447049751) (lf 47832447049751)) (node (lf 30239992635415) (lf 981883682330198068) (lf 30239992635415) (lf 30239992635415)) (node (lf 62127843418185) (lf 1103483073842315286) (lf 62127843418185) (lf 62127843418185)) (node (lf 811059) (lf 828743701202665492) (lf 811059) (lf 811059))) (node (node (lf 6375596055) (lf 125353386180708) (lf 6375596055) (lf 6375596055)) (node (lf 12953559221) (lf 9150548936441364922432) (lf 12953559221) (lf 12953559221)) (node (lf 1108007568553951430) (lf 1103490773510832196) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3318163) (lf 891802890870751264) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522835) (lf 104459510726688) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 85772108546076) (lf 2886000675) (lf 2886000675)) (node (lf 864796144030826654) (lf 1116998269160849472) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 52232909840411) (lf 7453115184498247565320) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 352267) (lf 3342661) (lf 891806190613872682) (lf 352267)) (node (lf 1351817) (lf 126454038659174) (lf 1351817) (lf 1351817)) (node (lf 98530627489893313900199942) (lf 981901275455766612) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181475939) (lf 7453313342881852227592) (lf 7181475939) (lf 7181475939))) (node (node (lf 936845489248239752) (lf 3359091) (lf 1071971067906162768) (lf 936845489248239752)) (node (lf 1450033) (lf 963864885774172204) (lf 1450033) (lf 1450033)) (node (lf 121510062301387) (lf 1053968765098475622) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407546245347) (lf 7305649320498383061004) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 101715094462601) (lf 900825483422728199) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076626847213796245654) (lf 864791191529979958) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728595) (lf 1103490771363348516) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 6272640665065582018582) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 7158066364012550996100) (lf 3326235) (lf 7231889378995314442276) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 1008906382290452534) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1597507) (lf 963880278936961096) (lf 1597507) (lf 1597507)) (node (lf 15101305051) (lf 6051207670890045292552) (lf 15101305051) (lf 15101305051))) (node (node (lf 112710479093893) (lf 3457357) (lf 855785090176237624) (lf 112710479093893)) (node (lf 15772000427) (lf 8633977032190565351452) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852103) (lf 1117009264277127252) (lf 48933703852103) (lf 48933703852103)) (node (lf 195719848542244) (lf 8191246156226359771144) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 1482931) (lf 8486322028001467220020) (lf 1482931) (lf 1482931)) (node (lf 8707854109071898132620) (lf 1103483072902791176) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676909) (lf 828739303156154380) (lf 15906676909) (lf 15906676909))) (node (node (lf 14698111123) (lf 954873077803057159) (lf 14698111123) (lf 14698111123)) (node (lf 136901614297241) (lf 1008906379606097974) (lf 136901614297241) (lf 136901614297241)) (node (lf 48933972369477) (lf 1103483075184492586) (lf 48933972369477) (lf 48933972369477)) (node (lf 2039929) (lf 8781532967083465801750) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074117765) (lf 3162411) (lf 999889283538681892) (lf 11074117765)) (node (lf 125906229436549) (lf 963880281621315656) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734143692867) (lf 1035937873914544200) (lf 46734143692867) (lf 46734143692867)) (node (lf 105785658228184424664186958) (lf 828737101985218568) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 1187979) (lf 3227993) (lf 1071957873766629432) (lf 1187979)) (node (lf 95119232770189) (lf 1026906484464451612) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455598217) (lf 1008926170815397978) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911075) (lf 6493920523659648335884) (lf 16040911075) (lf 16040911075))) (node (node (lf 117108525670533) (lf 112160387686476) (lf 117108525670533) (lf 117108525670533)) (node (lf 99517816152213) (lf 9150485879449511854132) (lf 99517816152213) (lf 99517816152213)) (node (lf 14966989007) (lf 134700106776596) (lf 14966989007) (lf 14966989007)) (node (lf 131407344877742) (lf 693635712381304852) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 990895282651873420) (lf 116557293158484) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819259547) (lf 8043681241621995257920) (lf 12819259547) (lf 12819259547)) (node (lf 52232775720983) (lf 1103489673193881656) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040449) (lf 84668301180954) (lf 1040449) (lf 1040449)))) (node (node (node (lf 1188959098322862084) (lf 3391797) (lf 7674728331454972461094) (lf 1188959098322862084)) (node (lf 8486322024707295297670) (lf 116558434123860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111478853765) (lf 1026932873683042380) (lf 117111478853765) (lf 117111478853765)) (node (lf 1008928926440472734) (lf 7231871349203642138632) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1140957193) (lf 3391845) (lf 936856480538820676) (lf 1140957193)) (node (lf 3154468903) (lf 8043645201829859950636) (lf 3154468903) (lf 3154468903)) (node (lf 129207314784459) (lf 1053965465624068192) (lf 129207314784459) (lf 129207314784459)) (node (lf 9076870067985174806694) (lf 675616915825278988) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10256777044239291965446) (lf 954857684640038919) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 101717107957911) (lf 9150593965840568942644) (lf 101717107957911) (lf 101717107957911)) (node (lf 101553901283135817486237712) (lf 1103478676064174106) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007267) (lf 891794095985967124) (lf 2007267) (lf 2007267))) (node (node (lf 14966579355) (lf 136347495825419) (lf 14966579355) (lf 14966579355)) (node (lf 12685058205) (lf 981890280339488832) (lf 12685058205) (lf 12685058205)) (node (lf 1108007568553853078) (lf 134703462678598) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3227913) (lf 855775192826560544) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155653) (lf 3195149) (lf 792726996127137824) (lf 155653)) (node (lf 53330676293663) (lf 136348502573176) (lf 53330676293663) (lf 53330676293663)) (node (lf 69823350956079) (lf 1026926275673751616) (lf 69823350956079) (lf 69823350956079)) (node (lf 66526963769431) (lf 1103512764549021776) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 9731907717) (lf 3162431) (lf 7674755353052736733222) (lf 9731907717)) (node (lf 12416589991) (lf 117657945751638) (lf 12416589991) (lf 12416589991)) (node (lf 7822338331541218279556) (lf 112158642667596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332689952801) (lf 6494019600652427411464) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 3288473609) (lf 3359079) (lf 909835982286176326) (lf 3288473609)) (node (lf 7449600047) (lf 8043681230626878980140) (lf 7449600047) (lf 7449600047)) (node (lf 8634058123378647646346) (lf 1117015861346893920) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1892553) (lf 7305604284502109274124) (lf 1892553) (lf 1892553))) (node (node (lf 118208171548823) (lf 1116987274916986924) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669463) (lf 9150620987438333214772) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709085573321) (lf 134702522892320) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023603) (lf 7305604289999667413014) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1597573) (lf 3326229) (lf 936857579513495584) (lf 1597573)) (node (lf 12013838499) (lf 1116987275789402156) (lf 12013838499) (lf 12013838499)) (node (lf 35737953509409) (lf 9150503904843137646664) (lf 35737953509409) (lf 35737953509409)) (node (lf 122610379350171) (lf 6051198663690790535176) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1663115) (lf 3293511) (lf 7305766433879904206896) (lf 1663115)) (node (lf 828759099600830600) (lf 136349643423864) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 127008023060679) (lf 1026937270790029396) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369789635) (lf 7305766411889671651336) (lf 15369789635) (lf 15369789635))) (node (node (lf 82814444134824463330082835) (lf 3539315) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11216124826914795126800) (lf 1026915280557473836) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 130305886871693) (lf 128651317084266) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407411765419) (lf 7453232280287582666764) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 101165338640520) (lf 1008911878707740736) (lf 101165338640520) (lf 101165338640520)) (node (lf 66524279136309) (lf 9150503894947532996662) (lf 66524279136309) (lf 66524279136309)) (node (lf 14430150867) (lf 1103512761596231716) (lf 14430150867) (lf 14430150867)) (node (lf 8523800631) (lf 7010555464011580047382) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630585349) (lf 3293473) (lf 7305703376888051138596) (lf 4630585349)) (node (lf 99517413499043) (lf 900825488791502912) (lf 99517413499043) (lf 99517413499043)) (node (lf 13356277955) (lf 981894677446475848) (lf 13356277955) (lf 13356277955)) (node (lf 15101305037) (lf 7674521149379438624776) (lf 15101305037) (lf 15101305037))) (node (node (lf 7527046286980976582794) (lf 3293521) (lf 8781532985775163473976) (lf 7527046286980976582794)) (node (lf 1417261) (lf 7896161312436369653788) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 8634085150467459645526) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676933) (lf 936823495189987336) (lf 15906676933) (lf 15906676933))) (node (node (lf 99516071190675) (lf 112159246352395) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388627) (lf 7527136372163099492404) (lf 12282388627) (lf 12282388627)) (node (lf 5436465223) (lf 1103496267042521096) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574827) (lf 8781532961585907662860) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 15944730714125) (lf 1008916274136809483) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622837) (lf 1026920779055136822) (lf 16711622837) (lf 16711622837)) (node (lf 1531272257522401300) (lf 134701583630378) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007261) (lf 8781541974282720559126) (lf 2007261) (lf 2007261)))) (node (node (node (lf 7231862348606289805445) (lf 3326251) (lf 7010591501604692099110) (lf 7231862348606289805445)) (node (lf 10846928735012479320070) (lf 109961364357192) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681115943860034904130) (lf 1117002667207360584) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 123710025195735) (lf 74772696530952) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1302667) (lf 3440987) (lf 7674737351848366751806) (lf 1302667)) (node (lf 130303739076749) (lf 1053928082228723740) (lf 130303739076749) (lf 130303739076749)) (node (lf 50033081294923) (lf 1053962167089184858) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911015) (lf 7453151215494289850380) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822230220957885309074) (lf 126454038847590) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857885867424759956) (lf 8265096207105371308084) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14966972615) (lf 1103486372243030036) (lf 14966972615) (lf 14966972615)) (node (lf 7584211025) (lf 81369766297620) (lf 7584211025) (lf 7584211025))) (node (node (lf 2214846487) (lf 1117010364392734806) (lf 2214846487) (lf 2214846487)) (node (lf 104466222497946) (lf 8412634137495366893632) (lf 104466222497946) (lf 104466222497946)) (node (lf 122609976631495) (lf 1103503966845255736) (lf 122609976631495) (lf 122609976631495)) (node (lf 925761) (lf 7305703371390492999706) (lf 925761) (lf 925761))))) (node (node (node (node (lf 548871) (lf 3326221) (lf 855785088431357984) (lf 548871)) (node (lf 10625756967207516225564) (lf 900805697582202908) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575607) (lf 9150620994035402981440) (lf 12953575607) (lf 12953575607)) (node (lf 66526426865737) (lf 5534653800828964536328) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 10268844169) (lf 3350935) (lf 999890383050309670) (lf 10268844169)) (node (lf 1515687) (lf 1035951069798908000) (lf 1515687) (lf 1515687)) (node (lf 8412670172896167501956) (lf 8634040113371674230868) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 123710025212113) (lf 7231916385199915925512) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 5436219409) (lf 3391851) (lf 999907975236354118) (lf 5436219409)) (node (lf 16040468655) (lf 900814491930394668) (lf 16040468655) (lf 16040468655)) (node (lf 44535388921869) (lf 1053967664647323748) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040009) (lf 828739301008474124) (lf 2040009) (lf 2040009))) (node (node (lf 6715326495144419672198) (lf 1116991672963498036) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642742935) (lf 1116991671688364084) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709085524113) (lf 16442392608) (lf 123709085524113) (lf 123709085524113)) (node (lf 1108019663920054450) (lf 891795194289324054) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 1597575) (lf 3277079) (lf 1071967769371164704) (lf 1597575)) (node (lf 15235080355) (lf 963869286505037876) (lf 15235080355) (lf 15235080355)) (node (lf 106115691421873) (lf 8265096218100487585864) (lf 106115691421873) (lf 106115691421873)) (node (lf 122610245001371) (lf 7231790284410349322248) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 81000833945388945089052676) (lf 3490121) (lf 7674737344151785357360) (lf 81000833945388945089052676)) (node (lf 10994736874783114616842) (lf 810733702350274588) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8486466154191170060422) (lf 1035944470044786772) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15504007331) (lf 7674728314962298044424) (lf 15504007331) (lf 15504007331))) (node (node (lf 14161191059) (lf 3449251) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 1116987273641852972) (lf 11879686289) (lf 11879686289)) (node (lf 121510062301325) (lf 1103463281693196296) (lf 121510062301325) (lf 121510062301325)) (node (lf 1071986469458493610) (lf 7305703363693911605260) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 85232590831888008332066826) (lf 105560632983563) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416639157) (lf 9150539923744552026166) (lf 12416639157) (lf 12416639157)) (node (lf 14698602707) (lf 1103489671985922086) (lf 14698602707) (lf 14698602707)) (node (lf 16712130791) (lf 7305739397988488773654) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 828752497295687716) (lf 4630683653)) (node (lf 11611185285) (lf 1026926278358106176) (lf 11611185285) (lf 11611185285)) (node (lf 13624729795) (lf 9150593976835685220424) (lf 13624729795) (lf 13624729795)) (node (lf 14832738461) (lf 6493947543058389352456) (lf 14832738461) (lf 14832738461))) (node (node (lf 647185) (lf 3424597) (lf 8781541992974418231352) (lf 647185)) (node (lf 26941055082509) (lf 963856089681149980) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614661) (lf 1026938370301657174) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 1071931485487562760) (lf 1892455) (lf 1892455))) (node (node (lf 86321931657349) (lf 85772108652572) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339638579237) (lf 864790092018352180) (lf 31339638579237) (lf 31339638579237)) (node (lf 6375989323) (lf 1103463281961631756) (lf 6375989323) (lf 6375989323)) (node (lf 69826438324327) (lf 909804096448970764) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 121506572230805) (lf 109960223506504) (lf 121506572230805) (lf 121506572230805)) (node (lf 136902151184537) (lf 1053942375879884854) (lf 136902151184537) (lf 136902151184537)) (node (lf 1098999269653364884) (lf 1103486374122078256) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1810621) (lf 999881586957287446) (lf 1810621) (lf 1810621)))) (node (node (node (lf 319495) (lf 3178801) (lf 7674674288259443916838) (lf 319495)) (node (lf 88859811120685952352403462) (lf 1117004867975446604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943860034904068) (lf 9150548943038434689100) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123710025162911) (lf 6493992579054663139336) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1433735) (lf 3211615) (lf 999903577189843006) (lf 1433735)) (node (lf 8707709974640019669132) (lf 1116978477951549468) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99739700883462732043010058) (lf 119855224062042) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143526599) (lf 8781316788803793485836) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1237015) (lf 900805696709787676) (lf 1237015) (lf 1237015)) (node (lf 34638441930791) (lf 8043744285419708792884) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750412361) (lf 134700107235348) (lf 53331750412361) (lf 53331750412361)) (node (lf 974931) (lf 792714904183635988) (lf 974931) (lf 974931))) (node (node (lf 4228112411) (lf 1117015861950873696) (lf 4228112411) (lf 4228112411)) (node (lf 1548469) (lf 9150539929242110165056) (lf 1548469) (lf 1548469)) (node (lf 122609976533143) (lf 1103492972131467326) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195139) (lf 7453376403172240179226) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286739) (lf 3260687) (lf 101160975794208) (lf 286739)) (node (lf 1335331) (lf 1026906487148806172) (lf 1335331) (lf 1335331)) (node (lf 106115691372703) (lf 1053947874377547840) (lf 106115691372703) (lf 106115691372703)) (node (lf 12691900407449987498056) (lf 6789032397843495747592) (lf 12691900407449987498056) (lf 12691900407449987498056))) (node (node (lf 7379382255801213173892) (lf 3195205) (lf 7305793452179133595690) (lf 7379382255801213173892)) (node (lf 1450149) (lf 125354527031396) (lf 1450149) (lf 1450149)) (node (lf 56630151028807) (lf 8634058127770183745620) (lf 56630151028807) (lf 56630151028807)) (node (lf 15101313232) (lf 7010591485112017682440) (lf 15101313232) (lf 15101313232))) (node (node (lf 11879456905) (lf 3285391) (lf 999910174259609674) (lf 11879456905)) (node (lf 12819226791) (lf 954857686519414828) (lf 12819226791) (lf 12819226791)) (node (lf 1495239061920104460) (lf 1117018060370149476) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1630363545429098570) (lf 936825693675978764) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7896026205551422750854) (lf 1035927978913873974) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 7822284278442500816950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008921229322190992) (lf 1103483074781839396) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007221) (lf 6272631657866327261206) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1335443) (lf 3195163) (lf 7231871364596804927524) (lf 1335443)) (node (lf 1351717) (lf 1116991673835913268) (lf 1351717) (lf 1351717)) (node (lf 106115624304816) (lf 954873080621727816) (lf 106115624304816) (lf 106115624304816)) (node (lf 999920078253801626) (lf 666607517547266056) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 112710479126669) (lf 3342667) (lf 1071953475720118320) (lf 112710479126669)) (node (lf 129204361732267) (lf 7822320292945868685340) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535120453701) (lf 1053958869493825620) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 7453376393276635529224) (lf 1876069) (lf 1876069))) (node (node (lf 12013756563) (lf 3219847) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 7822239241346715402292) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 1103473177297993736) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726093) (lf 7305739392490930634764) (lf 15906726093) (lf 15906726093))) (node (node (lf 10537361555) (lf 105561572507659) (lf 10537361555) (lf 10537361555)) (node (lf 136902151184567) (lf 9150548930943806783542) (lf 136902151184567) (lf 136902151184567)) (node (lf 14698569875) (lf 134701315194918) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 855766398478565398) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074084997) (lf 3260711) (lf 7674737337554715590692) (lf 11074084997)) (node (lf 15369281669) (lf 105563317846080) (lf 15369281669) (lf 15369281669)) (node (lf 15235375299) (lf 1026930674659786824) (lf 15235375299) (lf 15235375299)) (node (lf 69825498701911) (lf 738665108095631368) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 647199) (lf 3359063) (lf 8191291218610912624696) (lf 647199)) (node (lf 97318390292645) (lf 1008892085954936860) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614601) (lf 1117010363386036310) (lf 114912455614601) (lf 114912455614601)) (node (lf 65427854647335) (lf 6051198665889813790732) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 117108257235077) (lf 105563317338119) (lf 117108257235077) (lf 117108257235077)) (node (lf 11363446580124630417428) (lf 8043681235024925491252) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 7449862223) (lf 1103490769752735756) (lf 7449862223) (lf 7449862223)) (node (lf 110621361574202983892762670) (lf 6789095454835348815892) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 846763051944411276) (lf 1008922873824018516) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819341467) (lf 1116992771602710582) (lf 12819341467) (lf 12819341467)) (node (lf 1761367) (lf 134701986283568) (lf 1761367) (lf 1761367)) (node (lf 1040505) (lf 828746997589868570) (lf 1040505) (lf 1040505)))) (node (node (node (lf 1368199) (lf 3309873) (lf 7305766428382346068006) (lf 1368199)) (node (lf 15503581351) (lf 1035944472729141332) (lf 15503581351) (lf 15503581351)) (node (lf 117111747322053) (lf 1008918475173527628) (lf 117111747322053) (lf 117111747322053)) (node (lf 8265145767599913156766) (lf 738665111585325064) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1695919) (lf 3342687) (lf 8191246189211708604484) (lf 1695919)) (node (lf 3288719399) (lf 9150404810258172526636) (lf 3288719399) (lf 3288719399)) (node (lf 129206509478091) (lf 1026943868799320160) (lf 129206509478091) (lf 129206509478091)) (node (lf 135805726941351) (lf 6272568601973985820684) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10256632915856606773254) (lf 819749699241558060) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307581975) (lf 9150566944242804670516) (lf 34638307581975) (lf 34638307581975)) (node (lf 62128917192781) (lf 1103486372377247766) (lf 62128917192781) (lf 62128917192781)) (node (lf 679987) (lf 7305793440084505690132) (lf 679987) (lf 679987))) (node (node (lf 6375858207) (lf 126451354222603) (lf 6375858207) (lf 6375858207)) (node (lf 12953559213) (lf 963875881829974080) (lf 12953559213) (lf 12953559213)) (node (lf 999917328870719638) (lf 1103496271069052996) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3350935) (lf 936838887815544864) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3178773) (lf 891820483057057824) (lf 1106053)) (node (lf 3422871587) (lf 810742501127651372) (lf 3422871587) (lf 3422871587)) (node (lf 1581121) (lf 8043699260418551283784) (lf 1581121) (lf 1581121)) (node (lf 1558297154224275530) (lf 630578720528236552) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 614411) (lf 3162439) (lf 7305739412282139934768) (lf 614411)) (node (lf 12416589961) (lf 126454038773862) (lf 12416589961) (lf 12416589961)) (node (lf 98531217785703672605851654) (lf 8634085149367948017748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181492323) (lf 7674674271766769500168) (lf 7181492323) (lf 7181492323))) (node (node (lf 1204243) (lf 3391859) (lf 8781650092559614853200) (lf 1204243)) (node (lf 35737416622125) (lf 9150566939844758159404) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323595) (lf 1117019159479058534) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407546245323) (lf 7453223273088327909388) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 828746454143238280) (lf 954868679756480519) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651826838) (lf 864791192469504054) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839167571) (lf 1103492970386636836) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 6789149499130388987926) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1089541) (lf 3178785) (lf 7305676355290286866468) (lf 1089541)) (node (lf 10773348927598900822020) (lf 1026920780799967286) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4765294659) (lf 9150548940839411433544) (lf 4765294659) (lf 4765294659)) (node (lf 14832853205) (lf 6493929528659879837704) (lf 14832853205) (lf 14832853205))) (node (node (lf 112711552966797) (lf 3178833) (lf 7305793459875714990136) (lf 112711552966797)) (node (lf 11745452195) (lf 900805694897848348) (lf 11745452195) (lf 11745452195)) (node (lf 44535120453641) (lf 8634058128869695373398) (lf 44535120453641) (lf 44535120453641)) (node (lf 1603336999258325028) (lf 8781541966586139164680) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 46732801187861) (lf 3441023) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170915) (lf 819754095744565300) (lf 12148170915) (lf 12148170915)) (node (lf 8707854107422429315212) (lf 1103486371437723656) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 8781478918390379118604) (lf 15906480301) (lf 15906480301))) (node (node (lf 8043492070650799079562) (lf 954873081225707592) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526453) (lf 9150593966940080570422) (lf 12953526453) (lf 12953526453)) (node (lf 48933972254741) (lf 1103489672254357546) (lf 48933972254741) (lf 48933972254741)) (node (lf 8120901689) (lf 7453376400973216923670) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 13221601413) (lf 3195179) (lf 6789167522324991524902) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 1008916277895102536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 1053952271484534856) (lf 46734412161093) (lf 46734412161093)) (node (lf 105784551419033653416149022) (lf 882780298318970888) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1187975) (lf 3277145) (lf 8781650079365475319864) (lf 1187975)) (node (lf 103915460059277) (lf 9150611967044938924060) (lf 103915460059277) (lf 103915460059277)) (node (lf 13490495625) (lf 1008926171754922074) (lf 13490495625) (lf 13490495625)) (node (lf 15504007367) (lf 6789068428839538032652) (lf 15504007367) (lf 15504007367))) (node (node (lf 117110136348821) (lf 116558434197588) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447573) (lf 900818889976905780) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040730831) (lf 1103472078591655956) (lf 16040730831) (lf 16040730831)) (node (lf 1076488969238724782) (lf 765693303332274196) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 8117414155484147122316) (lf 1117009264881107028) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819194011) (lf 8412616123096857378880) (lf 12819194011) (lf 12819194011)) (node (lf 48934106488855) (lf 1103490772705525816) (lf 48934106488855) (lf 48934106488855)) (node (lf 991345) (lf 7305649328194964455450) (lf 991345) (lf 991345)))) (node (node (node (lf 9740205138888510980100) (lf 3473717) (lf 882796792335859750) (lf 9740205138888510980100)) (node (lf 11879637157) (lf 981902376712224854) (lf 11879637157) (lf 11879637157)) (node (lf 125908377247941) (lf 1035940071998275660) (lf 125908377247941) (lf 125908377247941)) (node (lf 1004422578034032798) (lf 7305658325498614562824) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 2214731789) (lf 3424613) (lf 8191291225207982391364) (lf 2214731789)) (node (lf 4228243499) (lf 864785693971841068) (lf 4228243499) (lf 4228243499)) (node (lf 129207314768067) (lf 9150639026026098540640) (lf 129207314768067) (lf 129207314768067)) (node (lf 16711999717) (lf 6125012663782550487052) (lf 16711999717) (lf 16711999717))) (node (node (lf 84023517546408279781031942) (lf 954857688062918700) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091751) (lf 1008905281033994292) (lf 105015777091751) (lf 105015777091751)) (node (lf 101553901350691461298487312) (lf 1103486372645683226) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007251) (lf 8191246162823429537812) (lf 2007251) (lf 2007251))) (node (node (lf 12819095703) (lf 136348770959472) (lf 12819095703) (lf 12819095703)) (node (lf 12684992669) (lf 8634085138372831739968) (lf 12684992669) (lf 12684992669)) (node (lf 53332287348821) (lf 1103512763877933126) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260681) (lf 891803990382395424) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 286725) (lf 3244301) (lf 891806189405683744) (lf 286725)) (node (lf 53330676293661) (lf 136347898544139) (lf 53330676293661) (lf 53330676293661)) (node (lf 69823216672815) (lf 9150611986836148224064) (lf 69823216672815) (lf 69823216672815)) (node (lf 66526426882121) (lf 134705073340504) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 10268778629) (lf 3244351) (lf 909818390100131878) (lf 10268778629)) (node (lf 11879637129) (lf 1008926173499752538) (lf 11879637129) (lf 11879637129)) (node (lf 8412634141899923931268) (lf 1117004866230616140) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338081) (lf 7305676339897124077576) (lf 6510338081) (lf 6510338081))) (node (node (lf 5435957257) (lf 3408231) (lf 936857580050448454) (lf 5435957257)) (node (lf 11879702699) (lf 8265042159511796252716) (lf 11879702699) (lf 11879702699)) (node (lf 8634058124478159274122) (lf 8634112179761805312100) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16711983305) (lf 693631314334793740) (lf 16711983305) (lf 16711983305))) (node (node (lf 118209782161559) (lf 94567060717612) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642841255) (lf 1035926878798266420) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085556937) (lf 134702925594656) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859795) (lf 738672804677025814) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1138823) (lf 3162391) (lf 108857557303328) (lf 1138823)) (node (lf 15235063971) (lf 819754098428919860) (lf 15235063971) (lf 15235063971)) (node (lf 4362543153) (lf 918844283602698312) (lf 4362543153) (lf 4362543153)) (node (lf 121510733373595) (lf 6124985639985762959368) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 1155085) (lf 3342663) (lf 855780692129726512) (lf 1155085)) (node (lf 1400875) (lf 7822194192156302082076) (lf 1400875) (lf 1400875)) (node (lf 127008023044291) (lf 9150611997831264501844) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369789603) (lf 855758701897170952) (lf 15369789603) (lf 15369789603))) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161333678096) (lf 1035922479812231212) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 121510062301381) (lf 1117021358905032810) (lf 121510062301381) (lf 121510062301381)) (node (lf 129207851638955) (lf 747674509863337996) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 101165338624136) (lf 1008911876090232843) (lf 101165338624136) (lf 101165338624136)) (node (lf 66524816023607) (lf 918834387998048310) (lf 66524816023607) (lf 66524816023607)) (node (lf 14698586323) (lf 1103478676869480486) (lf 14698586323) (lf 14698586323)) (node (lf 7986798679) (lf 7305703369191469744150) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1409392645) (lf 3326241) (lf 7453277329477995986980) (lf 1409392645)) (node (lf 125905692565667) (lf 918839887301017664) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 981894678385999944) (lf 13624713411) (lf 13624713411)) (node (lf 15101304989) (lf 675614716802023432) (lf 15101304989) (lf 15101304989))) (node (node (lf 7527046286980775231620) (lf 3342673) (lf 7674737348549831868472) (lf 7527046286980775231620)) (node (lf 26941055131685) (lf 8265096193911231774748) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933703852041) (lf 1008923971792142422) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369543845) (lf 8191291192222633558024) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108257235091) (lf 117656804573195) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466531) (lf 7822284277342989189172) (lf 1466531) (lf 1466531)) (node (lf 6376005711) (lf 134699301928968) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574823) (lf 7453376395475658784780) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 18143888187405) (lf 1008916277022687304) (lf 18143888187405) (lf 18143888187405)) (node (lf 136901614280857) (lf 1035927977370370102) (lf 136901614280857) (lf 136901614280857)) (node (lf 117112149942421) (lf 1103503965905731626) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007229) (lf 936831191771381782) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1105927) (lf 3440941) (lf 7231952430489609371686) (lf 1105927)) (node (lf 10847144907794593103878) (lf 954875281389813836) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926090784102505085681668) (lf 8486457149184428113996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025195727) (lf 1071931485487104008) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1433739) (lf 3473755) (lf 891817185730150462) (lf 1433739)) (node (lf 6936768500368374268044) (lf 9150638988642703196188) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 58829174317131) (lf 9150639022727563657306) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577781959) (lf 7674512144379207122956) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822230218758660702340) (lf 10201653360) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857884217955877012) (lf 954862084565925940) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16040714439) (lf 1103489670777962516) (lf 16040714439) (lf 16040714439)) (node (lf 62129856716849) (lf 738671708655091732) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 4228128799) (lf 117656804900950) (lf 4228128799) (lf 4228128799)) (node (lf 103366039781530) (lf 9150503900445091135552) (lf 103366039781530) (lf 103366039781530)) (node (lf 122609976631447) (lf 1103512762938409016) (lf 122609976631447) (lf 122609976631447)) (node (lf 794689) (lf 792718202718519322) (lf 794689) (lf 794689))))) (node (node (node (node (lf 155659) (lf 3162383) (lf 891813885987192864) (lf 155659)) (node (lf 87046201075363972919820304) (lf 954848893110747164) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12953575599) (lf 1035933475868033088) (lf 12953575599) (lf 12953575599)) (node (lf 66526963769417) (lf 5682227753418909384712) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 110511187435657) (lf 3547567) (lf 7305703380186586021930) (lf 110511187435657)) (node (lf 1368201) (lf 123155503775840) (lf 1368201) (lf 1368201)) (node (lf 1630279) (lf 963886876006727764) (lf 1630279) (lf 1630279)) (node (lf 123709958095056) (lf 7305703361494888349704) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9731940489) (lf 3457387) (lf 1071965570348023878) (lf 9731940489)) (node (lf 11745452199) (lf 9150503889449974857772) (lf 11745452199) (lf 11745452199)) (node (lf 42336231399437) (lf 1053967665586847844) (lf 42336231399437) (lf 42336231399437)) (node (lf 136354878750920) (lf 882782497342226444) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 7895918115861830975622) (lf 900819990092513334) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802505322663) (lf 98964503134260) (lf 135802505322663) (lf 135802505322663)) (node (lf 1008921229322191048) (lf 134705073340448) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2040053) (lf 82469277925398) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1204363) (lf 3293463) (lf 114355115524128) (lf 1204363)) (node (lf 12013887651) (lf 1026919681288339508) (lf 12013887651) (lf 12013887651)) (node (lf 106115691389105) (lf 8486457146985404858440) (lf 106115691389105) (lf 106115691389105)) (node (lf 120410684874907) (lf 7305577260705321746440) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 81000834017446539126980612) (lf 3162443) (lf 891809489148756016) (lf 81000834017446539126980612)) (node (lf 10994736873683535806474) (lf 819740901605031964) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8486466157489772093574) (lf 1035944470984310868) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15772442819) (lf 882780299661443080) (lf 15772442819) (lf 15772442819))) (node (node (lf 10403111059) (lf 3473785) (lf 10403111059) (lf 10403111059)) (node (lf 12953460881) (lf 94566456623148) (lf 12953460881) (lf 12953460881)) (node (lf 130306155323533) (lf 1103464381204840456) (lf 130306155323533) (lf 130306155323533)) (node (lf 1062978719843958954) (lf 792710506137124876) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10404368998033136959498) (lf 1116998269764829248) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 101717107974297) (lf 954863185017077814) (lf 101717107974297) (lf 101717107974297)) (node (lf 14430134467) (lf 1103490771497566246) (lf 14430134467) (lf 14430134467)) (node (lf 16712130775) (lf 7674674279463350894614) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 4630814725) (lf 3162407) (lf 7305766427282834440228) (lf 4630814725)) (node (lf 15369347237) (lf 1035933477612863552) (lf 15369347237) (lf 15369347237)) (node (lf 14161600707) (lf 1008916276150272072) (lf 14161600707) (lf 14161600707)) (node (lf 1826911) (lf 7231817306008113594376) (lf 1826911) (lf 1826911))) (node (node (lf 385035) (lf 3473749) (lf 7674755362948341383224) (lf 385035)) (node (lf 1351106279510458404) (lf 9150548916650155622428) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13490512069) (lf 1035945569556414550) (lf 13490512069) (lf 13490512069)) (node (lf 61029808365607) (lf 5534689831825006821388) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 99516339658901) (lf 94568201642028) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339638464533) (lf 9150449850652492824628) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449731147) (lf 1103473177566429196) (lf 7449731147) (lf 7449731147)) (node (lf 69826438291503) (lf 8781559983183671934988) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 103914386186381) (lf 1026932874555457612) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622809) (lf 1053942376819408950) (lf 16711622809) (lf 16711622809)) (node (lf 1098995421161226388) (lf 1103489672657010736) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 134156258083004) (lf 1071939182068957206) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 581639) (lf 3211569) (lf 828753596807315494) (lf 581639)) (node (lf 11745419427) (lf 963886878691082324) (lf 11745419427) (lf 11745419427)) (node (lf 117111478853827) (lf 9150566957436944203852) (lf 117111478853827) (lf 117111478853827)) (node (lf 122610245099727) (lf 7231862342004387381256) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1695879) (lf 3244383) (lf 7453376426261984362564) (lf 1695879)) (node (lf 8707709976289488437388) (lf 810742498443296812) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 99740291179273090748661770) (lf 1117012562812010586) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407143526567) (lf 675616912067182604) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 30238650327059) (lf 1008892087498440732) (lf 30238650327059) (lf 30238650327059)) (node (lf 34638441930775) (lf 963869283820683316) (lf 34638441930775) (lf 34638441930775)) (node (lf 62128917192783) (lf 134700240994326) (lf 62128917192783) (lf 62128917192783)) (node (lf 974899) (lf 7231952420594004721684) (lf 974899) (lf 974899))) (node (node (lf 6375596059) (lf 1117015862219309152) (lf 6375596059) (lf 6375596059)) (node (lf 1548461) (lf 954868682575216704) (lf 1548461) (lf 1548461)) (node (lf 135804653068439) (lf 134702925807678) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227907) (lf 7674737332057157451802) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548883) (lf 3293455) (lf 1071957873766367264) (lf 548883)) (node (lf 2617548835) (lf 1035913686403563548) (lf 2617548835) (lf 2617548835)) (node (lf 12819292335) (lf 1116998268758130752) (lf 12819292335) (lf 12819292335)) (node (lf 12691900407449987481672) (lf 7231754255613330292744) (lf 12691900407449987481672) (lf 12691900407449987481672))) (node (node (lf 106507) (lf 3227973) (lf 882798991359115306) (lf 106507)) (node (lf 12416491657) (lf 1117018062114979940) (lf 12416491657) (lf 12416491657)) (node (lf 56630687899719) (lf 981901274516242516) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101296848) (lf 7231952413996934955016) (lf 15101296848) (lf 15101296848))) (node (node (lf 14026940553) (lf 3309935) (lf 1071967769371279434) (lf 14026940553)) (node (lf 16040452263) (lf 9150539918246993887276) (lf 16040452263) (lf 16040452263)) (node (lf 1495239061920055308) (lf 1053968764158951526) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1630363545429098538) (lf 76971719786508) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 84122774184073) (lf 1116992772475125814) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925158) (lf 8265006136212335362102) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008921229322158224) (lf 1103486373316771876) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023543) (lf 6493992586751244533782) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597587) (lf 3244315) (lf 7453232293481722200100) (lf 1597587)) (node (lf 55528894341157) (lf 98966248079412) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115624272048) (lf 8043744296414825070664) (lf 106115624272048) (lf 106115624272048)) (node (lf 990912328639266970) (lf 8191020976244990836744) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 112711552868493) (lf 3391821) (lf 7305766438277950718008) (lf 112711552868493)) (node (lf 11611234467) (lf 8265042150715703230492) (lf 11611234467) (lf 11611234467)) (node (lf 48933166964805) (lf 1117009263874408532) (lf 48933166964805) (lf 48933166964805)) (node (lf 55531981545509) (lf 7674737322161552801800) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (node (lf 3557187619) (lf 8043600170231632674868) (lf 3557187619) (lf 3557187619)) (node (lf 8117504253868195217548) (lf 1103475376321282056) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726061) (lf 7453313345080875483148) (lf 15906726061) (lf 15906726061))) (node (node (lf 120407060603027) (lf 105562445430848) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639129) (lf 963870384271835190) (lf 12416639129) (lf 12416639129)) (node (lf 8043744303020015894674) (lf 1103503965637296166) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577650871) (lf 7305793441184017317910) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13221568645) (lf 3309863) (lf 891802892078989348) (lf 13221568645)) (node (lf 99517413499013) (lf 918844285347528776) (lf 99517413499013) (lf 99517413499013)) (node (lf 8338874188302428700867) (lf 8634112164368642523208) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825364451415) (lf 747672307484590088) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 647215) (lf 3178841) (lf 8781587028970692018232) (lf 647215)) (node (lf 103915728511147) (lf 9150593952646429409308) (lf 103915728511147) (lf 103915728511147)) (node (lf 13490512009) (lf 117656200806486) (lf 13490512009) (lf 13490512009)) (node (lf 13208400242012121219142) (lf 6124985642184786214924) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 117110136316053) (lf 105563317919808) (lf 117110136316053) (lf 117110136316053)) (node (lf 1387137825643986964) (lf 8265042163909842763828) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14027448523) (lf 1103496267310956556) (lf 14027448523) (lf 14027448523)) (node (lf 131407411994799) (lf 7231817312605183361044) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 990878240020267148) (lf 1008922871206674443) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12684976283) (lf 7822320312737077985344) (lf 12684976283) (lf 12684976283)) (node (lf 48934106587159) (lf 1103512762401538096) (lf 48934106587159) (lf 48934106587159)) (node (lf 1040497) (lf 882790193923620890) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1630343) (lf 3326257) (lf 855775194571587622) (lf 1630343)) (node (lf 15503646887) (lf 116558434009172) (lf 15503646887) (lf 15503646887)) (node (lf 125907840344261) (lf 8486529206778466173004) (lf 125907840344261) (lf 125907840344261)) (node (lf 1008928926708973726) (lf 6494001586253917896712) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 7600842271574581133446) (lf 3514795) (lf 8781541999571487998020) (lf 7600842271574581133446)) (node (lf 4228259887) (lf 819749698637578284) (lf 4228259887) (lf 4228259887)) (node (lf 120410282221763) (lf 1035951067114553440) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407143297191) (lf 6493929530858903093260) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10256777031044682629126) (lf 864785695515344940) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 65424633159703) (lf 8412724202890844700724) (lf 65424633159703) (lf 65424633159703)) (node (lf 62128917192777) (lf 1103490770423824406) (lf 62128917192777) (lf 62128917192777)) (node (lf 1666396739890462770) (lf 882786896731209748) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10671579287) (lf 126452293746699) (lf 10671579287) (lf 10671579287)) (node (lf 12953559197) (lf 981890279399964736) (lf 12953559197) (lf 12953559197)) (node (lf 1108007568553951382) (lf 134703328460868) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178761) (lf 765703198936973344) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 936856480001851424) (lf 1138821)) (node (lf 6644097059) (lf 900814493675225132) (lf 6644097059) (lf 6644097059)) (node (lf 35738356228145) (lf 8265060189303468556360) (lf 35738356228145) (lf 35738356228145)) (node (lf 1558297154224275482) (lf 5534689829625983565832) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 1155211) (lf 3211591) (lf 7674674293757002055728) (lf 1155211)) (node (lf 1515697) (lf 1117021360649863274) (lf 1515697) (lf 1515697)) (node (lf 98531217821732469624815622) (lf 1008922872280514644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181459523) (lf 828737104132898824) (lf 7181459523) (lf 7181459523))) (node (node (lf 1543675923) (lf 3424627) (lf 1071978764487606360) (lf 1543675923)) (node (lf 62126769446959) (lf 1008900882047959084) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724082829) (lf 126452293828710) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307900137643) (lf 738667310608580620) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 84122707067016) (lf 954868683179196480) (lf 84122707067016) (lf 84122707067016)) (node (lf 9076653868811560468630) (lf 900819988549009462) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6107603027) (lf 1103496268921569316) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 7305658333195195957270) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 872488965) (lf 3211553) (lf 7453250307880231714852) (lf 872488965)) (node (lf 11611185315) (lf 100065759592502) (lf 11611185315) (lf 11611185315)) (node (lf 5033730115) (lf 963880279876485192) (lf 5033730115) (lf 5033730115)) (node (lf 14832853197) (lf 6789077433839769534472) (lf 14832853197) (lf 14832853197))) (node (node (lf 6346382602072256233604) (lf 3211601) (lf 7453367412465659838520) (lf 6346382602072256233604)) (node (lf 15772016811) (lf 9150485866255372320796) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964745) (lf 981902374027870294) (lf 48933166964745) (lf 48933166964745)) (node (lf 1603336999258325028) (lf 7674755336560062316552) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 10182836931262867980292) (lf 10201653259) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148170899) (lf 9150404814656219037748) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 1103489669972656136) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1067481769849749676) (lf 7305766414088694906892) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1286173) (lf 963880280480464968) (lf 1286173) (lf 1286173)) (node (lf 106115288703129) (lf 1008906380545622070) (lf 106115288703129) (lf 106115288703129)) (node (lf 1531272257522516036) (lf 1103490771766001706) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1693419988264353848) (lf 7674737329858134196246) (lf 1693419988264353848) (lf 1693419988264353848)))) (node (node (node (lf 11074183301) (lf 3244331) (lf 6789194543922755797030) (lf 11074183301)) (node (lf 1368103) (lf 1026930676404617288) (lf 1368103) (lf 1368103)) (node (lf 55530505183301) (lf 1053952272424058952) (lf 55530505183301) (lf 55530505183301)) (node (lf 105785658228184424664121374) (lf 891787497707929608) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 1302673) (lf 3342681) (lf 7305793463174249873470) (lf 1302673)) (node (lf 130303739125901) (lf 1026906485403975708) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027399305) (lf 1026940569324912730) (lf 14027399305) (lf 14027399305)) (node (lf 15504007335) (lf 7010429357724455305228) (lf 15504007335) (lf 15504007335))) (node (node (lf 117110136283269) (lf 117657945825366) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973625493) (lf 918833287546896436) (lf 101716973625493) (lf 101716973625493)) (node (lf 13893198023) (lf 1103473178103300116) (lf 13893198023) (lf 13893198023)) (node (lf 131407344681134) (lf 828743699054985236) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 990895282651824268) (lf 116557293273172) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12013887643) (lf 900825486107148352) (lf 12013887643) (lf 12013887643)) (node (lf 52232641470535) (lf 1103492971728814136) (lf 52232641470535) (lf 52232641470535)) (node (lf 991329) (lf 6789149501329412243482) (lf 991329) (lf 991329)))) (node (node (node (lf 9740205138888510980100) (lf 3506485) (lf 7674737338654227218470) (lf 9740205138888510980100)) (node (lf 12416508069) (lf 1008923974476496982) (lf 12416508069) (lf 12416508069)) (node (lf 117111747289221) (lf 1035940072937799756) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 7453232278088559411208) (lf 1843297) (lf 1843297))) (node (node (lf 3288473613) (lf 3457381) (lf 999906875724726340) (lf 3288473613)) (node (lf 7449468971) (lf 9150449846254446313516) (lf 7449468971) (lf 7449468971)) (node (lf 8043708269824413548682) (lf 1053965466563592288) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15504023753) (lf 6272586616372495335436) (lf 15504023753) (lf 15504023753))) (node (node (lf 100615582834835) (lf 963864887317676076) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091735) (lf 1026919678603984948) (lf 105015777091735) (lf 105015777091735)) (node (lf 101553901350691461298454544) (lf 134701180551200) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007219) (lf 7674755343157132083220) (lf 2007219) (lf 2007219))) (node (node (lf 14966579351) (lf 9060728944) (lf 14966579351) (lf 14966579351)) (node (lf 1564735) (lf 1008911877164236864) (lf 1564735) (lf 1564735)) (node (lf 48934106603593) (lf 1103496271471706186) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293449) (lf 909818389160312864) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p40389 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d8a06cc0d90ece46ba133c06d04cd47de03891f6a54304342a380d8902b205406c529f80da0dd48f1529d82324a6e2ac80f6a533046494bc55b01ed477e8ef80aea52b0ca407b485390a6221a411c91510454a4e03491daa5231d9c2bd528f88460822946c09b241d4a2e44e87f6a51320d444f5287876e0e5a942c5d50cf94a0e03a84d30dd612ba940c7e3064d49fe2848592a4fb1f44676527b8dae24744835279a45e084292ac44124a9478e8f180d8a3670bec8d9527782324792938c89f116324d445851e581460c1c07b4503814a140a03fc06901b2203c49987f700fe001c8da46638fa2198a450c0d923ca05da409c0d9101e204c49989270fee2284938849a8a0f0294283527580ea0c2407b5273898615e2041c08324220842938c00900fd49be2ad867ca4db0dd442b526b86ea483a934c03f015d499e33f8660a4cb1fec42f52618a8601a42209260a4c701a4930c4bd0939497e45e857aa4bb0c643af525b86261d7a40cc81901b1496606c880f12661fdc03f525780d205da92ac71309e1452e342914aa4a71fec4605251858e0c8a927c80f01b146be8d78326a36b46d4133491d926e24743bb524580d24912926c7fb10e1492e8d68082a493040c923c06901054916021807aa487040c17a8856a483108c193523f8d0a15fa8e3c6e50ec5215e03491f311e6215c1328015000e471a8f9c0690ffe20bc8f951e3a3c609aa444c9151111472606c91c9042148f6415883690c723cc4314897924e225a453c88d114d477e8ef80d89023204406c514b81b215fc8a5880ea477484410452398faa344a91bc06901f602ac03e92358ff6201a919c12302e948c62d086510c3d0aa604d82a8a45f20ac420522d918e2234406522b90c623cc40552298fae3052904c09f02220b8490447f38fe6231a471c93711c545c62698592902f205c06c48cb926e232a42dc85b22e20c8a913c7e51a49214e4938853236548963ee8d24a4471f8469352218276076290fc55d0ebd207e40f89350ff148762ae80f6a43715a433c47f5821e1fd290cc0f30ebd485e03981fd06fe06328e8c0d923a2217290ac93310b5484e4938852a42321043fdc9270ff54836036920ca41f01ac06c91e502f9304e60987d518294836020807a900b24d440251b1a3620c92905c6bb237b1ddc8de88f8a413016c05f51f9813601b410d91f905562144903c93510b9478e8f18852a40b01b48fc520383c6070c06c80ad23bf203c4998802909f03fc16683248feb027c02880be8fe703643fa88188fd7213c42b87eb0fe61fdc45291dea403204c06c51dfa3be01fa8ffc0d9093a204c8fec927114147ee42b88f3114947e610d8266a3ef137c04a51f58882178425151f380f600140ba51f1815647be19191ed900a47ae49a886ea3d302942ab80f6a3cf479406c51e1a3c20362415c9271055479641591e3924e204a8f0c81522c605d243ac7f310e9477e004849c904f24cc41351dd80d6010c08191db80f646b606c91ad0fed20e648a8838a3b3227441e51c3a386213a8ebc1eb02e947562128322a3a724cc4274835926a20d244ec9331139474649a8810a39f20f410551cd80da10941328209109e24cc41e51cb81b247268d6883c905b20b448a8854a38f05d403d91c5904e470e49987f6a38320fc8dfc935103d46f649d891aa2ab02948aa51bb8fe6215a8dcc5570d25243649b890ca36f042c10451b590ae03643f98816a367086c13251b181b246be43691ad9266203a8d5c2950871469e8d291a6a3531f5c59851a796621f5c59651a58faa1f7459751a38f2611d432485ca845b1e4c3e0422b845608b43c651a187ee46328cfc187073521ee49b887aa33b1ec43c783b50f81466e8ac803aa3330fc40a7878f06760f1c1b251978f26169432581510b9946563c9833b02ae0d928c9c59f0b81247e48f8776919b24b446651919192238649d88e091ab0f2c21945e38bc6232449d88d4a31f0f8c1f2834705851ace01a80370d6546363269188a31708c418982c2a31302d40ed518787ee1f3a2ccc30f0585163e2c780e30b3146162ff91838b3a16fa8c0c021006e12128bfc22504460f9a8bec3e307ce028c1118311058545ee2f685e5027117ee22685faa2f302942af844d0a0d45de3ca83bd07e60d8a8bac12702c145ce4279171926621b28b7c3ef07cd45b606f80e30cf145ae2b281ff0bda19d2442c933110945a61fa87cea2cf01dc25587b3095145964519163922a20b28b0c4ab22bf1b74373878ca2bb0fb419d8362a2b703a4077803aa2b30894113878ca2af01dc2af84a8a2ab158428351538ad203da8a8c5430af923ae49988eaa29f156c2cb514d8af222748a5c933117945260a282450075451e18687608bf702942af84fe8beb17ec3c185f4a28b1a343e751438bee17d43d98676a27f0294223913e8cef156403b84cd088a12aa339c67701e619ca89dc55922754506038811709b6025289fc5190aae13fa89ec55909aa12a289dc4d50b2d092612d8249007544e632683fd0f9d44de32687ce91f724dc47d51358c8a1f3a899c78b0f060edc13b839aa26313a4310512f8b0a163407b4939927624e2896c137037944ae8958c9f0c02331a895c6050c16323a894c5a90b5600ea893c229061e09ea892c6030ae24482891c5730aee31ca890c4970991) (ReplayFast.packedGroup 6 0x1bce37686f30f194d8632587cea6bf1144227878ca6bb0fec1b151d181360bf48e8535ba386099a99cc37526714d662ac84aaa58716942e542e385c64b0a9abc8e50c3921a643482cea6ab085c92291c304c94d4e2b284b0a6a3133c255534f8a8e23da9a6c7e313f94d2e03981fd01ed4d2601f84c30a224d1e03e9345a46a02b29a1c8012683231c2bf533f83fe063299ec7350e5d4cee2f6867aa39f209c8e7532f88360fc49975339823e05d441791bb23654cde07d9335807e01ea999c2ff24014cc630c81aea65f0d041f3532d882203da843c30b04024a62842d0850d12421a995c20122a54ca63b0875f0d521cba8d1c5a523454c9e3448578a64b10f424d532389ba1212990c12703294aee0fe807325754c7e36684aaa63b082c056931b900a20fa98cc37123ad4c5e2b492e2a62b111426784a8a5af159496b44438886206a8a9c31922a54c4e2b285ed095d4c46351872ea61f2084403530d905a09aa985d24724a615e2940c7fd0ffe210c43a928104214c262638689248e4c1e908820aa60b159425453038d9a4b8a92ac7fb104220ac92a807ca5fb04240e3804725f94c0628880aca5ff19242e652fd8592495a963c59d258d4bee2ac84a8a5f31a2410552f782ee458c00d52f58ab216420e9c11303a614b406052f38072121a978c4c7248d4bbe3c787cea45f1a0c2ed820b245e05da976c177104e2072975c5e102f94ba647b91cea4bf23dc92f52e7806a0972972c5bd02814b8e18c8760a5c305dc91e81aca22f1a2488b52df888a12c296ec21b25b7485415852d989a612aa96bc5ed09614b562ea86cd09614b4e32487cea5a3456412e52cf8ff601f2966c5672597111425551f9820a131c8fc52c98f2a1e3c1e852c78fe221e2962c43d09394b0e29780c2a58307f4175c12703190b9e17587cb05cd4afe22284cf09114af645e8578a5570c6420d529d8d8e1222939c7fb00f549a6089852b0185498e2228488a4af02ac91582aa90b7026c163821910b549560a085ff02ed493e19287e50645490e1b5841aa483471403d523fa4ca01f291bc44b08921e32901c1ef11ed47ee03d91c523ad47e63b385490af5478e07f8049059a478a1cec18f0f6e0e5a1cac3950f0a0e728fac2c50a12030a8f8d1fb0939203e086880ea39b04248e6408380d2020a42dc2f310b5478e04b91f0a3bf025c8ef51b580da46d28eec06d23c5458607e9202a29301dc8b047eb80de1faa49dc1e523b924de0a99148926b041c93949338a8e48fa496c2f72481249e04e92548cc7155433149258a9a47d2491c097246d24860f292aa923f01dc94e491b83ca495a48cc1e52485245e2a29262922b025c934491185f647e203dc06900f50206034808080fb01a403e41ab813206aa132c06d04c902be04b80ae855f026c15742ab81360aaa0d6c099035906be04c81ae893f01bc24f449d80de1272055c097015513be04e84ee893701bc24d44a380de128a250c06f094109a6036826884db01b4136426b80da09aa0bec06b02f905de035817682f301ac0bc417b80d605ea0bac06b02e913b604e84ec815b025c05640b1812e02c2158c09b056113c604e84f0855b026c156490f925a247a47ec92d11f922de49b88b68fdf249c3f748db924e236a425c92710952086493882091ef24cc92747e992661fa2457c9331221223e49988ae824b223c0924881911e2202435c88f10d523a647b88e891a323dc46848ad91ee22b2221c9190885242e48c890e9213246448448bb923222ea455c919115523fe48c88fe8fe324ec3f849059276242a47ac93b1209223644688f491bf223446f48c7911a231a44dc88d113523ce4798916909b23cc42648f1922a23c246ec91511b9220e48a88829087245442147ed926a1fb244ac9351129212649a88488eef24943bb489192461dda40dc9210eed1fc648d87768887224422141259036049200dc7f100351fbe3f7801a8fdb1fb400d47e98fd2006a91dc10300d248ea8d9c06d2365475e091806b23ad4ae60f192b8a5071564941422d8f5e08b28cac3ed2329462e051918a8b33028c2cc513d80ee44f289dc117227513fe05284fe818f027c06340c3813e030a1b3c79506cd140605285008a0b0294282427b80ea09ea161c0a3058517363c985cc895701dc255418d80e606320c9c073032506560398194812b01c404a40c1813e030205fc09f017d031604f80c4832301cc0c8418f80e6063a365c7910d95174e3c985d28b9f1e4c2e745cb8f26172a2e8c7930ba10d963ca836486d31e541b443638f2a0d8a3e0c78f0f8144b6050912c837b02840de44ad80ee12b2257c077095d12a603b84a8a2bb1e548ae5157889a455a893c075224d4aee18c921c90b7216c155523ba47601ea95cc099024207040d540838d12131c04152b78d5e00ea95ac52b0b25483639a87ce90d3246443441d7820a48320eac1d70f9a07528f5c2f70212108c191485da3d62172959c73d0a6948ce0f6806d06ea48ca950c7e30421203e95085470d0a203c499883d117a0844190857c896301dc258488b91e6222a429c30100da07b44298408a5631f3421852af86e2215a45ac88d116920ce4998832a55b025c07f82cd009202aa955c11f02e94aa601b848aa54f1f9410852a58072122a951c4a50bf147468e882b0a283015c8a051af8626)) (q (ReplayFast.packedGroup 6 0x1b3407780ed01ba01dc03a85970ec2422c88486d322393f2603a80731f91279e4f387d913c153b603b807500e6432c7e18371210544de1fd9136a9d725944ac849712bd53a603a807306720e6aa73c7e71341435638484889f93422c86a83711f91539607780dd0b2d538e3fe88a3097a538624d800900f94e460f39390a9bf0bd48da47eb8fd6099aa6ec7870f1608caa6dc2c3068253661f783e2a9af10f425b849aa9ab085ca69c30304cd53460b38161299f192c2e554cd893a035c13354cb8af24b3e96788c0a99301440878094a98f00940168033007244a42e7515ba2b612aaa62c5670955530e07180e10ec5530629194bf888e13faa5ec121038a06b2a5dc2f901fe4802a5cc0bf018652de1f89136a96b186c0d754b383d6048c0be54b18b5e115622a878ca95f037406d844700c200eaa56c62d0bf552ae17d826ca95307c40be54a78f1a158c39084550a014fbe1f593eea94b220449887bea94728bc50a8a73827a29ca4a8c94b12ba04f44a854a187d61f3aa4fc5a50f6e1e32a4ec7b107721f02a4dc46128f31a6c35c476d8eda1dbca3c54998c8e1a4aa4bc45f0d7152563e587c903b6076402c80c2a5530084954549380ba031aa48d05d20d61c4c839548f8d361aec4fbc9f712054d6e9ad807ca91b03a407280a501421e0c33d8638a9171e0c3e04a038faa280aa44c5870d2d521e448948591a216faa41c8d111213d7e326853a9eab3d7c7aa81c31db9520635d947f91fe21f2a3ec33506a5519e1fb9466a5471ecc951547b8c864f1a7aec69b0d753bfe0518eff28f6070c0e28f5ca8f73bfc04f80a31db207047855475814a028431e94748e3313a438c54798b8251de1a988d39102234aa3ac5a70c6d51ce327861e8db71b6c3c65471879e5182a37c3cd28c13f4e47f86b89ea70f242194eff813e028c0508eff1fa6071c7a949738faa25ca501c7dd14054f163ca93c4a4e749cc420546d8b2e14eaa35c03f00fa48d448a546987ee10caa33c09f0142191c0ed534d8fc226de3ea89b693df4d344f754658f9a10e2a31c1c51e2d51863d787c0a8bf0174061545d830e16942e585f70bf215949a8545b845e08c43c6545981360bcc40b5457a7aa0ff406054558cf6037c2ca46ff8a961104251927109e1112622485a509161bfc242545380da085c3f45351888a4d42a28c54f08821b4c251544f8da61282a26c1231141512e28085070c7e05aaa24c09d0a9a23daa23c30103ea4802a22c6830d123b1a11cc2170471054e0a98368a8871a04330544182220b640614f71a186130c8694f6f9ee2130c7b7543f8ace12baa1ec5590b2550ee02a8094a8731f743ea8c62a86f50d4a1b87d70fb6305aa1bcd290fca306aa1ac7dd0faa1f8460c44518b5e17ac228878ca84f01cca1353b78b5a4edaa19c69b0d7d50c6a0880f701420f9aa17c50d0a163b82a16d387093550ae398873509fd50a630a88df1001509e03b85f4a84b151425e93870941508e16382a89f2708647c95421807e1434056541f8c3613b2a0ec4c709863ee2a0dc05f02cd506637b827aa82f1c4c27741ab83d6048c0d55415a4e6201aa09d23501554b9602692e4a823028c18880f6a81f45e42fd87350e5550362de8610903f13142de881f00f9502e08f81231da15026185841a903f207c0a048a180d62282a03c1eb035648f40bb5265a4ca0aa2a02c2c92807086c154540180c600ea9ffc21905960aa29fec6ab0f6a1e329fdc0e301c21d7a42ec2f30646217415453f985e6086416382aaa7ef1d9c19353f583ee04bc0ca53f38aca12ba9ecc55f27b1479e0f291e702f54fc608880c2a7df10341a083e0a7d74fac21c53ed8ad2451a9ebc64327ad4fae8438696a7d31a6435d53e78b3a17f42e053e591ea23e2905c69924154f8e3238690829f053c1b253e18c86172a0b5c5ad0c6505960b5802102c94f7e188841aa7bb169c2e553db879a1f029ecc44d09554f5e34b86910872421c219448d8ee61afa241c483004a12329eac11301854f4e02e8523088e12124fbc88106a127d64fb87d713e94f4631e85a70b994f3e27d936ca79b0cec1f353cb919623ec35c87710b7d0e663db8398a79316942e753c78b4a17329e2c3f30f9d4f0e1f98364a78311f436553bf857645ba9dec6a30e514eee32093b6a7731edc0c385f6a76f06e431953b591ca23342e046a58d4e1a9401d53b38b4e18c29d8c3ef0f9d4ebe0ae8366a75b05442e653ab85761caa9d4c2bb07c14e9e11182c2a74b0cac21853a38d361c62310c59f0c414e8603688a523fa46ec900801104cd4e7e04e854f11ed4e7632691a107ee03dc04f81daa73718fc31b539980ba03029cbc805113d4e5603585e1124a45940be5393838e02aa9c8c2f7084610229c7c6a90e514e3632381dea717011425c9389893a4e1e945807ca1534e1485784c521514e1625c84bf21554e0e31d8645037a0084060538180a203029bfc73d0a794df6315912ca6f7038c07092e30d521d7a9bcc36f02e94c6e055931b04154dde0fb9375833206329b9c42303ce48ea9b8c3b703294dbe0f8837502e94b6e17d821b03ae4b6c3fb536d8b5a18ec3328630a6d7069c0c65305888a17b4982525785f6086c92b53698202012c28880aea6231ccc98853678fee01f29b2c04300f94ade35892b6a6c700dc095812d0962) (q (ReplayFast.packedGroup 6 0x1dc039807112ea3a6471f8e9f034a5474a30950e92eb25d44c3486f909221ba4bbc0dd12ed278e16691b0930f0374259897781de164a4bace27043e407c259807700ea01cc03880670a12278c14c8e8b12ea3ae47238e831cca39d475781e5009e0a7c749810912ee45144c38e1d07de39624c3c2f5042e0b344c34e5981ba0074a804987a3be02bc24a88072426099a4bbc07500e23a0c17a80771d7214240768067005638dc39e87350a5e3b041618e1d0a963a124bac21f1c4e407c4f18e8b0532142434680ed00ee01d4038802b12ea39f472f8e71053e3a3c17a810912ee1f3c39e87350a5e0b0c70c89a11cb210744c0497780e201dc738835d07de0fc40388077053e3a3c06e8029003a058405f83c91c320b344c04975896601cc03884b71c82397473781e5053e3a340848e91228a0fbc06e8071003a25d416695011c2d25d6038894f07920edc9c4898712ee25d42018ea29d2301c403a8e7b05ea39bc28480ed00ce00ac71b873d0e6a14bc75582c31c2e152c4d0804923bd3a2e03b80711a8e350425b8d3e9d0b26848ef4e7787ee0f240b049e3896644dc2948e27043e407c34694a113c5396602491ef015d393643a83229c27079410849e3843e0a6425991370a5214ac28c8e27203e01dc03980710052007414f914506ba0fc41f7816908fa384c4c0911112fe278c1668e711c76177473a4e1380ee01d4039807100ce3a3c73b8e931cb238f47488e1303ca177404e854b01fa53e474583d507a6393474282fb289926064c087e512ed278e03b807300e2387470c85dd1c19268616482cd1cd525fe4f189a1064225fa888d08b22221c3a736ce131cda0b2c7425137805a00743c987910911407e259807700e23b2c75d84bb096e3b1c7588f838d223df6016801d0a4e17242424f798592477a71bc0ef01ba14742c94e33a03a12f480f4e318912121439c91369c531f844f64e27aa2227c64a989ed0faa27c24e1c07700ea42044e1907e9c3f415c2639054843f087c03b80711c5e387c712cf79098e3dea70fc07100ee087c7178f7d00e612cc07780dd13263dec0cf84c51eea389c4af85ff12ba4f4471292b500ee3d6470f8f629c4f01c403b8073033e3d8c016801d28f619942428e250a563d6470fc1d51c3e3b8a4c9c4b329c9087e10f84b313265394711c4bf097a3e024c9c4b3043e12e425f84bd13263e0c07780eb00e601c47bb819f29d6388c9e8867c9c4b03bc07580dd005206f41f892b52719388e016801d1c431c0424449939f0651ec3328f812a0a01c4039802d003a3ddc7b2819f1326121429593971dd207547ad8e1f8386252a10fd51100e238dc70f94fd00e238ac71384bb096e38cc716821f12c601c469684b300ce00b400e866528f644fc94e8993090a388c7188e250a1214ac9cb809d0a96382c8b08e209c4f01c471a4e1fa9fa01c40398e1f2a3a38d210fc07100ea389c17a829f1c51087610f821d0fe124a63df87f1125154762ee895eaa3738d425d8e32aa33228c8fe91632402003c0bb55118cfe54428b0c04922c1545e3c387810bf144de014801d02ce058c3ca91369c970f24725551581324582a88c7df2a2108f610b82f50086040c48c807b06e61fdc3fc835323a6212411e89c904cd544e180926caa23254c3ec8a04a1171ecc845550f92d21f544b5550d878605a2a85c87b06b1542632493c6aa0f1cf48b45505805a00743c987910912359aa81ced303ca3b3a94ec02d003a4a72a80c1d1017d3f66a0a80ac9f93071c7e44f059e0a3f640e28f109e0b071c0e08f04a9ff209c0ba54fd80e601c40cf54fb89f61ca2a7cc3750602479aa7bc41b21cd53d639e80bd0a7d43b62bb895321d953ce10b94dea9e3110427654ed83d651329cbc0eb005252dc0de538981da03ac215841a9c971f7c3f389ae9c1f383c70881c51c95383e0e381c11c1d4c3e11b86c0a1db1f7c4fc4fc9815a4c3c0a049cb8032001c9c449c98d321ae24dfd3970159264e016801d0d8a12224c7c73b0f9d254e4c789531326258c2bb896693271c344ac898f9326254c03b807500e601c41e7870d29e243647658fcd211a44341b884bd2716263a4c9c95321da0f3ca7887c100e601dc2fa870d01de03b43d687b10ec2264c7248fc9098e272c4e487471399264e4c989bf097653b2876c70d21da1ebc874538b8f620eec3e0511f887a4e2a888c7af2115270e03b807500e212ec2638e7c932b26542fe8609137d26564e185ff13c1254e4ca83cf12a540be4fb93e893cf4934192495392a6279c4ca80ef01ba01dc03a807300e21c3414f82990e06165c8768ec51f8e42248839059205e42c44ac82f5127e259424a893aa1db258c8748959211618244ae50e992c62564301895ea11701dc03990838b4a17e24f3c0ef01d61ebc33d4953932a0f2c03a89e7211a01cc7e6899501da03ac84583b912a60dd420d90ec93cf279c4ca9083079e392403980771f8612fc3868958a10726541e589e70bba265484583b900ee03ac03a908301da254c1ba841b21d1422e1e789949c9301dc03980711d9639242ee8eba93cf01cc03b85f513cd3f463d887c0932b26543e04fc980ee01cc88f91110bba3f424cad4f101de03743d687b10e1a165c8458fc9132953c607780eb28c219eaa77c029003a058c1fd8166a23b09b4416817ca117) (ReplayFast.packedGroup 6 0x3a3c1488e709c4703bc06e852f0b25387e39c870e93e70dd448c49dba60e01ea4d4c7f700f5265616680ae930f0dac8ee49838fe615f24c0c21704c925263a386d686bb03ac014823d87e206f210fc4b301de0374016801d129208f410f835d1302149c24286430b21260603b8071128f0f1c74c84c521790f1e25f84b71d2d0d7610f823d129212cc03b80711ee63a7c8648f7d0972430a10fc949043e193ca1384b3005a00a400e835d0c8a191c3218485078e251c0b483c302c50f1e014801d130205a40b183c721b2274c30689e4930301dc03889811c5e13147ba4981897e12dc716494780ee01c471a8f7b09723dda1aec4b329ca08f64a4821f0c9e509c2598077005a00a400e8977130e1a541ae823d128e441c81384c30d0a43cc4b185c9090a1934a864947896601dc0398995098a131c8788fbf0b92176c4e9435d8c9e1a54a1384b300e20d744ca84bf0976176425b89d30b923ab21aec64f284e01d4039835d097a42247e38947053e42c24a4c21f0c9e26044d4894913b6260c347835c9307276c327942700e212ec2ec868f130627824edc07700e2193ca1380731d6e3ae472186810bb61a3c4f0494992ee193ca13807700e6276c4a484c71f7e176c4af83cf13ca1a5430789e0929301dc4e1864f00e6441c8578fc10a8e0bd414c8e1f0d1e409c34289491275276e327942700ea01cc25f84bd21123f1c85889478aa2019c0f985e1128e26be08282f511ee22843fb800500f526a64c9821f1317193c348498780ee261c7118e24930f01dc038951b1c5d260e3418e629303087c327942700ee01cc038829f13023a6471f8e9f034a54724c0c64f284e01dc0398071130643247d685db1301260e327942700e601c425f8fb10bc226060d2895e92ef01dc7378977097e25fe25e90d292ef43244bac4c7218d22a66fc84c31be50d76327942700e601c47328ec51c8e1a142f089e0847b193ca13807700e601c472f8eb9288a390c2ed89e0843f12cc10f8e2712ea08f425e84b9097e22a41ae8977053e434a4bbc4b3097a12e425f88a912ae03b406e807300e200a400e8943133e1f3c14f81a512ee0cc41fb83f302c125de014801d07f20ff40b04943853e430a454ce8b21fe1a3487d435d9c4e1a5c7138975047a22a425f84b900ea01cc1ae902121863ee483e93850206079448c82f524da0dac9c490e286c3086c8da435d843e389c4ba823d097e22a4039835d1f623ea414c8f9907de396477d82cd07d626021aec21f12ea08f425f951106ba428480582990206079482492450fee1ff490a884304160fbc03a90631cb23cbc0e18fe707ae424417d93fe86bb087c4ba823d097e544403a810506ba41bc801829903ca40e4021807b0ffa210c1058211084641dc1f783d51cb23f8c0e18f2686bb25d411e84bf130e142428c835d0a560b144c18977013a3d321aec975047a261c25f821f1cb2250c4ed836106ba3cec166904c86c30074015836104b90d76259802d003a12248888975047a12e410f835d1cee25fc24b898b064226a438187dd135d262e4c589f31c6308dc1ac947f0d81276e10f807300e200a400e847d29de06941ae83f102d1250e25980ef01ba250c2c9898385ea12fc284851912ee3cec78b8f4d0532152c49d8f1e92ef041401f9415015d22a625984b9097e255c454869692af44dc6fb48a9897e12e425980ef01da037403a807300ce00ac3e7899f1f7241f49c28e37020a0bd4810859321f20794284873d0e6a14bc2a582c31e86260c84b423d843e389c4ba84b300ee08f445484c5098e3a3487848a980ee12cc88384c31d1a43ca264c2fb240908f64ba807712ae409c08190c92a2208f4879804500f601cc03b8fc1204e07940818075210203b407587fd1086084420e829f215e2464211836b29ed08f6039807712ae3f044ba902700ea4204864856b08b20a642649057115223ec43d829f047a42ba4abc21f12ea12cc07780ed00ee01cc03884c512ae42f40d28e3112ee11f44b3911112be181c4b487c10f5a1d844b2896b0e8e43324cfc0ef01ba14a42c9497d8f6e51724abc975098a389c10f8f830d1a5444259807712ae40744be829f215125f603b80731f6e07940818df300ea41e406e80ef0b2624641b5837521be25f420e842b04221f3c420852f0ff64cd47a0497d80ee01d483c82f51be6037407785930a1203b4075806700564aac87b897d0f9e38dc39e87350a5e43bc1618f410a9e42544c1c03f1ef125f603b83ef07a639644c0909505923d024abc0dd096603bc2c985091c4e087c4ba8f830d1a44dc14c85290a561f3c80f8e7721660ff44be896712ae0c844a7497d896600b400e81510912267c4be83cf0c1a260a4cfc99f0c1a1c244d7499f933e0c844ed50d98c0e17fc4ee50b38966087c73b835d005200740b4816108fa44441e783ef130225fc30389af93f20c844d74e7786ba00a400e8e76a03f1f3c03b829f20123cb48228103007e49143fc8805122a02b416581c3211e0f5c7f24f83896601dc88684c5098e43d47c191089d23436414f90b292eb389c10f84b300ee01c44ba8e911d723adc2608e8d1d513a4603884b31d223b1425a8e8d1d5d3a4603884b3097612dc7568e8d9d161a5a718c02d003a38c2745c02d003a1724742c645090939be03b80711d323a7c25d8e9c92eb)))) (q (q (ReplayFast.packedGroup 6 0x4ec25980ef01ba00b400e8591090a51ec2d1c07100e6098471f81ab043e04ec0ce951d1d3d12464cf80ef01ba0074295859128ae3a143e7426184c203ec0d584b9097e12cc07780dd12ee164c79d852b2185098610f804100f6168c3fb88270ff2087c02081ab097e04ec259807500e601c4033819d127e124480a8fb120de13ac49081e5023e43442a5844104c11246038821f027601cc0ce893f0fee209c3fc81ab097a010403a806720263ebc836892103ca047c0bb84910926098613087ec915307cc34fc5e102ed098613088f68b4706ac25c84bf218513ae016801d08b7146489f8443a7a212121e8c2cd042e0bd48f18377083a201c4259213047209941a5836b07a10dde16680aa835701dc0d5900f06ee0a7c8044377843e01dc03981ab1f1a047c03a8ffd201e274c0eb82f50fee4854413936f20320ddc2218f111e0a0f74a0290068887087c4e981ab00ee403c1bb81bf00ea3ff40eb87ff10ea0bd408280dd003a02fc162924e86ef01dc0398f8d023e04ec03a8ffd03ae1fdc413936f20321fe442491bf100a041402084b3028216e41bb90250886407422e845b015a3c4414c8ff328a602744a2851f2045110e03b802d003a1214284852b015a3c421bbc07500ee3ff408284b301ba00b400e856b098638cc94e848509123fcc28486b5042e02b411d8f11058a0b1c29880bf200e0f741f881d88357087c4e9807700ea01cc0818d7703560ddc27581e51f3e3efc7d3844303ae1ff44218429042513ae4e9821f0206010403b807500e613ac83f8fbf215a047c0eb87f713b6209c33f891b1c5a441a275c9d3043e040c020844313b50dde0d589d30206087c020807700e60ddc221829f12de3eb2221c67f1ca10dde6bb8077053e431a1b9c10300f506ae6bb89d3043e040c06e807700ea01cc00e81bf038e07040d5907f1f7e3d247f781e5017e0b141b9920905b2415484c9245042e0bec932437380e601dc7df807520fe42b471481d724da1fdc872921507ba500c84c41ab843e071c0df89d3020601dc06e807500e6019c00e84c31c4606ac7d68f9f1df23edc06080bf0a460b1414f8fbd1f4e38a404e854303ae1fdc3ff88f710ea080e1018322835735dc4e181e5043e047c0df89d30986388c0e38103008201dc03381ab1e6a0a7c7968e2903ae246493687f70ff20ddc1b98f3f104e0f7448d8f2901364b6c71288f70b4613ac34f8442835706ac6bb89d31c6e037400e80c1017e1cf40758029037a18fc03b852311521f3a71bc0dd003a030405f873d01d600a40de863f096614d489b87ce9c5301dc17a830105f642941ee908e9c4707040df810300ee037403a807300ce00747828fe11fd23e147f580c103ca148c7f6829f013a150c7f289a583ae0bd48d641ab9aee1f3434b81aa92df07944ed41ab9aee39bc4b789d3043e040c020807700e601ec3fb8833134a3efc7f781c103552696728896307920f3c71489a492df274c081807700ea388c4b781e51c6e3c8c14f8f2d07aa0bd49368f3e9cdf35dc10f813b00ee01cc03890c7033a39444b14e37843e071c711896f03ca274c081804100ee01d47138e5120fe0f5c1ea909921ca0bec9364e2783ca040c4ed496f843e01dc0398fbf1df239444b74e2381ba00740e78e6e92df071c1f8896e9aef01dc0398e2703ca078c0f38f851f660f5471381e500e601dc0f48fc31aee087c038813b0966264c8a2868d1c6e067c71181df1295389e25980ef01ba165c4e9821f02060104939867f13a6087c081807700ea01cc10581c71c4e3c8c7828ef91c6e0f541eb8f3f26723ca271bc0eb037e00a403b821f13a6389c78281bd0c76071c2598e37133e3d042628f4a9c6f01dc6aa87ce9c4f06fc03b84b301ba007406086450a5639dc71b8df31c4d38de03b84c51bf6037400e80c10c8a12cc71349d380ee01c410f8e991c6e274c75c4e518d0a43b270cc1c71c31389604d821b0fd9386607e80ac93a7274c3048e1900e201dc039813b01d600a40cf8f7912be258c72885f50cca06f270cc4b313a616e4016801d00ee01c42de8ea9090a18240398e43023e1934712807100ee386409d8e5f03be03f47454e25896600b400e848500ea01dc0388e7d00e6390c9e9852b1d6a3adc04e8543053e3a3c17a810d1142079472f49d380e201dc09d89d31c4a38646a080dd003a3dcc06080bf0e7a3df49d84f838e7a4ec27bec07700e214b42988eb709823aa27bcc07100ee01cc09d8e5f033e07044a54f7380e201cc09d819f12ba257c731c64b278d3896038807700e6390c08f8e251ca207ac9768e969c4b011c038807700e6390c08f80751cfa03ac01481bd037e050440e8821104e201c9b781771d4a03241ee80ab1c4a3a1a4e9c07700e64f444e985f50c9e19944a989d593aa183c4ee4e3780e201dc2598e371cc63adc75c84c11d523c9e74286969d2f011c0e281409d1b208441b4e85805a00743218e849d1701c403b80731c86079408f80751cfa3a2c1058841107e20ac41a936f1d4a0f5495c8e509d1701dc03881c71c3239de06e801d037e39be1f780be9cc7087c038807700e6390c71b8e5f023e04ec25980ef01ba164c28486451d72067c2ff895d0ba614ac70c8e59808e03f47e44e3780e201dc0398e431d7238b62ed86030c0e254c4f64e279c461f3a712c2c90596) (q (ReplayFast.packedGroup 6 0x3df608394e29ef3025ca5d4f73821a4fda7a8c06d288d3d26081820a9e83156ca2a4f3f8a8e510a793c10728493c9608491d49e4707cc9ca4f178ace4d8a783c2f325f925a604f89689d2f048474b499580922652712c06d1c493bee0f794b49df31e4ca4f4239808608e2755c553289d3a4e08093009d230464a1e4e8b8246501a742c647270539de02393929cdf07c49bc4e6582024d22499c10b126524b6084892c924f152c493466383ea198a492c06f1249248e01f89229c67190471949538a86254a490c1fb124139760fd82a8829f0fec0a74e19808e3862728c64d29e9393e3d7948c9c970c5ca0c4e4984024aaa722c11328ad390632093b69c7f04bc9bb42e382260b8a48ac0fb122938f639993bc9c7707ec9be41d380b2074a71cc723231538de36987ea8d0f1a1c1054e33837218d2716c0e101c60b0c01c85009c5315a4711c31301ed26d63eb87e5136938761a083969c2f11649f041438b7a050a409c8130006004ca164e1586e226024e5c9cb04d1383ea15872a9c1b04143f54d77887a01141b880810fee22748e9849d01ae09aa62bd1c500f927c619d83ed07c527b621e849e93cb064c4f0d321034d277e08980c493b70b1c8f549d58ac60c4c392875c8fd7272c3f549d38ad2080433c49c3843652aa4d2c05f02d1267e2319432878f0f1ca318fda9327190c2e6497792de316c3a18c5e92df1d1c3a28c5685ab0f9c16a917c927f00fc49f496980e2043c8a94965898e1a242bf4963905a05ea4b0c217060209924afc10f270125760298127032e058a4adc5a70c651ab6356803a92af111497d4953887e142c276495188360fac1f3494f8dc653124a5c7252895251608b91f68b3308a42cc494386020db48ee493f81f6504c03d49218ac218b433c475b8e6a1abc27c87288eb3049c1bd937489d71d6407a875a84c348f40d7421f80ba02fa0d5c05709ba0252075c6d329a500b603984b3043e06ac130802d124212fc25e8fc729ca01cc01681ab043e098449084bf096612f47e384b91f720a7c7d480eb1df6267c6bc8041127e3f348a28f8f038e4dcc27583d51f6924fe2598073124212fc25c8fb91d0a262a490c07300e212cc72384bb096e3914720899f01d60a7c7068e3d13263a14348807300e234bc09d9145033e38e414c81c71c76252c16683fd129d212e32681de86ef071c1bb45a3900e212c11d4493896a3b1a248c59f0b7d0d7630c8674855318b40de421d83ca042445040ed8552218ca2c40eba26e124206ec097013a3c92033c5b70f1900b625980dd035600b425e84bf0972019c79390fa80cf037410f802d035612e402084bf023e04ec03a807300e2019c0cf893f01da03ac1ae895f28f619944ae896b12c2167c2df88c911c2187430f854b088207ac0bb8829106220d43f688a709461e8410e92b920050d7610f802d035601c409d8073033e24fc25c84bf00ea019c249835d20fa250c8109385020607944d2435d8356124c24b80dd043e047c0168071027601cc0cf80ed01d624fc25984bf0972255c130807500ce12444cf914506ba3c5c80180fb053e402c0eb82f50fee474c47b817304d50d76038813b00e6067c275835d27a20fc41f6895089d701c409d8073033e07544a583c7838e070478340eb896606ac25f84b912ae087c09d90ff09d6124407540ed8c9e1784a13895e81d706ac10f8041097e098403a908d1ea2445474880970882075c3fb94530532416a06ec1ab04c203ac06e80ed0c9e1784a13895f13ca0f34a7340ed835603ac06e826112a6392c4b440dd93da03744a940eb83561f7c4f880dd8c9e1784a1389e0805b06ac10f813b00e20f1c25d84b70bba03747568921005a278430785a2805b12cc07780eb00ee01cc016801d0bea03b424293d10cf1168e13084b30b4643a2490c1ab078e12dc25d807101ba3ab410f85dd04c204ec2598921128a256c1e7895e92b700b400e947b21a92516038813b00e6067c4b4492183560f1c10f85dd02761834490947b0faa277a490c13b00e601c40cf895e81bb087c1e380dd0355168e1e789e481db01dc03985f52a12193c4a989d50c1218344f640dd8bba12dc08f813b096601dc0398071033e257c2fa864f124251ec33280ed1cba07940bb8829106220ac40288a71082168c06e40ed805a007489b8491133e03b49cb84849243258c4a9860f12d103b609d80711c1e07544a540dd896e12cc07780ed00ea01c473d80dd12ca1b4c3b08eb281bb03bc06e80710d9a128c2c980090882142470c8eab0a3e385a2d1c07300ee17d425b84b301d601c4016801d019a12544b2908b0f6625742fc86090c1a082c4b481bf03821bf49be84891c9d0f1e10f811f035604ec259807300e239940cf81e5078e151424a84930a963b144b2895f02ee3b04845882909d625744028eaf08ba01344ad8e190a3e38721e3c071043e04ec039819f127e399403a8e8304c206ac1e3836b06ea3a9c0f2807500e23a0c08f80ef01d6019c14f8e9305ea042440a88a1108617542f08e490cf603b4075867f0422107420d43c7927e0794038811f00ce168c8f08109078d168e03a80711d060bd41e3c29f1d2509864bb807104c206ac2d183c71d3d168e4908509043e01c413084b31a76124470a804700e638fc08f8e5b0b46079470c85d5100e20ac0bb4921843e) (ReplayFast.packedGroup 6 0x3d72a43c461290d48c63259230a9df1684487c3350f56243aa75c1a903b1539e4568900a7cf0fc419d83c123560d8a973c05f25cd48c69ed878327592336542923111ca23349f38a7aa9cb192c96154e38ca6195465f4a7d8ca6195453e47178d361c5a168c237261e0b44a69c86b1205504e32081b907e2504a9cdc1b907e24e6c9dd84f3177a19eaa65c64103720fc419d941394822e54a098635297714940ed548f846e523aa5ac5610ce943a62c090e88b6f00e42db5339846e4c02310c4e908c6124431088cf0352242c99c83e6a9574d7c258549fa1661b02a46c709231552162fb85f90aca19e2a3bca8f0fae2a4a66eccdd0fae336a9efc33b07824f7aa36c05902cd322e6458a58a8c74f540ed4ca399462972a2ec0e30cf50efe1df814ea8af155c2815455a37e227a9efd17d06c53ec6470861e994717fc53f4c8b8c0629ba58cc7d7163130f602e81dc972b0f9c9ef83e296cb15842804b5b8792069a5a9c3c928d122ee45d88ce9693167c8984b39804600e42424a9187522e524eec60b0c1a29724decb49074e2ce24c8c9bd13220e944ee4a399946183c61a4a35946a2d6c5bd860916d128d651a8fb10c1e2d4a51acb570c1a2d92514ca9114c6182453c4a279472289c51483a714692ef60729412968f027c05280db01d251b259acb69168e0e9c59a4b97972e2ef2013c0a1004e513a614cc8b187a30a4a2a4cc986920f8215ec02b04660af407b4c8b9916515c6644c8b991632843038c2ca8af18043068c389483028401893bc947328e45208a52999331342ff8cc8a8ab32443018c32a89f0f8c1f280a30691513605080a307c9511e0da93bca88b038c33a4349868e0d2401d4c018142027c0ee4a4187520e8c5204a39874a0ea451c4bbd977a0e8c600544387c238e43c6542b828247041055427888e1402a12c791068e1a9c3c653dd8c964f72943c7b5250d50660d49130972f0e941d48b96a82b159c254541381e208048c754078f221ce4a5b439f8f620d041f883e107c616640d881b5073d27de22385048edf1dbc4fb540580b202faa01d0fd221212e476353dd82a2174a1ddc63d27b90e7e1cf8e1d0776063a23ec47d0b954fde3b98356a77b0f9c1f18311058528f61d28a3ca76f018424353b187462bd29cbc7b30f194e5622c813b0ba14e4e1a0841707c14e261f580f7058610441f0538586820fa29c1c59f26f14e069bb9478a6fb16749bcc46129364ddea428900a6eb118c99a536f8fbe33d29b5c13b06ad4d8e63287d918994d260318488a53b09dc94e4bb98c162ee299cc2a727451716a3b85c4a66b04f492f9432a47b48f448043b586824fbc20687b1076a16641cb531b879210e2984cb630faa2d82983c69d0e9a33fa4dec02d13794c0619a8350a5fb1a6ca40528784ee4a1a22ac45308a94bb659887d916413ed63ef8fb495b31f7c56c52db9a2a1f6467952ab87d60d0420683e2a53b1ed470e527380b60302932d47f06ad497e48089031102234492f8356849f093c174525f8eea170a91ec8d10b893ee67dc87d90fbe32ea917c4630d7148a65f387db190d489e43d8feca44b0d049fe5223889a157c2804acb8c022b2a662c6011989482632485190aae172c2d485a70a0d43661fa90d8a40b03cc20d51f7874a2f028f7c3f525dd479e094816097f3479c3ed87d517f1479e5fd87e119dd47563228690a3a346443eb87d5196d464665c87dd19753f267e487d70fb2327a7e4ccb90fc6328a5f7cbef0fb63f225f7cbef0fc232ea8c5d161230b46143eb87d51a0146168b08d030fba34128b0c7d90fc61f7c6944cfb99f6454e3ec87e31a494446888913796f21f5c5be51118fb21f8c5c74c1398261f6c9114c03a2221f7c3f087d51805444688887db0fce3412888cc1b0fb2300287cc1850be943be87787df0fc22d22877cb7b0fce2d3a876c037004a059a608c7e1182143a62c480f6a1b30cac17750d58b5e00ea866c5c32167234448050b18f0e1e042f950af83ee04bc0de50ad925621ec46583531edf1dd42e04cb1a322170a655ccab196138ae7b78e2a99571d1c65550998e8a1d3462c508d8e8a1d346564a1b827a286a614c6050c1e30a2845c03b069241fe2d8878c8c43167c31091910b7d41de086925e9ee33dc474f50638f1e50da82dc9e50349409e8f2843497d7409c5f787d717d5409e3ed87e51971407e3a18caea03b2dac3eb8b6699ff125c36b4bff97fe1f943f38cfe97ff40743ec87d717fd407660c87e31805404e230918498bb404c3ed922692df25bc62e5013a4523042803c3a10f81400e1d1947c9fdb0e94a3e4feb95d204f465b4a05940a1f5c3ea8d22940b489469349f993f21f5c3ee8a0493f327fc3ea89f89fd33fa43eb87e516a13fa65c787db16993f9e3ea87dd171d3f967e18fe38fae1f745c84fe199ea1f5c6784cff9a061f6c5ff4cfb99fe1f5c67d4fdb80d6479a7e6c6090c162afa629c6090c16314a7e4c7d517d93f0e5c787d517193efe0948168987b182430585fd1879296e30485fd14b53ef619682ee9f7332843ea8ca295b31f5456c4fb58faa2df27d8c6090c162d6a7d4c10729953e9e07e931a9f3307fc9b54f8f83d248ba7c6c10726113e160f691d08107041c0414143809a050a6bbc4b91aed259608389649297158c4a5437782120dda4a4c7a11291))) (q (ReplayFast.packedGroup 6 0x5262248c3f1037252ec31b41dd876a0fc432392ef0e7e0774a30849107963172248c3b528c2114419d83cb0f0a0ccc3868beb1fd2144c2cf849083bb0fc43108c5d07e20774310cc9707b623521aac7d716b907761da834106761e141998beb03ba0d542cf870d0c421246248866f18861f6c59744918b3e08dc248846118861c5663187db17bd0d561aa8a890a27144c7f0866e8a2708dc2898461200e31d2289cc470fb62f6a1aaca890a2507761f8864725de0cec3c283330f1606e431b84e30a4a077409d87c107421c341aa8fe90e2a21f41a947158d3623fc485949b11ce1c521aacfe9046e4bf41aa46218b3e1a6c3108b6f16b22cf43d594868c431f949bc8b428a271a6c5b68b3716aa16743d591bd29350e7e3a18cfe846308c48cc8a05076a0e7c118919908a2144c1f88c91231218843eb8c8291731cfc3e74513873e08c48cc83b508a20fc43238b17196631ac64c84e91c6615ac5f78afb1866117c28988b911fa50cc11a823722ee2da257dc5850e7e140c70087ce88a319947204231873e1144502943704620ed48e88a410b0e2be6487859f26f2267a536cb2d046e2e32520ce330769267e63287d718c1243e8c48cee892354142484451a88e0fc452083b50c8e4bbc22893e728de325c3488697036219ac2c5852f1096059c011801d2712103c81383e088a311441dcc3b928c119be57d938315f1114662e8beb0cde0ed43d783f10c8e5184977878f10d2522434886970c9e46342978b95109606a409d8e3f08a2166c48793810b8211844648fb11609243e09d93810b82118446788c911fe23847ae861f046e2d52473cb090e8a2c32434c3c528c111463c685f908a21b749ac43bf96322c521cfc39f23322fe4473890f077e334c6408d2719ce167423186570b7e2324470861f0352304a1dfc3b50c8e0fc434d8c91077e267c3108463163a33044348b74933f0fc46378c6d16c233ec32b87a323422e942068433076629b21dfc3f1077e29b43108463198216742df88cf11fe33744cf4c9199de1884643490f876a0e7c1f8935691cf0e7c8cc8bf9192232cc635869b182606a40dc8c9919f613a489888e511ce242c9d182a727de2eb44878a79077e2da2609c3b50c8e0fc49104bf987e22fbc9188bf91826188491453578c8e06e4910d3bd00464882918c3f103724ef401183f1076a191c0dc9221a8c61a5a8ccc3b507e2191c39f92ee90d3167411b9376873f0e7c434518d87e206c45de4869940a50dc8c2918d19f621a43eb8cd490d31a6c1da864707e21e8c32b91d10fae2cb48cc8fe5046e46845e893ef2556103415381a9086a187c18d886911cd4686487833511ca224430f88d1035248842e05199877e2a828c6d15323131f5c6755185876a191c66c8cbb0b3a4de4a448c64a2c3534c1694bb58f461e945da4e338c8e1a5a674c8b1117d33961f881b928260f8c20b84191c650e7e1da839f0c32325c671c1b1197b191c9f1867d0b061a5a64bc3b507e2191c97781db0a5e1a5a64ac69b046e0cd4a7a4c45a6f2318a621c7e50fae4de45f14a898c8e52221cfc3b50c8e0e7c8a98a890f2e1eb4a448c45188632f46748c9519ca338c23084970d321d1c9e589070dad311664b8c450fae330c9be8c46988b32fc9be8c449937038c33e4a89a7b62a249ed87d71515325e64b87d71935454e1f881b907c6103c2088e32873f454c1cf8417083238cc89b5153876a0fc432392ef282644de5fb8fe18fb61f946764bf797f61f5c5fb4e3387e229041da81b9277a463401580f709e6199c7194cfb8b3e16846484a3d8b16160c07b4a2f947a28ba63ad50d06a11dbe3b786ba8d5b1ecc3c686ab8d561ab2494c79f125119be3378c7499bb08d48bb4671918e211a337c3f1037216b4720864107c64ef431b86710cde105c01580390a024624a184c7587e206e463a8e4084630fc452081b922fa4ef41f38599046131d63388b94857b0904128803a84630fc40dc83e7046200e41f184110c8239042d6866f0c6e0af48d08500876b0ed48c283b522c131c62d793fc96fb48b42bc40ed85e603b2494c335074a24a2433c8671fc10ed61da948d1fc20ed4a4688678fb21f8c68943b5876a2ffc9188866927b1f5c5dd48cd91a6170a1dacbff076a51bc433c8cd28ed0ed65ff83b5119a219c49e94fd226e33ec7e48cdd0d36167c5be87d718e2331c5dd84e926ad2df634d8ccb16462efc63a87ab046e0cd48de899e927b219c5ff878f291a0fc419d83c127be0d940e694f690cf23345ff83b507e2193467d8fc90d36454c66e859f23324444a3b83cd086610e41ff831b16fa1f5c58f8cc7177608dc3d58657121e219c472893d059e187438987d296fb332c5918bbf16fa1eac11b833510ce1ddc1698881014e0d5c09d81dea33323348cc9476a2a723345ff939b0f064f6ca3b48cd97fe23349189152919b2ffc466946f22a71f8c3ec8aa29847118c2308c22919b2ffc1da88cd0fc61f64888915319ae32e45978bd3046e0cd434d87ab0b3a53d2466cbff07e20cec8cc83c127be0d940d481b902761f8c3ec88cd19d95436a3f9432a6af195c9ab5505a16650caa80c55b0ce94dde9bb899ea9fb1e3ca46864129ef1cfca505483a906170aa77c81511e219729abc90f26ad511e1f88035288d2df65df8ccb29de2df2a7ac7f111f2) (q (ReplayFast.packedGroup 6 0x25a24cac0ff132949a62698e909cef03f473b416b8c7605aa0dbc641036d32f61f68cbc87a303ec1e8480f83d2203a918c06d29f1478603591e0a4530c34198522185f64b728e6c2f5239914e603595188a6f14e43e48536a4330db44b051f18da647c407551a183ca32428cfc4c3008a01f28ccc8550ffa01ec0038266a3133df425e91631236005c002942ca30b0264a76405580aa466a8bbc6430d2d454e0298094a26f0fe41258362a2630fe43e750bb80c21212853c329086d42460789218a0ff027c052853ca09302840528636a08f06242fc8c6d0bed409e0c4839a9e573cac5ce83a516a1406e3c187850271402e3c29484804f0fc405080a301ca039c997802698372f5460d83a317213ec608780c29e5f336463285ff197529f653e90a7084a406a4decb9713793cae1d383a91681287e50f8b349e3f07549fa819c9e3b20d43fc4a4194821f540ee46f58dea1e325f7c3f727192f865f08bee9d270bec3f54e4183be076c094941a9c7f00ec0da944e96ab060409c425b86822d52124c25b04912f865f085ff17e5341619c93fc90d321a4300860d17b105ae332816a877f0fc41df4cff82a24f4267dc7b320fd339e05080a307cd339678e9047059240fa64dc0a51935338e10083e299bb33748488f2f0596412266eccdd058e0b347954cdd9e3e0b2482044518ab619ea0dbc1b708a133060fb818e997f012c7494cbd86760d9264fc1f7025e0632248ccc10922334a64dc4470075325e0bb800f11ed324608f817699171c4c1554c8988a613fa640c39b072e07f40c74c7581be326a124c3fb049131be0e481a68ec70c643b14c6d8aca12aa635c5e129d931762fa8c28873b0e741ca4c4396ca18da0d9c1b30c650926124833d188531163da83430f19310e0a483649867047c615c1e51141304e222915a98230e6c5fcc1330f192fa61a18396976b1edc83f4b21829200ea19fcb070c162c0a19ec33d067e00ea1a1c34317692c5e02e926896172c2c5908609162d2f6e0ff81a4977b03cc2554bb5868a00ea5bac55b0b212a2e52c860b14b926be03689ae950f06342fa4a3995162a1c51c4b558f6e467a580c0bd1ebd2a460c383949517319465d86091a092a1e306860b189d2a0e85d90a10846405253ec41f0842402a52dca7d150e195c53f4a4594b6322a4e6ca8b0ca22a124c8cc9f198e17fc625481380de204a487c061090a059c19c923691fb191c97748e9825604b43c648e78e6e1f3a46ac64d26fd02ce05981da88a316d431943bf8c8e1f3a199d215107908c6207932c83bb29ec53285ff150902ee5248a450bfe292a015c23111ce0774118802b0f7602ec50283b50c8e1a4446a87bb231a1a5c2c385830b162d54a3383f108a2183480e8991147a103c21988e907420ccca4783be88a30ed43238691231a1a5c2c1858b28ce0fc42288435086623a43c5877f0f0a52dc29781db271a38fc2fc8329123d23a621a83e1060e23a48f248d5876a191c34886970f760ed4a3383f1077a10e421989f9210d11462c3840f0faa273451e402b846202ec01588d5140900ae1da864704621a4405d84510d2e463432785870b06162c5aa83f111aa00ac3bf91d1296e243c297859f03b64e344cf81a902761184472ccb10c3d00ae1da845107e200ac8e881a9121e167c4cf861f11ca23f4a4d48d58796518205dc3b50c8e1a448c686970b06162c1f8867d037223540ed877f017614bca5c423184625274a1b4a7994f21f943ed8aa294f329443eb8a5494832a0c53c4a1f95221eec1d28b349317024c0cf48e19442183450f486997ae181c5f447758eea18343008c368eeb32243038c2a846308c4a1b451d8a3a1f3a118c2310eea1f6c3eb8afc8eeb2cbc3f28b00846321a45208c5d076a51841d084511fd208dca478f5d0eea23e4470913706660ed43c78647046206a44c5861e948321a462e8a4106661e143e083a1291e3fa2520c3b507e2191c977878f04623394671402b87c64ef401583e690d321a4a1b83b51482160c19d87950c8e0fc497794cb04621a440d8867c96db1f5c5324a8394c617fc541486990d250da529ca530fca2a820eec3b50c8e0fc40ee87930f9e1cfc5aa81dc96d31f745e94b55876a191c3c983f10f9e1a5c3488529231a172c2d385a519792d0e2fc933f0be52cde34d94968f331e643ce8cd6963b1e643cf8bd296334fd40ec4b058fba304257dc2cd127d00ae015941095f31d9c4c14a8981c2037c20d4231876a191c1f88b95177a08c245cc50b1f51224622284ac892313a463641dd89220774310c7bb140912460ee87dd0faa188424888e717a512460ee87bb23a21f743ea83b50c8e0fc445c878b0efe0cec3e78b8f0e7e2244248859f19d922e60ee87bb23a21f743ea8621151223545c788b919d92a260ee87bb23a21f743ea83b50c42191c9e2873f22a633b42cf9489188924a62cf859d197d23a601582c291cf0fc420683b1086523560dc9153182522e62cf88918d3624a2337c335291d1886a1a81dc8a27024c0d342bd857a0d8a118c62103b5077611881dd0efe0ed432383f11172144c8e88a05076a1144323948915f1188632387cf0a5e5262289c3410efe0ccc3c583b50c8e0fc43e791d1092228141da864707e21a6c8c28bb5231233ec3f88891119223a42e0813b1096076429781a928e6) (ReplayFast.packedGroup 6 0x56f608384c72b774b3c2bf55b982d234b29e5c05d279545be00b849a946f45bc0fc83e09437286c51b452d822614b45ba53b58f121c8c4a8461d8b3e4ed430e55b7822e454a311c5210c4655029b8c5a5272d3d6e0ae8f5aa67b069c9b8819e9eb70fec3258c00878f0f1c7ad51398d524cf27acc4792585253604f80a103aa253277fc73d2271145e0548516968f0f2407480e7014a027c05180a128ce0fdcab7843906560ed4994872c929b3bfc4a644778e722d1c23b907e9e0b3c147ac4e4f814a02843c195b31c9d56d633d95b38c7618daad8c1c304154f3605180a107de0f92944c0a301420fb49e64925924a4a2477d55afa7b24d6429d55ad828e06040d155ab87de56ac15b8cc8ab5700ec0dd944e89e713cc3338630a623028c0529310ab530bb408880c097771f7c3ee8bbaab4f1f1434b46fb8f221dec3bc878f0e1e0a2437d55a585b21fd291ac68503d2084248ad2351229568e25e8d9aab431bec387559f820e04146e9559d842e09a2acdc77306a1564e44e88d692e7564cacd87d52b2625ccacd528ba51650b2acdc78f2a49566628f81130aae164aacbca330fae28da8ded1bd0d7140be11b902eab2b1e3c8c55593a0c60f243e3959120c60f2409d81a6ab230a8421c558f898a131c6fa558d842e562e17a8266ab13201470c5587913a224aac2c6971805560e291848aab0314ac9cc49bf820250b428689be975b1e3c6014b35820e467a50fca1f166a2eb41d18becaaff1f14348557d8f8a329e10086909943067c15181a098a72b5c09e8ca0946b1e543c78793146a1e445858237194e314c67953cb8f221e4c9314a6f9a221f5c68a4a2d8c162a3a508ca2d142204f45374a5b809a4f2a4e6ca5b139a2a4a06cc10d01b1510e1ef8e3b288555ee0948e5ca6c31e4c1fe936088a7114c3148506aaf30adc8b750559ce612fc82a52f380464bcaabbc059018d11f6324847caaeb15a42b0938e99c707ec67145ad8b5a3222ab9c685041d55c6034810505e620528f1c42305ee478aab7c7c90f96076a926d24d248955b62d287b72ad7061c2fc542b823e0794a15555d8c76191c0de4fb180a23ec29dcc05b27a949762d293b8a30751ec3218fd580c2172a2f1d1830b3a178a780c56924b90716aae8f01038a3f52ab4c009020e01f440088c70ffe21d42a487671ee6559e3f3857ea49f0b3407f921310e2493aab2c05927a9558e094812d0c65558632585d0aabf161c601555d838e3c0277ec1c703823bf2aadc7d514a95566180826a9c6f154c71b55578bba4682853c0fb00f93f5e0f3810b10313d962ac84ae9ec719242e94f039e0607140e08f0e9e073c0c0e38fd69eb33d647714f61822e135497d803301ee104c8534f5b9dd23d6c0e18f649eaf3d5c0e18f609eb33d8c0e18f589e033c340e08f00aaab086caa9c55323e1168e02482cd0b462652439c84310e51b2636494a0892b01bc24a88f6aaa300d40b0554f807e02aaaa6c7d512e71f74551497192e625c2aa5c7d52a931f745755547824605daaa2c3f703b5550e2b0862d297d55062b094beaa7f00fc713553d8c861a42a9dc6cd262d49369268322aa730bdc8e4553790860842a9ac3c9034954ce2ee8610aa6313344ab552f8882152c24e552d807e01f2a95c0df01e6164aa94d47b0c86069c348819f0b9a0ecc0ff952782660652a13c557284d549655287d71541546e010951a832707fc0c95523871a0e0421b5521906a20fa06cc2f901b1217610c82c710b9547e76d8ed510b63b62a8ec73527f5546e01b8486a4f3079493c8174aa330fac21955118ab6164aa87c3eb0871543628c8592aa0b14a4a505075a0ea41a41ba90b6a0eb0dc41b79074a9fb226c40654f98e1a532297cc10b25f133060978cc0a2eb014c8ba54f780a6059aa7ac55f089a12c2a76d3a1093a53a600994db803246d2993c4bb264d2d962238b64a75b1ccc9d654d38aaa1d529d2c3c907ea4e928dcc12703212e4e33391b90c612d161f586330c6e15842238231289d2cce5a28b9307522cca5a2c3a7074a2d12a65c13d28f92c460c381a48edf1dac3b749e7820a279c03e4b0f96222c3a952c063254a0972a5dc5430af552e619e803b028a0d92588c7d51621523e2b084fe9a0b1e54682548d8cba06b441a88eca913105421b54878b6217e2a42c063193538362a685470aaa444a606c61b1fbd2f2617a8e0c970b2f2460683a317094a460869290803710fc027801aa8ef07240de525980d24962a39c6eb26a121de08683250af6231c43b5463808204840e08103035a3c7403e545b86e246ca648c1f30bb63242a23c55129ad50ce2a285dd29ad4a5e08b807104024a5aa18c0a3061e03daa16c54b0882126aa09c4cd26094fbe09081e303594d1e262850f268d4f9e34181e91e914f7e0978e5c903f010440f52eb83e64baa9e5c43d096e4f162de8466a4b71c9492d53c18226155c28f80c1004a13fa9d6c6a30e55256e31e895aa757041403e53a9a2c605da9d1c3f107c54e6e2a9821723e14e263928500a7071c443ae538182060824908807c875b1edc1d694e8a6ff18f431853678086514c9b3537d87de4ea29bcc73727554dde189945b29b54d5e1fc8339075e0d921bbc04706ed3df62a28f7c9ee70be47b948d5817a2352996c64529114bf632593aca5bb1ce49e049698402))))) (q (q (q (ReplayFast.packedGroup 6 0x2a22b17cd4d0a8615142a38ee51dc63bac77b94f4ac5b026c0f282fb26aa24ec957951306d6151c2a48edd1dbe3bac776962b885e3922b14c18d1d9d067e2ea8ed31dd2067c34485ed1dd6151c0f48660a8470bcca1156098baa1784b0456278dca449ab12c5ed1dd5452e2a3914aac4712cc07c8ee7022e491c70551f5a25e47d4aedc5491dcd47d617c84b30cfe44bc77387670afe576c3a851f184021c9470ad5b50cf90a5e2ea8303022e47c47718559052e0a6c1518ed51c2a3b7214bc07110a22154903916302f605dc1b8837528163b7476f80a1052e07e4a088ed501ee3b6418591f4ac430a5c76e51f18baa47c408b83030da6154cb10945125da128c7728ee10876155c28c8057090a51ec2c85621914622948b191bb02ee4ea600a8266a3e312cc26a84db1dc63b8421e855325da47c445180152751325e46088bd1056325a4e5c4bd1396587e3668760ac3701c408a80f6ac2f585c9ef533d830e05fc03c80df267954ee9538932a4ef079c17b88f6a39b026c17e920086f71d7414187112a3d0226044837a90a70bd417d8edb24ee3b62044c1871a9a022477388531dbe0e241c88be91dc6154caf083191dd92fa69af913c8113066c0c380730a8a150c2a48ee31dca3bb4052844d29ea455ca9d87b50dee02245f4437b834e0e041bd8ed6870b15142a185491dc63b9477686e329e90dee705818706d603342a08ee91a9a069c1c2837b06fe3b7c4298ee70a8a131c771924729561fdc366961a90a7061c0bf818310a6045c99e4853830e060c039836b1dd235344298e0b034e0e041c2837b1dae4734771935f2c3b134c97d561ba3a655628e6c0cd01ae150425f854b0aa63b9477680a501ee0c4c76c821b1ec309948e1924690a73b4c0c3817f030601cc1b580d50a823ba40cd8edd08422f84771854b0aa2154c7728eeb1dda029407b831706260c3476b8ed91db6086c8e68853037e39747684be189aa3d8489e89571eca531c434870317c15866226913caa77150405285450a8e15247718eeb1dda1134254808f2655500691b9400844301d46a6924500f63b5401e8221008a00ec91b8ee09167573c085844100de150c04e807105423b6cb08953b1166230490081e703d207940f18edf1dd63b3c76896192b8e3ba2b0cc0a10a861d9c776932b27f61c442788619215e274cb0bc3f1271958561c68ed6ac2707fc0c7553ba3fa50b4aff961123fa50b42ea92132a76079c0f281e31dbe3b3c76893f506d60e3476b89812acd54eea9d956785363b52a9dc09d0a86042c220921305460a3cab38edd1dae3bb490c94f32a763b7ab08c2f52c05582e17a854500de04342b485631dd63b9404e8ed303d248048fe95cf2c15583e2128210ac1b573c76d810d008601f43fb889d2ba63bb42b485631dd63b94b05d5fb285958260ca8eceabc31544af08eeaac0f0a3c705560585423b6ab01c28f1dad58062ee8ee8abff57ec77555d1820e01f2ab3d5d12acd57f61638324abf7176477455f9a9563b8a229c56108a557de0368819236a22d400c84f086c3026c1b055f59db257ce1ee8ed0abe3026c04e8ed91dca155ca0849a984d647748e98003135157be369855323fa484c24e95ed803203aaaf5d5e72bd30a6c70555e7821a0c0caf2c4bd1c6d509e28c9426abc708042ad8071022e504418c932b014a137c99485930e6a1d7aaf0c54b0a8a3b9477380a5252d577e17a806d236a205c8d88215043623cc1628ed90ea20f4c1ee871107b24ef2aeec1f503da3bac3168ed0abb723cc46255d99da6046c0f3932b1dbd4d6e001801126b549b69368ece909707940f18ecf1da24f7c1f8884aaacf559c70555d78d023ba2aeac4231dbd574e76d956785f2043425e8e371dae1d9c2a282831daa010c03e87ff100221d44639567064d5746147829b1dae3b549cd95cf89763ba224ac1fd092a06340108ee9097612fc77389451c15125604c81fd00e6573476e95551c163ba476984bb03c63b9c08b829b0ab60a84a088ed5051e3b6c76c82c71dae0bd40848f250992125443655cd8336572e7059555897e3ba29dac319276a1d8aa70ced303c607a40f38ed11dd63b7c64f93f5033617542f68e0b1dd23b8c25f955523fa1feca70555587ba3b6442f95551dae09fc1428ed523eb47d476d5555a7ea17b41ee8ed91dc6327c0cd8e0b1dd212fc2ea85e70bde02840398d4d2aaa3bb499583db26f61e32aaad5551d5600249c3534381d63b8a489c3050a9212a425585d50bda1b347758ee90fa207d43a98f3f11e2244a976c6d3087a154c25152678baa17b477585970aaa1f440fa9266a3eb0864a114f97821a15243b3857d23ea0c927aac549020e1d9c9a192469d8b4cac3474eaf85c22c5a36dc6e10db52a2e267894e945328a475784bd21f528a625a84b91d8927765148a8b13ba183c53841c5838a3d5277bc5e50bd608aa778d2ed0faa1f7c5914a3787de28da541ca8305960b1c77b4a839de20b247cb4a1d9a72108c69e4a1b943629ea505ca21141604f450e41b38c8206ca53eca7d15053dfeae58f7f0a1e3b9aae5c5110a163b92967c107259e52eaae4c1e50bba05eaae3c5450d1212ec2bf55c58a9256f2a35c0fb28d5570e02c8168ab0701743c887932b05570628594bb0e2622fc45884eeab7f01840b45583888e560aa5dc50b2975) (q (ReplayFast.packedGroup 6 0x3b4c4a58ee7183a0784b378eeb0d0a491c3fe88011086231ca9d4c1d82163b4a131c6cd0d3e3b8c1318e0b09ae3b4c34f8ee312963b9c1148ed701e6037c25584af27b20094222844f0baa3b9429b8095013a50bc0c28ecf24623b7c0fc82011da218e4775861b1839098eb3482291dae0c041318edf238a5942b34c6cd0d3e3b8c07996692ce74d447705669808a59a2b33c07d0012127234fd6670d3d59c625a93248d3f252c773869f1d9e3b4c0ff8eeb0d0a3ba434a84bb0bb229740c28c38accf252c77385450d3e3b3c0fb8ed1013207841148ed700da3b4c08581fd1dbe0c0490091fd03fe3bac07980f109663ba42ec84a11d561b343b08eec8d3f3ba4769894b1dce078408586890d3e20c441588c710824a9cae3469f84523b5cae4869f2ccd494614e8edca4670dd44b0494b9296382c76982291dae0a8476d82f50212252c70584df04523b5c9198eeb2ce659c404c800f1da207dc0fc8ecf1dbe49441ba9676a46748cc0ff8ecea46707ec76882011dbe08a476b8375246659de4169676ace71544b398ee2acef3b7c1148ed71296382c14d89611da959c64a58e0b05363b541148ed700da078440a881722c646ecb3b96711d9d59de1148ed703fa3b7c1518edd06da2602b38c94b1c160a6c76a82291dae01b40f09251281607e476f940f2cad49464a58e0b04523b5c0f0817518af0dc4b2b494b84523b5c03681e112963b7c0fe81f904023b4c7678ed128163bac081809918ae494477196732ce2458c98c891b1dba175414f89571db63b8417a804523b559c64a58edf04023bac0fe8ecf03f2502c769810318ae494477196731da202641148ed700da07843fe92451daa59c440a56738aaa153477696791dc959c61148ed705ea59c2928c94b1dbe07e476880991da6040c1008eeb03fa3b3ca0582291dae07842a885e1115226bc8b18edb0ffa4914b3a4c57896613642698ee11dc6011462b88a8929708a476b81e1060259cc76781f703fe3b447758ed30132040c4a58edb2cee59f441e9250acfb08a476b806d03c2512447b8ee50aaa15447768ee32cf7134cb3cc44d129d59de210966b853e3b724a5d6731d9e3b4c08181ff1dd6078421192512ce63b3c769810303ee3b4404c81ff1dd608a476b830100da078441f883d1086481c47b91992cd615443668eed12963b8ab39c2291dae0dd41808ed3020627cc9aa9672aceb0a5476a56739daa59c614a8edaa38b4714923566984523b5c03681e123b6026476881f703f259a2b37c2291dae07840ff82011d9e59b6a898edeacd7033406b82291dae07842aa8eeb03fe0804b34d26d1dbd599e1ba8edea8974cc4283494b819a035c1148ed703c203cc327854d1dca1134a7a926d03ee512c4a587111db2086c1584229845258f2928d251042108a6114966582123b4a114d65f045259862128ed2845308a443887fb2cc949463418ee8845359841148ee305063b5437591271db20bcc9284229acce209c34f8edf05ee0c8c14182c505ee599c45788852cc207840788ed52cba0b1c1b78ed91d9e08a489382c303fe1b3437287111dd63bb43e894d28d3f07840fe81f904023b3ca05869f1dd5599e3fb9665acca581a792c2f3058e3c92b32c28905063b6c76a9663820a4912b30c2831daa58f41478e0b00860dac0f0810500f61fdc44288272ca23b7cb2e965f851a3b72b28c1fd03f25944767565d883e0bdc204565b85063b52b2cc0431da9595e1518edcacab23c44515653851a3b5ab28d1d71da1593e1428edcac9b4614b25c5db1dd159262b384b0a9570bfc77682f31db61b94a55564783fa0652b22c27d1da948d60839234ac1b0a3c14482830dca382c76d8ed52c723b8cb0683170ec158e602186e50ad6159c9a896391dc21c4426195d10fee485444793f91db227547728f7f2c87150cb20c43f09dd58fe3b3963d85123b6ab1cc3170ace1d72a07c36f042e0c0413288552426458c900800f02e94c361458edc90df21bc11d4913a61a05ea3a9ceed0ece152408686cd05e203d42ea84a512263b3c03581f12c763b5c18786f11db2516447987510ea61c4c3e88ee51dd658e4a07563b83e201ac1ba911d2402483c909801504d944760078011223945ce3b3810d05e20c541888ed71db257ac76a84c922e657f2489c4a71225537e04d821b29bd58e61538e0f0baa17b43328ecf0d9a18b476896371db60bc40709639229e3b9ab1bc2f106120c2c76b8edf04360dd4b1b5639821a4612b1bc26d105a52ca83bc76720ed383e77680f501c215242a985550a9e3b9c7718eeb1dca129c25296370d52383c3328596ac6f12948bc8665229d58d63b38ee709be165ab18c1e503ce3b3c1c68ede97f30e340ca813117f158be10c82fb04cd58b68e1807ca957045470580431da6046477380f901c20794b168ed72956150c2a2962f1dca3b8c13d94f506d6175403d91c502f552ae07c81151c1604647738ed32c5a3b5c0f280430136038c0708d4d2c6a3b8cb18827b06d601ec49d87f705fa209c76f817b070e0e3c2ea94aaac6b3b4c08a8e0b03ca026c03481191dce03e425e91890bc24d9477587f70ff623dc8e682ff1dbe58ce98b8eecac6303e408a8e0b02323b9c769803903ca01a407184ab096212cc2ea8ee926ca1a243fb87fd0ff6209c42191cd02f6384c76f836b083a) (ReplayFast.packedGroup 6 0x33c920828f1c164ddc94d81ef1dd6156c77395d58512574a9bbc1052c794a6e6a682d5051e382c776855300de02643af5241ac0e00bc014822901ee03e46a68133026200d413d82d51dda154c037812f1da2026406786ef0ebf392c8ed46ef83c63b4a067c2f10ebe3bb401a80cf0dde1b9413d46ef868a0dac3af8eed0dde033c0658d4d05123b6c17982f71db23b7c391838d071e1e3476781371da2581c8fd8e4b8086596a5dac037006a392c37b8721068a2ed28f8c043248205d25dacbb52c91471e014802f022e4a6a3afc75f019d214e375827a8ddf033c3778eed0ebf0be4b1e46f59df63b92377c0cf05e2047401a86ef0aba159c2b485631dce3b8c7758ee50dea09ec1b595cf0ebe3b3c2f092eb22ca50b23afc035019e0bc437a827b1a9a04bc0998393071a3b7c9bb95d48deb1b9406746ef819e0bc48e342d58dde1bd2067c2f11dae0c0c77680cf0ebe3b5c17d8ed906023b7c1ee8037005e00a40108349019e0c0c77680350452353439182d51dd60f4c2d8908b0bde04e21e9d1f10b6a19f216aced705f63b641818eed0e4a3b9438883011dbe0f7476882f51db608a401782f1019e586c70580291da6214c77380d701a6047401b86850c363bec41b883b0ff622d444684f10cba002422085d51dc650542598c8a819f3b5c1818eed0ac63b942b38ee3088215a4775802905f63b6417a8edb06023b7c06b80d1019e047401b8021005e0d241ee83d31da2186c77d8837107622d4278871105aa3b5410b87ef00860a84705485386063bb4114855d10a558d625986810a8e3074463888d0af214242fd86192bfe19728cfd3d91c161a042a38c1d099e3b848cf95ff0fee200447588c70cba24d430c85090bf558564ea8ed8abff07a476955f580d2151c60e92010ff6467a8a5c1e92295578e035806d2c2a3b3aaecc5490aa6153c7738ee31dca029448f55d585fa3b62ae2ced31dba079473781751dbe0dac544555983e201ac60e87f7001e23dc18082f72c7a3b5aa9dc0432c8954e62a483052401535e0368ed901361fdc47b929f9dbe49460f38ed2a463154c369849ca39722344538ee109661a2460e91cb1dc601bc2a295c7087a535c3b3849d0bb23bb43668eeb13aa4c5c76c8edf0136079c90ec4232a71472e2598689183a472c775854703d224cc2bc87670a123bb42fd86e30c3253d42ea865ca3973b8434484d72396382c77680450ece57128e5c4b30d1230742b5856700ee0c6c26b86e326a2382c08d8ee1233e1ff44008843118e46c405295d92656575410851b1983a15ac7728f7f0a8615e28c2ced7042e3b8c07588592426229c8c295ff0ada3b9c7748c1d1dae3b8c10b80eb10b2231c76995c70ece58128c2c55306061b4c03684a30942004c8c28eeb0ada573c77351859da607a49008fdb821258127c2c30d2439322e081807c9373107460e8ed303d2472c91a496385fe322a4a2c94512970a2476b49458542382c3668545183a01bc11486d31dda15a4186875d262e1c4476f894523ca03dc76c80a104363e147684945860201cc76781f1255e59aa34fc09b058e46c22b6d60505363b5408b855b010a3b8c76981092c220a3c1518ed71dba10942b68eed2bc63b7c2cb81e7243219fca9b88548adb3b4c2128217021201c411480eb10aa484c42188711e4a0c9c76c9635282219fc76f81e7042102167698071045215940428037004a0a8476d856d0546251476e81a11dd210942f68be1032915b61508edb2c223b4c084844d1dca02742228ee1089e00dc1148d4d1dce14dc7bf85431dd21a242608579137222f447b81e51d9e4c4c2f6922503290216636808504c71bac76b408598da3b4c1318ee7010a1b8c776830318da1b342b284a90baa17b476781e5052e3b7c60e8361230a57d2042c2631dce3b4c2b284a90bda3b3c0f285e50baa31b436680711a9a15242a18eed1dca1bcc05282971dbe4cac0428348852f0dd44b1955884c7159425485ed04c6253c7764269a376270a131ced31d9e079414b422983c208a476b894b1dce3074131953b1c163b4c1348eeb03fe08040fd8ecf1dbe3b44a05830106ea02648f0856d246109a64a58ee72a76382c76986850a8e30741148ed700da07841348ecf03fa07dc76f8ed10602026440a88432ced09a64a58ee70a8e3b4c13184b3183a1a7c77182291dae03cc13481f91dbe0c041ba929f0d9a12bc9ec85d51dca02747ed4269aa76382c1148ed72c9a0bd476d925104523b5c13184b32a76382cb2682f51db60a4c76a82171da2252c7738ed30d0a151c34f8ee303c203cc1b89319105e20c48dd888d04d21b3425793d90baa3b9430d865cac9b3b444a58ee70a8e3074b26553b84c6252c7739279898e3ba2131c94b1dce307413185471dd649e4b378e0aa4f33ba41148ed712963b9c13185471dd6080476f81ff1d9e0dd476981fb281630743449231aca249e2131c94b1dce078476982631dbe07f40fc82011d9e502c77586851dd2176c0bb8831118e237c49987dd0c29098e4a58ee7183a098c9188e0b2a763b4c1148ed700da0784180881510864a7c76781ff1dd61a14b3bd651042159a60128094aca3108c21092511db54a7e1148ed712963b9c60e953b03c20c0494f553b92963b9c60e82291dae02640678ed103ee07e40fd8ecf1dbe3bacb25963aa463))) (q (ReplayFast.packedGroup 6 0x1c442f692fb23ea43a47a04409825e3b440f1863303da3b943908eed005e00a4114817f01ee03e42048ed700da0264067811d006e205440b883911e612543aa8711289518ce0c98ee303da3b940bf812f1da2026409880cf006e1b34a7a84ab22f64d4426984d71dd63b8477395f51c1512560978ed103c60264067802f005208a40bf80f701f2102476b806d1032231c0c98ee303da3b943908eed026200dc24a86cd0e8e53d4255917b0966134c77589331dcd12562048ed700da04bc7688099019e00bc014822902fe03dc07c88151072064c77181ed1dca04cc098811d006e35341b08ed9035e186428387270f1a17c437384b0832707b477287211dda00bc014822902fe03dc07c81931dbe102476b806d025e3b4404c8133019e047401b86d30aa63b4c0f18815102e12549d091b5107223cc775863300321c4425187550cae06ba0f6c7211dda153c0178029045205fc07b80f908123b5c036812f1da2026409880cf023a1c8c77187e722f607b477547e78e423bb42a784e3005e00a4114817f01ee03e42048ed7025e3b4409980cf023a1f9c70a8eea8e471c8477684091dae1b4c525472182fe1d846a68229025e04c409981931dbe330c3908ee50d9a1bcc5258ee28e431c8439287230f19330e0bf81931dbe04cc0988d4d0db61d8a525c02f005208a40bf80f701f2064c76f84091dae04bc76880cf023a152c3f38eeb0dde1256036809923ba205ca76836b237612523f3c06d013207b2391c39112a1198e3eb865e83db07bc40a88391df505fe0bf81ed1c16040c76941ed9fb63b4a0bfc12f1da21bbc2a084091dae01b40978ed10132033c40a8817240220e48dd91fd03da3bb40bf855f0aae3b8c77386d32bda1504ae7849c82ff04bc7688099019e15042048ed700da205441c81ed1dda48048fe88172376038c0c98edf023a00847728efb1dd615942ad8ee31dce1b4c2209261093a382c259849502fe02520f6c11d0e45064e0978ed1023a064c331883903da1c8e2b485630dea3baa0f6c6631072064c24c812f1da207b41ff84091dae02640998131019e00d41148d4d0fce1b343798ee314963b6420587230e221c947758ee50aa2186cafb4a4b83da033c08e803704360d8426481af0a96214430c8ee5240e141c38882b08e47102c39187250f1a1eccada85ef0cf91f9e3b081928c67141c280863f0c65198e0c98499025e3b440f684091dae01b404c81330262033c01b8029005e08a46a687fd102a150407b87e71dd6198c2a285431dc63b942f686f329e9198e01b81310266064c3fe812f1da207b404c80cf08123b5c0368499102a00bc01482290a8203dc42a83ff006a198c771854b1dca1d8436684c91db21c9420546639a9a198a3f3cd4d0a8e154477186638de6588ca624499805200bc11480f9183a03dc2ae8ee6832704bc76884091dae00a401782291dda064c07c8c1d01ee3b9c2ac855b0aae3b8c7758ee50c3657eca2896550cc5064e776812f1da207b42048ed700da026406787e710c2205490088f123fa064c2ea84991dc61b4c4c3d4db094512662ea812f1da207b401b8029005e08a42f68eeb1dd21f443318f3f0c32186c7738ee526b243a42fd4193825e3b4404c80cf03da102476b806d10c2206445a881711e600dc0c98eeb09321b4c77194f5095a587477284cf1dce186c4a98ee089331f4406794d30e2212620c9c4091dae04bc768809903da218401b93531dc61b4c0c989431db9064e2048ed70da601b40978ed10132033c0f692010ff647f44c3819303365734b338e0a930f102476b86d3025e3b4404c80cf03da261a430c131025e15542a9854f1dd63b8c772917b29e91f9e77684091dae01b40978037005200bc11486cd0fce1ecc24c88610a8215542a485531dd63b9c771867b225e4bea430c7110d9a3bb476881ed07fe02640678037004200a440b881511e620e43aa87d11dd62184aba87cb289d21860f6811d04524cc433e4499825e3b440f683ff08123b5c0368131019e00d424c47e78d9a3bb40978ed103da0ffc2048ed700da04cc09880cf006a35343c686a90933102c76c821b09320ac43898ee506c21bc6098812f006e00a401782290a8215542a485530a023bac7738ee321d245ec97d44998132033c08e8861240e20e440881af0aa6153c30c8ee322f23b92205d4d90585102692082770de23b8c920838d1dbe06240978ed1026600a40178229081203e460e80f71dce155c2ae855b1dca18e47768eeb0c361f44afd8cc288131bc4771806f025e3b44920838d1dbe07b41c08edd06d60264067840b1dce151440b888b0812107c76d827d050e573c76a8e0b00864962204c1ed019e1022205c12f1da249041b5838d1dbe0e0476e86f11dc6102c776806f03da05fc0c48099019e00a401782290aba3b4c07b84210232045ca918e0b149e292c24c84972495102e03781ed0132033c014802f0452154c40b8815111623c493e8ee7081603dc08c8ed327223b6a205cee70aa607b406785570ab63b94775861b0fa2102c3f3865ea4fb0a3caea8e0a8de304bc7689241071a3b7c09881331a9a0e4c3c68189006e1bc4b2494f509623bb477285590aca3b9c77586392c7e186c93e5241826604c401a8d4d04f6490477186f98de21be43c652419a9a04cc098803504f60b54776812f1da2) (q (ReplayFast.packedGroup 6 0x1ac067881723761be476d872101d61bc470546f982fe3b3c1318ed70d3e0dc476e807f1dc6154c0f580cf013201ac40b91bb0da60a44a6a8ed48d3f01fc771855302fe3b3c0f580cf0132098c76b86d323b90e1603f8ee302fe3b3c08e8029005e08a407c8c1d01ee3b9c2ad85571dd63c8c7724263850206a41c2869f02fe3b3c13183151dbe03641364263813205fc76781eb019e06a41c2869f00fe3b8c08e803504f60dac131469f80fe3b8c0bf8029005e00d411485410aa615447768eeb062e09ec07b8345027216d4217c5b118e90e16140817f1d9e07ac04c807f1dc601ac06786e51dda0a3c2a982831c1623dc76a87f724890a2e3728eec85035994b1e426d80fe3b8c0bf8ecf013207ac08e80cf04c75804907417982fe3b3c06cc36f2cbd01fe136826302fe3b3c430817f1d9e05e41ba8edf019e09b4366838504ea0dac11483711dba01fc76d842f083501fe0bf8ecf01b2382c1c2826d0d9a033c08e80372cca0a042b3919922c605dc2ea84a909664d6c03f4281819e59941c2826d0d9a0d8476c817f1d9e05e41ba8edf1dda0a0442e95de850309b437386dd1dda00dc0108029005e00d46a687671dce422cb0e427586160c4476d8ed92cca0d8206cc17902fe3b3c3f3817f1d9e3b4c0f2838504da01ac067822904ea471c7738c1d0df23b5c37b828b05020a1c7768edd1daa3b6cb1f84250d3e0364489ced910bb0264af946f982fe3b3c62b817884eb1b34185827506223b6c76b8ed92cca537a1c2c3851c1605e40bf8ecf0df21f9e76f837506de4c3476b46f9870a382c2a0826d006e00a401782290df203dca0883191c1e3bb489e95da8df3024408b80851dce151c7754385870a033406a854104da1b340bf8ecf019e047401b9247096612a42ea86f902ed0e1606a817f1d9e04743fb882702ee17543f383851dcd1f9e01b8541023a03540bf8ecf0fee209c0bb85d509a612a2319c17f1d9e00a40178229210e046476f927506ea3b5a136c03704da12ac42e817f1d9e218431947558ece58ca2bdc045183a4b3c2bd8ee50a1252b2319c03704da12c40bf86331c16307425584b30baa3b3c08e8727a38a05da319c0370e4e09b60bf8ecf019e04742a085650abe15647758ee51dce07cc04e8c1d114205fc76785652c963baa0bcc17f1d9e033c08e81790a8215942af85591dd63b9477381f3013a3074b25920e82f305fc76780cf006e08a43aa84a909561754366826d1dce05e470591c71da6079413a89131dad05e63198edb2cca00dc3aa84ab0d9a12a406781790df3458c8cc82628c6709b477380370eaa12ac2548029005e08a43198119123e3e148f28e0e84db00dc3aa84ab0d9a12a40678c1d0df23bac77480851c16270c0bc84c71db620bc8b187e723761ff476b807d000e09b24e1c0370eaa12a4774817922c6131c3fe8a4a8df3307401b875509561b3425485b10baa05fc76780cf023a35340f98547241e026488e8ed11dae04d437c475589661d548b187fd176a382c4e18ed70fce3b6c525d665248d1f9e01782291a9a18cc184891f2bb21f9c77349c3976a382c3aa91630ffa20bc8dd84b3019e270c5258edb019a18ca5dac7551062231c25984d509a23b4c7738ee11dd21a248d891cb2c09292e25980cf1287250c03e49c3a756250e00382648eab05fc767875510c30794769485d89a63b9a0bcc17f1d9e04742ea81788eab05fc767811d02e918ce0bf8ecf00d6033c08e80370c660c2418583071dae3b7c76c81f101361d549008c1d1dce134c25484ab0baa1b34a54882d905a270a319c17f1d9e033c08e8037005200bc1148d4d01ee586c07c8e0b1da607940ba91e122c6026400187fd1da201f409a81370c651f9e2a18eed1dca1bdc5da875c8eab20ac909817d25aa270a391c5650abe3bac30d8ee48ddf09ec258836b0baa52ca204c8372426086c0c9c37504c905fe0bf81931dda0c4c18c812f02620fa20c9c17f03263b6c18383091db23b5c377885108121b3426444098dde21440bf81931db60c2476b83071db2086c9a1817f03263b6c1848ed700da10240978ed10132033c37788611022307477380f5006e4b62377c12f1da205fc0c98edb060e3b641848ed70436102407a80cf023a00dc9038835056206bc38887130c32141c772419383263b5c0bf83151dbe0c3c76c86ef08463b4a377d66510ba596a0c9d665081205fc07a812f1da20264067803703263bac2aa86ef1c161c8477187230d9a1c9e26b84aa8e475994a7983611daa3b641888edf12865882390d6650da653ccab346ef881201b40978ed10132033c40b91bb0dde3b8c07586f1800e476a377c409025e3b4404c80cf02fe03d40998131006e353424a86338966452224ac07f24b21b340229672832700dc0c985490aa63b9c77185ed2c39064e12f806d2cca10240bf80f5025e3b4404c81330262033c01b8d4d102e21d48dd81931dbe12547058ed3125a1d9c773829b09be3b548a49184892b1024036812f1da20264067920102fe03d401b84951dc65554af744958bda12c425486cd096601fa0c9c0f506223b6410d80eb03263b8a204c12f0dde3b420f6d5551c6d064e6a685ed22be12c20bfced303263b8c0f68ee50e423bb40178029045205fc07b80f9025e3b4401b81e30c6610242aa85492bb21bc47758ee71db6) (ReplayFast.packedGroup 6 0x1fe067822900fe0c3494c40cf805200c400f8033014a3b942a58ee30dc6134c8ad402d819a035406b8029045201d403b8ed71dc64abc48c89f30a9600b41b58edf1dca491c72487fd083a033c421940b1da2084433f813880ff3b4c7058edb00fe150409b817f9dae05f63728760826f01fc06680d501ae08a448c89f306d63b7c724841d026e502c76881390cfe084498b817990861b348cc413981aa150433d89d30baa1864130891a826f150411480f7005235341ed80cf1dca152c77181370cf6274c2f285eb0c4a1bcc3c694a10e36530a09bcbef262e38ec37940cf92422fbc72e407f862e0c6476b89f31dbd00a6114802f005200dc0bf8ecf00fe3b8c09c8ed1019e15042a985510a9615147768eeb1dca3b9c31684ff12423b4c51e8587062e0c3418c8ed71db63b7c2b689f31c15033e0be81791dd604dc776827504da0a740bf8ecf019e04746158ed2826f01fc77181371dae1b4c0bc8eeb02fa09b414e817f1d9e033c430826282fb0a7409b8ed700fe3b8c0bf8ecf019e0a040be82d51dda1b4cb1d8edf06160c4476d8ed922e613247738859114e51449768ee5227e3b820bec0f5053a04dc76b81791dd601fc771817f1d9e04740648c1d2cca3b9c76d8633061a0c1c0be8eed1db220bc369826885ab0a7409b8ed702fe3b3c067811d06320c4c76f8ed903e20dd49464281853a04dc76b81791dd604e4768817f1d9e033c08e862d1dca027414082d51dda0c6476f81f124d50b5614081391da205e4775862d1dca186414e81371dae01fc771817f1d9e033c369963b0dfe3b7c38983111db10a0607a829d02f23bac0bf8ecf023a032460e96651dce3b6c319830d060e05f47768ed9105222c4140413782f23bac09b830f1db20c5c776809b019e0c2476d966502fe3b3c03583151dbe07c440c88b5050203d408e8229250a2282140c1391da201fc77186190c5a249c772413782f23bac09c8ed1026e04d40bf8ecf019e047401a8d4d04da0a741408eed05aa09d413d836b10c2483a140c281051e382c03f95d51dc50a7603f8ee302fe5804767428182f23bac136807f1dc605fc7678029005e08a4773855b1da603dc0f281171c1658040bc8eeb02723b4403f8ee302fe3b3c067811d1142204c04e84b91dca3b84316913e84db00a4017822901f2307407b855b1dcd05e614e8ed7050204e4768817907ba3b6404d826c82f30a7476b82811dbe0e1403f8ee3023a05fc767817925d620c4453882b053a3b5c0f985e102723b4409a806b019e00d490791cd00263b64251830f0d9a09d413d8eed07321f444f44385853a594a0bcc29d02f23b5a14ec29d07a63b6c03f8ee308123bb4369842b02fe3b3c0f985e1019e04741c2911d241d0a7676983d31db601fc77184091dda1b4c0bf8ecf019e0dc476e842f02060a72217c1f30bc2098a215c07f1dc605fc767811d060e0c2c76c8edf06ea20b49754409881209d609c8ed1006e09d2204c3d31db60c3424c826c853b0a7470543d3acca05fc76781f300fe3b8c2f081391da2033c01b82630da63bb413682758136027476c8ee50ac61c940dd850684db05fc76780cf03e601fc77185e1023a2282131d3a129d2128a09cc07f1dc605fc767806b019e02640f582631dae10ac76d826d2cca1b3409c8eeb0bc2154440c88a7130d04e634f8edf005e10ac76d8409005208a4b3283d304ea3bb41318ed702fe06a403f8ee31d9e00dc01081390a9657847728e0b1da624641b5925b0df104e6017842b1db6102401482292cca0f4c07b817f1d9e07ac04c81a900d6033c08e80370042204441a8349035e04e430c842e8d3f10ac76d82631dae05fc76783750d3d10ae13a8eed04c63b5c0bf8ecf03d6026403f8ee3019e0474014802f04520c3424c83d301ee586c08c8e0b1dce4abc2a28edd18d64784775836b06ea58ac76f43d384ea3bb40bf8ecf03d6026403f8ee300d6033c2a085630ad2157440c8ee51dd63b9c45383d284db09d4776817f1d9e07ac04c807f1dc601ac0678edb2cca1c8440c88a704da158c2b4855d1dca3bac77383d388821784ae7849a84db3b6c0bf8ecf04c63b5c13683751dbe0dac20481a9006e0084014802f04521be40bf8ecf1a9a08a40d4901b04ea3bb476d840904da0dac1318ed706ea3b7c1b88edd07a63bac017802901ee59940f580cf013201ac3908811106a0474a6187250de90f4e017802901ee00dc0108035298639249da842b0692422c1e983e68e4305fc76782631dae09b41ba8edf06d63b6c20482751dda06a403f8ee3006e0084014802f045215042a580f71dca530c39286f986922542136cedb0812098c76b807f1dc605fc767869f1dbe09b4af08e0b12323b4a136cedb2cca09b234fc4092cca098c76b826d00fe3b8c0bf8ecf005200bc11485410a8a03dc77381171c1627cc7694409acca09d477682631dae05fc0d4901b1d9e07ac03f8ee3019e047411480f506320c4c76f8ed906ea102413681af0aa2186477594870cf909d61318ed702fe3b3c0f5807f1dc6033c36985530df21c8476d96650d3e0dd413a8ede8e431be403f8ee304c63b5c369817f1d9e0c1c76c96012c6d1be603f8ee304c63b5c369817f1d9e0474014802f04521be407c8c1d01ee3b9c2ad85571dd6249477246f980fe3b8c2a982631dae05fc76781eb0132)))) (q (q (ReplayFast.packedGroup 6 0x1b4c7718559123e134c217c033095510aeace80432c59066eb128ece82eb0be490040859da60214767806b03ca066c7738c1d05420a3c14d82a31db63b5c76a8edd2c2210941b8898110aa484c8dd9163108621c40ba8499064e003c2b78816833758140be8eed09be02147678ed3022e15b4775855505363b540f2806b00e208a4b329611051e0a8c76b8edd06e22604a0792131dbe57c490040859dd2066c773817d1dda021426f811705463b742b68eeb0aaa10ac14d8ed50baa3b4c03882290d0610bc2ac82a11db61264422883d10ea23ac79286611db21f44a088ede885f066c2178ee689335994b07442b9da607a42b68eea833702147698d4d085607a40f381e31dd63b7c76885ed0bde3b8c4598ee50ac2212c31684ff07b652c2042ced3005208a40c7819b1dba021424c8ee31dce22cc772842b1da608a40f481e31dd63b442b096170c5a19d224cc085085f0a6c0be84df1daa3bb41479184810b00a411481951dd20e84769807109ae021477581e908563b9c2ac8be1084a5812215d605085e30742b5842b1dc6135c0428eeb0d2a151c76982a31dba1094108883d2c220c6c24c88f700da580a24cc09b0132269c76c8ed107ba10da215d6572b9e3b4c212854500de10bcb088c1d0856004c8e4442f9da61a24774442b9da610944598ee5005210ac770807100ae326c10a85452c2208a421791fd2426126c2ea819506d60a3c1328ed6885f30744208210885710f425a8ed311663b942a2806f2c223074774868908563b74212828f04223b5c420883d2bde23dca768eed01361b34b0a442b9da600a4114819b031e063490b85d506d63b7c24d88a311124e421c7c545096a4b121c3cee31dae0e1c76a82172c163bb4af380eb1c16484c4388ed31ee61094b2b438785ea01bc60e8541005208a4af58eed0ac615a47728eeb013a1104ae795ff102e23dc90091bb0fee47f424d960906d6250caf4437b85123ba4263856500d2353476d837b096217542f68ef71d9e292c3fb88010ff6209c463838704f61bbc1b58ed102f603540f88edf0eaa15eca398ee0870f307418a830f062e3b7c76c8eed03e2026ca9c437b888a3b84022844d1dca3ba42638565183a01f496787671dda0c5c1bd437d9db60df476f838f01424e121bec37d070d0e4e76d80a3070e3b7c1c7d63106d6599401483412722221c44587fb23e608841c98ece870f3b74b18836b2cca01e4014838d071e0e1c767819d23e621d42158ed9129a08843fb882723ae57ca215cf252cb50e0e7cc8eea86f309fc76a87ff10ea1fdc90a842b1dbe0de47678381085d0de63fb921508563b7c13f8ed50ffe21d441380e31a9a07c4217836b07060de40bd85d50bba57e2217d1271db2276c769442b81c209fc76a837d04f6449c204c21528463b621e9d6650ff6491a1ccc4452cca15fc3b38a8b1dd905be7708045098e1d549678ee51002231c3ff88750fee209c26382f52cca08a42af93d929ea4d442ea8ee12c6a3bac2f68ecf070a3b7c3aa8327083a05bc1cc924302f50e6606a81eb0af63b420b7c0450fee474c3fc84c705ea5994034831106323b64776809b2366152447b956902de38921c2cecf03e249b21bdc801118e1fdc447854326a23b84a17843f252213bc9c18eec84eb12fc2628ee30cee3b82134c6a30d95098e02182f92cca38dc03e8ed70fee01d490a822905f24fe471b8ed928623b5a0bec17d2ca609d476d817d1da6599403682f505460a647058ed5042e3ba492287f70ffa48548e9884304ce098c3668edf262e508c7758ed904d20a764ea8ee484c7079c211868b042105fe0f3813882fb3b7413a8edb0aba3b4c212817f1dae05f414e417f82fe137c0d38ed31dba09d476d8e0b2cca3ba425992470fee474c44e838509b23b842698ee3087a1574014822904c63b3c039818d031e0dac2ea91b309363b6406a80cf06f505fe13a817e86f70bd4212966506f63b84022928106e50dee17a966506d64d5476a82230052018c64d803b1dca1114771854b2c3e26a2131c371123105fe2ae8edd02fe045c0be8ed71db63b4c212802904523ba40d382631db20dec8d9945b06d658a2131c17f022e3ba42ae8e0b02fa3b5c76d80e10ec21b343718ee3097e2f242a58ee50e4a4fea0bec0e102f905fe76e8edb0aba08a47748385073203dc0518ed904c605fa1cccee900e201cc03b8e0b03463b8c25f895884c73b7477483850aba098cb30837b85ea59941bd4385acca0bc418c8313062e3b7c76c8ed706da107c8d9837ba426474c43887f706460b1c76a829b1c16491c26284bf1dc23b8c184c44515150a7676d9665045201d418b86e528620dea13ac55d023209d436682a10dca1b8c7058ed71dc61c142c9829f1dba3ba425f829d1dc21464772854b08821274453880101020b5614a9658853b011421e82291aee020476787f700e6227403f80cf09390a062c986450b2d09d62ae914684db485413a826d1db109d62a7963d013a599413a9127071a578c76788f703d657ca13ac89d013a08a46a686cd0dd61b7c3748ee300de110425188f70baa2fe4a81426d8e2658f49fc965a84d307a4a244263ac3e132209cc423042101fe08c8f84805b3b4c70580cd01aa035c03f8075005a3b5c76d92af1dba04e476f962b06d6215a09cc0cd01aa01d409bd5131dad) (q (ReplayFast.packedGroup 6 0x3b5c17a9665010a382c04483851dbe07b47718077019e4caa14ec0ef00ea3b5c17a9665010a382c04483851dbe07b477180770452151c2aa854d1dce3bb4772831923d102260f68ee3005208a4044829d031d02260f68ee3005208a40448195053b17b477585470aaa09b477342398da609b20f6c2391dce07b4136c17d1dd907b60428e0b01de01d476b82f52cca07b211cc48f01de01d476b82f5010a382cb3282292bce0e1c25e85451dda1fac36682391db2028c18980f700e63b3c430826d013a0a72136c069249508e603a8ed7010a382c07782f50a8a599425e87eb0d9a579c776848f070e086c11c8edf0ec60f4c388885f0561098e31281bc847301d476b821b013615140428e0b097a03bc17a966500d2492c2a280851c1612f407780751dae0bd4b328f6103e23b3c07780751dae0bd4b32836b06da0b5a03ac0ef063602147058075062e3bb41318ee70472574c771423984c608e4773426380ea03bc13184b3061e3b6404d83151dbe0c5c77682f12cca021470584d309b23b8c7708553008a494492c426380ea0c3c76c83151dbe0c5c77680ef04c63b8c37593d904da3b92131c075061e3b6404d83151dbe0c5c77682f101de59940428e0b00d2154c13185071dca509c2238519227e1c449d684872bba018c40b8ed510c64fe2283c075062a3b7c1878ed9062e3bb4077826dacca0c6c389828d05063b7420f951e84c701d418a8edf061e3b6417880ef010a382c7708045097259940428e0b051a0a0c03e8edd1daa1ffc20f82c71c9901d603a82290a0e3b9c8f48ee504da098c771426d8a0e3b9c03a82290ab203dc01986eb09a64d62131c5071dce01d4114826d1dd6156ca188ed902fa3bb4389817d1dda156c07780851c165554131965a84db021470595550a9602742838ee701de59940428e0b02fa3bb417c826d1c964962136c0851c1607d476f826d0bbf1fdc923456f858a0c92283c2391dc603bc18d80851c16574cb068eec847303bcb3280851c161bac141837b1daa3bac021854704723bb43b3869e847303bc0428e0b050658e476a4125808a130c96740ef84723b9c76d80ef00ee0494114829505123b5476b85070fee474cb1794d51db23bb42b391e48a0f0214705804324f2574211ccedb051208e476b442b8e0650da11cc0ef0ab205f4776822900ee479476c82ff024a086c0428e0b052a099c76a91d300861fdc1b98ed281df252c11c80ef1dc6021470585071dca15b477084b91dc603bc11c85071dca15b4770843d02fa10ac776456d89b25432283cee3047205f47768441069a10ae9cd9674869b0214ae542399dc6049477382391dca02147059261114e200425e8c1d248d0b5ea708edc84733b9c0778229014a49d476b8ee3024a08e477682d724b63b6216bc545010a382c25e8c1d1d2508e6181823881df3b8c09280ee847302147058c1d2bc903be07a80ef01d202147058229052a0a2476a8ed7008608e477694d510b2474c45387f704763b9c94c85571dd63b94afd9450847712f4ae84239810a382c0218029045205f42b48ee71dd6307479384bd2c120dac2154125810a382c014822905123b5c14f82951dba3b5402185070ada3b8c36986d50da21a2c776817d24523b9c1628c1d097a15144a2823b2ba23bac3fb87f9113a474c447884904720d3416b85631dca0274220942d26ce177c2f0960910361ddc1b5890b024a46cc36f42d78da63bb418686cd1a9a1d74388873724421f3c16b8ed88adb141c14f86cd0ada3b9c26992690cee3d949ec853d28c2387a2b6c507010a382c14a8ed500860a2476b86cd0ada15042b2855f0ace3bac7728eed060615bc2bd8ee1088a12b493c809d183a02147058d4d24b207cc0f781f51d9e3b4476f85f10bd2575c1ed85cd1f521e3428486c3090515ee2b584c31efe4b3c21f95d10e861fdc44784ee8adb01dc0428e0b052a3b5402182891dae085c14f8edd0d9a00a4114935123ca3b8476c84c301360becae887f723a64864132945b1dbe0dac767830b032a17b4217856d1dd5141e14a8ed5053e0a2476b86cd04521f341b4857b06520cac2838ee70d163b8c374807726a210bc07b8ee10e1602947bf853712f2273c11b89888dd3021470580690a8215942af85671dd63b94776809d060626e2345c2891dae0ca42838ee7083a021470582951daa010c25e89452ba23bac3fe8843246a3b4a2bdc7cd0f92021470582951daa010c14f8edd05123b5c34580f50a82141c7738c1d06620b1417682a70af63b8c36986d50da212f44a28eed2ba208ec77585630fee1fe4772889d111e212404e8441285a08e49b385df0bc20d3440d87771216049436fc7170c3613c22bdcee7183a15040428e0b0aca159c7758eed1dd2010c3b2857a8d3f15ec774468b8d163b9c60e87cd0f92021470582951daa010c1448ed70d9a08a434f8ee300ee4d448f28ee11db20bb426182fb066248a4ae8830b1dda1524a6b469f8d163b9c3e687c9010a382c14a8ed500860a2476b86cd04521b4c25e89451dda574477592290fee0bb444e91e513aa01cc7728ecf0bc250b2345c2891dae05f477682810da618ce2698ee28af7131c34095ba8adf15942af8eeb1dca02742b6c4cf1dc2021470595ff2be908ee10b80432ba208ec42687fe885f01dc21780f68a0f1b34114817d1dda) (ReplayFast.packedGroup 6 0x1a403a80f90022476a014c0851c16011404440119dbe00647678003001e00440148ed501121fdc41391d303263b5c13f8e6f1db9022603a80f9010a01ec705402980323b7c03a80f9010a382c01483851dad00a676f80851c16003c00c8ecf03e201d407c80d923e100660bc80cf23a601d400c81191dce022407c80e301c202147058d4d00520dac3db80ef1dae0cb48d98ed9068205f41818eed1c721e344e585e91dc505f60778ed7019e474c014836b23663b6403a801901121edc0bc8ed301f20214705806926aa099476a8011052223dc70e81e32be505e603a801902323b9c04485450a8e5894771416f8d0a1982077c289003100a601480ef1dad00a61148029031a033c475807500323b4c08c8ee70112175407c80e1010a382c0b78ee30bda3ba40d38eeb03d23cfc1e482910836020c76a8edf080a100c9aa416f819e227403a80191da6046477380890baa03e40428e0b005212f42a28eab285a12847768ee50d9a275476c82fb102607a4a70838281df08a4014818d010a006414281a6819f1fdc03a801902323b9c07c8085033e382a00ccee91db6033c76b82f5010a382c03a80f901de131c773801902f209d2077c0851c163b6c1e988410033022400c8ee30bda3bac7748edb00ea03e476981e90d0612641088edd083a108c76f837f1511006676d80cf1dae0bd404485d501de1fdc44e91d3069a05bc11c82670032127a0b7c085023601d2077c0851c1601d407c8ee9097e491a067c08900ea03e406d80851c1600a411480ef031a1edc1c580cf0fee0882067cedb01de22141148029031a0e0476e838d1dbe0dac06740ef811201d40708d4d030e03bc77185e90be208ac42940ef80ea03e40428e0b01de1fdc922965a81df022476d85d500ea03e40428e0b113a03bcae6827f1dd23b5492283790d9a12842a9828a81df02240c38edb0baa03bc775816f05f20bcc77696271db105be76d921500ea03840b786cd0506449c13d84091da905be2a8889d00ea03e40428e0b00d2128c00995ff11ed03be04280291f31033eb2e96311da502260428e0b005208a40c78195267a01d60428e0b01de07b477180cf1dce01d42b285671dd63bb477484c70d023d5203ac1ed1dc603bc03a8ed702fa022476781f11dbe08a40f58ed1014201dc0f98eeb26563bb40678ee70ece504476c82f52cca066c3fb87ff23a621d4a2d95fd1dba0a6476a408982de033c773808903da3b8c03b80ef00ea3b5c17a80851c1600a4114819506d6066c3fb91d3236609941358ed9000e1b3405194f525be03dc7728ee1062615ec776419b82de033c77381ed1dc6021470580ef2cca2cd49238ee109661114254416f819e3b9c0f68ee300ee021470580ef00ea3b5cb32822903363b7ca088ed902de1b3426491d3035f1fdc0cfd2f11dd105be0cd8edf02fa033c77381ed1dc6021470580ef00ea3b5cb32819f1d9e07cc7758ee9098e491c9a8816e833f17540678ee7011207b477180ef2cca021470585ed1dd23bac2638681233e0f4c77288c10af20e64a17419b82fa07b477181f103ea066a0bec0cf1dce02240f68ee300ee03bc03a8ed705ea02147059665005208a410d8ed9014605f4770804509862cd492c935b0fee1ffc04e80110d9a474c47588751dca53d4132855f06d6504407b8edf06260dd47768ecf1ee60634201819e82fb086c76c80a3019e3b9c04481ed1dc601dc07780751dae0bd40428e0b2cca01a4114844502fa480404e8ee50abe504407b8edf062606bc366875326b612cc8ab41af83da3b8c04e8ee50abe4d420bec21b1db2028c0678ee703da3b8c03b80ef045205f40d784ab282203dc2548edf06261d4a0d7c17d242607b4771855f1dca02740d784ad0d9a0c3a0d7c0851c1601a40779665011201d476b82f503da3b8c2af8ee5013a204441a85651dd6512443680cf1dce159c7768767064e107407a821b1db208a42ea829d1dbe106c1b583dd04ca3b4400a8723035d0a7607780751dae0bd4b3280851c1601a404481ed1dc6157c772809d103222342b28eeb019e3b9c2b38eed0fa23cfc774421b819e3b9c04481ed1dc603bc03a8ed705ea0214705966500d2026c10d836128b2480436688630ff62cd4770844502fa4f64a628ee51dda1c4c158417d810a382c07784b307a5033e0be829d03da3b8c06786cd1eca0e1c24a95ff1dd512562f69502819f033c7728eed03da3b8c2ac822900ee0e1c94f94111db21c4c03a8ed7043603bc17a84c910a2481c1584387819e3b9404e830f01de01d476b82f52cca033c772809d010a382c04481ed1dc6156424a86cd04ea3ba2187c08901de01d476b82f5010a382cb3280690de246d214ec1ed0c65033e0f68ee3053a07b477186cd09a63bb40678edf03da3b8c8ab808901de599403a8ed705ea1754b1d8ecf0ab20214705919911e2499a067c1ed1dc6156403b80851c1603bc03a8ed70452504476c84d327b21b342b684c91dc2474c02287f727561314774408983da3b8c0448ee7019e0c3c776854f1dca0a7626993d881130a7477580ef00ea3b5c17a9665010a382c04483851dbe07b477180770a92150c7768ee5014a4caa187c22903da3b8c03b80cf1dda153c77291e90a8203bc03a8ed705ea59940428e0b01120e1476f94111c1e0b5e2699156819f0a7477580ef00ea))) (q (ReplayFast.packedGroup 6 0x187431280a10ad200741578a3d2b4d00760d487c300ee15ec30e801d07ee077c18c86250ad209e413b82af92420f749944279837231d213bc7790f261f0c3ca877d063215a433283dd265252b427f90ed2b4e17e408c8199087106a603b857b04021874312801d07ee077c09d81a907fe15a43a0864f03720f6c33e89d3262e52843d9951d26f61e349b8859b0b5a1a5c08c858d08723c040c9873304f209dc3eb8c55195231ec1d68ce084ef04ec3eb87030fba33bc6328c8704ee32ea13cc13b04f20abc63c8c51194a337c1d6c45d11c90abe1578379984630c422f8c68855f0e843ea813b055e2c5465b83c11c622d9a157c7d502760abc641946f14d50abe2e188cf119223fc49c922f0ed61f4a13ccced18c632146898cb904ef187c22f8cb084b70cbc21c41b58f76462a03bc9f90e064c5a00ec2010c3a18942b48e4907e206e40da81df0cfa1edc12d801d00e601dc8418277075a059a13bce49271650da12dd3170af639242b482010c3a18940dc867d0f6e0d0412d87c326f61e342f2861d0632080431280a11c9206e40da83dd07e2077c2b4867d13a615ec12d83410f8631c41bc951d291e03e433f87b70baa06fc2f385a50d2e4a5c08c858d121e3c04388873704f200ec01e805f04ee1b341b5839b0e060f4415784a30a7e3bcc541891089473c3c7088f13070e3c421e8c4a307a218ca251cf0b0a7e3bd21e8c5070946389c7fb83d12009128e74484a311c22892319d03f1cd641049a3903a855f0abc319925709460b246728cdd268e410a319ce69206a40dc9a39038855f0b2c10c80ab24560aba283c5070156201c4019213242a18cc92b8f93055d18ce7ca959d1f3514fe0f291cf02f509e613c94dd092a0e6a12dc3190402187431281b913a639242b4867d07e2077c1ee81b50682028478086a91df21cbc3198a3d0a7e018464d82790466096c1db84948d1715148c4466183ca082a12dc7b706820e6c12d85e702ce1e5436d46338f6e3224a5684ff1a0a55ac876462587e2076a30ec6410c8e274a2bdc201063215a4995941101424cbcaa294670c82486a03ac54f00e9141e0538a831f2a0b347d044a3814e26847364499a6be12a224ac35f2835104e50b8a75027a28c2066c61111ae236c44e884109360354066820a8813154434185d90936564c308440589a64bd2201c54d0d0619721e9c4c507334f9c9088c8a87274be48e092e48717048440f438789720e021c2c54d283d0e0e0ed805903b10e069c3942c86ff04b486a437d876e09cc2098a9086f719ac34a85590be90de61db81870f6e09dc899839b0bf21dfc3c484a7188a021c0d24361a35e1d8c1f0434d825206f2196c05901810c3e9af84ac85f726f45cb8b7a85ab1cd4a7d42bb8ef2541a14ed1610d7508f611e83e0852300dc01281608517155c28f8502850b194466b427f99b6538c6764275827a1872136c1fb296909ae3c8898e847328a42618eb884571cf42c942298b4a11f2110c7952261086e39d86ca83db0fec9d741af8e6a1ca20cfc12325c1067658c819c8337080433d41938e6e0aec397417d84ae057c1b34179822602fa0bac73d160104de2a381f511ed03be094947681b304240ba40d7838e478a067c3f708690216085934e80eb10fca0b402d89d61d842b1872e8053147c06240198a46517a008c0191d9e00440148ed7005a01d476f82f706de593c76d407580523b5c00c8ecf010a382c008807501f2033c13e8ed5008652ac03d8ed90fee209c1ee8285065e502cae240cf810a00440678074805b02140088075005a033e76d811b05f209b2016c0291dae004400c8ecf00ea00b476c94ab2c8900b60168edf00523b5c00c8ecf010a382c03a80f907ba3b44a9d91fa805b01d408c8ee700523b5c00c8ecf010a382c00880d701a603e4a9d807b0fee5564a7f402980220c0417d8edf1db257cc00c8ecf00523b741b8801100ea0bd476d80851c1603e416a91fa8053004417a829f1db50046008808501de01d408d802d1dca3b4c0678ee300323b3c70580d91dae00a43fb882723a6134c8ab93d90baa1b349d4891a805b006476780850a9e153401640299da6036476b80191d9e021470580ef00ea046c00880cf1dc603e403d802909a60014770867712ae1b342ea919922c6246a06cd65b010a382c0778edb00ea03e492287f7242a03640448ed881b3036400880cf1dc61bac89340ef81b2004406a80191d9e01d407c80e1010a382c11481192bb23b9c776854701de3bac76b92af1dba58acb3640d980220dac06c8ed701aa0064767807501f2021442b8e0a81b30dac0678ee301aa0064767807501f2021470580d91daa03bc77392450fee209c0bd85d5250503be0678ee3010a382c2a385491dd63bb437b837a81b309f413f8ed3010a382c1c9837c819f006476780850a8a154c2a88ee7005b3bb40168eea8023006476788610021022610c9422802300440448ed7019e01d407c80851c1601a43af40898022006476780cf10c2022476d80191d9e01d407c80e3010a382c03488f72402476c4d787f72426001c2ea924704ce12cc24b86cd095e3b8a044c0110112033e04d89128113006476780751da6079408c8ee701f20214705806911ee06ba008c0191d9e01d407c80851c163b7c0f88137010a382c72580191d9e3b7c0f880851c16) (q (ReplayFast.packedGroup 6 0x336e590937899873e0c157802a996354aca4c4c578fba315a651c73d23dd16de01a85b697af30c43f28bd697bb31443f28bdc986f186c61b40c7818e524c02d826895732aa411b8ab899131e34590c071256d05160a282bd80e20af23dac4710b5912c62f887b5096126ae03881591641063e093818e873f1a741cf496b887a119a4b3c43d27351bd6864906f0da6436a1b3c3f70871084e4b58366841b1cdc39540c984260324106407180e2259a169c4610d321bd2039c0a905a501c64d5807300e254d263dd1d30fee4eaa63bc12318d531c62a2849a98d718640d6496b8f1617424b3c9670fae25aa4ffc59d0f4e1a6423091bc935726ac3ed89fe98d30dc483049ff93561f944ff49498d32125c35c93e5129126ce83a8fb306da3e7a4d5c9ab1365319e09d85d293571f5c4d54c3d80c230f2632c3df0f19315e3ef8c4a988f0f2412d4c2b85065682611c64b0ba530863c89425211530763c988e90b8e204a60dc7d526dd305e4af87f50c8a4aca608c7c708712fce3e890ea97db02a4008486990d22fcc2ff8bec97f71f5463046298c5215846444bf994121f5c4feca0313f928265018a0897c3150c2868579245a02ba5e4c06f0aa647fa5dac5bd08112e5e5cb842108463e8a5cbcfab084a3e925c9c7d50fba32122dac5b50b6600ea5c6c1e525f12e2e3ed8cd6971315243b3857e96f70fd421c47578eae187a5b0c9a52b7e1b2a599c53127312c663038a80960f44ac6808cd50bfa32da580ccf1199a19546894a9190c23c741b94a8b8e6e1ac415c872a847b08f41f44a838ac64e2253ac0a31c5129c604c92029497176c3f34a459842319c2308c769463037c07985968ca3194c3288c3e94531e4c9694a258c1a182c5834a198fae2aba50bcc650bfe33624fcca19027a28ca4facaed0fae2ba24f4c54920ed278e386943693a71774a1649cfa2ca1f9a1b9c04106e5092e1fc824b06d1272e04d82f324011b4608c85968027436c82690d32192004c83746338da218ca4e1c8b324e250b24dec463247a48ba10fc53b043e14d24dcc699292d26de04682a4936311f43c392dc91a7234c8c949af8b4a172cab689a924b9213e4ca91ed109d26a62228c6c9343158c27f498f898a12dc7174989813e0b9a4c3c037004a05a23abc757271d25464a8884092f326dc4d8495980c61b1c95f4957a8c250da11fc23f049a00ea439c109064621cc108495190561f9a4a6d1812b7d252e2d293e0928b3f845fd49438b4a450c9f049398f9a1a4214bc1f1052d0c065998b6117ce0e8c5d242fd86020bf482e4927a7320b9a492c8d306ad246e3ef87dd198d246609896469227051c0aa803a922351348c747eb83c61faa391c2af0e45243e0f1946287a701141e9456d8aae15b2485c10b2b8d23963c9937091c3026cab848cf8c762e4a464c549252100ae35a802a9167152ca78488b8a16590a187c77b061d189608c86248577191415d48898a8a59c2296c68d0a5905f61fc817c910f046491444f38c7613ca442c19722e921b601f90a690c71764a23486183824fba013c033004d217e31e93b290bb16948c148598226560242bc6430ba50156038805490a7047c92a484d87e238fa425c3451821009e00f8026909330dc6238655188121168ab89570a7520be394872f0ace388a416c4cd25e9206ea5e8e8d1d2d20662d2919726fe06f2136c62d04d9204e02f919a8fd703f4ad847e783d6551a3e9c54d0a161a144a98ce912691dde32286968ed70b24aa7456f80d607c440b40138ade004c79d456f842e03ac8e987f70606012411d8e9f249e0a848504013842e03ac42c88a70da60e3c861921310e20c0c11a825f00264344291876b21420a9408687670ade3ec2009c21701d6216445386d3071e430c02e8013242621c446383030aa6110493087771d3e4284087810d1ee63e5c8da82052029004e10b80eb10b2229c3698097013a004c4fa8f3b21a24e6c38084b32b32434c1c790c300ba111c29184868ed71b4ca6a91d30fee1ddc004823b0ed51dde36994d510b2229c48b876b85423a7a3b1c5572a191d7e07f89e284c707e4a0841cd83f604a40e68262885b10b43e747598c5a4552189c3130e4a4e9a11cc239145212fc25d84b71d5908e611c8759098a130475b4759a1e2131c7544239847243ca187c7810f120c3a3aad4e722491d4e1d6822c8e473bfc1da472182aa11ec2e746f78dee2e2237ac6f5202504ce32187212716063c093813313251c86a9393210b991c6e32383f727d651a237fc13b29d51be63d693da8def1f5c5c546f59fa6233a378c6990dad08e611c9106849f1cec1fa832b049d1bbe1e8912707c11ba62bb91208dbf424c79e82c921451b5636a8b4d171a0e9c59e46d58daa2e6c1d48bd08dab0e8c1d28c168da31b4468e874d1a451b463a287471a311a7e7958c1a8c67348469487431a4d18962ae85968c3f1cbc39483130ec118765228ca314e116b632485ca8b3719949b694270d2915ee35093968a7f17e40938b428a0f0b0411944a387e206e49de444b854a0f4618a827a878307e420d43ad8b4a4f1c2e58061090e00dc22584450be617e40ff8199031a1d6477c42af8e6a52da134c73304d109e6025846729fa02b213bc23711f621ec9fb86ba835308dc47d887b00ef566c35d401d83521f0c03b83190402) (ReplayFast.packedGroup 6 0xaf605284f9057939ee3eb8c8e87e739f425b8e7a877b0fcc7d283bd08713e961de829522b93e8e7d18e81098a41ea7d1c4c7098239ea7d0d08120fa12d4844497fa19225fc74f4f9fa0d212f48364ebb805a1caa249ceb109263aea396c72b0e5a02945904e759cea416425e90569f3701842444e839d0641f426190889f2f03f48e44f95a0663c84165905c9093212474145bf8f761f742df91d0909341f425c90808da315643684653973210ca328c653109219446274f938fc6313a79dc9771e75309e3eb8c268897040c1084431889610c27c2c55b0d213dfe3eb8c8692eb25d474e84bb1d3125d625f89749ec3085c77d958a9eb31f8c66542858fc62efa13fc28504fd331e66387d919ad3d563eb8bd498bf317c8614f418fae2e8279fc7a3260d3cee84c8c629e033c0490f86948caf15c4641427f998e340c32b827e850b538c142827e9e671f5c6274c5f9d3e12e4864496f92de317a4dec6991379310e2d38c43088e18da622d3fd0d563112792d1971e492ee605f858b0d2d2ea65dc8ba885db028c04f82ec8b37166c4a543c38786094c8ae4f2782a20fbc6738f2712253cae1638b129e4f0d1c15b83e7146e0d32792c3f10c8e05440ec93f51941310e2d38c4312b53c8e3218f589deb3bd45304f1f8b7651e2728c2b7073d27e63f0955a82eb394464d8174881727e453b43e988160fa278ec10b28553c4e256844f0b95332607d8cc8828b0cec0a24cc38c9a330a059c3f501652e260868b888ed703ec3b5416f8a8e05ba563c10b158d28960858a248d17040c3454c1b98364b6a787c66d0d2924661c489189e170f74a214efb85ea493a71bc5432b8138761e781a0968b41245a247538f5e1d4a64bc06b192d27a617c89e89993012c9a341ef83de5232429c04110a50e1e0228386880707a42014b85821249da042c1e9010905be0f4816e962704149264b0b860638da563c545264d28960f495728037027400d43a7874e2e1219fc33f1615183e9e68e1c873f513466442498f4e0e7a0acc24902b10cfe19f8a250c1e2c4a562cac70c1618145624bfd8fbe2ff205bc73d016e3ef2533d23700c2122a125c46108be299a0afc24b226e057c3c587b506793be63068a7a8ebf025c3af46018f761f548e8860119ad3bde51e86929deb183453b4ef39de630fc3008c349de7181c3068c92935700dc25389aa857b0f0c19e82bc9c1f33944c940cfa7c638cc336866b0b1a33a41188329019d06760ce864d1c1d06761fb83c90339383e1fb8f1f188e030a15ece0f006a0af2776c1b91729323617093f0832306448dc85ab13252e660d28a912c8d05161e183ed028a32f25a5ccd70b4233b2494c3f506564c6a2dfc9290b7d2cee3a28d0a9523069c09381a48f3b182c3028c8c8f37186c54843a98f361e721d3c3a9074a0e9c5a543a997320ea459d4eeb840210ca1b2c15904a209041b249ab8b5e2d0a1fdcbbf0c162eba0acc3fb26ba0da40ac833c86cb0fec4d5833d06c93ba610081fd0be90f0619d83ed22ba3ba41e0917c9dd30cec1f6915d274e0f825d8c05f00751afe3b886be8f3b1e743cf8bb09dcf1994a9e45c5827a1712772c73d1451217635087b30b4a21744a5847318413b8e63a86929dc31f545e94edf8cda54f276ec913278d3b6e3ed8c3e98f3117463c4ed9a3ee2dfa76bc1272c253b563dd91d09da7191c8c345b58b6a18c21b3c32b06cd28b65168a769da30954121803a9d9f33945654ec5887210cc3488d050d2d3ab632b85e29597244c4c944198ad21a3a0c1c18308320e52563cacb158d3aae3db90469d5318ec3e74e9781be5172749c7930f19174602985d09d1318c43e2878c882f105c20c80f687370e5c1cd8417269511fe222941488e3192423f85cd0b9611c4489447f8c9216a4672891308fe174a737cfd50b9939b633e94989cd7080407b4e6999d21a5a726c40d2a3132063ee9238926f024c0a88b5a924b32241da484b881a0ec494e44a597020ea460443f9909632021d7c59d027a24942e04363894a55b219cc3f906724d5c1d7893706c51ab62d786ac9c9704a40b14e3f8792095a71cc3c91a4d30e609e8e308ca7212432986571871076e1fe80bd0c9a076a2cdd3cf0b35312e3ec8c4a933f1914a9542218c8a088238dd439133d095ea33871b27c509161e4843684270fe42e882130b5616a412b8245007538467088e390a1a142c7994e39a17e144479b4e119e72433c28790c09963057465e4a2b83f232c4a4c852f2add28365158a0c98af315c9b14c1d865e3842038c071183929d60388a748b6b01c42da4c2180e23082409c071102508fe038823e922701c4489482f80e220ba131c07104c51c6e038871a86ff01c41bf46ab80e21aaa356c0710d5938a603891e89c4f01c4a004e2380e2521203fc07100fd387e0388ec49c3b01c4ad54c4580e23112352c0710d493856038908a9c2301c494a4cc980e233225a2c0711689383e03894b8909b01c44264c9b80e2326a124c071049108c60388230867b01c419e4a3d80e228f21a1c07106850d2603883489c1701c4a274d7780e247926a6c0712821349e03893d69a4701c49ce4d1980e24caa682c071210d24de038893681ef01c407b4ce980e244ba01dc071007533960389128945704f45154ce188c6295a66fc33b078644da110c73d0441)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x145609e8ab28377194c120893880cf06ec03387bb07533b54306871a8377019c05d87dd0faa32e46428aeb17a62e3c631845d066a0e942e240678f76462c05d87dd07521c2c033943503762e4c321871f0f761f5438d91a5140a1ef45758ced0c0e02a42748cd71546252c1e489f71e6d06ee32194750b4e4f441dd8e6f188606ec1f58e3902c10ea63dd918b172602ec3ee8b1d083250d4033870b0e020ea220cc7d50f7e2f4c1d28b8e87530ea47738b1d125624bc4848419159a2bac55e8ae1260e2b9220cc3a91dce1eec3ea871b234a3f945e98cd71a3e02a420c83a5092e524c448954d07923cd21d4cb1d0f761f548d28a0517263f946768aeb17a602a41d284e90f7e24ac45b83a90a29106643d864318ce3fb21d4c56b22ed019e0da8733286a1e441d480bb286a1c2c03382690e0210644a683eb0b7e2d6c150931a8b7f1ccc351870b00ce09a4380841923023ecc079866b07fe2a1a20ccee70831019e3dd918b0f761c2c3998269286a02ec3c8806707521c0439986a31f661064079894d230229040ca8ca080cf50d4399879100ce0ea61f58ea880cf1c0438582690d1e4604a1a87bb0f721ccc35187911f66019c07a83eb1d760f641d483a108650ea613484590d1e1c041d487bf1256232c2df468fa86a1ccc3c8864329411066399864308e61a8c7d984191c7a44fca47868e8833157420c4a298fba2c6453049bd8fbe1f745dd83a516f126de27d8192922b245499b487385ee108c43942d589f60b5430f82bd0aba087a075c2171df603aa4abcef914c923f63ea8aa28dbb1b74a8b42338f1a08cc67248cf81be511238fc9df0d2d1c5689690af0bed1bbe51b81bc8daf016c6464693998a32722d9ccd319fa17f465945af99e62b741038c068ae32b5c56485fd159d02ee05d949d2075019e03386ca8857125c21544fd9fb6320a251cf031eae00421bfc03b06fe049c2fb44578ae2295a11dc0430475019e91b806687cf26dc07b43e18e6a28a21e2c3e707c20d3205dc0bb078a40ea212c463219a48ba0e6cce3039a2e521f0c3e103f20f9a1ffd3d9259a1ca213dc0f504f50fb62b4867c87832a7c550874515490da652c8ce114bd0d9602b809484a71c543eb82518fca2f8a05dc3ed0175052612881492035094686f8ea3097e438a120cbdb20b5053ea8886908293131425b8ea4828b40648528425216d02ee823833b22ba09040a283bd202a44dc32380bb22fa0f0425181b101ea29aca1b40bba0920cec8ae82410dde32f40a2814f206a0ef480a813b04a64a241b28cb10c8e19fc3ca84fd0292094436b88fd055e0da422b8fd301760a541ff4457951213dc51585931cd90ffe0df83e3039216cc22b83fe817702ec4674457972e109463443ff9f160dc47fd4251a2ba094c82494610e1d05260a28cbd02924574128928916420d94824833b202a094c65886470f2a0ffc1f085af0dae23f4157871f08ae4fcc7b2869288af120c22b48cf949a292452389bd149d1b5e8ae825320921c3a1b4c3692b6e3b8a22bd48b08ad16ce74a900d1f5654fc79845af877a255a27ec1b90c8216cc27e863689ef03d4902442b8d321b5c9f286ba878729148468caa857b0384071876082a70a6c11c4145877a1e54820815325120cec66f8145006e233c15e83c3088a4054322920d0782038407880bf206e14dc9b6858708563d921e1c2bd251241040a2803706760ef41e184f70b5e06548ae829b0349291665c901f196916be1de90410786233c3228cdf0f2a03c481f44f7a6da13dc81b43c3857a233c9449041028a337c1de83c30b5e03c407983c10eb6300c38187608b5f00dc19d90370c7e16cc318867b01ea15a43ad83c087870ef41e1870d18050f0e944904102a605141e18cdf077a16bc3d78c0289ef338c87c42bd919e4a248208145006e337c19d8153077a0af427b83c101e240da2d7d289197a00e41bf833b0f2a48dc2f9878d19c61abc5ca83c1039a03843e780bf229e16ba467d047202a291419d8795251241040a2935f089e00dc1e183bd0dce1c3ca308f65095e2f5c467903697af338c34a4a45a0820f0c8ca8483197a04ec8ae8235077a0a6c81d94610e06291411c952b20b529165eb8bdd148a24044688c270b86167476d8bd8948b1b049f48463148932de65b874519754136ad482e8984f0de42308463184d41261de842a82a709440a94a69a24629a2823c3bd13c5410e3f287db18c541061de8a78a07f48341e04a6ba8c229aa81dc3bd286d40e607880df066140de0de8b94a06b327c96083e2a0373a9c25c90e6a02b0ef45ff50058aca1a527fbc7df15252cee3a18b3a9fb7118c65b4fd58fb22a727e9ca430fae28fa39fc70d23150da6a1d809500a60da22d7c5af29621e3429b86af0e7d31e663c8ca49f4b1bac15243759f5e42e41ba906c9f473e942fb4e839f463a0a7e3c1192a213ef654a846114ed1ab635486ac983f142c60f46ad99f61ab401d4fb3a97e187a7d2c0f305d53e7e01b84889c8f0684a644a2b840228aa612cfc7283a391a534cc61184a15d46264125a1fe4454092911884cf535413382f52169295e5308a570aea29724bfd2ab081a33041ca497592ea25fa2b8c571151e15cc5344f559eaa2f4279dcf9f1cf129ae33e869092df3cec4b745718ae215dc5354e7d8c8645a227cc32b0871) (ReplayFast.packedGroup 6 0xb525b9cce30cf9064e9df878903252cfe11b8b3e928f1e444a34b3f81762cfa5b4c5e70bde45625a5c05b1c8a4ee41729144871f14448a6838e96931b8ca1f4b219de63cba58cc5430a1624d257cc5ed27e92bae3808c6c95cb209c44e85e10aa245bc454451d808a01f459a81032001146e28d851c95bf3bb433e4add8b3a109253bcc510fae31524bfc0211f3d251e39c9134909729dc2ff8a808e7f12bc25680e32cd11cce4a38c5e8d47299454e8497150910362ae876087631ccc351427384e60ec44bf42738e7e212c206827305120ec4a4492b11cd10fe63c183f88e7f1cfc42549f5aa9627d256cc0350042097256bd0690aa241c2425d19d10961c3a567c40b14361d1c20945d1812a06ac2e844a389460f1c25b8f048927500c24984bd098643d2527c7b7149d129660387db094a345255ec73b0f2245a2557c6431d9e339423985ca953f3dfc6414a8d8f22191439c94a0950f1ccc76944158fea1052351c6a31d7529ee3ea84a485970b2c8474a6b8fae2b3252fcadf14be2e02534c7471a1d297e09e8ca8882b55dc0d3418b882a062c1ca47a78f4e0e847264a579efe13f2527c345204d13e61fa84f8949b49949f449bd8fae3d624c4cfd5151924be3e5843889eb192c0ad8c3d2ac1087e39a80e309ea160c10f48ff846e10aa426ca8514ca29ec1698a9c87f31e1c3c583f88f6311842f147a7a86e1ec480347558f4e526c9f2930688bf117c3aa89b8908b4bfc24385ce8f431f5c6654655961a08dc5ae45e38c121e8424b86550bc51e7e8ab88450a791e76643846319751dbe52386968caf29a4680865718c11c7e47d8277272a4c3a126d58712d502e605c871e803f007c019848920fd022e051898880cb02e4126808b08f6056c0324693a86a181e05d83a88b8b1e7434943a986a6171430383a88b8b26f41d4c3a906a61e4c66185c48edb0cac310466f812606921d4c1b506a6171432683a9017a1cf41fb89291c8243621d4c5c506a61eec3378e330b0e0ea2337cfe70cde24ac0d491a48cdf1f543df879f0ede2bda310c3f7263517163dd85c523150fee1fd884c8b8b17141a980cf037655322e2c3530eda0d4c1fb931b2a99141e3dd80bb0d3d0d4e05d87d50a2a0d4a279c3eb04b613cc118843286a70d4ca1a43fb85820e7a1a9c0bb0f76462c28383fb0f260d4c39e8e7c86a73f9c1a987d50fba2f4c3378b2e87f718841a987bb11fe3ee43ea83fb0b8a2b6247fcfb50c433b547f383530faa55243ea8507125e171619a879f0d36532c2e2887d10f223fc78f87f087f72acc1fd85c5175d0d4e1a986210a0e19243c9873529411dbe11b876e86a706d43ee8b1d0a0e4cb41a9492f975e24bc9968ba0948b223c95e450781762e4ca1a87d50a0e14567f383a516d1141e3ea8fe7036a145428348fd948e090228ac7dd140623f41f58e388a0f0da411a87bb0a290d1e1a385069213118c2e14369a86a24240da424b84960da2484ca45121255320ddc3c9012606ea522c067148a55341e491772a7a156c5239529048204ec4a58459190224a42df87dd149a0e947704a4d8faa38c45974a4781262902522c0bb148a019c5238a450b7e0e94aa689290fba2eac5d18aaf15e6118c524c13d046e497c9874a478fba3b62522c067190255342df89290fba1f5465c8c8515d62cbc2318c389483045c2c945078d62141a51bc63d18851ed62d487b4833b0f240ce43d787ae3c2a515c0bb25a128a631d869693ef042c8a54957887e38da067d467019d21a62598868925f18342e24515a3a20d2c23186c112062204980892f0a2a0d6249cc7930e6e39f2497c359143624261d98e4c91c751fc98748cd88c61b02465c2f915f1046e30691d0811f1634047811a8b6b326c2da48b782022f82437cf850d2d1ef61e1860d12dd019e03394348f7305a40d346018fba18023b6ce331f8e4f8a38fc64b02b6077a37fc7d50f761f747f291d10b8a2baa347c5a5278e39bc1488eab02c10e0e19583b116f5019e03381b987623932033c0bb037226f403383830371181e1d0825687070e8412b9434837306e43ee8ee083731eec8c580670f22191c347806703720e0ca1a93e31c66156c30394670dfe463433e8e3f019e1f544ab86c512951bfe0dc8067286a38fc9f186650e1628a20dcc0670c8e1e440dc868f8e7645a4a1a41b98fba06e4033868f1e4a0e0ca1a83f70f3e1efc49580bb14661f54471887b0c8e34946768c8528fa04eca3d81d916965062347c06707061e7c3df892b11c6232c32381b90fba50d41fb87bb1daa1f545028b930d1e33b20dcc38300ce50d40dc860687071ccc03387911da650d20dcc3b50c8e0fdc0dc956f07064f54719468f96921bfc8c946078f223b4a2e2c13d0eda42b43df4419827a2334a6543538fba1eec8e8871b1fca183420c424f8d2210dc100867c80cf50d420e80bb0d6a1eec03382c50e76436412787010656257c89382a507921c2c2e2816506a6163c4ee87dd081638d47c08f6b1eda3d9c0838043042e0bd4437832686a71714a1a80670e7643644af832b0e02093c893870b054a0f241d083f501761e4475487dd08163bd458e87bf125621ec465860728fa0d4c7b78baa8c0f2d9c8c98b728b8b50d403381b50e761e4473e40678e16019a20cc7d508322bac5e9892b027a489a2dfc0bb1fcd)) (q (ReplayFast.packedGroup 6 0x4172113c0df01c2036c2a9854f20d241aca56862d147a45b2101c11920be0be408b8e7900d2044c790803f012e3fe407c8da90e2a41a42a9906f097e322c3fb87f90ffe22745c288f7100a21d483281e903c607948388fdf1f3a01c481992ad059a080a038c12f022e036c03881a71f3233043db838916d2389a038c12f01b601c42ea85ef0bce126c21d881280e304bc08b80df01b6279448c83911c4e48dc113915900e218ac2db4a879c323da238ad531099a038c22291670232417c17c81171cf2044c790803f012e3fe438a93051f3a2a1c2a7906b0a3244fc332858e950f079407c92928e2b045c73c8ff920de175408c905f05f201a40898f21012e03e406f90710d0615540f492e929de06fc0e186190e2a3f7a533c1ff08a128365068a589467131c7d44a1f8f223bfa109c1e711ed0576325815d042525d62748f4e926f1e4454349259a3a1f5c69048a58a3244fc3b192f30906546ca5793d08edf040c974472384d21c0427546fb89d60c5c8938eba8d0f1e9c50f44f18bb213c2320ca3307462942278c4b710c6228c46e8614876b18b4a4743a581fa1a1a197c55b1cd50a1e0119550833b026c999414d8f4e3b64688401385420a1c1e48329065e004c0a6897516a60804194832f0792004c259814d16120cac3d38b47183a3464a9a819d232e19ac11c86fb0e460ed471e8482829b0534a34401387920fdc1978329002610cc0a6c2011a0a519c3b7401396120f24197814d00260e941298b47012624947308e5f088213c47338295051239549cd8e56874b004c0a683c90542396a009c14d07920e9400982a11d320a1e2b289250142027c07294672a8a190433c427d92d20072009c3a5029a0f2419784f1002603261508ea10da60a2473c4013865e0f2413e84f1091e0e940a681bf083a54bc45188a5108646ec06489370d123a7c34482870526004a49bce9d21ae0a1c149906d29aa412a278d4691a32027c00e43a587921e9c1298093074a09f4278884123fa50b42ea824089e313c412987a7029a06fc20e80c9236e19fc34481e703c62d1c0498925126e0f241209535034e13846a38e531d4e17bc38583db0e46299a278c27d074a11041298093029a13c42b48ec9052a0a24739939b1d0113c65a384f0874b2d1c1298093124a05341d28eb6924b0f245ac43a584a6024c5a3814d037e0cac20e84f10aca0e9406486891d710e962b280f3012624dc3d383c90176210446d81a5033a17547198eb90d12185438583a917520e945bb44f18792249213ec14d16120f2413e84f104a62d1c0498eb516b3159449244f1961213c2492cb59183909f60a68b0909e2053458481bf083a094c04987051d7e3b049f686891d86032413e884089e30f241508e9a84fb57bc1448e7e829b2c241e481bf083a2db413e92470ffa210c5cf80c9029a13c4867868921a113c60a68b0916da09f492387fd108610740df8b9f019219fc10480d503c61fe440287f7111e22745ee832b124a1104a1685d50ce6186427887110769249603c83c9124a06e40ce49258bda2f84863414d87922c245b6827d248e1ff4421841d037e2e7c064867f0412078c0f387f9100a1fdc44e8bdd00f20cac3d38253168e067460e85d50bde144c2f385ed030215a40a6828917be50b45f090e51fde37e41ed892497c301e40df94210d123d2c6378ff097bf42145ef8b0b222e444a5efd1030d1244125cfc3c916122db413e8bdd00f20cac5cf90110f4e2d1c0ce8c1d0bda15a4811902d05122c2c7ff4b9f96122db413e92470ff220143fb889d17ba01e40df8bdf28422e7c5f08569168e30725f0c3c906563c6480b809f0f4e30740ce85650baa50b48144b9f837e0f245848b6d04fa491c3fc880517be50843fb91d317ba01e4195832f17c22f8c3d38253033a17b42708b9f1b16517c2998531052a0a242168ff31ffa486480c4be3a01e3c342b2809f18392f8692387f7113a01e41e4832b161650b42ea819d0f4e0a247fc419d832a4c84010819c97bf2c245b6827d248e1fdc44e8b47183a15942b49025206211045ef427d820603ec083902b1e2a027c60e85650ad24094818844117be229c4008081000e010caa98ff504fa40025efd231051240025eec3c900f206925cfcf1116160a247844b6d87922d661fb8eea96130f241fb80a50ac23bac60e47ab907e20d4420882b02461f9c0d685d50c3219ca3b7c0a101d2348c2ca43e7983a0f9a250d32509424314369906689e704841dec61b03dd0d563e48ec484a71c6c12984f30df20ef41aa4655a8ca1a5a279c3a109e6518456244f38e061be43f186f90baa19545b683a104a61e9c37c8f330f821e0c32191772a7a156c12082a10ede093ca3a84f28cab1be458486f904a62d6419a87ab0b3a1f5c1de8c5b14ca1c244948c550caa482a5acc7a71e812c263eb8c3494c308046a646f998c62fec6318c4b0e123144631904317be0ef4a4e8b59173e0cd43d28a6128de4f6c37c8ac50f0631644948b09046e482c9f4859d120630c4440936b13252f661e68432958b30fc3eb8c3a84b339d482a84c7097639c2123c259048e00ea2b8cac50ae128ee3ec8a3a954b3fdc5524bd785ea26025ddc6cd1ec12dee093923710252de625586e72292179424c4a278f4e289a1d3c7a7074d26de11180bb04b90b5631f8735136e) (q (ReplayFast.packedGroup 6 0x15e42bf85090a1a14448359067297e18643314361807e16dc3fd8c8a8477007483685470b6e03e4839823b20be045473c836120d6143431f857886c341cc11d905f022a39e47fc806f0b6e00748368361071e24cc31fc63f11810e3e11d905f1ff207a408a8e79003a41b42a385b701f2038c3a4874b071e419c31f88c111de15e432f85090c3252fa31fc5b70ff621b21b0ce79007e3fe404b801d20da16dc04287f7191508ee04b806f003a41b42db82f90ece27dc7fc4003812241a403790710b6e0074836811120be3fe4001906b013a08ec83982f90ece27da11dd06b021e39e400e906d20e216dc1b0823b20cd0d862a38045117108ee83584411ff207a4088905f00de007483685470b6e03e411d905d139647f424d82dd8bb241ba11dc05d20d6043c73c801d20da0b7411d82db0d8e26da11dce79047640ca16ec01d20da1fdc44e82dd24c1000e7fc81e90222417c037801d20da151c2db80f900061fdc40087fb113a231c4e583610af22e2482e843b0a122a0c83940039ff207a4088905f00de007483685470b6e03e46d480030af22e24284907308aa41744e5863f23fa0d8222aca8313aa1b8422a463f9ff2043c73c85b70c57002464543618b6e0074836811120be2e24839810f1cf2245c16ec6cd0579000e7fc810f1cf2007483685b701f223048fe80030222417c0878e79003a41b407182f905e641cc82e87250c561404716843b05ba245c36683608c57043c73c801d0dda41b2048c01d20da41c4315809120d6113431f8f21021e044473c905f05f20bcc113907320ba230454187fb0ddb148c4e0463f8c7e201c40687fb118e089c82f81150dda39e231fd0710c560244835844d01b61bcc73c811520be3fe417c82f320e6417454187250a1245e44ca8e190c7e40cc7b4956304462ec2379c09120d6034c00e906d0a8e16dc07c8da91ff21bb43fb87fd100223ac42188c70af215fc28485fb0c32197432f85d50e9653d483986f320de18bc9f38a8783863f7a376cff9007e16dc6454091803a41b42a385b70122230445f87fb11622014376905f022204547908ff91cf200fc64546ed8b6e00748368da905ee0be4179906520e641745848f210a1a26548198223168e419c031886d1cf21bb45438ff8968f254c30d83128ddb038c06d844509a200ec25591670dda23a2584c10f1cf241cc00e906d0612270659a9066812316dc00e906d01f215e4286850b1e42419c088905f05f20242315d071001a3c84087811120be089c73c8ff9003a41b42db80f9000701a446088bd0ff60214001807c844f16dc00e906d1712089a2aac5db20dd00360068ff881230c24839400d812e007483690710a8e16dc07085550baa18ac447808500d200040068e79022a417c048906b0a1a22dc27782c5059a0b243889033274e4172048c0691cf202448ab462b8b6e007483680f90fee22f42bc85110a1a419c835915709a254b473c4555a0e207a404b801d20da151c2db80f90c5623dca7788bd0c3215e4284850d0aa918ae2db801d00d239e40488695138116de00e906d01c636a4259906f098e130425d8e7920ce41a408a810f088a0c2482f8f211ff212a483987670d12175417c8b0920e218ac0f491490b6e17a40358f9c96130074836906f098e39e408a905f097641a42609067061241cc17c85490966038c22284a90baa3fe4344810f1e42025c3b380f901be4c147ce806b03ca260c22992e90a1a28f67b48813855241aa315c01d20da41bc2609067098e39e402b84bb20d2111406d83488b6f00748368547012e03e44c194ef0a12143430c85558bf641aa229c1c7239e4682214c72507b2114c36d94c28407111c5418501090e417438886c727f240ca00ec113022e3c8473c9337040641cc08b8e79003a02bc837431387ba3f7a08cc9b720b902be26284bf20ce01c61849068803b1fe440287f7113a48541019073022e39e40898f21007e3fe408c905f01f236a418980d301aa07a40f381e303ca41c48328fdf1f3a00741ee93df20ba02bc83593ff0a1e40cc8338071282641a2189c7fd10861fe440287f71066045c73c8ff902263c8408c905f01f20c4c7b481c704121dac211905d20ca0f7495c8fde862741bc3fc88050fee22741019073022e39e40898f21007e3fe408c905f01f2037c2aa85b720d210a426c906710c641c415480ab255a1dac1628312855306fc0e18fdf02520aa2214c11920be044c79081171cf2080c83987f9100a155431587fd10863fe4284858f0cfe10a422547159cba3f7a315d46b132a0b141648313a0660c4c82e45b7840659ec8394555a0d616dc2aa90688b6f41bc3fb889d040641cc08b8e7900d2044c79080971ff2046482f854b285a54bc5c285d90d9a419498b90708aab080c113d0730dc60af2101d06f0406419c08c905f05f2045c73c806902263c8401f80971ff203e42628c8b0fee089c838855503d223da113c0f90232045c0898f211ff2080c8338e79007e131464587fd10861fe440287fb00d2417c0718da9044e3f7c0e181e319921dac05682091ef241ac82e85090846154c314906520d20f6422684d32291089e3fc88050fee080c833811920be0be408b8e7900d2044c790803f012e3fe407c8227170a23dc83281e51f3a02bc287906b27be06fc3b58390815f02bc164839187ba) (ReplayFast.packedGroup 6 0x2324839827d00ab4a3c8324007a0de038473c810f1e42045482f800300123fe41c485b7003a41b407c80df0d1201540e1818f1fbe41ac0388543116e0f7c000800701da417202ac0e11cf2043c790800300123fe41c4801d20da4be442388c701b20154222844720d241ac2868ac681b300748368ff9000600241c492f9107e201434480e11cf2043c790811520be03e47d380ad01b21434223906a8713079c0f29065047724647ce4055821e3c8400187850f16036c6d48049008e40cc7b4812b00a903867fc8009003a41b407180e11f3a41bc11d931520d1063e0e3818e847717743454227921e3f7a0f8d06b013a2e12070c0030012037c09883410329036600180db059a40cc0318348811f1864113407180061e243c2878b1b520b2407040098006007483685d50012419c0388e79166a1fdc3fe8801113a209c42188c7111241a42f6906f1f3a023c3f390651fbe07c409a80d91ff1089e4a9906a81b31a247a48b19037e397483540718012419c2ea80030b6e007483680f9022a043c038905f1e423fe483480970a2217b48378f9d0d1201ac0f2845313d23da4839805301b2201c404882b11b6210c3f386110cc23f7c2dc81bf06763efa06cc0030f0a00748368da9197e4da40df81c3058a0b247ef83d720b901c60049067021e3c84025801d20da14442ea8889113e22c440280d88013007483680090a921514038907281c3319482e40839cf216dc9244009a0de002404180030f0a1e2c06d805701c217e4222834881c33fe40878f2100ae175400187850f1616dc00e906d01b60e2409885ed168641a40cb8f69038e011c4df906b088e0d22041c0090baa000c2db801d20da39e47fc868901c23e741c481310bda3e6483480611efa210c46e86110b72089c0f18082844f4be40df817f817605a2070c01d20da3fe434480f903ca023c418882b118e21049538964811f175400187e701070f6c7ef40099ff241940418e79022a10dc83780831cf2045482f842305ee079c0048f210b6e00748368689012e3e5c4d1899b011e2552041c1e700123c8404b80030b6e007483680f900d200fc837868919161fdc3fe88f710860bf43f583df1fbd002600e906d021e044473c905f1ff2108c0f3808320dd000e2db801d20da03e4001906f001239e40708f210222417c7fc8689044e419c0bf8449047610a464590650ffa108c0f39536889336a42a485450a8641cc834906b0bca17ac29194a6885305fc0708f21044e419c02e906f001239e47fc801d20da1a24088905f000616dc07c8da90476322cade88010ece231c8398579262e142422486da847705fc2ea822720ce3fe40048e790006007483680db1b52001402080431ed240cc11d90690d163e742f785e716f508ee0bf85d51ff2002473c80030b6e03e42f68f9d03ca1c9a0bfc0091cf23fe42db9249003a41b40708f2120de3fe4344811120be000c07c87fd108608ec0bf90648477038c63a8a290335089e83780091cf203847908ff9003a41b4344811120be000c2db80910a3a20044638226841f150c83540e19ff2002473c803f20de000c2db801d20da1a2464587f90ffa20044028843118e1fac7ef820f20ce08ec284850d01c108ee2db801d20da03e406f8e19015a15e47b485431025083e0048e7920de00fc2db8c8b1002231c3fc8805003a41b4344800301be144465f8b191c3228f20c7c2a91ed1002683780030b6e007483680f901be043c7908ff90d1200248338511031e06fc0e381c31ed23f7c154834d20d618642a18a4512a5063e0878f21003a41b400490670a2241bc7fc86890b6e03e465f8809101a210c463857901aa4be2004c00920d2000c0718da9088a13445bc4009821e3c8404b8ff9022a417c8378003003a41b407c80db1b5208ec833805700121424286906b088e18a45b29541076a18647ef81c303c6063c43081ad1ed204740918c891f3a17bc0cb9612831f15140378689107620e441988c7102a20f4485831f041d002600e906d0a8a3fe40878f2120de000c2db80df158e230445f91fd1162201470c8f6901b2002424d85d50bba3e740cb818e81b3043c7908ff91c323da407c80df015a03640df838f83861864136c34d1fbd08ee7fc810f1e4216dc00e906d01f214440258ac7118222fc8fe8897100a50cc4b58a5b015a3e742dc8f69037e2572101cfdf01c3550c83540d981f2037c70c80ad116628f2048cff90222417c0878e79003a41b4834854500de16dc07c80e301c2011488f807d0d9a1fdc40087fb111e231c048876720e64c5c3ae90650e22079c8e6888b20ba1c948354091803a41b444e88890baa3fe4088905f0a8a01bc2db80f91b5252ec2bf906b0cfe09b47ef809903c62e1406c89cb20ca41cc214905c80070074836907100061a048374003a0e2024483480031e423fe411d809700de007483685470b6e03e407181e9071e02149008811117a0d8490385791cf214242868511022a41ac833905f00ae1374101438f847600748368547071e39e408a905f05ee0bcc832905d08aa22fc45888050c7e41ac220850d070b0e14189463f803a41b407c80e10e4a18fc4ca9033274e0b141ee8a87016118fe28485111506111c83344558b6e007483680f91b5215e4284850d08aa41aa1c7c1e9003a41b42a385b701f2038c1b088c111de)))) (q (q (ReplayFast.packedGroup 6 0x4e62ee80e1032e3e7208ac4d71cf22cd440088c702222c6483594f50bf61b8c28490730a9224d207cc13720ce12cc837807120da16e408a906909ae39e407c8b34822b04dc83384b320de01c483685b9111204544514137811e12cc837807120da16e400084750b8e11bc26e84cf1cf241a409b8f21065a3fe497e868901c229fa09bc86d0ffa200442188c7026e17648388ff90d121fac5638fdf0a1a0ed4835413790da03e608a87fc811f12cc837807120da16e400085d50b4a023c83480f925fa53940d5813681f301c4047906923461754259906f20da16e4000832d1e4203e483384dd026f39e47be811591ba1844088c6891ff103e6444804b0a220932047d1a3096641b42dc800109ae133c73c9067077653940228b350bf60cb43fc906b1c22225404740ed8a6e4acc3fa40e18bb217748388ed71f3901c6000807101c2419c076906b087e03e497a8b7520e241a42dc906f096e10247fc40f981c2419c076906b087e01c42dc8001096641bc07c815702a20cb4790804b0a1e119c449889b113a20044368e7909aa221483489d31f3903e607080ed20d604441dd80f8822312cc833843f0b72175496181d31e42012c28784671126226c44e8801285a21b4834810f89aa39e207cc673139a41c2076c07101c700042ab859481c313642c78071800201c4834855901c211d42cb40e18f6a16b42d2961c811f10fc23340718f6a41bc28485b91ff201c483385ad077612dc21e85a50812023c83885810cea078410081fb03fe0e547ef8f9d024617740bb88291062225446f84650d26184a038cff920de16e429585191e4241ac220807101ba39e425f80b508121754533907081bb065c8a040b5897e0242038c51920d6152c29580dd1e423fe4037906f0a1216e40008f9d0bba02d406d84bf00e1036e7fc8f9d03ca03f40d2829b054240cc82f8049132a0b34403880323be20ac5c282f30fce4194189905c816b17742208409285a270c83888a30c32156c33c916303f602c63f38fde81234a2c436408fa5f641a425b8ac50bba17647ce907103fe5402038c1ab1cf101565168aa0803b39e4263906e801b144413c400981760592003c50d0af1000e05d816680030004790810f1cf2044482f800720e23fe400e906d0b6e03e4004800320b9002603481e90a8e272c3fd924880070004790810f1cf201a4088905f000e41c47fc81e9003a41b4342854700061e243c2878b01f236a463283d91fbe419404c921c8003001c8388ff9003a41b434285470b6e03e404b800d0af222fc45e88c3100a210c0048a25015a0004024803f010a40cc73c829320be0c74058400980aa3da47fc800901be06fc0e1826c801b00748368511001a419a02ac01d20da001c8388ff90d0a151c2db80f9008e071c0419067001a2df4056400d8012007483680e30a121434a5f906a80131864004800d1fbe015479081c31ff1015600380030c3200344ad8fdf001206fc7fc81c11ed204ac19d95c2801b0074836800720e2151c00183db20ca0f7c0fa905d001a3c8408781111cf2417c7fc88e10d0a108c421844a801b000c1ed906507be4174003907103ea0074836854701f2003482f81151ff239e403483612399003600183db20ca001c83881f5003a41b407c8ff90d0a003409c40099ff20074836800720e2151c00180f90d0a07a4004906500e23e7402a80070aaa41c2041c51116fa32fa004c00720e2007483680091e420034512842320be045473c93e720dd0036003907103d200748368685012e151c2db80f9107a211c47588c70cbe15e43e8850d20e64fec835872505fa003447b806f20d1002600e906d000e41c42a3800301f2043c0888e7920be3fe40348685001201c4832843708460bdc512883d026e1a544d3407183d224642ea80558cba2234423820a80130074836800720e23fe4342810f01f23e7433088410ff6020a003c0030b6e007483680f900123fe41c4800720ce015473c851d008a1fdc3fc87fd10662014421808f1fbe01c465f938104163c8433f8111119e417c30c8423035a4194091823a80e3002463a80b51e423fe40478fdf03823da402c80030256001c8338055012216dc00e8e790a3a1fdc447807120da036c30c895320d6113419e83bb2b85023e00390670b6e007402a8e790a3a1fdc4478071000641b406f8135037a397404740b5800e419c2db801d00aa39e428e87f7111e01c47fc800320da037c0e1818f1fbe41ac09a81bd0c32254a02ac071000e3fe400180df021e3c8402a81c3038e3f7c7b48135067606f402983bb02d101560039067003a41b40878f21000600247fc8389197e200c419805512320f6c63a8f9d18ee3f7a02ac01d20da043c790800720ce32fc4048843022a417c00180091ff20e2407c805480e3001c833800300123fe41c485b7003a41b407c81bf00e202d47ef81bf000e419c00180091ff20e242db801d20da03e473c851d008a39943fb87fd27023c8441988430222082c82f867f0846233c8328619123206b406cc1231f3902d60df800720ce000c0048ff907121e243c2878b0b6e007483680f91b52036473c80690a3a39943fd8f210222024405a905f18ca52b482e906b0a86272a06cc1bf000e419c00180091ff20e242db801d20da03e4038c115021e417c7908511197e20244068843118e) (q (ReplayFast.packedGroup 6 0x74e02c8071037a049c0bf41bda0d60444833800701f212cc7ce84d309be41bc8348e790bba0114a1688a71002322c7fc4081810239e2088c00709b203e2003d06d20de0444003416f8a1a3c82003c16f20e203e40388ff9000e000c1308f9c81072274413849b002e05da003d06d1ff2042c0b790710106419c03080f9096639e40e9824d1e4206f44368203034a20040ff88c7055241ac2a18006849b042c000832d04771424291906b0a864c2a0e9ce7920da3fe40b790710106419c07c84b3037e080c0e98f208407042c01f886d0ff21ff44028843015a50843f585090405074e0df8e7920de41b40e48fdf03c63e320b7d06f20da01c40b781bf03a63e740018e791ff207a47c641d382de06fc836906f01f212cc0f985db03a639e411d882702ee3fe4002839883a705bc0df906d0106419c07c84b309a241a40e98ff8847712cc08385de82df03e4038816f0cde00220dec0711c962a1c509416f8106419c0388127026d020e837906d01f212cc038824d20e21a042a38ff901063e740018e79166a0f4c40081bf118e06ac49a408383d2042c2a386810bb608ec0b7865d0c32020c7ef812314963e3c41881bf118e06ac2bc40838252020c0d581bd0af207e44608c9720ca20ac203817a810706fc0e480831e4108ee08588f1111a230c423857904761982126cff908b203e4038824d1f3a07fc00184e10aca4cea001c12700a6065c001424d81f2093473c826181260794837906d00e202ec0b294f7037e04a497c87ab1fbd09360b6906d20de1a24085807100f22cd40d287fd108619840df8008847706fc0d541f5939e22220e9c10b0d0a2b9441e866083570004284851102730cb4790411586b6269207cc0f920ce41bc08a81391cf2131462b4139827241b40008071022a41bc4ee8197229e41bc89d8c5c827341bc038811501f23fe483384c10d1228e43ea8c4c822b41bc07c906700e2000408a94610c3a453c83684c1158a06ac09c90690e064fca0d5c6730c3239e459a87f7111e254c835856117b619ea08ad07128c204520acc6832852322a08ac7bb20de3fe407c906700021a0c278906922ae41ac21f854d022a39e402284c5020601f432887f70c32223c3e984ed20da142497a411580e2187407c9067032e44ec7ce906d0bb6130456240f980e203e4834811520de056483885d91ff21a0c3d0899082b301c408a906f1852187407c90690002453c83684bb158a04e47e88240822b175407c906920de045473c81590a1206ac8368ff90a8a12fc56388c123fa1fec315849a835714ac28c8f21016a41aa0acc0f920d212fc03880012176111c83580b5285a3c8445193990392210c7fc81bf1fbe4f9c0f1907125f22dd48364115a0de175408a80f920d201840388001012a065c7fc80bb1f3a17d40f28169037e056485d8b75088e41b483584bb25f24764a16415980c201c408a80bb02d206fc0f2906f01f241a4284815920da2b1c33892f882b300048a7411581f241a4038812d024e04a48c08f9d1fbe14240f581150baa1f9c418882b118e210483785f90f5e28e47fc8ac720da14ac79081c301fa1f6c104411580e225fc08a906e82af25bc2759072822b1c2461440f980c201c46d4926301f23f7c08a8137023a04ac0938f9d02ae1a8467d88e90f5a30a4837415783d611149ec84ad18da41ac2ea90710fce186c1304137817656fa08ac07100c2111424292630c9a11dc08a807100c2498c361806124c6111424287391b5223a43738309095a0ffc83987af20de1ef4319411580e20184931844502b2121450f80f91fbe0264284803b02ce41bc1849073022a065c1508ff90e122bac7ce905f067e44ec838806b05f2203c8364115822a0c24839903320de085422285090d6a39e402181370e022bac36893d920e241b47068681146504de73c90330a12417cb3185a310023c84463852b23f241b208ac4451da103e6038808f80c2498c05081290d4a11142428739011e19340e487012b5d023e0309263088a121439c80bb16c101c6038906d20de023c07c9069022a3e74086813702ae069452e418f8baa176c254856520e1055e038906d022241ba09bc07120da41bc04780f920d204547ce810d00d63fe4085868903ca27140ab9067026e11343da8c1f20d5055e038906d20de023c07c9069022a3e740868ff90d1227140f2810b00d6111409bc2a1129e417c8398b890a920be43f9410d80d6000426084c720ce39e42e385c905360a8418485d12066417c83981511ff204342a482f90ece1a240f2875f1e424e642848523130602748354115811e41bc038906d0002045426084c720ce39e42e385c9032e174208ad06f00e241b404780f920d2055c838868114ba05440cb81371cf204548ab4157a60a0eec8b54137a0d641c442f8c41215e303208ad06f00e241b426380f920d216e42ea85ed20e21a0430888d711b63fe4475884103d205bc3ed844a81f341bc038906d01f2044408a40f981f21694837807120da12ec247808f0bf21ebc62b411581f21754837807120da12ec04785b914ba18440cb88dd1efa39e207cd06f00e241b425d808f1b522b142ec85dd01c241c47ce8155028e07fc9908ff90d12271c33985a706823114624867b189e15a483987470df1023e837807120da023c09b90670776045483484e101f2) (ReplayFast.packedGroup 6 0x40a8906d02de39e42238519000a216479080b120d221b43fe884311ba038c2dc84d92175038e8378005000e19fca9986111f3a176409380e320e105be26d876282a315ac0bb41378176261a087c0070cfe041c0a8816f0af1043626e8ac4816301848378005000e19fc0008445021e074473c84d1012a04dc0cb85b91f3a063c0cf906d0d2a04343088ac511ae3c3c3328827069a02c20cfc1d11cf21344837844500c2000404a81971f3a063c0878005026e001c0cf8f211ff244f40e989430b3619b41a68fdf03863a2a0e8c19f1e42043c2228061000a36a40e8906d2a6219dc3d981370b8e074c284847d122a0b145158f9522be028c117803a83a713342ac80010b2507460cf8f21021e11140308005000e072c284850d20d602942af8c9b099e4d4409b92f310ba12a20e5d06f098e21b440088c70ffa210c07d8005000e19fc2bc85470a8641c483580e39cba038c7ef419f800a21640bbc697000d043e222806120de0014003867f000200d4017811d024e04a47ce8fdf03d6043c790832d10b241b4091818f02ee20c446381511cf20254238869515d612220a8c00510b241b4000832d20de001c33f8107098e01c2091c4b309a239e4083823a821f111426780d9824e3e740948fdf03d6047483780070cfe063c0bb882b1082038a048d06d0ab24522047c005000e19fc0d58b3524a624d2002c0071c66023c83380051e423fe40e48fdf03c6001c0df867f012239e40228103041621043fd807d098a41ba048c0051e4207247ef81d100b206fc003800120de02442ac84d5012a065c7ce8593024619fc6d4851f0a5e41ac8a290710c36176c2a681ee812341bc0479067000a3c840e48fdf03a201640038647000236a483484b70122147c2c3852f20d602548a2819720e218d42fa85d9186d02460479067087a41bc25b806f000a3c847fc81c91fbe078c04c81d100b206fc00380011b52030c04882e305c251048a2903320ba41c4027821910c6102444f85b90fda000c06c40918cfe000482f8109041621048fe886320e2156c26f8592811f00147908ff903923f7c0f181bf000e0004047852b0222024473c82a109b60374837905f0b263e74084855b02463e3c8384091a0d219fc081820b1082210c3fd809120664d9425f906e81232c5c2958da91d5e0b6c5a5905f20ba2b5c47040718a12148c1078578800b001c71980911fbe072c7fc80051cf201c4833800720de028407d81bf0cfe0004087811120d212fc43687f90ffa2014421820b27ce079c83890650ab6098c682905d0ed6417a088c4cd2879043e01f80fb1b52142429480ad228a2024838884327cd02467fc80051cf200fc07d80070c8e06fc33f80010fd6210441f87fb100a21b405684b30a12053c719401d803a41b2002c005011f38cc003408383ca19842ee808310790016003807120ce098483781bf0cfe136c06e91411f3a05447fc8661108220ac0029069088a023c0c780b0800b01c483380dd1f3a06fc003867f04c2136c7fc8661107e2014420882b107a0794035914102a2000412b906f012e17740bb80051f4e02b416285092176111c83585930a9603d42ae88f7066241cc17c905e80e309848378459000e191c6d480711f3a024407c8e790006065c4a5819107f2172a07ccfdf000e19fc262886d0ffa210c071c7eb1ff102460388f9d08b206fc003867f000236a40fb81cb1ff2024483484b7087a038c28485110a1e41b48358e2901f239e41e9886d20e21fdc3fe91450c5a2274421945704160afc38e80d5272612842ea932081f3000c0cb894b1981038e025824d04f239e42dc800281233fe405080711f3a012c0df80070cfe00040488509015a2024421820b03d2079c83890650aca105c57c40919ff2028402581bf000e19fc0008091015a200c404888f1086082c06a81e903ce41c48328565295a098c68c906b29225902048c5110a1e41b407c906a80e301c42ea85dd20d2001c02581bf0cfe038c05680911011038e288850f20da0b5c8354071800e095c02581bf01c6228c4048071197e02b4834906d0a12143c83585fb0c3203e47ef81eb033d03e62ac81bf000252b48388ff907a6043c2c940e3837e001c33f8091908619847fc4071887a12dc025867f2866127c24d942d20da1b3406a855320d641cc7fc8fa7058a221c82f82c913aa4172003cda900e203e425980070222419c04881d3037e038c284851f1e42012c1268e7909aa000c83790691f3a177413e80ad100e20ac3f38fdf0396146a13ec00701c6024428f8f2104c303f47fc424d90da03ec9a240e3800e038c04841d38122001c00081d30a3e0cb20e9c1d31cf201c4004809301f1074e088906701f2001c269906909663c8443687f7113a41bc43190710ff2201403c80910aae01c400081d320661654284946b132a0b147ca905f1aee40e40ff80bb2a6a05920e9c0f9000e02442ab80710002017c25980bb0e1605a42ca80350a120974162946a837b02ec4d24091a0de01c40de80031cf20444833906b087e001c07c84b309a641a42a581d31e4221b428780910fee17542ec888f20e213b42ad81ff06b9074e83580f9000e134c834854b0222419c0008071037a000c73c804500d20274259809f03a606fc0e48ff91fbe040c64583d303c61fdc83888f70ab607fc101c2f101ed))) (q (ReplayFast.packedGroup 6 0x40518d1920e2023c835809700063da4000864727320f747908fdf0c3652f204bc0010146387a048d06b0002028c68c90710a120e12047c7250ac642446a640818002026c04b809d01324174790906b1fbe0c442238523076a07e47149499273100660018f690002035c21188731e420844162801903e220f2002c0810009020e284850d090a01747904081888a133c80284a880a7000c7b481ff03f63e747fc8fdf03821982003cb3524a62c62002c0031ed2419c836800120de00147ce811f1ff21a540f28393038e07047908fdf03f63a1434b40059c661a547fc906720da41bc26080031ed216f400281a7000e002626b8ab4800f07fc0018f690002071c0e08f211fbe01440608e8527be03b2002c0031ed2330450781c11fbd000e0008007000a020c833800320d200247ce812700a641b40d5917712ba39e40e5808f1e42151c2a1809f00b25014ae1907120d6058c2f6844d06720902029c00320d2020c83380071b52156402980910c86252c2e587830f162fa424c8e7909660114040409180123e74093808320ce41bc002895d1cf2131405a4053800641a42ac80091f3a020c833906f000a001c33f87fd11ba014c04884a90baa252c4ae8e79098a1854041800500123e74003800320d212a44a585e90bda049c6d49149022a47541b44091800641a40418005000e113c9f0813680a7000c26990688013000c834808320ce41bc00280070cfe0004029803702523f7c04880091cf20114058906d01021fdc3fe882710861f9c0c78587065a3fe43f58f208163002473c805302523f7c00190690106419c6d4808f166a15243fb9073104e3c5c2ea87e68013014c0038083025a4f8400280090162024c00190690002001c04180050d2a1594094812b006e008401780351b52036463684a91e421ab40b5832d22f2191407640b180a604b40958037000641a46d4855909aa4522048c12d025600dc00190690106419c8378da9096613040484053800641a4041906720de001400380b1098213148368e7900a602ec0b486431296172c2d4961c816305b40019069010600140038da901623f7c06d8e7900a602ec0b486431296172c3c1878b17d245da06dcff90106419c00280070cfe000403c804b034a1ff442187eb1e42027c02c9405065a058c0af8160816b0014003800110da3c84a0280b5065902c6058907103e641bc2ed800320d2020c8338005000e19fc7fc869501b639e4022804b02b21ff4421844b083a50d206dc05309aa2b144a5817e816305b40418005000e38ec9f080b1034a014c0bf40b182ca058c02f915c8097011464540038106419c8378005000e19fc25b80030b72190c2e5812d00963e742ee953311ae22744138ae5285a1f9c838871520d5012e00380030c86020c2e5812d0776252c2dc9067087a41bc25b80050cfe00048578ff91fbe10248389613032e39e4022810300fa1fe43fe8895108625ac3f585090271000e00280070002012c0018f21280a02c47ce8127016b0884ae140b18096000400280031e42501439e80070c8a41bc0419067096e17740588ac50b0e41b429a81f51fbe04a472e8694816341bc2ee816d0096000400280031e42501439e848f0106419c0038da90bea199433683ef01de45147ef81f520d9000e025906f0106419c25b848f000a001c33f800320da161c0588f9d0bba2b142fa86650cda0d347fc80dd1fbd02c60258007000641b42c38083014e19148379067096e00144ae80db1cf241ac29e80fb0a961cd488f86cd02ad012e837808320ce12dc0028001065a3c84058906b0a1e012c7ce895d1cf2332443680b50fee1764447907111663fe40ff838e809702c4835854b000200141968f210106419c287804b087a41bc25b80070cfe177499289c3113e228c30c889522c6237400484690fce18547ef835303060d32058c001000a0cb4790848f20de001c33f80db1f3a17740588ad71ff20374abd8fde81bb25443f540dba0de020c83384b7000a257473c886d0fee2274431907127be03e2058c00520de020c83384b7000e19fc2ee93251146458c46e87e70c2a3f7c1b481290379000e837808320ce12dc00280070cfe15140d58101011e15e473c88c1000647f4a198f9c8107001c058863b01b641a406e808320d644fc311869481bb001c05886450b92001425980bb1299036e00380b10c8a172422284cf2175020e002800101622ccc79080070c761724837867f0a96110406d8e7900063e742ee8ff90936079407e8083114614e40e1916310863f7cae48e13069a10040fc906481b7152c002800101622ccc790906f000e21b405a88010bb2231c838810f0d1a41b2058d06f000a001c33f8001016241a4037815120da2164790809701c641ac2a580db01ba39e443680fb016a1fdc3fe85d50bb21774070884320e23e742ad81ff1ff209043f58fdf014203dc20b82f10426419206ec0db016241a4071906b0a9600140a8906d10b23c8483780070cfe136c06e8f9d1ff2177407e8083158a070c9b685f50cda09b206dc0b120d2038c835854b000a054483688591e42025c037806120de001c33f84bf1cf203748a0829b05423e7405d8ff92066417c2ee81e500920b344398fa720ca070c7ef8fbf03f20d3406d885f0cce142452340e382a241b4058906920de00040b78e79097e) (q (ReplayFast.packedGroup 6 0x3da421d8447089a419c83485bd096e176406640fb9b52000404c8f21014e41c428f855720de000c7b494c10bf613fc833906908763fe42de84b70811029e28f862d03f60ed414593c1004a1abc0e780c30e6e4de48a2921a813341bc0018f69014e011c7fc80fd038e03ec006907101323f7c316913f20ce16f408a8f9d285619fc4904115a7be0fc49c6892081333fe40018f69038e0034837812103c602d441092e50132419c41f913f106a31aa07dc4e301f6000c7b4804720de000407e81e9038e1a0c98e800d0416142404d884120ce47f4431906909aa045207dce7901f601ea08ac55f0b2503e673c80d78542417a03dd06f20d602940018f691cf20104034800100f641b426386810a8e01f4ade87f70ffa200444e8827115e23744638c910af23e74284810101f2419c2de88630c2241a42ea92230bf653d4388861927a21b3437180d720e603dc17894d30cb200144eb88f6820341ac2b1876520e503e6837807b20da1a0473c84c70a8e000c7b4804100fa200446385790a121fdc4138c911f3a1ff446e80a500d20004a5f861927a2035c07b82f114e23f7c09780f909062ce40968e2320d2019c2ec861481f339e4837906d098e000c7b4804100fa1fdc47586810a8e56f426790690bb21f5c32d40d780063da40fb82271ff101ee83780031ed239e402080010aae01ec06b8591096601f43fb889d09b20004837906710c6101483440d780063da402085090a3e14647909067098a035c126407b8cfe41bc0018f691cf2010403d87f70ffa227446e80f920ce13142de88630c2241a42ea82d681f300042b640ef80063da402085570ab241ac83484bf0bb20e0206bc1c71ff1034e24192f31c1d02b600e84b320660b3482f800d00063da402382a10b1e39e428480fb1fb1007681982cd20be00340018f69008e007426c82a10b1e39e4284824c803b40cc166905f014e3e54839800d0006000426c8307058a1be43b1833101762fbc55c8e3d15761d1456040178c86120a006c0d320be02b473c800d002e018c363801d12460b14164811881a70a5400b40ad8536005e00b903300063da405681211fbe02848368101008e0004150905f059a4ab48378ff910161a247d380d710ea034c0f49065064a41c468c8136802f005c49f8e78802f03bc73c80031ed202b408f8f9d02423f7c0fb8017001a41b40808047014e00047ca8d7700f61fdc3fc889d100a508483580f90abe1584834907105ba31c2056c00d20da000c7b48047014e00048378115088e03740568e79049a21b449185090ff20b148df8141027e16e41a5813920d215140a8903301de3e5411b8a83060e41cc198815709061c340ac87df0eca56f20accb5b152d055e03387090e16069c53141518d8e4a9209cc0031ed2011c836800d20de045406e80ad1cf221b43fc91bf028216e43fe88dd049a133c096c5090df2038c24191570aea018c2ea80670c2902b600681150006015c05684d122ae4f6407195090e02498a071c447088617ea056d06d001a41bc08a80dd00063da40239069015a14240718141103a209441988df025a41c42ec86810c2104b622380031ed20ed4aa08fdf0c3221847fc40e3815a14240068057022a111c2dc9322815b41b400681150202000c7b48047015a201c41081410b72137407140dd897603748344115a0de0034836810100063da4023906b0a1a02b4403880d1042231c0a081151cf204b425d860920d24544150830920be04de3b39072825b00340018f69008e41b4837906b0a1a045473c80570b720404056880d118e150c05385790d0217f483889bf20d211142688c6d0912121438187391ebe3f3208ac4c7049900368369067001a043e260906e801b41b483380031ed241bc65f8807104204042de92e5002e003207cc4b3000203743b18f3a81df39e48198afb20bd03b629180012732000c7318001000603b402e8523088e1c2c24540ed8a464e6473193d281c74f4c790844720d2000c7b48057090a14248378ff91c3248b456340e1897641ba06ec4b3088e000c8ab93d901c2188c06e93c701da39e2070c4b322ae4f64223800301f20384071852101dd03e6259844722ae000407c85fb0c4e043c3b1906c821f15ac2598003003a4f1c02b848481f312cc8ab93d9088e000c28c8521003a03be9e380ed80ae3882071ce7901ba12cc0708519003903869ec844722ae00042fd816b12b620b4242848320da018c37e80670cad03762599157000241bc263906d227e1464316816b16e9036e0f280031ed2071c07e80012342114c414882b0cfe20144208e190a12143c83384db16ea0e9483840d980060dcc7b4409980063da40e0812120de02649728e790136419a05ac0031ed220dc95c40b1861a0c6482f809720c9026e223805709b6116a04cc0031ed2078c97c906d0132040c9f3838b20e2419ca09913f20d2186425f890e8133078c0018f6902423e7404c8e790206214c1c5883720ce06b430c913e8133000c0d08f9d1ed204848a0906725ca207441395570fce41a42ea9618812f0424947409190c65154972408f8002028c68c907100063da42ae8ff904c604240f48fdf0382186c105952110c10206040888f104e01bc82f80031ed2000447b82f905e641cc82e80a31a3241c4047906b0882024404b92bb1f3a047c45440979066) (ReplayFast.packedGroup 6 0x417c21b85ed2626108c3818868802b0014835809d20de003483281e7060a01ec73c80150133042406b4015800a41ac04e81e7060a01ec73c843f00063da42de804d240220449cf8821112e481c41e84670a12143c790805112be3ec40df82c5012e4b9482f80152882258c82e407b80d2131408191ad009500368379071000a41ac0018f6900020804006855b1a9a417403d9067009a16f421f80991cf2069c03484c50206012c3fc87fb112a119c2878f21013e3464839819d03c607947ef8f9d025e105c99f409980063da4837807b20ce16f4838800520d6000404c907312d2346479080a10a1e39640908fde8133000c7b4807b20ce01348388201000200342ad8d4d20ba001483582ff01323414050809f1fbe07540e28f211282143ca8a4099800a41ac82e871320ce000482f84df053640cc9fc8865116a49fc03a407ba0e2003403d8e7909b60804000855b1a9a4174002829b054240cc82f809920e60c6490f859322724c5a04cc219000a41ac0018f6900021c4c78392b51e4101ee8388201000200342ad8d4d20ba41bc002906b013a000c7b4810300f612fc057906920e654c4a0982ff0baa30cc7ce407b8206000c7b4804120e20804000800d0ab6353482e8c8b0ff2201403d8f21038e02ac3b58f95052a417a03dc7f7242a0804000855b1a9a4174002809f162e346419782c529220bc4156400da0de41c4002906b00063da4000906d0012042c3448f21013e3464839800d1cf2010400384c7191656f483387f710021d9c02e9215118e417c03880c328821b5c162905d206608644b1400d80123c84837906d0d12042c838800520d6000c7b4805b001a41a403d90670a16033404c407b89ba01ea04cc50b14b501ee15080091e4241c4836805b0002027c68c907320be1d9c37c400d8002027c68c9073040200148358565001a03dc6a682f10616417482f8b890ece23144ab88f320ce1d4422284d1263d016e83780030966130425d94c920ce41a4007d30503410036002800112d208046a694908013000c7b481c70019001600180991e42016c028807b000a419c29184d101c50016053807b01323c8402d8051001241c40078fdf20de000c7b480010182147c2918f6320da419c26086810b7a02f430886170baa1eec00280b50ae102f60018f69024223648df80b525c901ee04c8f2100b60144004907120de000c7b4800120d2176403d80c10a12147c291906d20ce2224ac38a5a80f70024838906f20d2176402d80031ed2003c7ef812101323c840df809120ce03b404d906d01ba043202dc00920e2138c096400980063da40078fdf02420264790906f00f6147c291906d20ce002473c8107016a207a004c07b01323c8429190670a3e41b4284906f00063da4004906914b6225c4608ac71ff1002603d80991e42016c05e80031ed241bc29190670b7a147c83684c11ec6003c7ef800900063da405ac1c11ff1016e0018f6901323c8403d852320ce147c8368f630a12003c7ef81210002016c05380be80b7000c7b4906f0b7a0134260802500a2016c73c9033166a1fe444a91bf14b611b40a19069046e288458181a30e0a4b5a03dc0031ed201ec8338561001e3f7c04c8f2120de02d4012805109fe39e430c84c5121e3fe205ac07b20ce026479080010182029e0df8ff900063da4837800f1fbe04849728821016901ee04c8f21000236a4a2f862316ca4e641fe88e6801f0264790906f014a0004053906d001e41c42b0862d03f603dca6082f120ce130403d81bf1cba008401b8135018202fc3ac937d0a120b1468c830b20e6417c2a4876710ed01ee053906d20de0264790800f20e2158431694c120ce000c7b485bd009a01ec7ce8ff90d123c7203dc00f20e207ec2b080991e420294001800127be04bc03d8f9918de0d0420b839c80f70264790800f20e24f7c7fc81cf0c5a04bc2b094c120ce07ec00080a501ee029c836906f00a201ec284852501f61d6415f83fb1a321cb207dc4c100063da42de804d087611342339069019b225c4608ac680f70264790805120de029c836800f20e23fe4344862d025e1584a6090670982000c7b485bd03f602947d8948f295a140c21d906919b603342ea83ec801f029c83680991e4241bc27180031ed21a0403d80fb1ff207a408a810b04162104423882b118e32447ce81f7025e003c833852301ba24cc08080a5000203dc08c8500801f042c34081e90416211c4638841104220f405284e300063da400084c125ca24cc005800f0202080c04240fb81323c8427180a720da01ec028906f0d02151c05280031ed200040df895f0a12148c833804d0b7a130407d8579118247f4415889711b6218c648846708da185c8348f9d08760d4c2af84b106860e6a07dc0a720da042c7fc407b9cf2041c03d40a781323c8427180011b52147c053907101f606fc4af812d9cf201ec0818ff881f703ec3178da90002026479080a720e2147c837812d0366257c42c8ff91cf20f4c833412d81f6189c00193d100020264790851f0aae41bc7b48e29025a03044ef885924e6009483383690a0216f456483ef0e6e4bba096c0fb1b52000404c8f21014e41c428f855720de029427181b71ff207a408a8501023239e4081807a82331c4417880511f6200ec16282b5042a2a2c82e82ab066602c208ac6830006))))) (q (q (q (ReplayFast.packedGroup 6 0x647ce801d20be0a4c81980d101960034833800b03d2001483580031ed20004023905d05fa0bfc10c906520e6006c95d86251086028404f867f1dfa082a023c0191f3a007482f82f1001a419c00580031ed2028c0239073060a41940fe891f20d20144048906e80a3000c7b481bf038e56947904047800a41ac005854d00063da403f862503ee19fc7ef81c10779007600082f705e60be4832905d20e6028c95d401981a20bc4002906b001a419c21f80031ed20134005854d03d2027408f91a125ee20a445880191cf2036c7908047003a417a023c051042a001483582932066086482e82d928820b0c284871109dd0076005800520d60bdc17982f920ca4174839808f0d0641ba00cd1630ffa0362006c00b00063da400c8f9d008e46848b187fd001a0dcc73c400d80323e740018f690016011c8d0882b1082003402980cb0cc219fc00e84b3000a41ac06d8f210a56163a029c00b00323e7402380031ed2047c002906b0a9a07a404e88a1043a040c07c40478baa17840234019801a006473c80531fbe02840fb805b20dd01ae050800105e203dc2ae9073060a0bfc1c8906480b7040c034800520d6002c2a681e9013a000434180ef04061dba029ce7900063da4002906b0f36002a00cc00d000a41ac005854d00063da4837868300a600642798fde8033450402b801d0966002c3278005014207dc097801920d21114a9886771032388200cc00b20de1a0c006800520d615340f4809d000201bc14d82a12066417c084801925d2419417c92bb20e5014e2ea85d9008f54c4834401da0de003400581e900063da4341800f1cf2007404c820a803b20fc402801d0a56000c7b4800b03d20034341800f1cf2136c58b82c5107a4504002906b0a9a0a8482f8a470b1e0424439855920ca0204834401d80063da400581e9001a1a0c0078e79228206847908e190a12011c0ea80a103ee0a6c0018f691cee0034819801d06ee01fc82f404789b6015c001896d156e034c14d870900ce2afa007c041191648447a4400d80063da40df81c710b23c82005c00520d6000c7b4907120de002c2a585430a9e41a48369073001e003473c804119161fdc413804720ce133498284451f3a063c8d04047a0e20014835800b0a9641a42a1906d0a9e41cc007906f00063da40068e790082322c3fe88430ff222543fb921501aa150400085bd087e119c284850f09ce1394790890f013e3f7c0fd8a7501ee01fc82e80b120be06fc9fc927320650036838800520d6002c2a590690a8641b42a79073000613540069067002a17b45a4401580063da483785bd000a41ac7ce81a1023e53240558f20801f41bc0018001096602bc73c8b49129e17b401281a1012900360079140801741bc838801520e6002c0578e79001a41b4004805b1e41003600a907320de002c0578e79013212cc006906503ce41c4002906b013a000c000804720ce45040d081ff260a29d4834905d05fa01bc40b887505360a8481989db20bd011e00a907320de002c0578e7909660034838800520d612dc83480a716923c842ea85ed01b63e72005c01520e6003483281e720de41c4002906b013a000c7b48001001639e40208103191603343fc87fd05ee0bf4402884320be29d4023805303f63c843448fdf05b241b40e0838b162e419a005c00d20ca026400580ad05ee035a005d06f20e2001483580031ed201ac005806f1f3a41a4060906d00123c8405e90670b7a142c05a40c180de41a40358f9d0bda41bc0018f692826135497d9067298e16f44dd40ada0e200548398569001a41940f3800520d602740018f690002204440b88f7100a21d441e80471e42027c02880ad037e070405f8fdf058a07ec07b830d23d6417a056c1e7000a41ac04e88f7107a025c06b404783ce000c7b481c7001239dc04b8209058a417c20e8886802b003483281e720e20014835809d00063da43a08305002a419c0608f21008e03f40e38009015a033473c91410342504c834806f08822f249cf80c9107a025c82f40cd80d20372056c0031ed2030479081c701fa0054833800d20ca0c140f3906f20e20014835809d096602b473c8069097e48048348853260a3e72056c4b301823c8400480031ed2071c07e801520ce003483283050e82079c838800520d602740008057012a0684a09906900de204497488050cfe0a6c0568e7681830054833906f20e200046d480c10966038c73c805b20da156c58b88590a560332071c001098e12fc83690690a560442060c00d20ca0c140f3800520d602740018f69018239e40348041020603768d68c8a81830054833800d20ca0c148379071000600046d480bd20d201bc060906d0ab62c5c42c852b09b603361fe822b228a1642060c1e7000a41ac04e800102161a247eb92e9118e01c60df8071273102f626893051c8d00560069065060a079c837800520d602740018f6908b216f403d8e79002a01ac005806f1f3a41a40558f21014e02d4284850b12be41b461184d5137502d6002906b087e000c7b4804d08ce224c44c888f104613b40a08619037e07048578fde814f116483784c1014e41b2055c50f1cb10056002906b013a41bc006906503ce0c1403d8e7908b2000c7b48015098212dc8369069014e3c8407e850f2b122042053c4b320ca41bc83880030a5a532415085d31942) (q (ReplayFast.packedGroup 6 0x3f61f5931a809b01ac12b804d027a5184535404d8f821e1409d93c328c20132035c7c10f0a04ec9e1911100d6518409e87d7159a03ec540406b8fae01ac09e80fd0e1a1c2407d86f915aa1ec456d40fd8b721c3406c8709151e3ef42f1406b8f821e1409d93c32221001607e919d020e0014035813d143101ae08080fd233a01aa083c25701f603f48ce8a3a82031f043c1813b233a264c07e87d9127900168ce87c10f0a04ec9e1800501fb1f043c2813b278646745a0878317a603f4559813d175e264c14240fda33a290c07dc3f728c246745ec95911731001e8ce800708650396aa694350792180407c94352a7a45dc1f58d2701ca51d493740f9923618143ea87dd1a0503be5e38497176503b62d2853e81c7144442740e19eba1bda06ecf5b02b9036e01a802f08e225fa06cc0b114c9035e4d8806681ab528c259824a812f079c04b40d3879a1952068c55922e102e61fe80b8819b191410f40cb8f4e0c02064c7a70d3d00a60898028808f1eec023404b898a012a061c7a70a0d030610b826680b301645dc40bf8f9a073205ec3191e0102d60218c7b17ad02c63eb86f8815f0b4c7e440ad8f4e181c17d40ab874226ca053c13d1f91020e0418af4813b404c85989b880b719147c1404780b6011a04cc2312869025604a8e5f02123a3a04ac10502064022048ca0d0826125c508408f8f2215ea041cb3f178502063d1859d290501ce05d8fe480e302ec59e406b8fae2eaa02dc7a70c0e28ba029c84d153101464358072809b1f5c5b740478176289a00ec641147d006e1f582b3081e0f9200cc7bb0f4e0ea436a40158f4e1b52007c059025207240b0400d8072009412e400b820a4fe4021923e80131f945e94007ac8e0682002c7d71679000e2e285b280033fe4000800b03d20034836800902161a14790800720ce000c2849399037e082c4208019001a41b40048f21000e419c00080030a124e6402e80c307fa003c002906b088a020c243864b04d5000e006800720ce002c83686850c9e000c034806f1cf241a434a82a10612417c839876713d5000e005800d20da1a14085800520d615340f4809d000602144c1883d254d000e0039067002a3e740018019061241cc17c801d20bd0066006906d20d20384002906b088247f4006906d008e31c2001c00d00123c84003906700ba027c005906d0d0a042c0f4864f000a41ac0018f6900022104460820b042245440df81c1063e02fc5998fdf20be0b64170812f215e16d4a6e8630802b0034005906d0d0a042c0f4801520be006c00e9073003220ac42092a68033000c7b4811f000e419c007801900150076178800d00123c84003906700ba00046d4830505fe419482e944105b214cc298842d0661006e0018f69001a002c836868502160014835854d0afa23044158c9120dd00560018f69023e001c833800f00160034836868502160014835854d03d202744659073002a15f4460882b0033468445485d508fe41a200ac0031ed2047c0039067001600348368685021607a418f821106122104834882b1151001e007800d00123c84005906d0d0a0014835854d03d2000c7b4843f0a16001c73c810f0176013422c810b0af2230446188971086119c105813d037e305c5ab400f80160034836868502160014835854d00063da4259800f20ce013421f850b0af2230444b93c520dd003e00c9069096600340048f21001641b434281e900063da400084d11cf2003c0918014803312cc00680091e42002c8368685021607a4002906b0002110400c906720de176463888a323fa210c460807125f10066002906b0882002c006906d0d0a042c2a6850b0af2230402391fd18e100560df9398801b0064002906b001a419c005854d03d202740018f6920de16f403d8e7900363f7c00e861900a200540fb812f215e308c02984b720d244ec837800d20ce001483580031ed216f4005801b1fbe014404e854d03d2006403d8e79002a07dc097801d0c3242bc6118053096e41a42ac81bf0d06000412b82a10b26417c46a810925d227644ce832112f5014e005906f0d06193c616955d0d210146002906b013a0034833800b0a9a07a400c807b1cf2000c7b485bd087e12cc26a840920d10076002906b013a0034833800b0a9a07a400c906f00f639e40018f690b7a1a0c02888d700a612cc00e861080a741bc02888d700063da4002906b00160034833801b1fbe02742a681e9003201ec73c85bd0d0610fc000801500a6100c30888ed096e22c483484ed0ab249fa029cda90baa17649fa90690ab24bec257844f24490146002906b013a0034833800b0a9a07a400c807b1cf210fc000889d111e23ac43184ed080641a4284801d2879006e09081c10c364b94746886080330034833800b0c9e001483580031ed2000417880190baa006c73c801d008e41a42ac92fb095e00cc22780f720de0054a6387030b7a07dc7ef86390c361dd464c404785ba002a00ec4d50039006e00c800b0036134c00ec2dd20d1006e006807900390066065800d003239e400d801d9cf2419c00580031ed241bc0d386830b7a131452e885714b1006e0018f69001a419c026800b096601f43fe88dd20de1a0ca064019800a41ac0069067087e002c0018f69003212cc26a9069176a41ba00cc0191f3a000c7b4801b02423f7c0fb806a8037) (ReplayFast.packedGroup 6 0xdbc1b890e707a24202069d461233a0904003405784ae008c1a59461233a1c240698007012209044bf82a100ae05a412296471c39034e3e087830696095ca3081dd0c86264c7378161005e0fac76240af8e1251848ce8bb7004611640268bc50d321ae448088ad0e1a2e840578bbf0c061ba2057c04d233a2f1434c802308b21ae447c88f50f821e5ca308bb70e1a2e8424b86d904be1bc43a08249179e1e044cc80d3015e229439483eb06a9034e8ce8053148502be8ce8bc501a60fac05740d3846a08dc152832b15ed02be8ce8ba128c21c0c44891ab04b1008e02687c10f0651848ce80230fae2edc3848bc5015e1c345d040af815e2efc9f082d3175d02be22f8ba705a616b45d740238fc61c341a580d30fae008c129804d000a1f043c1870328c201ac04a82570202059439f81dd014f1a8c7bd4095999602bc3848cf480d70a84035402384a6013400287c10f061c0ca30919d01f603543a487470e86008c2568f65095e029c01b802501e63a0c0ca8371184a02540d294d0812b173c0d181dc8047094c06a8023012a041c1b686d30292591c0938f75131e3dea04ac41d224e0a0c144810b021a39c47478e87012a216a086c6a316b60914093964682170a24141810b215212fc25c8105212e216c829410b85060a2485481050216131484a885b20a1042e84d885b20ad008e129841d0216041c89381110046043c84d82830512043482b4111aa6a1a8a011c2531c8638bc1b7814907a2008c01a953529a1043e89384c5097e4254141828920a2043679590a882170dc43698fc11c8613147db410790920fcc26284bf20f103ee129870328c22d2411c840d06320c3421b40d581aa03ec887910109723b3207dc0fb21ee12fc75940fb896e131475e40d5895a3d9425780a7006e03cc741819506e23eec7e784c11f95034e38194610136034c06a87331eca50fc7b88ea1098a431206ac7c10f06013438480050f2e518453b8ac50d321f5c19a80fa81a7026c8ce87030f821e040268709066a0d2c00287970f0651843a380d300021b3c06a8ac501f7313c9f08c35258e51f206ac0050f821e0c3819461233a1ccc2568f65095e00dc0128e2b01e6416ca6840d38e8e1d0489380a70e6629dc4bb820d205e2c32053c4ad095e00e413d409b8542543a035d4650b95014e15080cd01a6001c2ad8a46809b0134381805301350136026806b0123029c32187c10f064f843c791772a6a21bca828a4680d71c0c048404d8e06035465680d50e0601344948a9a809b035402680050e0651846678b270b3a2a6c07d8c7d0e12342411b806a81f71c0c8ce8bc7009a1f043cb80cd1a2e1c2464a8d0881ab1c2402680050f821e5c3819461233a1f5c6688bcb195e342c2ce8335153a035434d8d1b019a31fc035823712522ca2066c00728c2467412082570f821e0438182bb0c8a0b5406682a1049d035621291bd18fe11849968c5a814f1f043c1899328c246740c8932103fe001a04dccf90fae33da026c0bb009901ae231949f1211014e3ec8052809b1c0c0264007a8c2467434887cd28ca0a843294005800a1f043c2813b27861c0c003804d81aa2e1a003c007000a1c0c083804d01f6042a026c007009a3f2409e8107000a1c0c07d806a809b026c083813b0099026e0838007000a04ec3e087830e0651848ce80fb02160434053932d0c8a06840d382bb0d2e21bc9fa82a10fea3d9412795b3013601ac09e84a3185d04363818005000e041c07d87d902172b8c09e8cae814f029c5694107800e00143e0878502764f0c381841304ae262206ac7d71705024654e87d7153501ae3eb8ae0800f04ec3e08783000a1c0c4c9800719f2014e3f18d1e800f04ec3e08783000a1c0c4c987d70fb233da002d461000e00143e0813b0f06014c4c989bd198d014e73d8c92800f001409d80070f821e149e18783203a264c8884007800a04ec3e0878300a6001c97f8fc8800f014c0028fc90276518438187c10f060014386870900a601ac2e685cf0f9a546c003406b8b1e3f249e885cf0ce6224406c849708ae273488440538e121c343e0878502764f0c3c182571326014c026840b141a528c06a89491435014e029813b0f821e0c4c982570e121c34002878527861e5c38182bb00d62b3c50694a311fe282a035c6450f820aec3c1899304ae1c0ca30919d0342069c34b886f0d224fd404682a10fea093c3348437038a393cad984fb1a9a4aec55383c30dbd014e09d87c10f06264c12b87090e1a00143c293c30f2e1c0ca30919d04a60d3c24b806b0576191402981a1034e1a5c43793f505360a843fa8f65049e3f7478d8ff30c32078c40d406b869e1c34129813b0f821e0c4c982570e1200143c293c30f2e1c0c0268053941e2b3c2158a72809b1c340d3808d054251940a780d2800b0014026813d00a6518456880fb1509014e2dc804d027a00143e0878502764f0c38194610e1a1c2403580fb00a501ae2dc8ac105a6297a026c0050f821e1409d93c328c22dc4386870916ba0b4c5c04005800a013403582570f821e1409d93c328c2467438687090122565c0d381a112524fd43fa81c5078e17fc1294091955a2aa4555846112910016026859d00d6095c2dc80050f821e1409d93c30f2e1c0ca308335027a1c343848107142a2b3c048869924f5041e0d381018542))) (q (ReplayFast.packedGroup 6 0x14c2fa866b2315009e1f78027019a11145a1878527463ba45ca401b8c96006a003c64b0036001c0508e6302b6052c355803511ca02840ad87b3232e26ac1a44007a9ca001c3878e630296465c050822908e6091c033952480370fbc772800704d61d4a003c7050e1a278c00389392315001e02c93c70176001c040847b005e0584094812b006a1c344f1801b0c0e11648d183ef146e0f141538633015e241438b8a04815f181c49288f913910166386806a805f1c34057918a8037020423c870d183602044f180bb08f6001ca3d86430d223b7c057816100b200bc00d8e68815f020426c8e328103278c4a58080800f001ca38894b2315025601c80ae800f16943909197234611bc00380950c7a1724057898b030242bc64d8192815f1cdc35880ae812b025400340d38146029a057c2b9014d01ae321918a800f01ac23785a50e420fbc728806b08de0fbc2d28007289a2b2a003d1972346001c1b4846f015e3b74a3889ee815f001c23785c9015e06044c5400780d611bc23c85a50e42465c1f78793289a382c1cf83490c1e42bc11180d325463b3c00387af274a300a066c03b069255e2035c46f099e3ba403580cd232e468c01a80d90146022c19580d481b33ba42379197234600d448982b7125203565449409124d03362d28721232e468c1f793c70f920bb482683dd07b20adc5aa803a80d7133c774846f0b4a1c848cb803507de137406a80d928f64f4433c80cd01d256b403540d9899e3ba423785a50e4200d406c8f270692039c494841a81b3051c2379475047d0356267846f07de16942fa85f303021e14673823e81a7339c035c06b0075033633c83c909ed02be1f793c727921f2423d82ed007500d61c18034804300840b040a78e562684397409d8e6e4d8204dc351222102561f7879311cd00d61dc9436804300840c480348043008405d81650b920d1405d81650f261a3c0c487b7290e16c48af40358f6e133ca434021876e06245278037004200d401787b7290e0dfc2b294728123427485b8423201d0206002918a80d7089411186ef22fd016671d8e6f23ce173202bc5a724dd014e11883e2804b238c99c400587960012011c02300ae546c9798024809b014c02640238b4a2d0c2fc8131004500960128c12804716c401b802100464f2202bc5a5279217e44d485f680a70a440b284ab18da16947d14025804200945de818c809b03b40b240239d261b0c4224007806a00843598e14800b02ec0039111009a001c029870700462e0434c946116e2565c0028091265a2dac56e8b6280471f5c011405380461f5c00395970e12001c5ae9111000e2e04a308b71009a0244169901c804702ec01180072b2d008e05d870d000e1c245bf80530dee2e3c011804d0df21d54888809116cd014e003805301761c245bf40538176014c003911080a7013434c8023000e001404880cd16ce2b745af4023800e518405d8b6e800f5184011809500d61c3438480070df23334647846100a6095c4948acd14922c6a029d4610046331c003c06b012a008c02687c10f2e1c0c38687090df2001c04085ff1f92034c4948053162a0f0c47f400780d6001c04a8fc90136034a003c04d00461c3437c84970e12027419a806b012a00144ff805718f2029c7bd886704ae034c00389290c8a0164150829b011a10dc592886f14c23372053c0230e12344c38680950e0651849f98007014d015e04a805700461c0ca3090f327e6001c58090fe813b01ac02b8023009a1f043c0870328c246745e98bb317561c3438486f9178203bc2ff8461013a1d548798ba3179a4f64a1f81ae80d7015c01187c10f061c0ca30806b0e1a1be2035d3e1077619cc13f85ad096601ac2c7849327b202bc0928eca815f02bc26284c11d8d02be87e84c71d61025602b802306961f043c1870328c21c3437c809527c2173c2d683bb299e01ac2c7827f0ce60a442568492812b008c38686f928c2212c011870d0df21c2402b834b000a025412b816501b10256011870d0df21c2402b834b000a1f043c1870328c2025406a80af01b33ef47bb40d58e1a1be474b93f3229e054c11c82a1051e53e48a98f6d1f4200447bb8f811ece0bd407140afa776059204ac6f904fe19cc7de90fe80af015c011834b009a001438194610e1a1c244488a77199a344c24b8a9501aa02047bd8095014f1f64678409584ae0244adf4081a8c2333430185ff19e20244652405788b2008c02680050f821e5c3819461233a107402b8bd309f22bcc13b8237261e241c481888106ae0cdc987890310d608dc5d986990e1a1be407788ff1e7e1b643a7826510a2484c903887105620b4416780ff064d015e19a804d0d321164002805724ca1af202bc023066a013434c8459000a518411b84f916362cbc5118081162a02443ec8b1e80471f5c3868057012a2a4ca3087030046224402b809501b201343e087830aee2a1424b8603220e163c518851908a2149c31889cd2219025604a82a100ae02bc19a804d000a1f8c06d892f23de2c8c38480a681b70a84a3240958fc602bc011805728c2001402683351f261c0c8ce80950e1233d40d38a4d046e172411a8b2307ea0cac65192f30861035606d951a814f33d411b8a4c80af026c02b825728c21c0c0118891015e0d2c002919d01a6029c03091b902c200d43518fc12192) (q (ReplayFast.packedGroup 6 0x37dc241852b0a1203446ac40498162052c3c88793024234e469e8d4105ee01bc25b8d3f0906146429585091a8634ac2a5804901fe0b348ef81e71a610486058814b0f221e4c26284bf1be63744241852b0a123554068c2cd122902de6998d9b097e3682036c0c90f221e4c26980b100da34cc6d084c51b3211147cd815680db00a43c884d301621bac37185590d9a1e4c05b806d0b26120c08980d10223052c69c84c51b9d01b605880290d9a052c0368d391bae369c26294d51b9e474c29587f7266e3542036c509005202c436687c50f221e4c3e1806d0f3e129c4b9810f1f36034606884c51a6a3d84695410f9abe3d8400840d19b5a3d846a9406d829603247d280b12b324f2c027806d1b5a131469a406d8f861dec39486cd0efe1e4c3ca806d042e562c42891d3116222543fb96631a7e34f46a58d43087e153c09084ef023a0344306846b12e61a4c696928728d903463c78793196e16f42ff8d2d07820a5c0cc8d2e819732dc65940b7829600a426986e30dd61b346a38dd51bde38246da8069020a0bdca6a8f6110a2484c8dd8d591162044cacc93cb01a238046fb8509087e153c2768123022a04b430c8e0703c235e42f6926e80f7052c3e385970b1e02dc089804b1baa36d47b08d58809702c43c98139146900a6014957f2b2900be69f8d411a66259c69a402982da052c3c887c70f1e1c3c21a955f0192013c3c8878f0e1e12cc269804b02c6052c3e3843512e600a40178d3f1a6234f46a08d3301962874037843d1a760a3469a821700f621c4909811112c248cc08e836b1a5e066499f407b85ee47ac09f82c52aca34aa017c78f0f221c3c259810500fa1ff43ff884310ea00bc6cb8d7f03ce108c950892c805f1e443c7870f0966041403e87f723a6052c3e38435005e36246c380cb1b0a0a346c080b524660dac6b78199259100be3c8878f0e1e12cc082807d0ffe21d43fe88430fee209c269877f005e37a46f580cb087a37641468dab016a2c2c17a812906d637c408e92c9033235d408781710fce152c6be8ded0c5a07ec4ea823c805f04143c8878f0f260bdc0f3842326e608445f5813f037e19fc305807b0b5e00bc2dd86b70849058e6d08d471bde37ec6c6810505ee079c03e812b0ffe154c2a588751c1238044ed89d51b8901ee6f48d5326e647ac0df82c513bd00a60278d5d1ace35a46b28d5b1a5a35b417b81e7084601ec589923b0a960b1416681bf1ad600a4008404b82961f1c21a80c91b9e34e46ea8d831b9a364c02587f723a6058c0658dcb051a369c4b0923306d635c49648973033235820b1c78f2abd013e0b18d3f009e34ca06ac7c506320804734810c81930a6406a816b019105b63c8878f09b21c3a06cc7910f26133493140d581aa376c69d879309b225640588ddd097e378a06ac7910f1e1e4c3ca816b01aa05b406540d59a760354141800101b2134c05884c51bc503660a58dcb020a379c3c8877b0ef21e3c6158ddd09662c2a06ac0d502d605ba06ac14b050603543bc877f0f261e546e58d3b0002377402282f5097210f405893ab0e0a1fdc3fc8de3113a218c6f29317072e37640bb89d51b76389408e80d9134a06fc9b98d8482ef378c69d84b9008a052c6e581051bbe152c1c3812b0baa07842ee89e51ae505be3c8878f0f261e540b4816d80361a1c230955f016105ae0a58c1082d3052c3e3843901971e443c787930f2a006c3438463019503563c8878f09a603520b1c045008636620afcdf9097e380a0aec4c11a8d056e3498c8081931e543c780150fae03220acc7dd2a49011e3ca87910f1e011ca92415792e635720a9c78f0f2a2bc49d88afe8297052c83141518f261e3c51687d71549053e3bf87c719cd052e3bf87c719ce1e3c14f918b0f8a1f1c76241498f1e1e543d380190c0e1d1c0644145828a1d343a18d12828f341c59d8d08828b29a468641439a6a35043698d4a81631be40588251000a1c6a0a0d157105e1aa418740fd863603f209fc0ff059a0c8a09cc60d1f9104de6888ae914da0eba09aca910f7104c615182a1086d004e009862082330f247688093152102460a28091083e1084804409783ce0bdc04b8843023104be36990ca810350d43dd918b2a9a0ecc04081871622280c1bd828f06fa0a6c0c583e681031f743d3879901ca1efa03dc08100f504b6040856e810b0204042412b81024962094c08126cd04960409452824702047a8412181021fb208fc0810fd104660408814822b0204900411181021fba087c081127504362b4819a82170af4275840d0aba1d8c3ab4107aa7a45dc2ad88fc820304f4469835681f7181c64040ef8fae039a074c17d19c9039e67680e70fba33ba073c0051289038e16482cd2079036e904850081b325cc6b140d58dc61c3a05cc49506be4b9a01ac03504e5000e5838743000502ce5748ae70e8a2bb2057c7dd1f861e64a528358815b27e4529408181021f543ee8a00810302b404089b5140102b63ed8081135a26d4040c00513f61f5c50340598fae302a029c5ab0b4e16a404a80b9007500ce3dd80bb0fbe02b2017cac317ce081c6394027888a4eda00dca7b0949001e003864b07de07642d294cf0296006c1f7800709ea465c3258035004e02cc5a2802f1c160334960841128ce402c673402f8b4a533c8cb814b006611145a18785206a) (ReplayFast.packedGroup 6 0x36001800d003e563c701401f80060034259815f0f221e4c2418003001636cc00c87c50f8611149e593492b5e355c5dd8d9e801b12cc00c800b0f221e4c26184bd001a36b46d784832796256418485091a9e36446dc82f90ece213a006c4bd098e130c259801900061e443c7801f0e1e1b346fb87c50f221e4c3e18795090625fc9a4806312b200e4223800d0a7605d416d89871b7e35a426491c303ad007e00c84c709661e443c7870f1b421b3425e84c7098612ccac68851100a37dc3c88793090614244ca8dfb2796356200cc0030296374c69c959f00321ff4421878f003e01240df80291b96012ca928dd51c660542025c14b033237546b88b8d1b0500a60248003029600a40234049803e000c0a58dd31a72002c6d3959f00321fdc41387930f2a01241d082a500be26947df81271af64c646b840498f261e540b2814b0f8a1e3c6e5802f87925612014ce330c422eb200fc14b12e6358200cd2470296131c6ea400b8032000c014800b0296374cacf87910f8e1e3c3e1870f051a0a0c2598de11b3e4d943d387ff224e21d46e182e905e60b1c191841d0095002e1468283029600a400c87910f1e1c3c2598049224e007c0278dcb1b2a36ec017800b1bce1c44275404f82961f1c3e182e9000610e4025c7910f1e1e5400d815300670d4c7198032803f0a0c00c80490096449c0a5877b0f1e1f0c37d872b003d012e0a58c11286901263c7802d837250da014c0031a8a052c69c80190ef61f1c3e1828d050634ec69987a7224e34dc17482c70052352c18b802c80531e443c78767165a2c940a48b268033000c0a587910f8e1e3c3c987c30f2a00a400c80491a8a1bac3728705051a0a0c6a08d4b016234ec1778d33096a1d9c0238d3f1f8600544bf805d069e1884adc404980320b1401480030dd61b94382828d050602c4024804b1c0a378417c84271625012e3c78795097a37f46ee82f90ece2c4c20e801480331bac00c402f80861e3c3ca87671f860be43c889e7275608dc4008d11118e1f7c5c44019800600bc01486e50e0a0a3414180b1009200646fe84bd1c090126ad18d9e803302c43c8877b0f261f0c00c8df90aa612e46fa966309061fdc3fc8509111e20144ca8d572b061ca46ff8599088213bc3898dc280331e443c78795097a1d9c00c8ddc805f00a400187910f1e1e546a286e5051a0a0c6a58d3b1a661d9c00cc14d003229b2014c0030296374c69c86eb1ba212f438280b0803f18cc6eb8da5058e3722001c003003e1614aca40038006007c259802901921f143bc87c30efa00bc6d084d909a637dc07f80491b6a0c541468de3008e05a42c4907f065e17cc02540498086052c6ea93ab0fee22746fd843d0ff6041403487790efa0bd405a8967024a0dac704811d262e381c2f985512c8e045499281731af100be001801f00520324017807509b2013c03d84b301321fdc44e91d3011212cc0a580491ba2369c6e7843d00d90126259958d009236b421e952f13da218c24e8db10baa36dc2a980a501aa36e203dc0c9003e00a4001802f00ea136402784b3029601ec051828d182202643fb889d016e040c0608ddd1bb6447c4f688630aa617546f280d51bcd03063c787950e0a0e9a05bcd891b1636144f688630f4e011c2ea82411b1d02660a58c8b2756360a03dc07b0fee12cc9d5812280f70c5426c84b3113a022403d8dbd1b7e27b4431843d2a5e17546e3849d1b8208042a980a519d204346e440898966366c6cc843d2a5e27b4431849d1b3a17546d18553014a03546d2407b913a485403484b3029608640448dd11b9e10f44f6811f0baa177408e8d71071a591a03ac4d3003d012e14681a503fa0e344f0402fab2a0324014801f00061364027930309661634abf82011a9a053c19782f101321f0c3bd872b02961f1c17486cd0f1e18cc6eb8da51b920b1c8d489e68007007c01484d3009600bc36692e30f1e007c269804b005e1b3426c8d3f1a8e00a43e2877b0ef21e4c3e1877d1a96050c18a828d1a761e9c0b491270b0e162483f872b065e17cc001404b9a82351c3bd87790efe1e3c3e1877d0aae15742ad85810b0a350c3948d490be63a2407c85d9092100be00f84d309b2032401484b302961f1c3c787950e0a4b8c6a5802f051a34ec21c83a6803f00a4064814b0f8a1e443c780b10e1e1b3405b8d391a8e34cc00f8d3f096e35042ac86e30dd6352c69a958d00f63d844288d2b1162027c08995990b26350c28480751a6e0c441978690803f34cc6a3814b1a721f143c887c70f261f0c241852b0a12007c1778d2b009626542c1858b100e55f490980f72b1a0c5469a40b7819202c405b80c11b4213146cc80d900c2055a060c7910f1e03240a5870f0d9a02dc37580c101b24f2c0308973021e3582060c0b100521e443c780c90e1e1b3405b86e30dd6030426281111b5a56348e987f72cc503062ac8069029637547048db5020a0be40608f6110a2484c6ac88b1022656649e585931c0237dc28480750a9e371408a81e11a9902de058814b0f221e4c05b812101a101260a58dd12b1a36ba014c0290e0a0122091c4b30296322c6c140ff89661b340a58d471baa37ec26c8043020a37dc03e843d0fee22748e9849d0aa638243728db500db085ca66404980da03240a587910f2602c405b80491a8e03466ea8dfb0972)))) (q (q (ReplayFast.packedGroup 6 0x2c207cc6190cf903de30c8504801b18dc00640ef89f60032074c6670019039e334800c81cb199400640618c760032010c061004100be67f802e81b7155c06d401d8f4e0072071c3c91d89038607080e31e520b1c79640e381c60b2a070d03d1e360b2482240dda61208dc58740038006314a06cc00314dd035e0018f5481ab000c09b40d380065492041c003010503460018924819f000c54f40cb80061e72064c00314d9030e0018fea8183000c32b40b9800613f205bc003142d02d600186328167000c4e840af80062632056c003132d029e0018cd4814b000c5d2409d8006320a04dc00315d1025e0018b2c812b000c598409380062612045c0031a5102160018c868103000c66c407780062f52033c00315e901960018bd0808b000c576404180062ac2015c0030056501c53740338006549400180bb00660cac022804114de08dc8c580cb0792095c0598063800628149ba933508c202c49968a56808b000c5968b2b0e8a2cc2020c0030e0218ca019c003172200cc7e1403f828a051a01ec5a7001900d61a08044800750d401a800303720102001c70b000500d60da87d51daa000c2df80bb007a1eec3ee8a03286e06e401f8bd3163a08d412182552602220449887bf0c1a03940588aa3019e024c1e48034807f1c2c01f405f8c8a018a029c109012d012e32280488007000c640403d8f4e00f201acaaf0269000e00187a70d25000e05287bb0096021400187870f1616a42d38693010224ac47d887b006a0da411a86c10d7611643b9806500a61cdc04a80a7014603a4672805f06a2215c87740538d26020449588fb009600d41b482350d761dcc43d80bb00a5019605d8693010224ac47d804b006a0da411a86bb0ee621ec04280a500ca24e404d40658d26020449588fb009600d41b4823500ed014e1a880e0806b1a4c040892b11f60214001804b014a0ff43258053015e00d4360845901ba0384a85813b1802027417281de806b029434986b5046a022c9a68235006a02d434980811256243447d80850006169c006878b0f0e1e0c05680a50d362cdc38c80b1054e0194672827100cd02d60018085014a012c0298b04806b02943b68034815f02949b08084813b000c3c5808503da029402580530d26020449588fb1eba1b0407084592a161f8409d93dd10ae2ff401ac693014a1ad401a40538b4e16a43c3873701a6014a04ac3bb0129000e02580a50d6a02741b4869301160214025809d06d2192c05283fd010224ac47d8003010a2c140da8e1728f1027611a80af014a021404e8235010a0d4c040892b11f61b0422c93e106a6020449588fb0d761dcc43d80bb013502be05d8693010224ac47d807790f601da045c32b01161db401a40858d263b54040892b11f6012c05287bb286a02b4466823506d202148c540ad9726012e3dd9437014a012c0da40a5a34a50d430387a7010224ac0d485be8133256c006407780ee0382044c45d016102163238abd070603ec1b383cb0eda549203ec5ff016101ee1d08257286d012e39e8645009501d611b835880db08e427080b0802f1ddc00b869680d32fc43eb8bf48007000c4734067800608ca031c003241901760018ed280b7000c157405580063e0a027c003077d012e00191688093000ca50404780061f3a022c0030f19010e0028bfe808306d4a1a80030c86056c01f86c9007e08d401e80bb0f7606d442b894b02760394057403f82b600fca038066807f056c06b803d017602c43dd811b0dfd00f605d87d50a2900e6a9e81ff194100ce3a286f6805f4bf43c591970c960fc49f1886f16e500a60018cc2803f15cc058401b88c202c2006cfe1001a2fda00cc00300b50036077800c802b0f24083400f88c61afc484400d800a33ac3ea80e68007007c151800280171304058400380060034017800a801b003c3c78158801700cc3ff88750fee000c0058019001a0054007814b054a02c4382801b008e37843b38de700020bd4acf80690f221de43bf87930f2a00a46c28323010a0b146f28ad9262e506c6ec83971f3227cc6b940338006003400a814b2b3e491a00dc14b2b3e491c00d814b0f8e4c6a00dc7fd110608d43c8878f0f2a1f9401c801b074e4fa44818881007a00cc1d5833512e60d5a019c7a7006500f63ca878f169e1f5c06140398ed23782014c31f06421ffc43a87f71bc236143b3808523d6379c6f293171bb1003e007801f82963044831400f8032000c005800d002a003c0a5959f05ea491c3ff8875064e1f6c3f0878f1a51003e0a5959f1b663604007801f008a00fc6d68d4f2b06491c6da8db110021a242a19340803f01f43ff880110ea231c49689331b5636dc00f83b71c9236e417c854917123dcc102812a803f1e3c056400f9b0202c40a587c7083a0f2421a800f00fa1ffc4008875118e3dcc4998db91b6e1c1498b400f8f221e4c3ca803d0082011401f80431abe36b46a78d9102ce059400780b903b64aa200ac01f02961e3c3ca8029002a34ea014c029000600be3e2878f005d00a6001801f12e634b43c9879502ca1e3c6a38e3300a900566088014803f000c00c87691a89003600c800b00061e443c784b3001a351469a801f1a7e00e4699870f0d9a3d8469593cb005100e625987910f26003400f8d3f000635149a484450053350425d8d46803f000c006815d1a89) (q (ReplayFast.packedGroup 6 0x1ea43a1869d01f649ea018c70d000500ae3848002800b0014001402380021bd408785db0bb23eb2010c7030005007e00180050c862ffa00ac0430005003601e800d08fa22942d6400f840203e2001d4370006462c1f5800f03720f8400a400f8006462c00791770c8600f42e583eb284e0034050807a802b001c00a8056801f06e4001918b0c86001c01d80572a7a00440988240800702ec0018fe3001d000e8c58023001e1f5ca1b805123a227d48d383eb000602144a3805f01b208dc0314003801e47443eb8023000602042ce91a700a227d4a1b803900421e9c06981bb016e007c2e088bb0061008600791d10fae008c00180810b3a01444fa9437037201dc090802a8023329c027400fa316003ca1b8a8d001e02ec7e18645286e474406c80110136012c02a8735019228140109334802300640084021a65a006a007c0bb286e00840699437231600cc3b987711f86003c01c91d1013a27f401d8035046a0d5c43f88d10b8602242898257130e046201acfc3286e1c04068869d140a24dc134870b018e253402e4033801e462c0198235286e015c01d80971f8602748e88257082a026c02e80a90e1602244a682690e021c8c05a8f4480673f0ca1b8033066a0192019d1d11f8650dc8c5803901160d5c43c80330006029a019c59d0f461fc2007d437231600e48e8809d01b202e401180bb1f860324007925f091900b603e80fb219100ae0448418804f22b443f401381de187a008c05b0055000e0288002801f118c1ab925f10fe23440074003a86e0044502918b004e0fac001809b13fa001c02b803b2636311c7a98ec50066004c11880bd0c8a1a5406781130246155c4ba40118006462c1f589fd00ae311c7a98013082208c402b931b0652017c07187c90d2a157467485571d2242c43944003805a50dc039834b000e0fac00187d7231647444fa8a09004e00d41d080d304b610cc98d80131d8a104420786950f921914674891f00fe38a44ef80cf022642c400880890e5225340198f44806b47442cf87d700ee28244fa918b083200d402b80e30076311c219931b0c8a031405e8033023d00ee1e48056806b47448c587d700be033c065811b011100c60448516800701cc00380390fc6000a013c06101c9008ea1b80219252015a003c0210046001c0269437004e163c321804110de1ecc2c983ad0229009e32480270a524b0a013c64900460124a1b4021a2ee00d2003c023004e020c3638229004650dc01180d30792008c003804d01a601ac8c5869706f629040d24007804600841148031000e465c022806705d500c6093806b0042169404a8155258611cc018931100760d241a382c1011e09bc1d84031804202540aa81990452049c0358023140a00c435386a5014201d2018c06b004202549618473030a05540cb8229024e013401185a5006202841a48c21011e17bc2f888190a02036c2b180b50d2a03048858ec9020a446a018c023140a01ac0108095258611cc0aa8197033208a4093804d0b4a01d40189425019a17bc2f89493013203dc04980cf13ea13a40548f4d1c3604147a34093804654f47784075a58611cc01180210b4a3b7464d80a3015a02cc4b8800d09d201d4049873b07de413203ac075013e02a479b86c5074601244bc4095824e327c96082eb13e203c41438161090209a41f487890d96086c3e5891081074b0c035c02300d5013601180351e461c140209436806b008c8c54027a8f6462a011c22d079e009c38687030045009e38487af00421c34a3880ed009a00d4013404da8e21c3405d87af00425394381804c806b16942d680210f5e51c4076870d006a17dc17580f30e064b2a01ac7b500421ebca3880ed0e1a1c0c6364023aa124f2438487af0046008605d83b900d60ee402893c701064b0c2d280350042061c36e89ae810701449e392c300420d8c4be407b9c72015a02ec09d0136030c5f68096808b011402e918a80eb4a24057405180a2462a033c0df03625252027c04f0d2101460889436809f21bc07c4045809e300a020c0bb1fca0104022805712520fac7a98c470fae103c208801314120432022c057125202ec06c89fd01920fac014805f1c72049404d404180ae24a405d80d101b21a6401c80a50082025c064804507d64fa403d931b1206026c18d8050808302ec0688fe50072036402b89290d32010403a91a68083015c49480d90d321e9c03d80950106019c020811d01fa0a7204ac057125200e419a87d7149a08dc04a40a58d322c3c06e930900ea1e9c52683350149011604b80751f85004e00283eb03722fe468c823101d21584335812100ae001405d83c917f2349c7f28013066a035a009c057000a004c32780d5012a01148c88b21020209d411b812901b1035605d8057000a004c32787d713ea4744053807d01aa09d4094c9471c7a033c2748a04824b018c8e8412380ae0f2420a41218376015a08fc1131e79047603380a90149046e38580d880eb08dca408074822b0fac12d4113a34e02a406740658372019201cc00501763f940888039027a27d201cc03923a10396072869082234f8c0098057800a034a01cc13b000a034ca9e947b22ee264c01c8056821f04bc86e40358f6e00d2086c6451ded02c626580b0821312d40584107897602c2082c4bf0161040e26280b081ff12dc05840fb892e) (ReplayFast.packedGroup 5 0x90422c813b00f251f401380b0801f005405d8021005600f4037800f009a03ec021804b0f4a016c348953d0c8a018401a807b06f23ab2007c021009a02ec01e806f01f6002c0008f65001e001402a802b00b6156c1208a41011a021c14d82a1003200a40bc804901c208dc530904e801f02ec002804300420134015805b0d32012c3d28055066a002c000836d002a00f401c806f0f0603ec36c8907123a16842ce8061006a1a44437871f0482290400c8048801700f401880650ad600ac01080bb0016005c00a86950d2e1ddc01c93f3003e191c030878500da257c03b82a100f6003c03a8a7d00d60074029400f80e6003a00bc02b0ad6005a005c56b0056002c00bc0170029002e2b580210016430c084807f2191002e2b580210016041c85e807fa7e61a5400a407b80fa00d203bc05f0fca01be02f8bb307462dba029d0fb1eee43cc85590211e8601bc2a281c700a501d603a90e721d60424871407580ea439407f90e080eb002c08390de80bb018c82d401d806a006c044805c800b001400e4073800a13da035c005017d000e099800280d300145444067800a29e2032d49d0005018e1e7800280bf0014034405d800a2f9202dc005180901660028a5080af001452a4055800a2d32028c00516a101360028c0a809700145cd4049800a2bf2022c0051739010e0028c1880830014604403f800a305201bc005181d00263ed8d1e800f001427b83f115bd00060028007001202ec00083a31fd1002600380010f4e00243ed800680271cd4009400780061c0c0019461000a001c018803700021e9c034803f220e03ec0028058807f0014a1f93f3095e446c88c84f717e5001e0018005006200dc6078709181200f403480fb220e224400390fb00362faa01ed461000500de018800328c20014034807d17d6007c34b80148003000c38680030e06000c8698043000200f474e4001800a010c14780010536412c01f836b00a212bc25680f309ee00dc0ca8374807f000c021800700820234022804b21ae0c0c4c0885522c6013407980511122430438482a1007e427c0248efb1e71014600194710081013602084af085e17540c281e102f63eba025c5670ec1012604f8041011a4f6402484ad061e1d6c0a0873105be3ec2024d47100050116001804101ea51c4257403f807e006c1e140438006431c384800521a603fc860801717fd010686980210082431c08280ff1d3a4304a64836505423ce4147829b057a427c000904b01d6435a020c0030042010474e94610e7d0106001802121a600f608190c128c22242003c01f000e2244789403b800a3fa201cc7c1000500d60028bea8067))) (q (ReplayFast.packedGroup 4 0x17c0108f65000a02ec3eb804500a20cd4006800f00e615742ad80ab0045003e1408593009e004a006c4eb007e1d0c019910f0bae3f12004c007000a416c3eb8056800f1f94002c00b000202ec0078009000a005401e806f001a01ec0038a7d0542090402e899f0d21001e05d8015001200f4037800d00f6001401c8785001e002c000806900e62e642c98281010e0a8414d80190d222984100800702f2337457783a315e5003605d8009000a005401c87810f0600f4037800b000200847b2800f003e54f401785cb0b9a21bc120888505422164520829b0a1214a4023810b002e00441ea800c802f29f404885dd172e3e447778f8b1f123e1c182884e8013005401080170012003a00bc03d001e007401e800b000200847b28017004e00ac05d90c900f6323c6668b6f003642f4012848300322c6a013cbb3005a2eaa00bc0390f06002c0008021007a3d94007802b003e172c2e6869110de116409d8017178201c45d98e3101f62bcc51f92fd04822164046829b05420b9c5308090802f00f40078017003b03ec5c54017817600ec00f80390f06173409d85cb08b21a4401e800f0016400c43e87db11562a8c05880790481003e0058001004202ec026804b00aa003c00a803d00723d9402f878301f6432403e803500b2007ca9e85cb0b9a) (q (ReplayFast.packedGroup 2 0x1a4407385a1001e1f5c020804500a21a6419a91bd08b2006c2e580348007001c0108005001a001c02f8009000600d403e800b0002279414d932100423d9400280bb01f61f5c8648f7b20ae0d3c0284009800e017c00780fb0011003e0038005004200363eb803680130024147800b0002045c01c8781000e) (ReplayFast.packedGroup 1 0x19c031803100ca00f400a800700be00140058001005602ec01c87830f2e000c06f80f30502)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40389 : (runProg 6 (evenMask 217) (s40389,get4 s40389 0) p40389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h64 h80 h84 h93 h108 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s40389 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,(R Z7418 u80 80),(R u1 Z3 1)⟩,⟨(R u71 Z751 71),(R (R Z4727 u120 120) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1558,Z5636,Z1558,Z1558⟩,⟨Z2245,(R Z6658 u108 108),Z2245,Z2245⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3570,(R Z7614 u108 108),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z999 84),(R (R Z4873 u12 12) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1758,Z5748,Z1758,Z1758⟩,⟨Z2459,Z6813,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z338 7),Z3782,(R Z7814 u108 108),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),(R Z5246 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1920,(R Z5850 u120 120),Z1920,Z1920⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6922,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z523,(R Z4242 u120 120),Z523,Z523⟩,⟨Z1375,(R Z5407 u127 127),Z1375,Z1375⟩,⟨Z2057,(R Z6298 u80 80),Z2057,Z2057⟩,⟨(R u121 Z2955 121),(R Z7163 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3415,(R (R Z7464 u80 80) u108 108),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z4774 u12 12),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1612,Z5658,Z1612,Z1612⟩,⟨(R (R Z2320 u46 46) u61 61),Z6732,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3645,(R Z7693 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z4901 u12 12) u120 120),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1790,Z5772,Z1790,Z1790⟩,⟨(R u121 Z2535 121),Z6847,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u1 Z392 1),Z3839,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1197,Z5296,Z1197,Z1197⟩,⟨Z1955,(R Z5868 u127 127),Z1955,Z1955⟩,⟨Z2757,Z6961,Z2757,Z2757⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4434,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1394,(R Z5453 u127 127),Z1394,Z1394⟩,⟨(R u57 Z2095 57),(R Z6386 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3029 57),Z7227,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3471,(R Z7508 u108 108),(R u1 Z37 1)⟩,⟨(R u84 Z892 84),(R Z4811 u12 12),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1672 1),Z5680,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2384 126),Z6756,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z295,Z3691,Z7743,Z295⟩,⟨(R u93 Z1067 93),(R Z5001 u127 127),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1829,Z5794,Z1829,Z1829⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6870 u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z462 u12 12),Z3898,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5326 u127 127),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z1977,Z6002,Z1977,Z1977⟩,⟨Z2825,Z7009,Z2825,Z2825⟩⟩,⟨⟨Z653,Z4485,Z653,Z653⟩,⟨Z1433,(R Z5496 u120 120),Z1433,Z1433⟩,⟨(R (R Z2159 u46 46) u58 58),Z6470,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7274 u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3522,Z7579,(R u65 Z70 65)⟩,⟨Z928,(R (R Z4846 u12 12) u120 120),Z928,Z928⟩,⟨Z1726,(R Z5705 u120 120),Z1726,Z1726⟩,⟨Z2426,(R Z6787 u80 80),Z2426,Z2426⟩⟩,⟨⟨(R u71 Z321 71),Z3733,Z7771,(R u71 Z321 71)⟩,⟨Z1114,(R Z5048 u120 120),Z1114,Z1114⟩,⟨(R Z1866 u108 108),(R Z5827 u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u116 Z2644 116),Z6893,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z487,(R Z4018 u12 12),Z487,Z487⟩,⟨Z1331,Z5371,Z1331,Z1331⟩,⟨(R u71 Z2018 71),Z6126,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7074 u80 80),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z705,Z4594,Z705,Z705⟩,⟨(R (R u93 Z1495 93) u125 125),Z5596,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2207,Z6550,Z2207,Z2207⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7325,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3376,(R Z7437 u80 80),(R u1 Z7 1)⟩,⟨(R Z779 u12 12),(R Z4732 u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1574 u29 29),(R Z5642 u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2253,(R Z6698 u108 108),Z2253,Z2253⟩⟩,⟨⟨Z182,Z3610,(R Z7623 u108 108),Z182⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z4880 u12 12) u120 120),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1762,Z5753,Z1762,Z1762⟩,⟨Z2472,(R Z6825 u108 108),Z2472,Z2472⟩⟩,⟨⟨(R u7 Z342 7),Z3789,Z7824,(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R Z5255 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1924,(R Z5854 u120 120),Z1924,Z1924⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6933 u80 80),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z535,Z4272,Z535,Z535⟩,⟨Z1379,(R Z5412 u120 120),Z1379,Z1379⟩,⟨Z2069,(R Z6318 u80 80),Z2069,Z2069⟩,⟨(R u121 Z2962 121),(R Z7191 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3424,(R Z7473 u80 80),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R Z4786 u12 12),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u64 Z1626 64),Z5663,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2332,Z6737,Z2332,Z2332⟩⟩,⟨⟨Z267,Z3653,Z7705,Z267⟩,⟨(R Z1044 u29 29),Z4940,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1813,(R Z5778 u127 127),Z1813,Z1813⟩,⟨(R u121 Z2544 121),Z6856,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3858,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1213 84),(R Z5306 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1962,(R (R Z5872 u120 120) u127 127),Z1962,Z1962⟩,⟨(R Z2766 u125 125),Z6975,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z599,Z4450,Z599,Z599⟩,⟨Z1407,Z5467,Z1407,Z1407⟩,⟨(R u121 Z2117 121),Z6410,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),(R Z7244 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,(R Z7518 u108 108),(R u1 Z41 1)⟩,⟨Z899,(R Z4828 u12 12),Z899,Z899⟩,⟨(R u65 Z1694 65),Z5688,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2391 126),Z6761,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 Z304 7),Z3707,(R Z7750 u108 108),(R u7 Z304 7)⟩,⟨Z1079,Z5019,Z1079,Z1079⟩,⟨(R Z1839 u52 52),Z5800,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2605,Z6877,Z2605,Z2605⟩⟩,⟨⟨Z472,Z3947,Z472,Z472⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5345,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u7 Z1987 7),Z6018,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2832,Z7017,Z2832,Z2832⟩⟩,⟨⟨Z683,Z4494,Z683,Z683⟩,⟨(R u84 Z1437 84),Z5501,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2180,Z6490,Z2180,Z2180⟩,⟨(R u126 Z3207 126),Z7284,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3531,Z7590,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z941 u20 20),(R Z4852 u12 12),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1735,(R Z5714 u120 120),Z1735,Z1735⟩,⟨Z2431,Z6793,Z2431,Z2431⟩⟩,⟨⟨(R u71 Z326 71),Z3739,Z7779,(R u71 Z326 71)⟩,⟨Z1124,(R Z5054 u120 120),Z1124,Z1124⟩,⟨Z1879,(R Z5834 u127 127),Z1879,Z1879⟩,⟨(R u116 Z2648 116),(R Z6897 u108 108),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z491,(R Z4042 u12 12),Z491,Z491⟩,⟨Z1340,Z5380,Z1340,Z1340⟩,⟨(R u71 Z2023 71),Z6142,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u64 Z2898 64),Z7097,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4619 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5608,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2230,Z6570,Z2230,Z2230⟩,⟨Z3317,Z7355,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3384,(R Z7447 u80 80),(R u1 Z13 1)⟩,⟨(R Z783 u12 12),(R Z4742 u12 12),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u93 Z1582 93),(R Z5647 u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2264 u12 12),(R Z6716 u80 80),(R Z2264 u12 12),(R Z2264 u12 12)⟩⟩,⟨⟨(R u84 Z186 84),Z3627,(R Z7639 u108 108),(R u84 Z186 84)⟩,⟨(R u84 Z1007 84),(R Z4887 u12 12),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1767,Z5759,Z1767,Z1767⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z6833,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z3818,Z7831,(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R Z5267 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1937,(R Z5860 u120 120),Z1937,Z1937⟩,⟨Z2719,(R Z6939 u80 80),Z2719,Z2719⟩⟩,⟨⟨Z543,Z4330,Z543,Z543⟩,⟨Z1386,(R Z5417 u127 127),Z1386,Z1386⟩,⟨Z2078,Z6350,Z2078,Z2078⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7201 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3430,(R Z7482 u80 80),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R Z4794 u12 12),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1654 u128 128),(R Z5669 u120 120),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2342 u125 125),Z6742,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z271,Z3663,(R Z7723 u108 108),Z271⟩,⟨(R Z1049 u29 29),Z4964,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1817,(R Z5783 u120 120),Z1817,Z1817⟩,⟨(R u121 Z2551 121),Z6860,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u65 Z427 65),Z3864,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1232 u120 120),(R Z5312 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1968,(R Z5970 u80 80),Z1968,Z1968⟩,⟨(R Z2771 u125 125),Z6992,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u93 Z628 93),Z4464,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u84 Z1425 84),Z5476,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2125 121),Z6426,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3048 121),(R Z7253 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,Z7539,(R u65 Z62 65)⟩,⟨(R u84 Z904 84),(R (R Z4835 u12 12) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1701 65),(R Z5695 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2402,Z6772,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z312 7),Z3713,(R Z7755 u108 108),(R u7 Z312 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5028 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1848,(R Z5810 u127 127),Z1848,Z1848⟩,⟨Z2629,Z6885,Z2629,Z2629⟩⟩,⟨⟨Z479,(R Z3986 u12 12),Z479,Z479⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5351 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u7 Z1995 7),Z6058,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2848,(R Z7031 u108 108),Z2848,Z2848⟩⟩,⟨⟨Z695,Z4548,Z695,Z695⟩,⟨Z1443,(R Z5506 u120 120),Z1443,Z1443⟩,⟨Z2187,Z6506,Z2187,Z2187⟩,⟨Z3231,Z7291,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3547,Z7594,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z945 84),(R Z4861 u12 12),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1743,(R Z5735 u120 120),Z1743,Z1743⟩,⟨Z2440,Z6799,Z2440,Z2440⟩⟩,⟨⟨(R u71 Z330 71),Z3754,Z7798,(R u71 Z330 71)⟩,⟨Z1129,Z5206,Z1129,Z1129⟩,⟨Z1897,(R Z5840 u120 120),Z1897,Z1897⟩,⟨Z2655,Z6903,Z2655,Z2655⟩⟩,⟨⟨Z509,Z4116,Z509,Z509⟩,⟨Z1349,(R Z5389 u127 127),Z1349,Z1349⟩,⟨Z2041,Z6190,Z2041,Z2041⟩,⟨(R u57 Z2945 57),Z7132,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4670 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5622 u120 120),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2235,Z6598,Z2235,Z2235⟩,⟨Z3323,(R Z7379 u108 108),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3390,(R Z7454 u80 80),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R (R Z4748 u12 12) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u93 Z1591 93),(R (R Z5651 u120 120) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2295,Z6724,Z2295,Z2295⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3637,Z7668,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z4893 u12 12) u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1782,Z5766,Z1782,Z1782⟩,⟨(R u57 Z2509 57),Z6841,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z370 71),Z3830,(R Z7843 u108 108),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),(R Z5276 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1951,Z5864,Z1951,Z1951⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6945 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z575,(R Z4368 u127 127),Z575,Z575⟩,⟨Z1390,Z5438,Z1390,Z1390⟩,⟨(R Z2082 u120 120),Z6370,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3019 57),(R Z7211 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3446,(R Z7497 u108 108),(R u65 Z33 65)⟩,⟨(R Z885 u20 20),(R Z4800 u12 12),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5673,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2347 u125 125),(R Z6749 u80 80),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z290,Z3674,Z7736,Z290⟩,⟨Z1056,Z4996,Z1056,Z1056⟩,⟨Z1822,(R (R Z5787 u120 120) u127 127),Z1822,Z1822⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6865 u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z436,Z3880,Z436,Z436⟩,⟨(R u121 Z1265 121),Z5320,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1973,Z5986,Z1973,Z1973⟩,⟨(R u126 Z2815 126),Z6996,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u93 Z635 93),Z4469,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 Z1429 84),Z5488,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2136,Z6446,Z2136,Z2136⟩,⟨(R Z3069 u127 127),(R Z7268 u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,(R Z7557 u108 108),(R u65 Z66 65)⟩,⟨Z909,(R Z4839 u12 12),Z909,Z909⟩,⟨Z1712,(R Z5699 u120 120),Z1712,Z1712⟩,⟨Z2420,(R Z6782 u80 80),Z2420,Z2420⟩⟩,⟨⟨(R u7 Z317 7),Z3726,(R Z7763 u108 108),(R u7 Z317 7)⟩,⟨Z1105,(R Z5041 u127 127),Z1105,Z1105⟩,⟨(R u116 Z1856 116),(R Z5816 u127 127),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2637 u52 52),Z6889,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z483,(R Z4002 u12 12),Z483,Z483⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5360 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u71 Z2010 71),(R Z6086 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2872 u120 120) u127 127),Z7061,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R Z701 u80 80),(R Z4577 u120 120),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u93 Z1484 93),Z5589,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2194,Z6534,Z2194,Z2194⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7300 u80 80),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨Z141,Z3563,Z7605,Z141⟩,⟨Z958,(R Z4866 u12 12),Z958,Z958⟩,⟨Z1752,(R Z5740 u120 120),Z1752,Z1752⟩,⟨(R Z2451 u127 127),Z6808,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z334,Z3775,(R Z7804 u108 108),Z334⟩,⟨(R u7 Z1139 7),Z5235,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1903,(R Z5846 u127 127),Z1903,Z1903⟩,⟨Z2659,Z6910,Z2659,Z2659⟩⟩,⟨⟨(R Z517 u12 12),Z4212,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1369,(R Z5400 u120 120),Z1369,Z1369⟩,⟨Z2052,(R Z6218 u108 108),Z2052,Z2052⟩,⟨(R u121 Z2949 121),Z7153,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4722 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1544 126),Z5630,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2239 u108 108),Z6634,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3352,(R Z7413 u80 80),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3372,(R (R Z7419 u80 80) u108 108),(R u1 Z4 1)⟩,⟨Z761,(R (R Z4728 u120 120) u127 127),Z761,Z761⟩,⟨Z1560,(R Z5637 u127 127),Z1560,Z1560⟩,⟨Z2247,(R Z6674 u108 108),Z2247,Z2247⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3585,Z7615,(R (R Z166 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4874 u12 12),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1759,(R Z5750 u120 120),Z1759,Z1759⟩,⟨Z2461,(R Z6814 u108 108),Z2461,Z2461⟩⟩,⟨⟨(R u7 Z339 7),Z3783,Z7818,(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),Z5248,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1921,(R (R Z5851 u120 120) u127 127),Z1921,Z1921⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6924,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z525,Z4246,Z525,Z525⟩,⟨Z1376,(R Z5409 u120 120),Z1376,Z1376⟩,⟨Z2058,(R Z6306 u80 80),Z2058,Z2058⟩,⟨(R u121 Z2956 121),(R Z7167 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3417,(R Z7468 u80 80),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R (R Z4781 u12 12) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1614,(R Z5660 u120 120),Z1614,Z1614⟩,⟨Z2323,(R Z6733 u80 80),Z2323,Z2323⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3647,Z7696,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R (R Z4902 u12 12) u120 120) u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1791,(R Z5773 u127 127),Z1791,Z1791⟩,⟨(R u121 Z2538 121),Z6848,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u1 Z398 1),Z3840,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1203 u20 20),(R Z5297 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1957,(R Z5869 u120 120),Z1957,Z1957⟩,⟨Z2758,Z6964,Z2758,Z2758⟩⟩,⟨⟨(R Z596 u108 108),Z4441,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1395,(R Z5461 u120 120),Z1395,Z1395⟩,⟨(R u57 Z2097 57),Z6390,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3030 57),Z7238,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3472,Z7514,(R u1 Z38 1)⟩,⟨(R u84 Z894 84),(R (R Z4812 u12 12) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1680,Z5683,Z1680,Z1680⟩,⟨(R u126 Z2386 126),Z6757,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z296,Z3692,(R Z7744 u108 108),Z296⟩,⟨Z1072,Z5010,Z1072,Z1072⟩,⟨Z1831,(R Z5795 u127 127),Z1831,Z1831⟩,⟨(R u116 Z2589 116),Z6873,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R Z464 u12 12),Z3907,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1276 121),Z5340,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1981 7),Z6006,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2826,(R Z7012 u108 108),Z2826,Z2826⟩⟩,⟨⟨Z654,Z4486,Z654,Z654⟩,⟨(R u84 Z1434 84),Z5497,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6474,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),Z7275,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3524,(R Z7584 u108 108),(R u65 Z71 65)⟩,⟨Z935,(R Z4847 u12 12),Z935,Z935⟩,⟨Z1729,(R (R Z5706 u120 120) u127 127),Z1729,Z1729⟩,⟨Z2427,(R Z6788 u80 80),Z2427,Z2427⟩⟩,⟨⟨(R u71 Z322 71),Z3735,(R Z7772 u108 108),(R u71 Z322 71)⟩,⟨Z1118,(R Z5050 u127 127),Z1118,Z1118⟩,⟨Z1871,Z5828,Z1871,Z1871⟩,⟨(R u116 Z2645 116),Z6894,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z488,(R Z4022 u12 12),Z488,Z488⟩,⟨Z1336,(R Z5372 u127 127),Z1336,Z1336⟩,⟨(R u71 Z2019 71),Z6130,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2877 u127 127),(R Z7075 u80 80),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4610 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5597 u127 127),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2210,(R Z6554 u108 108),Z2210,Z2210⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7328 u108 108),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3378,(R (R Z7440 u80 80) u108 108),(R u1 Z9 1)⟩,⟨(R Z780 u12 12),(R Z4734 u12 12),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1578,(R Z5644 u120 120),Z1578,Z1578⟩,⟨Z2254,Z6713,Z2254,Z2254⟩⟩,⟨⟨(R u84 Z183 84),Z3611,Z7624,(R u84 Z183 84)⟩,⟨(R u84 Z1004 84),(R (R Z4882 u12 12) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1763,Z5754,Z1763,Z1763⟩,⟨(R u64 Z2473 64),Z6830,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u7 Z343 7),Z3801,Z7826,(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),Z5256,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1925,(R Z5856 u127 127),Z1925,Z1925⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6934 u80 80),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z538,(R Z4302 u120 120),Z538,Z538⟩,⟨Z1381,(R Z5414 u127 127),Z1381,Z1381⟩,⟨Z2071,(R Z6322 u80 80),Z2071,Z2071⟩,⟨(R u121 Z2963 121),(R Z7193 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3425,(R Z7474 u80 80),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R Z4787 u12 12),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1633,Z5664,Z1633,Z1633⟩,⟨Z2334,Z6738,Z2334,Z2334⟩⟩,⟨⟨Z268,Z3656,(R Z7708 u108 108),Z268⟩,⟨Z1046,Z4946,Z1046,Z1046⟩,⟨Z1814,Z5779,Z1814,Z1814⟩,⟨(R u121 Z2547 121),Z6857,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3859,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1219 84),Z5308,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1963,Z5954,Z1963,Z1963⟩,⟨(R Z2767 u125 125),(R Z6978 u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4458 u120 120),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5470 u120 120),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R u121 Z2119 121),Z6414,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3034 57),Z7248,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,Z7526,(R u1 Z42 1)⟩,⟨(R u84 Z901 84),(R Z4829 u12 12),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1695 65),(R Z5690 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2393 126),(R Z6764 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 Z305 7),Z3708,Z7751,(R u7 Z305 7)⟩,⟨Z1082,Z5022,Z1082,Z1082⟩,⟨(R Z1841 u52 52),(R Z5801 u127 127),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨Z2611,(R Z6878 u108 108),Z2611,Z2611⟩⟩,⟨⟨Z473,(R Z3974 u12 12),Z473,Z473⟩,⟨Z1288,Z5347,Z1288,Z1288⟩,⟨(R u7 Z1990 7),Z6026,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2834,(R Z7018 u108 108),Z2834,Z2834⟩⟩,⟨⟨Z684,(R Z4502 u120 120),Z684,Z684⟩,⟨(R u84 Z1438 84),(R Z5502 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2183 u108 108),Z6494,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3208 126),Z7286,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3534,Z7591,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),(R (R Z4856 u12 12) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1737,Z5715,Z1737,Z1737⟩,⟨Z2432,Z6794,Z2432,Z2432⟩⟩,⟨⟨(R u71 Z327 71),Z3750,(R Z7787 u108 108),(R u71 Z327 71)⟩,⟨Z1125,(R (R Z5055 u120 120) u127 127),Z1125,Z1125⟩,⟨Z1883,(R Z5835 u120 120),Z1883,Z1883⟩,⟨(R u116 Z2649 116),Z6898,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z492,(R (R Z4046 u12 12) u127 127),Z492,Z492⟩,⟨Z1341,(R Z5381 u127 127),Z1341,Z1341⟩,⟨Z2030,Z6146,Z2030,Z2030⟩,⟨(R u57 Z2939 57),(R Z7103 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4661 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5614 u120 120),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2232,Z6574,Z2232,Z2232⟩,⟨Z3318,Z7370,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3385,(R Z7448 u80 80),(R u1 Z14 1)⟩,⟨(R Z784 u12 12),(R Z4744 u12 12),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1584,Z5648,Z1584,Z1584⟩,⟨(R Z2266 u12 12),Z6720,(R Z2266 u12 12),(R Z2266 u12 12)⟩⟩,⟨⟨(R u84 Z187 84),Z3632,Z7651,(R u84 Z187 84)⟩,⟨(R u84 Z1008 84),(R (R Z4888 u12 12) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1770,(R Z5760 u127 127),Z1770,Z1770⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6835 u108 108),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z3822,Z7836,(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),Z5270,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5861 u120 120) u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2735,(R Z6940 u80 80),Z2735,Z2735⟩⟩,⟨⟨Z544,Z4334,Z544,Z544⟩,⟨Z1387,Z5432,Z1387,Z1387⟩,⟨(R Z2079 u120 120),Z6358,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7202,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3441,Z7491,(R u65 Z30 65)⟩,⟨Z859,(R (R Z4796 u12 12) u120 120),Z859,Z859⟩,⟨(R (R Z1655 u80 80) u128 128),Z5670,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2344 u125 125),Z6743,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z287,Z3665,(R Z7727 u108 108),Z287⟩,⟨(R u93 Z1051 93),(R Z4965 u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1818,Z5784,Z1818,Z1818⟩,⟨Z2556,Z6862,Z2556,Z2556⟩⟩,⟨⟨(R u65 Z428 65),Z3866,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,Z5316,Z1235,Z1235⟩,⟨Z1969,Z5974,Z1969,Z1969⟩,⟨(R u126 Z2803 126),Z6993,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z629,(R Z4466 u127 127),Z629,Z629⟩,⟨Z1426,(R Z5478 u120 120),Z1426,Z1426⟩,⟨(R u121 Z2126 121),Z6430,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3058 121),Z7258,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,(R Z7542 u108 108),(R u65 Z63 65)⟩,⟨(R u84 Z905 84),(R Z4836 u12 12),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1703 65),Z5696,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2404,(R Z6775 u108 108),Z2404,Z2404⟩⟩,⟨⟨(R u7 Z314 7),Z3715,(R Z7759 u108 108),(R u7 Z314 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5037,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u116 Z1850 116),Z5812,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2632,(R Z6886 u80 80),Z2632,Z2632⟩⟩,⟨⟨Z480,(R Z3990 u12 12),Z480,Z480⟩,⟨(R (R Z1311 u30 30) u58 58),Z5353,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u7 Z1996 7),Z6070,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2850,Z7056,Z2850,Z2850⟩⟩,⟨⟨Z696,Z4554,Z696,Z696⟩,⟨(R u93 Z1475 93),(R (R Z5507 u120 120) u127 127),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R Z2188 u108 108),Z6514,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3237 u61 61),(R Z7295 u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3548,Z7596,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z948 84),(R Z4862 u12 12),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1746,Z5736,Z1746,Z1746⟩,⟨(R Z2448 u127 127),Z6801,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z3756,(R Z7799 u108 108),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R Z5219 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1899,Z5841,Z1899,Z1899⟩,⟨Z2656,Z6904,Z2656,Z2656⟩⟩,⟨⟨Z512,(R Z4120 u127 127),Z512,Z512⟩,⟨Z1355,(R Z5394 u120 120),Z1355,Z1355⟩,⟨Z2042,Z6194,Z2042,Z2042⟩,⟨(R u57 Z2946 57),(R Z7133 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4682 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1539 126),Z5623,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2236 u108 108),Z6602,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3326,(R Z7404 u80 80),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3410,(R (R Z7457 u80 80) u108 108),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R (R Z4750 u12 12) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1604 u127 127),(R Z5652 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2310,Z6725,Z2310,Z2310⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3641,(R Z7669 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z4895 u12 12) u120 120),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1787,(R Z5767 u127 127),Z1787,Z1787⟩,⟨(R u57 Z2512 57),Z6842,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z386 u80 80),Z3833,(R Z7845 u108 108),(R Z386 u80 80)⟩,⟨Z1182,(R Z5282 u120 120),Z1182,Z1182⟩,⟨Z1952,(R Z5865 u127 127),Z1952,Z1952⟩,⟨Z2746,Z6952,Z2746,Z2746⟩⟩,⟨⟨Z580,Z4421,Z580,Z580⟩,⟨Z1391,(R Z5440 u120 120),Z1391,Z1391⟩,⟨Z2083,Z6374,Z2083,Z2083⟩,⟨(R u57 Z3020 57),Z7215,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3449,Z7504,(R u65 Z34 65)⟩,⟨(R Z887 u20 20),(R Z4806 u12 12),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1659,(R Z5677 u120 120),Z1659,Z1659⟩,⟨(R u126 Z2377 126),Z6750,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z291,Z3675,(R Z7737 u108 108),Z291⟩,⟨(R u93 Z1058 93),Z4998,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1823,(R Z5788 u127 127),Z1823,Z1823⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6866,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z440,Z3881,Z440,Z440⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5322,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z1974,Z5990,Z1974,Z1974⟩,⟨(R u126 Z2816 126),(R Z6997 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u93 Z644 93),Z4473,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1430,(R Z5491 u120 120),Z1430,Z1430⟩,⟨Z2138,Z6454,Z2138,Z2138⟩,⟨Z3071,Z7271,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3517,(R Z7561 u108 108),(R u65 Z67 65)⟩,⟨Z910,(R Z4840 u12 12),Z910,Z910⟩,⟨Z1714,(R Z5701 u127 127),Z1714,Z1714⟩,⟨Z2422,(R Z6783 u80 80),Z2422,Z2422⟩⟩,⟨⟨(R u71 Z318 71),Z3727,(R Z7765 u108 108),(R u71 Z318 71)⟩,⟨Z1108,(R Z5044 u120 120),Z1108,Z1108⟩,⟨Z1857,(R Z5820 u120 120),Z1857,Z1857⟩,⟨(R u116 Z2640 116),Z6890,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z484,(R Z4006 u12 12),Z484,Z484⟩,⟨Z1322,Z5361,Z1322,Z1322⟩,⟨(R u71 Z2012 71),(R Z6110 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7064 u108 108),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R Z702 u80 80),(R Z4578 u120 120),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u93 Z1485 93),Z5590,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2196,Z6538,Z2196,Z2196⟩,⟨(R u64 (R u62 Z3268 62) 64),(R (R Z7303 u80 80) u108 108),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3564,Z7607,(R (R Z162 u12 12) u20 20)⟩,⟨Z969,(R (R Z4867 u12 12) u127 127),Z969,Z969⟩,⟨Z1753,(R Z5742 u127 127),Z1753,Z1753⟩,⟨(R Z2452 u127 127),Z6810,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z3776,(R Z7808 u108 108),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z5239,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1905,(R Z5847 u120 120),Z1905,Z1905⟩,⟨Z2665,(R Z6913 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R Z518 u12 12),Z4213,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1370,Z5401,Z1370,Z1370⟩,⟨Z2053,Z6250,Z2053,Z2053⟩,⟨(R u121 Z2951 121),(R Z7154 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4723 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1545 126),(R Z5631 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2240 u108 108),(R Z6638 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3353,(R Z7414 u80 80),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3373,(R Z7423 u80 80),(R u1 Z5 1)⟩,⟨Z768,(R Z4730 u127 127),Z768,Z768⟩,⟨Z1562,(R Z5640 u120 120),Z1562,Z1562⟩,⟨Z2248,Z6686,Z2248,Z2248⟩⟩,⟨⟨(R u84 Z179 84),Z3606,Z7618,(R u84 Z179 84)⟩,⟨(R u84 Z1001 84),(R (R Z4875 u12 12) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1760,(R (R Z5751 u120 120) u127 127),Z1760,Z1760⟩,⟨Z2463,Z6818,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z340 7),Z3784,(R Z7819 u108 108),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),Z5250,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1922,(R Z5852 u127 127),Z1922,Z1922⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6925,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z526,Z4248,Z526,Z526⟩,⟨Z1377,Z5410,Z1377,Z1377⟩,⟨Z2061,(R Z6310 u80 80),Z2061,Z2061⟩,⟨(R u121 Z2957 121),Z7181,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3420,(R Z7469 u80 80),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z4782 u12 12),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1623,Z5661,Z1623,Z1623⟩,⟨Z2325,Z6734,Z2325,Z2325⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3649,Z7698,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1017 84),(R (R Z4903 u12 12) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1799,(R Z5776 u120 120),Z1799,Z1799⟩,⟨(R u121 Z2541 121),Z6849,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z410,Z3841,Z410,Z410⟩,⟨(R Z1205 u20 20),(R Z5300 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1960,(R (R Z5870 u120 120) u127 127),Z1960,Z1960⟩,⟨Z2761,Z6965,Z2761,Z2761⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4442,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1398,Z5462,Z1398,Z1398⟩,⟨(R u121 Z2112 121),Z6398,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3031 57),Z7239,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3473,Z7515,(R u1 Z39 1)⟩,⟨Z895,(R Z4826 u12 12),Z895,Z895⟩,⟨(R u65 Z1689 65),(R Z5684 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2388 126),Z6759,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z297,Z3694,Z7747,Z297⟩,⟨Z1076,Z5012,Z1076,Z1076⟩,⟨Z1833,Z5798,Z1833,Z1833⟩,⟨(R u116 Z2598 116),(R Z6874 u108 108),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z469,Z3931,Z469,Z469⟩,⟨(R u121 Z1277 121),Z5341,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1984 7),Z6010,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2827,Z7015,Z2827,Z2827⟩⟩,⟨⟨Z657,Z4487,Z657,Z657⟩,⟨(R u84 Z1435 84),(R Z5498 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6478 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z7277,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨Z87,Z3525,Z7588,Z87⟩,⟨(R Z938 u20 20),(R (R Z4848 u12 12) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1733,(R Z5707 u127 127),Z1733,Z1733⟩,⟨Z2428,(R (R Z6789 u80 80) u108 108),Z2428,Z2428⟩⟩,⟨⟨(R u71 Z324 71),Z3737,Z7777,(R u71 Z324 71)⟩,⟨Z1121,(R Z5051 u120 120),Z1121,Z1121⟩,⟨Z1873,(R Z5832 u120 120),Z1873,Z1873⟩,⟨(R u116 Z2646 116),Z6895,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z489,(R Z4030 u12 12),Z489,Z489⟩,⟨Z1337,Z5375,Z1337,Z1337⟩,⟨(R u71 Z2021 71),Z6134,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u64 Z2886 64),(R (R Z7078 u80 80) u108 108),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4614,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5602,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2226,Z6558,Z2226,Z2226⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7346,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3380,(R Z7444 u80 80),(R u1 Z11 1)⟩,⟨(R Z781 u12 12),(R Z4739 u12 12),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u93 Z1580 93),Z5645,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2256,Z6714,Z2256,Z2256⟩⟩,⟨⟨(R u84 Z184 84),Z3613,(R Z7627 u108 108),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4884 u12 12),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1764,Z5757,Z1764,Z1764⟩,⟨Z2482,Z6831,Z2482,Z2482⟩⟩,⟨⟨(R u7 Z344 7),Z3803,(R Z7827 u108 108),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),(R Z5257 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1928,(R Z5857 u120 120),Z1928,Z1928⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6936 u80 80),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z540,Z4308,Z540,Z540⟩,⟨Z1384,(R Z5415 u120 120),Z1384,Z1384⟩,⟨Z2074,(R (R Z6334 u80 80) u108 108),Z2074,Z2074⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7195 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3427,(R Z7478 u80 80),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R Z4790 u12 12),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1634,Z5665,Z1634,Z1634⟩,⟨Z2336,Z6740,Z2336,Z2336⟩⟩,⟨⟨Z269,Z3658,Z7713,Z269⟩,⟨(R Z1047 u29 29),(R Z4949 u120 120),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1815,(R Z5780 u120 120),Z1815,Z1815⟩,⟨(R u121 Z2548 121),Z6858,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3861,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1220 84),(R Z5310 u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1965,Z5958,Z1965,Z1965⟩,⟨(R Z2769 u125 125),Z6985,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z621,(R Z4459 u120 120),Z621,Z621⟩,⟨(R u84 Z1422 84),Z5471,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2121 121),Z6418,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3046 121),Z7250,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,(R Z7527 u108 108),(R u1 Z44 1)⟩,⟨(R u84 Z902 84),(R Z4832 u12 12),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1698 65),Z5691,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2394 126),Z6768,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 Z306 7),Z3710,Z7753,(R u7 Z306 7)⟩,⟨Z1088,(R Z5026 u120 120),Z1088,Z1088⟩,⟨Z1845,(R Z5804 u120 120),Z1845,Z1845⟩,⟨Z2613,(R Z6880 u108 108),Z2613,Z2613⟩⟩,⟨⟨Z477,(R Z3976 u12 12),Z477,Z477⟩,⟨Z1290,(R Z5349 u120 120),Z1290,Z1290⟩,⟨(R u7 Z1992 7),Z6030,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2836,(R Z7023 u108 108),Z2836,Z2836⟩⟩,⟨⟨Z685,(R Z4510 u127 127),Z685,Z685⟩,⟨Z1439,(R Z5503 u120 120),Z1439,Z1439⟩,⟨(R Z2185 u108 108),Z6498,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3209 126),(R Z7287 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3545,Z7592,(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,(R Z4857 u12 12),Z943,Z943⟩,⟨Z1738,Z5723,Z1738,Z1738⟩,⟨Z2434,Z6795,Z2434,Z2434⟩⟩,⟨⟨(R u71 Z328 71),Z3752,(R Z7791 u108 108),(R u71 Z328 71)⟩,⟨Z1127,(R Z5056 u127 127),Z1127,Z1127⟩,⟨Z1893,(R (R Z5836 u120 120) u127 127),Z1893,Z1893⟩,⟨Z2651,Z6900,Z2651,Z2651⟩⟩,⟨⟨Z493,Z4076,Z493,Z493⟩,⟨Z1346,Z5382,Z1346,Z1346⟩,⟨Z2035,(R Z6154 u108 108),Z2035,Z2035⟩,⟨(R u57 Z2940 57),(R Z7124 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4666,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5615,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2233,Z6578,Z2233,Z2233⟩,⟨Z3319,Z7377,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3386,(R (R Z7449 u80 80) u108 108),(R u1 Z15 1)⟩,⟨Z811,(R Z4745 u12 12),Z811,Z811⟩,⟨Z1585,(R Z5649 u127 127),Z1585,Z1585⟩,⟨(R Z2267 u12 12),Z6721,(R Z2267 u12 12),(R Z2267 u12 12)⟩⟩,⟨⟨Z189,Z3633,Z7660,Z189⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z4891 u12 12) u120 120),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1771,Z5764,Z1771,Z1771⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),Z6839,(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z3823,(R Z7837 u108 108),(R u71 Z366 71)⟩,⟨(R u71 Z1172 71),(R Z5274 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5862 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6941 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z545,Z4350,Z545,Z545⟩,⟨Z1388,Z5433,Z1388,Z1388⟩,⟨(R Z2080 u120 120),Z6362,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7203,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3443,Z7493,(R u65 Z31 65)⟩,⟨Z864,(R Z4797 u12 12),Z864,Z864⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5671 u127 127),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2345 u125 125),(R Z6744 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z288,Z3670,(R Z7729 u108 108),Z288⟩,⟨Z1053,Z4992,Z1053,Z1053⟩,⟨Z1819,(R Z5785 u127 127),Z1819,Z1819⟩,⟨Z2560,Z6863,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z430 65),Z3868,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),Z5317,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1971,Z5978,Z1971,Z1971⟩,⟨(R u126 Z2806 126),Z6994,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4467 u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1427,Z5479,Z1427,Z1427⟩,⟨(R u121 Z2128 121),(R Z6434 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),(R Z7261 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3503,Z7547,(R u65 Z64 65)⟩,⟨(R u84 Z906 84),(R (R Z4837 u12 12) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1704 65),(R Z5697 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2407,(R Z6779 u80 80),Z2407,Z2407⟩⟩,⟨⟨(R u7 Z315 7),Z3716,Z7760,(R u7 Z315 7)⟩,⟨Z1103,(R Z5039 u120 120),Z1103,Z1103⟩,⟨Z1851,(R Z5814 u120 120),Z1851,Z1851⟩,⟨Z2633,Z6887,Z2633,Z2633⟩⟩,⟨⟨Z481,(R Z3997 u12 12),Z481,Z481⟩,⟨(R Z1312 u58 58),Z5355,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u7 Z1997 7),Z6074,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2851,Z7058,Z2851,Z2851⟩⟩,⟨⟨(R Z699 u80 80),Z4562,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u93 Z1476 93),(R Z5508 u127 127),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2189,(R Z6518 u108 108),Z2189,Z2189⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7297 u80 80),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3550,Z7598,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z950 84),(R Z4863 u12 12),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1749,(R Z5737 u127 127),Z1749,Z1749⟩,⟨Z2449,(R Z6802 u108 108),Z2449,Z2449⟩⟩,⟨⟨(R u71 Z332 71),Z3757,Z7800,(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z5220,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1900,(R Z5842 u127 127),Z1900,Z1900⟩,⟨Z2657,Z6905,Z2657,Z2657⟩⟩,⟨⟨(R Z514 u12 12),Z4194,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1358,Z5395,Z1358,Z1358⟩,⟨Z2044,Z6198,Z2044,Z2044⟩,⟨(R u57 Z2947 57),Z7145,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4699 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1541 126),(R Z5624 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2237 u108 108),Z6610,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3328,(R Z7406 u80 80),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3412,(R Z7461 u80 80),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),(R Z4768 u12 12),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1606,Z5655,Z1606,Z1606⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6727 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3642,Z7690,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1013 84),(R (R Z4897 u12 12) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1788,Z5770,Z1788,Z1788⟩,⟨(R u57 Z2518 57),Z6843,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z387,Z3835,Z7847,Z387⟩,⟨Z1184,Z5290,Z1184,Z1184⟩,⟨Z1953,(R Z5866 u120 120),Z1953,Z1953⟩,⟨Z2748,Z6953,Z2748,Z2748⟩⟩,⟨⟨(R Z593 u80 80),Z4429,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1392,(R Z5442 u127 127),Z1392,Z1392⟩,⟨(R u57 Z2086 57),Z6378,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),Z7217,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨Z35,Z3469,Z7505,Z35⟩,⟨(R Z888 u20 20),(R Z4807 u12 12),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u1 Z1663 1),Z5678,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2380 126),Z6753,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z293,Z3689,Z7741,Z293⟩,⟨(R u93 Z1060 93),(R Z4999 u120 120),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1825,Z5792,Z1825,Z1825⟩,⟨(R (R Z2584 u52 52) u58 58),Z6868,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z459,Z3883,Z459,Z459⟩,⟨(R u121 Z1270 121),(R Z5324 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1975,Z5994,Z1975,Z1975⟩,⟨(R u126 Z2818 126),Z7000,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z647,Z4474,Z647,Z647⟩,⟨(R u84 Z1431 84),Z5492,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2151,Z6462,Z2151,Z2151⟩,⟨(R u64 Z3090 64),Z7272,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3519,Z7568,(R u65 Z68 65)⟩,⟨Z915,(R Z4842 u12 12),Z915,Z915⟩,⟨Z1723,(R Z5702 u120 120),Z1723,Z1723⟩,⟨Z2423,(R Z6785 u80 80),Z2423,Z2423⟩⟩,⟨⟨(R u71 Z319 71),Z3729,Z7767,(R u71 Z319 71)⟩,⟨Z1110,Z5045,Z1110,Z1110⟩,⟨(R u116 Z1860 116),(R Z5822 u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2642 116),Z6891,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z485,(R Z4010 u12 12),Z485,Z485⟩,⟨Z1326,(R Z5362 u127 127),Z1326,Z1326⟩,⟨(R u71 Z2013 71),Z6114,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2874 u120 120),(R Z7070 u80 80),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z703,Z4582,Z703,Z703⟩,⟨(R u93 Z1487 93),Z5592,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2198,Z6542,Z2198,Z2198⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7313,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3568,(R Z7608 u108 108),(R Z163 u12 12)⟩,⟨(R u84 Z997 84),(R Z4868 u12 12),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1755,(R Z5744 u120 120),Z1755,Z1755⟩,⟨(R Z2453 u127 127),Z6811,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z3778,Z7809,(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),(R Z5244 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1914,Z5848,Z1914,Z1914⟩,⟨(R u116 Z2694 116),Z6919,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z519,Z4214,Z519,Z519⟩,⟨Z1372,(R Z5402 u127 127),Z1372,Z1372⟩,⟨Z2054,Z6258,Z2054,Z2054⟩,⟨(R u121 Z2952 121),Z7155,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4724 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1546 126),Z5634,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2243,Z6650,Z2243,Z2243⟩,⟨Z3355,(R Z7416 u80 80),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3375,(R Z7427 u80 80),(R u1 Z6 1)⟩,⟨Z774,(R Z4731 u127 127),Z774,Z774⟩,⟨Z1571,Z5641,Z1571,Z1571⟩,⟨Z2250,(R Z6690 u108 108),Z2250,Z2250⟩⟩,⟨⟨(R u84 Z181 84),Z3609,(R Z7619 u108 108),(R u84 Z181 84)⟩,⟨(R u84 Z1002 84),(R Z4876 u12 12),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1761,(R Z5752 u127 127),Z1761,Z1761⟩,⟨(R u64 Z2464 64),Z6822,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u7 Z341 7),Z3786,(R Z7823 u108 108),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),Z5251,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1923,Z5853,Z1923,Z1923⟩,⟨(R u116 Z2706 116),(R Z6928 u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z529,(R Z4250 u127 127),Z529,Z529⟩,⟨Z1378,(R Z5411 u127 127),Z1378,Z1378⟩,⟨Z2067,(R Z6314 u80 80),Z2067,Z2067⟩,⟨(R u121 Z2961 121),(R Z7188 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3422,(R (R Z7470 u80 80) u108 108),(R u65 Z24 65)⟩,⟨(R u65 Z847 65),(R Z4784 u12 12),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u64 Z1624 64),(R Z5662 u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2330,Z6735,Z2330,Z2330⟩⟩,⟨⟨Z247,Z3651,(R Z7701 u108 108),Z247⟩,⟨Z1023,Z4927,Z1023,Z1023⟩,⟨Z1805,Z5777,Z1805,Z1805⟩,⟨(R u121 Z2542 121),(R Z6852 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u65 Z415 65),Z3854,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1207 u20 20),(R Z5304 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1961,(R Z5871 u127 127),Z1961,Z1961⟩,⟨Z2764,(R Z6967 u108 108),Z2764,Z2764⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4443,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1401,(R Z5463 u127 127),Z1401,Z1401⟩,⟨(R u121 Z2115 121),Z6406,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3032 57),Z7241,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3475,Z7516,(R u1 Z40 1)⟩,⟨Z897,(R Z4827 u12 12),Z897,Z897⟩,⟨(R u65 Z1692 65),(R Z5686 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2390 126),(R Z6760 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z298,Z3696,Z7749,Z298⟩,⟨Z1077,Z5014,Z1077,Z1077⟩,⟨Z1836,(R Z5799 u120 120),Z1836,Z1836⟩,⟨(R u116 Z2602 116),Z6875,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z470,Z3939,Z470,Z470⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5342,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u7 Z1986 7),(R Z6014 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2830,Z7016,Z2830,Z2830⟩⟩,⟨⟨Z663,Z4488,Z663,Z663⟩,⟨Z1436,(R Z5500 u120 120),Z1436,Z1436⟩,⟨Z2171,Z6482,Z2171,Z2171⟩,⟨(R u126 Z3206 126),(R Z7283 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨Z88,Z3530,Z7589,Z88⟩,⟨(R Z940 u20 20),(R Z4849 u12 12),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1734,Z5712,Z1734,Z1734⟩,⟨Z2429,(R Z6792 u80 80),Z2429,Z2429⟩⟩,⟨⟨(R u71 Z325 71),Z3738,(R Z7778 u108 108),(R u71 Z325 71)⟩,⟨Z1123,Z5052,Z1123,Z1123⟩,⟨Z1874,Z5833,Z1874,Z1874⟩,⟨(R u116 Z2647 116),Z6896,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z490,(R (R Z4038 u12 12) u120 120),Z490,Z490⟩,⟨Z1339,(R Z5379 u120 120),Z1339,Z1339⟩,⟨(R u71 Z2022 71),Z6138,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2888,(R Z7091 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z713 7),(R Z4618 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5606,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2228,Z6566,Z2228,Z2228⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7349 u108 108),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3382,(R Z7446 u80 80),(R u1 Z12 1)⟩,⟨Z782,(R Z4741 u12 12),Z782,Z782⟩,⟨(R u93 Z1581 93),(R Z5646 u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2259,Z6715,Z2259,Z2259⟩⟩,⟨⟨Z185,Z3620,Z7636,Z185⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z4886 u12 12) u120 120),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1765,(R Z5758 u120 120),Z1765,Z1765⟩,⟨(R (R Z2501 u108 108) u128 128),Z6832,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z3806,(R Z7829 u108 108),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z5266,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1931,(R Z5859 u127 127),Z1931,Z1931⟩,⟨(R (R u116 Z2713 116) u120 120),(R Z6938 u80 80),(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩⟩,⟨⟨Z541,Z4322,Z541,Z541⟩,⟨Z1385,(R (R Z5416 u120 120) u127 127),Z1385,Z1385⟩,⟨(R Z2077 u120 120),(R Z6338 u80 80),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7198 u80 80) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3428,(R (R Z7479 u80 80) u108 108),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R Z4793 u12 12),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1637,Z5667,Z1637,Z1637⟩,⟨Z2339,Z6741,Z2339,Z2339⟩⟩,⟨⟨Z270,Z3661,(R Z7714 u108 108),Z270⟩,⟨(R Z1048 u29 29),(R Z4963 u120 120),(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨Z1816,(R Z5782 u127 127),Z1816,Z1816⟩,⟨(R u121 Z2550 121),(R Z6859 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u65 Z424 65),Z3862,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1225 84),(R (R Z5311 u120 120) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1966,Z5962,Z1966,Z1966⟩,⟨(R Z2770 u125 125),(R Z6988 u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z625 u29 29),Z4462,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1423,(R Z5472 u127 127),Z1423,Z1423⟩,⟨(R u121 Z2123 121),Z6422,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3047 121),Z7252,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,Z7532,(R u1 Z45 1)⟩,⟨(R u84 Z903 84),(R Z4833 u12 12),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1700 65),(R Z5692 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2401,Z6771,Z2401,Z2401⟩⟩,⟨⟨(R u7 Z309 7),Z3712,Z7754,(R u7 Z309 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5027,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u116 Z1847 116),(R Z5808 u120 120),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2626,Z6884,Z2626,Z2626⟩⟩,⟨⟨Z478,(R Z3982 u12 12),Z478,Z478⟩,⟨Z1302,Z5350,Z1302,Z1302⟩,⟨(R u7 Z1993 7),Z6050,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2843,Z7026,Z2843,Z2843⟩⟩,⟨⟨Z686,Z4532,Z686,Z686⟩,⟨(R u84 Z1440 84),(R Z5505 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2186 u108 108),Z6502,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7289 u108 108),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3546,(R Z7593 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z944 84),(R Z4859 u12 12),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1740,Z5730,Z1740,Z1740⟩,⟨Z2438,Z6798,Z2438,Z2438⟩⟩,⟨⟨(R u71 Z329 71),Z3753,Z7797,(R u71 Z329 71)⟩,⟨Z1128,(R Z5205 u120 120),Z1128,Z1128⟩,⟨Z1894,(R Z5837 u127 127),Z1894,Z1894⟩,⟨Z2652,(R Z6902 u80 80),Z2652,Z2652⟩⟩,⟨⟨Z505,Z4094,Z505,Z505⟩,⟨Z1347,(R Z5387 u120 120),Z1347,Z1347⟩,⟨Z2038,(R Z6174 u80 80),Z2038,Z2038⟩,⟨(R u57 Z2941 57),Z7129,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4668,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5616 u127 127),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2234,(R Z6586 u108 108),Z2234,Z2234⟩,⟨Z3321,Z7378,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3388,(R Z7452 u80 80),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R Z4746 u12 12),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u93 Z1590 93),(R Z5650 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2268 u12 12),Z6723,(R Z2268 u12 12),(R Z2268 u12 12)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3635,(R Z7663 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1010 84),(R Z4892 u12 12),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1773,(R Z5765 u120 120),Z1773,Z1773⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),Z6840,(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),Z3824,(R Z7839 u108 108),(R u71 Z367 71)⟩,⟨(R u71 Z1174 71),Z5275,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5863 u120 120),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6942 u80 80) u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z574,Z4364,Z574,Z574⟩,⟨Z1389,Z5436,Z1389,Z1389⟩,⟨(R Z2081 u120 120),Z6366,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3018,Z7204,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3445,Z7495,(R u65 Z32 65)⟩,⟨Z882,(R (R Z4798 u12 12) u127 127),Z882,Z882⟩,⟨(R (R Z1657 u80 80) u128 128),Z5672,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2346 u125 125),Z6745,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z289,Z3672,Z7734,Z289⟩,⟨(R u93 Z1054 93),Z4995,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1820,(R Z5786 u120 120),Z1820,Z1820⟩,⟨Z2570,Z6864,Z2570,Z2570⟩⟩,⟨⟨(R u65 Z431 65),Z3875,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),Z5319,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1972,Z5982,Z1972,Z1972⟩,⟨(R u126 Z2807 126),Z6995,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z632,(R Z4468 u127 127),Z632,Z632⟩,⟨(R u84 Z1428 84),(R Z5480 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2131,Z6438,Z2131,Z2131⟩,⟨(R u121 Z3060 121),Z7265,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,(R Z7548 u108 108),(R u65 Z65 65)⟩,⟨Z907,(R Z4838 u12 12),Z907,Z907⟩,⟨Z1706,Z5698,Z1706,Z1706⟩,⟨Z2413,(R Z6780 u80 80),Z2413,Z2413⟩⟩,⟨⟨(R u7 Z316 7),Z3725,Z7762,(R u7 Z316 7)⟩,⟨Z1104,Z5040,Z1104,Z1104⟩,⟨(R u116 Z1854 116),(R (R Z5815 u120 120) u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2634 u52 52),Z6888,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z482,(R Z3998 u12 12),Z482,Z482⟩,⟨(R (R Z1313 u30 30) u58 58),Z5356,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u71 Z2007 71),Z6082,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2864,Z7060,Z2864,Z2864⟩⟩,⟨⟨(R Z700 u80 80),Z4563,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u93 Z1481 93),Z5588,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2193,Z6530,Z2193,Z2193⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7299 u80 80),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3551,(R Z7601 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z952 84),(R (R Z4865 u12 12) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1750,Z5738,Z1750,Z1750⟩,⟨(R Z2450 u127 127),Z6807,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u71 Z333 71),Z3763,Z7802,(R u71 Z333 71)⟩,⟨(R u7 Z1137 7),(R Z5221 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1902,(R Z5844 u120 120),Z1902,Z1902⟩,⟨Z2658,Z6906,Z2658,Z2658⟩⟩,⟨⟨(R Z515 u12 12),Z4202,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1361,Z5397,Z1361,Z1361⟩,⟨Z2047,Z6206,Z2047,Z2047⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7148 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4707 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1542 126),(R Z5629 u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2238 u108 108),(R Z6614 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3351,(R Z7411 u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,(R Z7463 u80 80),(R u65 Z20 65)⟩,⟨(R u1 Z827 1),(R Z4772 u12 12),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1611,Z5656,Z1611,Z1611⟩,⟨(R (R Z2318 u46 46) u61 61),Z6731,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3644,Z7692,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z4899 u12 12),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1789,(R Z5771 u120 120),Z1789,Z1789⟩,⟨(R u57 Z2524 57),(R Z6844 u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u1 Z389 1),Z3837,(R Z7850 u108 108),(R u1 Z389 1)⟩,⟨Z1191,(R Z5295 u120 120),Z1191,Z1191⟩,⟨Z1954,(R (R Z5867 u120 120) u127 127),Z1954,Z1954⟩,⟨Z2755,(R Z6955 u108 108),Z2755,Z2755⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4430,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1393,(R Z5451 u120 120),Z1393,Z1393⟩,⟨(R u57 Z2089 57),Z6382,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),Z7220,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3470,Z7506,(R u1 Z36 1)⟩,⟨(R u84 Z891 84),(R (R Z4810 u12 12) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1666 1),(R Z5679 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2382 126),Z6754,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z294,Z3690,Z7742,Z294⟩,⟨(R u93 Z1064 93),Z5000,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1827,(R Z5793 u120 120),Z1827,Z1827⟩,⟨(R (R Z2585 u54 54) u58 58),Z6869,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R Z461 u12 12),(R Z3895 u12 12),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1271 121),Z5325,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1976,Z5998,Z1976,Z1976⟩,⟨(R Z2821 u120 120),Z7002,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z652,Z4478,Z652,Z652⟩,⟨Z1432,(R Z5493 u127 127),Z1432,Z1432⟩,⟨(R (R Z2157 u46 46) u58 58),Z6466,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3095 u52 52) u58 58),Z7273,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3521,Z7578,(R u65 Z69 65)⟩,⟨Z917,(R Z4843 u12 12),Z917,Z917⟩,⟨Z1724,(R Z5704 u127 127),Z1724,Z1724⟩,⟨Z2425,(R Z6786 u80 80),Z2425,Z2425⟩⟩,⟨⟨(R u71 Z320 71),Z3732,Z7769,(R u71 Z320 71)⟩,⟨Z1112,(R Z5046 u127 127),Z1112,Z1112⟩,⟨(R u116 Z1863 116),(R Z5825 u120 120),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2643 116),Z6892,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z486,(R Z4014 u12 12),Z486,Z486⟩,⟨Z1328,(R Z5370 u120 120),Z1328,Z1328⟩,⟨(R u71 Z2016 71),Z6118,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7072 u80 80),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R Z704 u80 80),(R Z4586 u127 127),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u93 Z1490 93),(R Z5595 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2200,Z6546,Z2200,Z2200⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7322,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3569,Z7613,(R Z164 u20 20)⟩,⟨(R u84 Z998 84),(R Z4869 u12 12),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1756,(R Z5746 u127 127),Z1756,Z1756⟩,⟨Z2454,Z6812,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z337 7),Z3780,(R Z7812 u108 108),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),Z5245,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1919,(R Z5849 u127 127),Z1919,Z1919⟩,⟨(R u116 Z2695 116),Z6920,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z522,Z4218,Z522,Z522⟩,⟨Z1373,(R Z5405 u120 120),Z1373,Z1373⟩,⟨Z2055,(R Z6294 u80 80),Z2055,Z2055⟩,⟨(R u121 Z2953 121),Z7158,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4726 u120 120) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1553,(R Z5635 u120 120),Z1553,Z1553⟩,⟨Z2244,Z6654,Z2244,Z2244⟩,⟨Z3357,(R Z7417 u80 80),Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40389 ok40389)
