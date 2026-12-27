import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s26358 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102258474123275) (lf 57349) (lf 57349)) (node (lf 6375596055) (lf 1032232) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964805) (lf 15301640278) (lf 48933166964805) (lf 48933166964805)) (lf 2023543)) (node (node (lf 1269899) (lf 1026940568519524363) (lf 1269899) (lf 1269899)) (node (lf 127005338427555) (lf 1053944574500094004) (lf 127005338427555) (lf 127005338427555)) (node (lf 1728595) (lf 6272559594774731063308) (lf 1728595) (lf 1728595)) (lf 3326231)) (node (node (lf 14161207443) (lf 954848888546983964) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622125) (lf 125356540198966) (lf 35737416622125) (lf 35737416622125)) (node (lf 104576584825608357357961242) (lf 7305766419586253045782) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293511)) (node (node (lf 101715094462601) (lf 954857684640038952) (lf 101715094462601) (lf 101715094462601)) (node (lf 104466155454634) (lf 1032256) (lf 104466155454634) (lf 104466155454634)) (node (lf 135255434215590) (lf 7969903260431649685546) (lf 135255434215590) (lf 135255434215590)) (lf 3441021))) (node (node (node (lf 1597575) (lf 837769590141796363) (lf 1597575) (lf 1597575)) (node (lf 87045020344130017658339344) (lf 102266124582956) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 99739700883462732043010058) (lf 8486529214475047567450) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1007675)) (node (node (lf 6346382602072256233604) (lf 125353654730852) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 2751766537) (lf 112158642372660) (lf 2751766537) (lf 2751766537)) (node (lf 51132995510293) (lf 999900281742016524) (lf 51132995510293) (lf 51132995510293)) (lf 3162407)) (node (node (lf 86321931657349) (lf 918820090991247388) (lf 86321931657349) (lf 86321931657349)) (node (lf 12550856883) (lf 8633977048683239768122) (lf 12550856883) (lf 12550856883)) (node (lf 6241755165) (lf 7453340374375221149722) (lf 6241755165) (lf 6241755165)) (lf 3424599)) (node (node (lf 7969822190145161560200) (lf 837769590141796392) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015911309471) (lf 981894677983346760) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925227) (lf 909831590682116158) (lf 1925227) (lf 1925227)) (lf 1035911486507892760))) (node (node (node (lf 4630683653) (lf 524299) (lf 4630683653) (lf 4630683653)) (node (lf 2886000675) (lf 918828890439909420) (lf 2886000675) (lf 2886000675)) (node (lf 8634058124478159274122) (lf 1035953266674679908) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3318163)) (node (node (lf 1695883) (lf 10200973336) (lf 1695883) (lf 1695883)) (node (lf 6862972516324592599178) (lf 119854821228596) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 52232641372183) (lf 891794094777827348) (lf 52232641372183) (lf 52232641372183)) (lf 3375413)) (node (node (lf 84022336846697872777953286) (lf 8412634117704157593628) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091763) (lf 119859250413626) (lf 105015777091763) (lf 105015777091763)) (node (lf 7181492323) (lf 828753601907441700) (lf 7181492323) (lf 7181492323)) (lf 3424613)) (node (node (lf 6862900449933387776138) (lf 524328) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161600707) (lf 112158239801420) (lf 14161600707) (lf 14161600707)) (node (lf 7315742797) (lf 891817184522174526) (lf 7315742797) (lf 7315742797)) (lf 1053928084040663068))) (node (node (node (lf 1122313) (lf 13691347020) (lf 1122313) (lf 1122313)) (node (lf 55528894275619) (lf 1026915281094344748) (lf 55528894275619) (lf 55528894275619)) (node (lf 7449731143) (lf 738665108900970504) (lf 7449731143) (lf 7449731143)) (lf 3326221)) (node (node (lf 1187981) (lf 116558433779736) (lf 1187981) (lf 1187981)) (node (lf 95119165653132) (lf 8412553067204515938358) (lf 95119165653132) (lf 95119165653132)) (node (lf 12691900403601495359512) (lf 720658411133599766) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3211583)) (node (node (lf 18143619768329) (lf 126454307012636) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651826838) (lf 1026930672914726976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315693637) (lf 855785095410728998) (lf 7315693637) (lf 7315693637)) (lf 3391859)) (node (node (lf 86322065875085) (lf 116554004594728) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687899719) (lf 14227783764) (lf 56630687899719) (lf 56630687899719)) (lf 1007667) (lf 125353654517800)))) (node (node (node (node (lf 155659) (lf 116557561364532) (lf 155659) (lf 155659)) (node (lf 14966595743) (lf 125352782102568) (lf 14966595743) (lf 14966595743)) (node (lf 48933166964745) (lf 1032278) (lf 48933166964745) (lf 48933166964745)) (lf 8121147447)) (node (node (lf 42334217805837) (lf 15436144742) (lf 42334217805837) (lf 42334217805837)) (node (lf 1035923583015338118) (lf 125351036977204) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5839151123) (lf 6272586616372495335436) (lf 5839151123) (lf 5839151123)) (lf 3244315)) (node (node (lf 1220629) (lf 85769960357916) (lf 1220629) (lf 1220629)) (node (lf 35737416605713) (lf 12214845494) (lf 35737416605713) (lf 35737416605713)) (node (lf 122610245066907) (lf 855766399954960406) (lf 122610245066907) (lf 122610245066907)) (lf 3244363)) (node (node (lf 101715631349909) (lf 1026915279751708712) (lf 101715631349909) (lf 101715631349909)) (node (lf 855786745484361882) (lf 128650914381888) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8121016421) (lf 118759604551728) (lf 8121016421) (lf 8121016421)) (lf 3359103))) (node (node (node (lf 1335443) (lf 1026920777309929483) (lf 1335443) (lf 1335443)) (node (lf 88521357631641) (lf 1026915279751872556) (lf 88521357631641) (lf 88521357631641)) (node (lf 120410416455883) (lf 1035947769519194202) (lf 120410416455883) (lf 120410416455883)) (lf 1711434936395595868)) (node (node (lf 253969) (lf 7526974227183351070744) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 1035944469373550644) (lf 58827831877675) (lf 58827831877675)) (node (lf 102762974726246480931749908) (lf 7453178241490100633620) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3244331)) (node (node (lf 702645114753925252) (lf 1035913683047710748) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12550824083) (lf 918836587021303866) (lf 12550824083) (lf 12550824083)) (node (lf 69825364451407) (lf 101165807730720) (lf 69825364451407) (lf 69825364451407)) (lf 3277145)) (node (node (lf 50031738707987) (lf 1026920777309929512) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015575691422) (lf 13422755912) (lf 105015575691422) (lf 105015575691422)) (node (lf 61030076801099) (lf 108863999754308) (lf 61030076801099) (lf 61030076801099)) (lf 85771235524636))) (node (node (node (lf 10000375941) (lf 954873077803057159) (lf 10000375941) (lf 10000375941)) (node (lf 11476967587) (lf 954857687056285740) (lf 11476967587) (lf 11476967587)) (node (lf 51132458639373) (lf 125352782266468) (lf 51132458639373) (lf 51132458639373)) (lf 3514795)) (node (node (lf 1433759) (lf 100065759117336) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 983092) (lf 1417261) (lf 1417261)) (node (lf 103367511432038389123694614) (lf 972878684514615316) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3506485)) (node (node (lf 84023517546408279781031942) (lf 116558702215196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 126456320278586) (lf 101717107859607) (lf 101717107859607)) (node (lf 15369789635) (lf 101166076002340) (lf 15369789635) (lf 15369789635)) (lf 3359083)) (node (node (lf 8043618172539877081226) (lf 918844280247222312) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1017928978064261315) (lf 126457528238156) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 7315497005) (lf 8191327250706466537534) (lf 7315497005) (lf 7315497005)) (lf 102258474024971))) (node (node (node (lf 79791760605869319544422404) (lf 14227767303) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 55528894341157) (lf 1053936878858616876) (lf 55528894341157) (lf 55528894341157)) (node (lf 1827023) (lf 101164196954120) (lf 1827023) (lf 1827023)) (lf 3260687)) (node (node (lf 1204243) (lf 1035911484024733720) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 12214337590) (lf 3288719399) (lf 3288719399)) (node (lf 119311240331416) (lf 7010528442413815775254) (lf 119311240331416) (lf 119311240331416)) (lf 3408193)) (node (node (lf 48930482233365) (lf 8634103132980131954716) (lf 48930482233365) (lf 48930482233365)) (node (lf 12416630936) (lf 116554004594752) (lf 12416630936) (lf 12416630936)) (node (lf 1876194) (lf 972878685722574886) (lf 1876194) (lf 1876194)) (lf 3252619)) (node (node (lf 87971467575436) (lf 1053958868151468072) (lf 87971467575436) (lf 87971467575436)) (node (lf 98531217785703672605851654) (lf 8412697198885266473044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 111830139851395718072385586) (lf 9329164328)))) (node (node (node (node (lf 77978150488493595035746308) (lf 425995) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819095703) (lf 819749693805723692) (lf 12819095703) (lf 12819095703)) (node (lf 4899512329) (lf 126451891093590) (lf 4899512329) (lf 4899512329)) (lf 7986798679)) (node (node (lf 81000834017453136196747268) (lf 15704612970) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26940786663461) (lf 8456241204) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698569923) (lf 7453205258689818394636) (lf 14698569923) (lf 14698569923)) (lf 3391773)) (node (node (lf 46731190542357) (lf 7822194192156302082076) (lf 46731190542357) (lf 46731190542357)) (node (lf 11215908654132681342992) (lf 1053942376416755766) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122060489244826) (lf 891795196973989910) (lf 122060489244826) (lf 122060489244826)) (lf 3490125)) (node (node (lf 119309428007061) (lf 4295393320) (lf 119309428007061) (lf 119309428007061)) (node (lf 35738356211759) (lf 116561655005256) (lf 35738356211759) (lf 35738356211759)) (node (lf 8121016361) (lf 118753161936944) (lf 8121016361) (lf 8121016361)) (lf 3473791))) (node (node (node (lf 1089541) (lf 954865384912748602) (lf 1089541) (lf 1089541)) (node (lf 88521290514576) (lf 900814491930394668) (lf 88521290514576) (lf 88521290514576)) (node (lf 129207314784459) (lf 128658162139236) (lf 129207314784459) (lf 129207314784459)) (lf 14093884496544902529086)) (node (node (lf 647199) (lf 8633778871607937433624) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 704564) (lf 102816082665643) (lf 102816082665643)) (node (lf 118761551708308) (lf 828750302298767380) (lf 118761551708308) (lf 118761551708308)) (lf 3391789)) (node (node (lf 954848892909928580) (lf 8412535038512355262492) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1387172460461703188) (lf 8634031091878768312378) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610177917086) (lf 891800691847757856) (lf 122610177917086) (lf 122610177917086)) (lf 3440987)) (node (node (lf 102815008792731) (lf 102260353220648) (lf 102815008792731) (lf 102815008792731)) (node (lf 175926223028256) (lf 1053952272021405768) (lf 175926223028256) (lf 175926223028256)) (node (lf 109412288167125515646877738) (lf 972886383511928902) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 954848892238331932))) (node (node (node (lf 73735) (lf 1026930675532202056) (lf 73735) (lf 73735)) (node (lf 12013854883) (lf 8486484153190006341676) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939107644646129676) (lf 101166076616740) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3211529)) (node (node (lf 1140957193) (lf 8633913979596758794264) (lf 1140957193) (lf 1140957193)) (node (lf 26941055082509) (lf 125352379449396) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106603545) (lf 909808495971876884) (lf 48934106603545) (lf 48934106603545)) (lf 3424567)) (node (node (lf 6715326495144419672198) (lf 954848890963263516) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 100617327796375) (lf 8486529196882861523002) (lf 100617327796375) (lf 100617327796375)) (node (lf 15504007331) (lf 909828290805055524) (lf 15504007331) (lf 15504007331)) (lf 3506539)) (node (node (lf 15944730714125) (lf 1026930672914726952) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505183301) (lf 8634103159368411021388) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826438291503) (lf 118754638495812) (lf 69826438291503) (lf 69826438291503)) (lf 109960491499560))) (node (node (node (lf 900799099506311300) (lf 1026937269984591883) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 125355869642914) (lf 900819985864507444) (lf 125355869642914) (lf 125355869642914)) (node (lf 13893214409) (lf 972878683709308936) (lf 13893214409) (lf 13893214409)) (lf 3195157)) (node (node (lf 5570207763) (lf 126454038577176) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 900819989085880374) (lf 7449468971) (lf 7449468971)) (node (lf 52233044189267) (lf 891795194289455126) (lf 52233044189267) (lf 52233044189267)) (lf 3178821)) (node (node (lf 10330573011789929414664) (lf 1035913684256079900) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11585104751532957909034) (lf 116556688949312) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892455) (lf 7969849215037097885734) (lf 1892455) (lf 1892455)) (lf 3449251)) (node (node (lf 2214846491) (lf 8053768232) (lf 2214846491) (lf 2214846491)) (node (lf 127007083520195) (lf 14228062292) (lf 127007083520195) (lf 127007083520195)) (lf 1859795) (lf 918828887084204043)))) (node (node (node (node (lf 1335429) (lf 128652189450292) (lf 1335429) (lf 1335429)) (node (lf 1318945) (lf 1053936877918650412) (lf 1318945) (lf 1318945)) (node (lf 14564270217) (lf 126458467762266) (lf 14564270217) (lf 14564270217)) (lf 1693419988264583256)) (node (node (lf 95118293049477) (lf 1138808) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288670247) (lf 13690830900) (lf 3288670247) (lf 3288670247)) (node (lf 51132995625029) (lf 828753600296828940) (lf 51132995625029) (lf 51132995625029)) (lf 3211553)) (node (node (lf 83418980732527781374738436) (lf 8486276978811053899804) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3557187619) (lf 102262634971194) (lf 3557187619) (lf 3557187619)) (node (lf 6241869901) (lf 7453205266386399789082) (lf 6241869901) (lf 6241869901)) (lf 3490133)) (node (node (lf 119309428007049) (lf 126450682724392) (lf 119309428007049) (lf 119309428007049)) (node (lf 69823216705591) (lf 954873080219074632) (lf 69823216705591) (lf 69823216705591)) (node (lf 6778593321) (lf 999917870841004080) (lf 6778593321) (lf 6778593321)) (lf 918817896196046872))) (node (node (node (lf 4630585349) (lf 1035930178205564986) (lf 4630585349) (lf 4630585349)) (node (lf 2617548835) (lf 8412634126500250615852) (lf 2617548835) (lf 2617548835)) (node (lf 8043708269824413548682) (lf 15436071014) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3187075)) (node (node (lf 1433745) (lf 10200875032) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 8456421428) (lf 129205167038635) (lf 129205167038635)) (node (lf 52232775721031) (lf 720657311621971988) (lf 52232775721031) (lf 52232775721031)) (lf 3211569)) (node (node (lf 30238650343447) (lf 85769960554524) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638307680279) (lf 12482953274) (lf 34638307680279) (lf 34638307680279)) (node (lf 1859683) (lf 891800694532128800) (lf 1859683) (lf 1859683)) (lf 3277151)) (node (node (lf 120409073885339) (lf 102262634922024) (lf 120409073885339) (lf 120409073885339)) (node (lf 5033730115) (lf 8486457149184428113996) (lf 5033730115) (lf 5033730115)) (node (lf 15772434602) (lf 999910180299456586) (lf 15772434602) (lf 15772434602)) (lf 10470121500))) (node (node (node (lf 1122439) (lf 109960223457352) (lf 1122439) (lf 1122439)) (node (lf 8338730055520019054755) (lf 128654404042796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302214727) (lf 828743704423596040) (lf 5302214727) (lf 5302214727)) (lf 3178765)) (node (node (lf 3288473609) (lf 109961363914776) (lf 3288473609) (lf 3288473609)) (node (lf 11068532859376786243596) (lf 128651317035060) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 66526426865689) (lf 7010483406417541988374) (lf 66526426865689) (lf 66526426865689)) (lf 3440955)) (node (node (lf 1253401) (lf 85769960734748) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 1035930177333149754) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315693667) (lf 8191327236412815376420) (lf 7315693667) (lf 7315693667)) (lf 3309935)) (node (node (lf 10478164982626875818004) (lf 112155958018088) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 97926090784102505085681668) (lf 1035940072937799756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 974947) (lf 999907976310145094) (lf 974947) (lf 974947)) (lf 119852807553035))) (node (node (node (lf 221195) (lf 8053768199) (lf 221195) (lf 221195)) (node (lf 125355869642884) (lf 900822184887795764) (lf 125355869642884) (lf 125355869642884)) (node (lf 13758963857) (lf 972852292208853000) (lf 13758963857) (lf 13758963857)) (lf 3211543)) (node (node (lf 12013707411) (lf 774704900767809564) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 12214517814) (lf 11745452199) (lf 11745452199)) (node (lf 51133398212635) (lf 101165136642070) (lf 51133398212635) (lf 51133398212635)) (lf 3162439)) (node (node (lf 119307280507029) (lf 94561490010152) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015911276715) (lf 15301640256) (lf 105015911276715) (lf 105015911276715)) (node (lf 65428391780423) (lf 999890384124100646) (lf 65428391780423) (lf 65428391780423)) (lf 3219847)) (node (node (lf 2080595991) (lf 15301640232) (lf 2080595991) (lf 2080595991)) (node (lf 1035937878814244998) (lf 1026937271326900308) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 991349) (lf 11543085067))))) (node (node (node (node (node (lf 155653) (lf 109960223064116) (lf 155653) (lf 155653)) (node (lf 10805829787) (lf 1035953265466703912) (lf 10805829787) (lf 10805829787)) (node (lf 4899528773) (lf 15435874390) (lf 4899528773) (lf 4899528773)) (lf 8523817079)) (node (node (lf 1400971) (lf 15301927012) (lf 1400971) (lf 1400971)) (node (lf 127005875298467) (lf 102262634922036) (lf 127005875298467) (lf 127005875298467)) (node (lf 5839167571) (lf 7453151215494289850380) (lf 5839167571) (lf 5839167571)) (lf 3490073)) (node (node (lf 12013756563) (lf 10469310492) (lf 12013756563) (lf 12013756563)) (node (lf 35737416622121) (lf 126456051843126) (lf 35737416622121) (lf 35737416622121)) (node (lf 104576584816600607743361050) (lf 7453340372176197894166) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3342663)) (node (node (lf 119307280507017) (lf 94563771711528) (lf 119307280507017) (lf 119307280507017)) (node (lf 104466155454618) (lf 1035953265466703936) (lf 104466155454618) (lf 104466155454618)) (node (lf 127008761233574) (lf 972870985383084074) (lf 127008761233574) (lf 127008761233574)) (lf 3473789))) (node (node (node (lf 1204363) (lf 954863185889493046) (lf 1204363) (lf 1204363)) (node (lf 10625473221738958618640) (lf 8486340038001930223660) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 99740291179273090748661770) (lf 8634103167064992415834) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1007709)) (node (node (lf 7526974222789667537028) (lf 1053968765970890854) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288670217) (lf 116554004594740) (lf 3288670217) (lf 3288670217)) (node (lf 102762974726248130400632900) (lf 828744804740546580) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3309863)) (node (node (lf 117108525703317) (lf 954848888547082268) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282388643) (lf 112162668904506) (lf 12282388643) (lf 12282388643)) (node (lf 1826911) (lf 828753601639006240) (lf 1826911) (lf 1826911)) (lf 3490135)) (node (node (lf 1269787) (lf 100059853537320) (lf 1269787) (lf 1269787)) (node (lf 105015844192430) (lf 125357748158536) (lf 105015844192430) (lf 105015844192430)) (node (lf 61030211084363) (lf 972881985465417790) (lf 61030211084363) (lf 61030211084363)) (lf 1053925885017407512))) (node (node (node (lf 9463472261) (lf 1138752) (lf 9463472261) (lf 9463472261)) (node (lf 3422871587) (lf 116559775957036) (lf 3422871587) (lf 3422871587)) (node (lf 1679437) (lf 1035953267077333092) (lf 1679437) (lf 1679437)) (lf 3326211)) (node (node (lf 1302663) (lf 1035911484024455192) (lf 1302663) (lf 1302663)) (node (lf 8633859947400709554314) (lf 15301640244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 103367511432038939215151174) (lf 81371242823700) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3391797)) (node (node (lf 84023517438318590189256710) (lf 8486421093999130017820) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107957927) (lf 8412697184591615311930) (lf 101717107957927) (lf 101717107957927)) (node (lf 7181459523) (lf 828755800930730020) (lf 7181459523) (lf 7181459523)) (lf 3457381)) (node (node (lf 8043492070650799079562) (lf 125351036977192) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235342531) (lf 119860458373196) (lf 15235342531) (lf 15235342531)) (node (lf 7315742765) (lf 972881979022803006) (lf 7315742765) (lf 7315742765)) (lf 94567328481320))) (node (node (node (lf 79790579942186610048679940) (lf 1026932871938015243) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 29140078370853) (lf 1026915281496997932) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449862223) (lf 828752500516749320) (lf 7449862223) (lf 7449862223)) (lf 3162383)) (node (node (lf 10805715081) (lf 8486457120597125791768) (lf 10805715081) (lf 10805715081)) (node (lf 11611177100) (lf 8486340043499488362550) (lf 11611177100) (lf 11611177100)) (node (lf 119311307448473) (lf 828752501456273430) (lf 119311307448473) (lf 119311307448473)) (lf 3277119)) (node (node (lf 48930482233367) (lf 128653330300956) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076653868811560468630) (lf 954875276826345536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315693605) (lf 101166210383910) (lf 7315693605) (lf 7315693605)) (lf 3424627)) (node (node (lf 88521223348365) (lf 14227767336) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630687883331) (lf 1053958868151484500) (lf 56630687883331) (lf 56630687883331)) (lf 811091) (lf 126453166161960)))) (node (node (node (node (lf 286731) (lf 119852807651339) (lf 286731) (lf 286731)) (node (lf 10671579287) (lf 126451891093544) (lf 10671579287) (lf 10671579287)) (node (lf 4899528713) (lf 1035953265466703958) (lf 4899528713) (lf 4899528713)) (lf 8523800679)) (node (node (lf 80999653353768227677749252) (lf 15435874315) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1035927981061849222) (lf 126450682822708) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698586323) (lf 7453178237092054122508) (lf 14698586323) (lf 14698586323)) (lf 3277083)) (node (node (lf 29138736029715) (lf 774704901304713244) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737416572945) (lf 8486529194683838267446) (lf 35737416572945) (lf 35737416572945)) (node (lf 122610245001371) (lf 909809593067536406) (lf 122610245001371) (lf 122610245001371)) (lf 3293515)) (node (node (lf 119307817394325) (lf 1053936877918584872) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564735) (lf 8456699968) (lf 1564735) (lf 1564735)) (node (lf 6913040457) (lf 122058139484208) (lf 6913040457) (lf 6913040457)) (lf 3383707))) (node (node (node (lf 1597587) (lf 100064014286859) (lf 1597587) (lf 1597587)) (node (lf 88521223381137) (lf 94566053576748) (lf 88521223381137) (lf 88521223381137)) (node (lf 129206509478091) (lf 1053962167626055770) (lf 129206509478091) (lf 129206509478091)) (lf 69826975227999)) (node (node (lf 647185) (lf 8043483061248158040088) (lf 647185) (lf 647185)) (node (lf 90068884478223274941366282) (lf 1053958868151468084) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726248130400518164) (lf 7969687075554907602964) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3260715)) (node (node (lf 7822122132367603810436) (lf 1053928081825628188) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 837769598262853778) (lf 954865381355978810) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 69825364418639) (lf 972878685319921696) (lf 69825364418639) (lf 69825364418639)) (lf 3342681)) (node (node (lf 85231410240267290920763402) (lf 100063611633704) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 860289795624386718) (lf 13422805064) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 61030076604459) (lf 118759604551748) (lf 61030076604459) (lf 61030076604459)) (lf 837755296490422283))) (node (node (node (lf 11074117765) (lf 109960491614280) (lf 11074117765) (lf 11074117765)) (node (lf 12013838499) (lf 11543429164) (lf 12013838499) (lf 12013838499)) (node (lf 59928551661581) (lf 1053968765098475622) (lf 59928551661581) (lf 59928551661581)) (lf 3547567)) (node (node (lf 1695903) (lf 819738703521300504) (lf 1695903) (lf 1695903)) (node (lf 26941055131685) (lf 1032244) (lf 26941055131685) (lf 26941055131685)) (node (lf 1777753) (lf 999900282278887444) (lf 1777753) (lf 1777753)) (lf 3522869)) (node (node (lf 100615582834835) (lf 8412670146501176623132) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669479) (lf 128655343566906) (lf 135802102669479) (lf 135802102669479)) (node (lf 15369789603) (lf 909817289648767012) (lf 15369789603) (lf 15369789603)) (lf 3391851)) (node (node (lf 1286173) (lf 954873077803057192) (lf 1286173) (lf 1286173)) (node (lf 55530505150531) (lf 128656551526476) (lf 55530505150531) (lf 55530505150531)) (node (lf 69826438324327) (lf 972881980499361854) (lf 69826438324327) (lf 69826438324327)) (lf 102263909990440))) (node (node (node (lf 110511187370117) (lf 14228185172) (lf 110511187370117) (lf 110511187370117)) (node (lf 125905692565667) (lf 1053936879261270060) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893198023) (lf 855785093397463048) (lf 13893198023) (lf 13893198023)) (lf 3293455)) (node (node (lf 1543675923) (lf 83570937479192) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 1035927976698970166) (lf 4228259887) (lf 4228259887)) (node (lf 14564262040) (lf 7305676347593705472022) (lf 14564262040) (lf 14564262040)) (lf 3440961)) (node (node (lf 48929945329673) (lf 1026906485001322524) (lf 48929945329673) (lf 48929945329673)) (node (lf 1515672) (lf 14227767360) (lf 1515672) (lf 1515672)) (node (lf 15369781412) (lf 999900283486847014) (lf 15369781412) (lf 15369781412)) (lf 3375481)) (node (node (lf 86321998758028) (lf 116556286296104) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217821732469624815622) (lf 125358553464916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2023651) (lf 94561490010123)))) (node (node (node (node (lf 1106053) (lf 1138740) (lf 1106053) (lf 1106053)) (node (lf 14966579351) (lf 918828887084269612) (lf 14966579351) (lf 14966579351)) (node (lf 5973286921) (lf 128650914381910) (lf 5973286921) (lf 5973286921)) (lf 7986667575)) (node (node (lf 95118293082253) (lf 983047) (lf 95118293082253) (lf 95118293082253)) (node (lf 22542605918217) (lf 13422362676) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698569875) (lf 828752500785184780) (lf 14698569875) (lf 14698569875)) (lf 3490077)) (node (node (lf 46732801155093) (lf 774704903586414620) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 100064014827574) (lf 1466419) (lf 1466419)) (node (lf 122060489179290) (lf 972859990266806294) (lf 122060489179290) (lf 122060489179290)) (lf 3375445)) (node (node (lf 101715631349897) (lf 112155286732840) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738356211743) (lf 8412670170690432434248) (lf 35738356211743) (lf 35738356211743)) (node (lf 6912811049) (lf 7382532144) (lf 6912811049) (lf 6912811049)) (lf 3539327))) (node (node (node (lf 872488965) (lf 981886979388424203) (lf 872488965) (lf 872488965)) (node (lf 88521290481808) (lf 7822338316140471222316) (lf 88521290481808) (lf 88521290481808)) (node (lf 120410416439491) (lf 15301804132) (lf 120410416439491) (lf 120410416439491)) (lf 14093884496544902398014)) (node (node (lf 81605370723245044590002182) (lf 900803493189976088) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204361732267) (lf 125351037157428) (lf 129204361732267) (lf 129204361732267)) (node (lf 118761551708308) (lf 7305631310497920057364) (lf 118761551708308) (lf 118761551708308)) (lf 3457325)) (node (node (lf 954848893111279748) (lf 102265050841116) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 11363716796102272647188) (lf 954865383637680186) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14967062686) (lf 972865486348386336) (lf 14967062686) (lf 14967062686)) (lf 3490139)) (node (node (lf 120407194837147) (lf 12482723880) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926222913568) (lf 109959619477576) (lf 175926222913568) (lf 175926222913568)) (node (lf 109412288176132714901618730) (lf 999907981276201030) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 85771235803164))) (node (node (node (lf 188423) (lf 1035937874518523976) (lf 188423) (lf 188423)) (node (lf 15235080355) (lf 8634058105779951190060) (lf 15235080355) (lf 15235080355)) (node (lf 13758980237) (lf 101166210785318) (lf 13758980237) (lf 13758980237)) (lf 3227913)) (node (node (lf 2214731789) (lf 837753102030815256) (lf 2214731789) (lf 2214731789)) (node (lf 11068262641749675245580) (lf 125352782102580) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 66526426882121) (lf 999880488519450644) (lf 66526426882121) (lf 66526426882121)) (lf 3522871)) (node (node (lf 711652314142883974) (lf 10469687324) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015642742935) (lf 8634103149472806371386) (lf 105015642742935) (lf 105015642742935)) (node (lf 15772442819) (lf 999900283352629284) (lf 15772442819) (lf 15772442819)) (lf 3539307)) (node (node (lf 18143888187405) (lf 1035937872303685672) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 1026932873280389196) (lf 55531042054213) (lf 55531042054213)) (node (lf 13503516619794991923246) (lf 909835983762571334) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 112155286634507))) (node (node (node (lf 900803498022609030) (lf 1026937272601968724) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1026915284114751620) (lf 12214255668) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695949) (lf 999900281473581064) (lf 1695949) (lf 1695949)) (lf 3227925)) (node (node (lf 1812127763) (lf 128653061865496) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 112162400469046) (lf 4228243495) (lf 4228243495)) (node (lf 52233044189259) (lf 909809593067372566) (lf 52233044189259) (lf 52233044189259)) (lf 3195205)) (node (node (lf 88520954929301) (lf 1053928082765594652) (lf 88520954929301) (lf 88520954929301)) (node (lf 11585104751532957909018) (lf 704576) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7449927751) (lf 7453376409769309945894) (lf 7449927751) (lf 7449927751)) (lf 3506553)) (node (node (lf 2214846487) (lf 8456421416) (lf 2214846487) (lf 2214846487)) (node (lf 127007486189767) (lf 14228111444) (lf 127007486189767) (lf 127007486189767)) (lf 1859763) (lf 954857684640038923)))) (node (node (node (node (lf 1597573) (lf 9329115188) (lf 1597573) (lf 1597573)) (node (lf 35736342749213) (lf 94566053478444) (lf 35736342749213) (lf 35736342749213)) (node (lf 118760746303624) (lf 128657491050586) (lf 118760746303624) (lf 118760746303624)) (lf 1040507)) (node (node (lf 112710479093893) (lf 1032199) (lf 112710479093893) (lf 112710479093893)) (node (lf 2751782921) (lf 1026932871938015284) (lf 2751782921) (lf 2751782921)) (node (lf 51133264076869) (lf 7969759128750899150860) (lf 51133264076869) (lf 51133264076869)) (lf 3244321)) (node (node (lf 86321931657363) (lf 8633850931400998748188) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557187603) (lf 7822320309438543102010) (lf 3557187603) (lf 3557187603)) (node (lf 6241869853) (lf 828753601236353050) (lf 6241869853) (lf 6241869853)) (lf 3539285)) (node (node (lf 7969822190145161576596) (lf 128649974415400) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823216672815) (lf 13422477384) (lf 69823216672815) (lf 69823216672815)) (node (lf 8120770601) (lf 118754638495792) (lf 8120770601) (lf 8120770601)) (lf 954846693215076376))) (node (node (node (lf 1409392645) (lf 1053944574500093963) (lf 1409392645) (lf 1409392645)) (node (lf 2885984291) (lf 8486421102795223040044) (lf 2885984291) (lf 2885984291)) (node (lf 8634004080183119200394) (lf 15704457322) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3195139)) (node (node (lf 1695889) (lf 1026904284635398168) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 14630469684) (lf 102816082649251) (lf 102816082649251)) (node (lf 52232775720983) (lf 828752501322055700) (lf 52232775720983) (lf 52232775720983)) (lf 3244337)) (node (node (lf 47832447000599) (lf 109961632350236) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512784544503578662) (lf 1026922976333447226) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6913040483) (lf 8191327234213792120864) (lf 6913040483) (lf 6913040483)) (lf 3318163)) (node (node (lf 102815008776339) (lf 102263037575208) (lf 102815008776339) (lf 102815008776339)) (node (lf 5033746499) (lf 8634031101774372962380) (lf 5033746499) (lf 5033746499)) (node (lf 15772237994) (lf 999917876880851032) (lf 15772237994) (lf 15772237994)) (lf 1026906483658555403))) (node (node (node (lf 1237127) (lf 954875276826345483) (lf 1237127) (lf 1237127)) (node (lf 1351717) (lf 11543707692) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 828744803935240200) (lf 6375989323) (lf 6375989323)) (lf 3195149)) (node (node (lf 3288604689) (lf 7822338305145354944536) (lf 3288604689) (lf 3288604689)) (node (lf 95119232770189) (lf 8456699956) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426767385) (lf 7305631311597431685142) (lf 66526426767385) (lf 66526426767385)) (lf 3473723)) (node (node (lf 18143619768341) (lf 119857237147676) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651925158) (lf 1053944575440011322) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6778806341) (lf 972867686848200740) (lf 6778806341) (lf 6778806341)) (lf 3342703)) (node (node (lf 10478164980977407000588) (lf 13690830888) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681079912863791333380) (lf 1053954471044661324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 974931) (lf 8191327257303536304202) (lf 974931) (lf 974931)) (lf 327687))) (node (node (node (lf 352267) (lf 9329115222) (lf 352267) (lf 352267)) (node (lf 1368103) (lf 12482723892) (lf 1368103) (lf 1368103)) (node (lf 1679505) (lf 7969885227341442498568) (lf 1679505) (lf 1679505)) (lf 3227927)) (node (node (lf 14161191059) (lf 85765396955164) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 1026920777310191670) (lf 12819226795) (lf 12819226795)) (node (lf 52232909840411) (lf 972878684648833046) (lf 52232909840411) (lf 52232909840411)) (lf 3211591)) (node (node (lf 88520954929289) (lf 819749693805658152) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911276699) (lf 15435874368) (lf 105015911276699) (lf 105015911276699)) (node (lf 127008828350631) (lf 972870983906361386) (lf 127008828350631) (lf 127008828350631)) (lf 3375485)) (node (node (lf 4228112411) (lf 15435874344) (lf 4228112411) (lf 4228112411)) (node (lf 1035941177416278150) (lf 1053958869493825620) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 958565) (lf 1026915279751708683))))) (node (node (node (node (node (lf 286725) (lf 112155286732811) (lf 286725) (lf 286725)) (node (lf 10805829783) (lf 1053967664244621352) (lf 10805829783) (lf 10805829783)) (node (lf 40136939708425) (lf 15704342614) (lf 40136939708425) (lf 40136939708425)) (lf 8121147495)) (node (node (lf 1663115) (lf 15301640203) (lf 1663115) (lf 1663115)) (node (lf 127005875364007) (lf 109955995140148) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107603027) (lf 7969660049559096819724) (lf 6107603027) (lf 6107603027)) (lf 3162395)) (node (node (lf 14161240211) (lf 1026906483658653724) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605737) (lf 128655075131446) (lf 35737416605737) (lf 35737416605737)) (node (lf 104576584825607806998102042) (lf 7969849206241004863510) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3162443)) (node (node (lf 119309428007063) (lf 981879282806915112) (lf 119309428007063) (lf 119309428007063)) (node (lf 104466155389082) (lf 125352782102592) (lf 104466155389082) (lf 104466155389082)) (node (lf 135255433986214) (lf 104465953177648) (lf 135255433986214) (lf 135255433986214)) (lf 3506557))) (node (node (node (lf 1335435) (lf 981884780365135883) (lf 1335435) (lf 1335435)) (node (lf 10625612834976808796176) (lf 837764096744439852) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 99740291233317385788735498) (lf 1026940570264436826) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 958557)) (node (node (lf 7527046280383705464964) (lf 126453166358630) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1400875) (lf 14227767348) (lf 1400875) (lf 1400875)) (node (lf 102762974726248130400632852) (lf 7010438369321756573716) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3326247)) (node (node (lf 117108257235077) (lf 10469408796) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388627) (lf 8633995063081749282874) (lf 12282388627) (lf 12282388627)) (node (lf 52232909938767) (lf 101165807566880) (lf 52232909938767) (lf 52232909938767)) (lf 3178841)) (node (node (lf 50031738724379) (lf 918834384642424872) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015844192414) (lf 126457259802696) (lf 105015844192414) (lf 105015844192414)) (node (lf 61030211084331) (lf 999903583229689918) (lf 61030211084331) (lf 61030211084331)) (lf 85771235426332))) (node (node (node (lf 10000343173) (lf 125353654517824) (lf 10000343173) (lf 10000343173)) (node (lf 6644097059) (lf 8412670155297269645356) (lf 6644097059) (lf 6644097059)) (node (lf 59928551710789) (lf 1053967665184194660) (lf 59928551710789) (lf 59928551710789)) (lf 3350935)) (node (node (lf 1433735) (lf 6863008534118911098904) (lf 1433735) (lf 1433735)) (node (lf 8633913990596238000266) (lf 15435874356) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 103367511432038939215151126) (lf 855785094202769428) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3424565)) (node (node (lf 84023517546404981246148614) (lf 8633995046589074866204) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091751) (lf 981886981804605498) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504023779) (lf 7453250307880231714852) (lf 15504023779) (lf 15504023779)) (lf 3211625)) (node (node (lf 8043618172539944263818) (lf 8053588008) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161633475) (lf 8634058123372137234508) (lf 14161633475) (lf 14161633475)) (node (lf 7315693645) (lf 104460987170878) (lf 7315693645) (lf 7315693645)) (lf 3489988619))) (node (node (node (lf 79791760533807327459983364) (lf 1026932874555457612) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 55528357437477) (lf 8634112148975479734316) (lf 55528357437477) (lf 55528357437477)) (node (lf 1695947) (lf 747672308155727880) (lf 1695947) (lf 1695947)) (lf 3211535)) (node (node (lf 1187977) (lf 10201251864) (lf 1187977) (lf 1187977)) (node (lf 1433647) (lf 837769594302578742) (lf 1433647) (lf 1433647)) (node (lf 14564360392) (lf 828753600967917590) (lf 14564360392) (lf 14564360392)) (lf 3350935)) (node (node (lf 48929945346057) (lf 10469965852) (lf 48929945346057) (lf 48929945346057)) (node (lf 1515702) (lf 13690830912) (lf 1515702) (lf 1515702)) (node (lf 6778560549) (lf 891813892429758502) (lf 6778560549) (lf 6778560549)) (lf 3506547)) (node (node (lf 720662262378037388) (lf 1026937269984591912) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56630687948871) (lf 116556688965716) (lf 56630687948871) (lf 56630687948871)) (lf 811059) (lf 128652189450280)))) (node (node (node (node (lf 548875) (lf 425991) (lf 548875) (lf 548875)) (node (lf 12819095707) (lf 126452293746728) (lf 12819095707) (lf 12819095707)) (node (lf 5973286981) (lf 1053967664244621398) (lf 5973286981) (lf 5973286981)) (lf 8523800663)) (node (node (lf 81000833945388945089052676) (lf 15704580202) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1035927981531652230) (lf 128649974513716) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14295916739) (lf 6272613637970259607564) (lf 14295916739) (lf 14295916739)) (lf 3293467)) (node (node (lf 46732801122323) (lf 6862963500321660567580) (lf 46732801122323) (lf 46732801122323)) (node (lf 91880723694654925561987088) (lf 1026920779055136822) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 120410684874907) (lf 999881586957123606) (lf 120410684874907) (lf 120410684874907)) (lf 3391821)) (node (node (lf 101715094446217) (lf 94566053412904) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356244535) (lf 112163608428616) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913040425) (lf 972881979022753840) (lf 6913040425) (lf 6913040425)) (lf 3408255))) (node (node (node (lf 1597603) (lf 918836583665713163) (lf 1597603) (lf 1597603)) (node (lf 725166411895472272) (lf 109962706092076) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 120410282221763) (lf 1053962168028708954) (lf 120410282221763) (lf 120410282221763)) (lf 69826438225983)) (node (node (lf 385035) (lf 85772107743256) (lf 385035) (lf 385035)) (node (lf 90068884532267569981440010) (lf 116556286296116) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119311307530389) (lf 693635713857699860) (lf 119311307530389) (lf 119311307530389)) (lf 3326251)) (node (node (lf 954848893111279762) (lf 85769960456220) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 29140480991253) (lf 116560715481146) (lf 29140480991253) (lf 29140480991253)) (node (lf 12913148743045081579550) (lf 999900283084193824) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3359067)) (node (node (lf 85232590831888008332066826) (lf 100064014286888) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356162593) (lf 1026930674257133640) (lf 35738356162593) (lf 35738356162593)) (node (lf 109412288176133265261609034) (lf 122058139484228) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 918820090991050763))) (node (node (node (lf 11074183301) (lf 13422878792) (lf 11074183301) (lf 11074183301)) (node (lf 15235063971) (lf 94566053756972) (lf 15235063971) (lf 15235063971)) (node (lf 12249124504285601153092) (lf 126452293894246) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 3383707)) (node (node (lf 1695919) (lf 837753097870065688) (lf 1695919) (lf 1695919)) (node (lf 26941055131661) (lf 1035953265466703924) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106603593) (lf 101165002768404) (lf 48934106603593) (lf 48934106603593)) (lf 3359031)) (node (node (lf 100615985504407) (lf 8486457122796149047324) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642841255) (lf 12483231802) (lf 105015642841255) (lf 105015642841255)) (node (lf 15772475619) (lf 972867685371478052) (lf 15772475619) (lf 15772475619)) (lf 3441003)) (node (node (lf 18143888236565) (lf 109956934729768) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042021443) (lf 13691191372) (lf 55531042021443) (lf 55531042021443)) (node (lf 69826438324303) (lf 972886377069330500) (lf 69826438324303) (lf 69826438324303)) (lf 9328656424))) (node (node (node (lf 684626317392527492) (lf 14227767307) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 125905692565637) (lf 94566456688684) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972619) (lf 101164197117960) (lf 14966972619) (lf 14966972619)) (lf 3326223)) (node (node (lf 1812111379) (lf 119856968712216) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 100063611715638) (lf 7449485359) (lf 7449485359)) (node (lf 119311240331416) (lf 7453250300183650320406) (lf 119311240331416) (lf 119311240331416)) (lf 3522881)) (node (node (lf 48930482233353) (lf 1026906485403975708) (lf 48930482233353) (lf 48930482233353)) (node (lf 1531963) (lf 1026937269984591936) (lf 1531963) (lf 1531963)) (node (lf 15369781412) (lf 101166210727974) (lf 15369781412) (lf 15369781412)) (lf 3408249)) (node (node (lf 87971467526284) (lf 704552) (lf 87971467526284) (lf 87971467526284)) (node (lf 98531217821735768226848774) (lf 126458065109076) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2023635) (lf 819749693805658123)))) (node (node (node (node (lf 1138821) (lf 125351036878859) (lf 1138821) (lf 1138821)) (node (lf 14966841503) (lf 11543150636) (lf 14966841503) (lf 14966841503)) (node (lf 14564270279) (lf 8456699990) (lf 14564270279) (lf 14564270279)) (lf 16577781943)) (node (node (lf 112710479126669) (lf 1106040) (lf 112710479126669) (lf 112710479126669)) (node (lf 2751782949) (lf 954875276826345524) (lf 2751782949) (lf 2751782949)) (node (lf 981901281160872082) (lf 7453223273088327909388) (lf 981901281160872082) (lf 981901281160872082)) (lf 3522845)) (node (node (lf 46732801187861) (lf 94568469331996) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 12482773050) (lf 3691421747) (lf 3691421747)) (node (lf 120410617757850) (lf 999881588031078422) (lf 120410617757850) (lf 120410617757850)) (lf 3391829)) (node (node (lf 119307817394313) (lf 426024) (lf 119307817394313) (lf 119307817394313)) (node (lf 69823350956087) (lf 8486457146985404858440) (lf 69823350956087) (lf 69823350956087)) (node (lf 8121000009) (lf 972886377069330480) (lf 8121000009) (lf 8121000009)) (lf 702645114081869848))) (node (node (node (lf 1409359877) (lf 1026922976333217803) (lf 1409359877) (lf 1409359877)) (node (lf 88521156264080) (lf 8043699245025388494892) (lf 88521156264080) (lf 88521156264080)) (node (lf 129207314800843) (lf 15301853284) (lf 129207314800843) (lf 129207314800843)) (lf 14093884496544365527102)) (node (node (lf 1187979) (lf 918817891967893528) (lf 1187979) (lf 1187979)) (node (lf 102815948431523) (lf 128649974693940) (lf 102815948431523) (lf 102815948431523)) (node (lf 14295908500) (lf 7453205263087864905748) (lf 14295908500) (lf 14295908500)) (lf 3522861)) (node (node (lf 1237015) (lf 837755300651417628) (lf 1237015) (lf 1237015)) (node (lf 1387172460461588500) (lf 954865384040333370) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610177917086) (lf 87968312754208) (lf 122610177917086) (lf 122610177917086)) (lf 3539291)) (node (node (lf 102814874558611) (lf 1026922976333217832) (lf 102814874558611) (lf 102814874558611)) (node (lf 1597507) (lf 116561923440716) (lf 1597507) (lf 1597507)) (node (lf 129207851638955) (lf 108864000081990) (lf 129207851638955) (lf 129207851638955)) (lf 981870490002604060))) (node (node (node (lf 319495) (lf 1035937874786959432) (lf 319495) (lf 319495)) (node (lf 12013887651) (lf 125355869110316) (lf 12013887651) (lf 12013887651)) (node (lf 13758972044) (lf 101166210834470) (lf 13758972044) (lf 13758972044)) (lf 3260681)) (node (node (lf 3288473613) (lf 10201071640) (lf 3288473613) (lf 3288473613)) (node (lf 11068532859376786292772) (lf 126452293746740) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 66526426882073) (lf 6272613643467817746454) (lf 66526426882073) (lf 66526426882073)) (lf 3359035)) (node (node (lf 819738705199775878) (lf 1026906483659030556) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802505322647) (lf 1026922978078392378) (lf 135802505322647) (lf 135802505322647)) (node (lf 15772442787) (lf 101166076510244) (lf 15772442787) (lf 15772442787)) (lf 3162479)) (node (node (lf 51129505521685) (lf 109959216431144) (lf 51129505521685) (lf 51129505521685)) (node (lf 55531042086981) (lf 1026932873683042380) (lf 55531042086981) (lf 55531042086981)) (node (lf 13503584176538181550126) (lf 8191327255104513048646) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 112159514787880))) (node (node (node (lf 1138699) (lf 1035944471856726100) (lf 1138699) (lf 1138699)) (node (lf 125355399856260) (lf 1026920777309929524) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695945) (lf 7969849198544423469064) (lf 1695945) (lf 1695945)) (lf 3326229)) (node (node (lf 10134659219) (lf 10201530392) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 8412634131997808754742) (lf 7449468967) (lf 7449468967)) (node (lf 52233044189211) (lf 999881586956959766) (lf 52233044189211) (lf 52233044189211)) (lf 3227973)) (node (node (lf 84122774184073) (lf 1053928083168247836) (lf 84122774184073) (lf 84122774184073)) (node (lf 11585104751532957843482) (lf 125351037157440) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7449927719) (lf 8191246172719034187814) (lf 7449927719) (lf 7449927719)) (lf 3539321)) (node (node (lf 4228128799) (lf 14630469672) (lf 4228128799) (lf 4228128799)) (node (lf 127007486173379) (lf 8486529211176512684116) (lf 127007486173379) (lf 127007486173379)) (lf 1728691) (lf 981879282806915083)))) (node (node (node (node (lf 1204359) (lf 8456142859) (lf 1204359) (lf 1204359)) (node (lf 35736342732825) (lf 100067101294636) (lf 35736342732825) (lf 35736342732825)) (node (lf 1663051) (lf 14630715482) (lf 1663051) (lf 1663051)) (lf 1007723)) (node (node (lf 112711552835717) (lf 1035953267949748324) (lf 112711552835717) (lf 112711552835717)) (node (lf 26940786647049) (lf 1053954470104891444) (lf 26940786647049) (lf 26940786647049)) (node (lf 51133264076821) (lf 972854491231944716) (lf 51133264076821) (lf 51133264076821)) (lf 3277089)) (node (node (lf 117108257235091) (lf 774704905868115996) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959873587) (lf 900822185827434554) (lf 3959873587) (lf 3959873587)) (node (lf 6241820749) (lf 972878684917268506) (lf 6241820749) (lf 6241820749)) (lf 3359063)) (node (node (lf 7969822186296669536392) (lf 8053489704) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 96114251522628260181950494) (lf 1026930672914841672) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1621361843396739112) (lf 104465953226814) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 981868290979348504))) (node (node (node (lf 4630618117) (lf 102263910498362) (lf 4630618117) (lf 4630618117)) (node (lf 3422855203) (lf 8633995055385167888428) (lf 3422855203) (lf 3422855203)) (node (lf 8634058124478226456714) (lf 15704506474) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3227907)) (node (node (lf 1302667) (lf 6862963498122637312024) (lf 1302667) (lf 1302667)) (node (lf 129205167055019) (lf 1026940568519524404) (lf 129205167055019) (lf 129205167055019)) (node (lf 48934106488855) (lf 828753600833699860) (lf 48934106488855) (lf 48934106488855)) (lf 3260721)) (node (node (lf 47832446984211) (lf 7822338307344378200092) (lf 47832446984211) (lf 47832446984211)) (node (lf 11437512784544503578646) (lf 102262635151418) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7181475939) (lf 972865487824945184) (lf 7181475939) (lf 7181475939)) (lf 3514795)) (node (node (lf 120409073901723) (lf 109955995140136) (lf 120409073901723) (lf 120409073901723)) (node (lf 6644359235) (lf 954875279242330188) (lf 6644359235) (lf 6644359235)) (node (lf 129207784521898) (lf 118759604731992) (lf 129207784521898) (lf 129207784521898)) (lf 1026906486276390940))) (node (node (node (lf 1368199) (lf 981896874993221643) (lf 1368199) (lf 1368199)) (node (lf 29139809902627) (lf 11543756844) (lf 29139809902627) (lf 29139809902627)) (node (lf 7449731147) (lf 828750301493461000) (lf 7449731147) (lf 7449731147)) (lf 3244301)) (node (node (lf 9731940489) (lf 112160387203096) (lf 9731940489) (lf 9731940489)) (node (lf 11611226276) (lf 837769590544482358) (lf 11611226276) (lf 11611226276)) (node (lf 12691760790363645214744) (lf 7453205264187376533526) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3506491)) (node (node (lf 13745439023113) (lf 8412697168098940895260) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 1053944575842664506) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6778806309) (lf 828755801064947750) (lf 6778806309) (lf 6778806309)) (lf 3482023)) (node (node (lf 88521223397525) (lf 1026932871938015272) (lf 88521223397525) (lf 88521223397525)) (node (lf 97926681115941660810297348) (lf 1053954471447314508) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 974899) (lf 999917871914795096) (lf 974899) (lf 974899)) (lf 1105960))) (node (node (node (lf 614411) (lf 14630469643) (lf 614411) (lf 614411)) (node (lf 56628540153895) (lf 1026922976333217844) (lf 56628540153895) (lf 56628540153895)) (node (lf 1646737) (lf 8191327221019652587528) (lf 1646737) (lf 1646737)) (lf 3277079)) (node (node (lf 10403111059) (lf 819740897712603164) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 100063611895862) (lf 12819226791) (lf 12819226791)) (node (lf 50033349713947) (lf 999900282413105174) (lf 50033349713947) (lf 50033349713947)) (lf 3227975)) (node (node (lf 101715631349911) (lf 837764092583575592) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015911211163) (lf 15704342592) (lf 105015911211163) (lf 105015911211163)) (node (lf 135805189808295) (lf 972878685991010346) (lf 135805189808295) (lf 135805189808295)) (lf 3391869)) (node (node (lf 6375596059) (lf 15704342568) (lf 6375596059) (lf 6375596059)) (node (lf 1035941177349128326) (lf 116556689244244) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 958549) (lf 1026915282369413164))))) (node (node (node (node (node (lf 155655) (lf 116553870114827) (lf 155655) (lf 155655)) (node (lf 12819112095) (lf 125352379449384) (lf 12819112095) (lf 12819112095)) (node (lf 5973286983) (lf 983126) (lf 5973286983) (lf 5973286983)) (lf 8121147479)) (node (node (lf 1155085) (lf 15301959780) (lf 1155085) (lf 1155085)) (node (lf 819750800901554310) (lf 524340) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6107619411) (lf 666609718046916620) (lf 6107619411) (lf 6107619411)) (lf 3195163)) (node (node (lf 7748434236364146507923) (lf 1053928081825529884) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941055115281) (lf 12214796342) (lf 26941055115281) (lf 26941055115281)) (node (lf 122610245066955) (lf 8191210135125922136086) (lf 122610245066955) (lf 122610245066955)) (lf 3195211)) (node (node (lf 88520954912905) (lf 11543085096) (lf 88520954912905) (lf 88520954912905)) (node (lf 102816283967642) (lf 126452293746752) (lf 102816283967642) (lf 102816283967642)) (node (lf 1108012517094375590) (lf 12348588080) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539325))) (node (node (node (lf 1597579) (lf 12214255627) (lf 1597579) (lf 1597579)) (node (lf 10625612834976808763408) (lf 11543248940) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 113813212455107) (lf 8634112174264247173210) (lf 113813212455107) (lf 113813212455107)) (lf 893021)) (node (node (lf 7527046286980976582794) (lf 9329164408) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 32438747504683) (lf 1026937269984591924) (lf 32438747504683) (lf 32438747504683)) (node (lf 102762974708232082422267924) (lf 6272586620770541846548) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3195179)) (node (node (lf 117108525670533) (lf 1026906483658752028) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824099) (lf 918836586618650682) (lf 12550824099) (lf 12550824099)) (node (lf 69825364451415) (lf 87968312590368) (lf 69825364451415) (lf 69825364451415)) (lf 3227993)) (node (node (lf 50031738740763) (lf 12214255656) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015844126878) (lf 128656283091016) (lf 105015844126878) (lf 105015844126878)) (node (lf 59930564976683) (lf 104465953570878) (lf 59930564976683) (lf 59930564976683)) (lf 774704900767711243))) (node (node (node (lf 11074084997) (lf 126453166161984) (lf 11074084997) (lf 11074084997)) (node (lf 11208532131) (lf 8634031084182186917932) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 1053967665586847844) (lf 42336231399437) (lf 42336231399437)) (lf 3449251)) (node (node (lf 1695879) (lf 819738699360550936) (lf 1695879) (lf 1695879)) (node (lf 8633913991695749628042) (lf 15704342580) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 103367511405016791359471638) (lf 101165002424340) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3473717)) (node (node (lf 84023517546408279848181766) (lf 918820093944234012) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135802505339063) (lf 125356808634426) (lf 135802505339063) (lf 135802505339063)) (node (lf 15772459235) (lf 7969759141945038684196) (lf 15772459235) (lf 15772459235)) (lf 3342697)) (node (node (lf 8043618171440365453450) (lf 8456241192) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15235375299) (lf 125358016593996) (lf 15235375299) (lf 15235375299)) (node (lf 7315693613) (lf 891817187206545470) (lf 7315693613) (lf 7315693613)) (lf 9328558120))) (node (node (node (lf 79791760605864921497911300) (lf 1035940073810214988) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 55528894308389) (lf 1035922480349102124) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695943) (lf 828753600028393480) (lf 1695943) (lf 1695943)) (lf 3244303)) (node (node (lf 1319057) (lf 1026904284635775000) (lf 1319057) (lf 1319057)) (node (lf 3288719403) (lf 100061330014262) (lf 3288719403) (lf 3288719403)) (node (lf 14564360344) (lf 765694403246637078) (lf 14564360344) (lf 14564360344)) (lf 3375425)) (node (node (lf 18143619751945) (lf 10470015004) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416630936) (lf 1053954470104891456) (lf 12416630936) (lf 12416630936)) (node (lf 107598678076771388835266596) (lf 909828290939273254) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3539315)) (node (node (lf 87971467575444) (lf 1035944469373550632) (lf 87971467575444) (lf 87971467575444)) (node (lf 98530627489893313900199942) (lf 119860995244116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 679987) (lf 8456044555)))) (node (node (node (node (lf 548883) (lf 1105972) (lf 548883) (lf 548883)) (node (lf 14966579355) (lf 8456699944) (lf 14966579355) (lf 14966579355)) (node (lf 48933166948361) (lf 125352782102614) (lf 48933166948361) (lf 48933166948361)) (lf 8523800631)) (node (node (lf 81000834017446539126980612) (lf 15704342539) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8486322024707295297670) (lf 8053588020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295916691) (lf 828750301761896460) (lf 14295916691) (lf 14295916691)) (lf 3375389)) (node (node (lf 29139004497941) (lf 7527046286976412385308) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215841098488869093392) (lf 1035927978309894198) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122060489244874) (lf 8191246163922941165590) (lf 122060489244874) (lf 122060489244874)) (lf 3457357)) (node (node (lf 119307280490633) (lf 100059182432296) (lf 119307280490633) (lf 119307280490633)) (node (lf 69823350956091) (lf 918844283200045128) (lf 69823350956091) (lf 69823350956091)) (node (lf 8121016393) (lf 108856349327408) (lf 8121016393) (lf 8121016393)) (lf 3441023))) (node (node (node (lf 7158066364012550996100) (lf 954865381221548043) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88521290514584) (lf 900814491527741484) (lf 88521290514584) (lf 88521290514584)) (node (lf 129206375243971) (lf 126459138850916) (lf 129206375243971) (lf 129206375243971)) (lf 14093884496544902529118)) (node (node (lf 647179) (lf 8486204919017992585240) (lf 647179) (lf 647179)) (node (lf 96218878664867) (lf 116556688949300) (lf 96218878664867) (lf 96218878664867)) (node (lf 14497259730) (lf 6272613642368306118676) (lf 14497259730) (lf 14497259730)) (lf 3375405)) (node (node (lf 954846693886673028) (lf 100066027552796) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1387172460461703204) (lf 8412670162993851039802) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14967062734) (lf 7305766425083811184672) (lf 14967062734) (lf 14967062734)) (lf 3391835)) (node (node (lf 85232590957989897477251082) (lf 102258876825640) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 175926223028272) (lf 1035937873511891016) (lf 175926223028272) (lf 175926223028272)) (node (lf 109412288176133265261609002) (lf 12348932164) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 918820095219302428))) (node (node (node (lf 738671712145571973) (lf 13422911560) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 11476983971) (lf 119858310889516) (lf 11476983971) (lf 11476983971)) (node (lf 12249124504285601153036) (lf 128651317149802) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 3178761)) (node (node (lf 7600842271574581133446) (lf 102264782405656) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 24741897609229) (lf 1053967664244621364) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426882133) (lf 8191246162823429537812) (lf 66526426882133) (lf 66526426882133)) (lf 3408183)) (node (node (lf 100615985488019) (lf 8634031075386093895708) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642841239) (lf 12483280954) (lf 105015642841239) (lf 105015642841239)) (node (lf 15504007363) (lf 855785095276511268) (lf 15504007363) (lf 15504007363)) (lf 3457387)) (node (node (lf 18143888236557) (lf 13422362664) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734412161093) (lf 13691240524) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826438291535) (lf 999917870841004100) (lf 69826438291535) (lf 69826438291535)) (lf 109960223064104))) (node (node (node (lf 7379382255801213173892) (lf 14228217940) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 94569074278532) (lf 100059853537332) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966972615) (lf 891813890416492552) (lf 14966972615) (lf 14966972615)) (lf 3178773)) (node (node (lf 3422724115) (lf 125354526933016) (lf 3422724115) (lf 3422724115)) (node (lf 4228243499) (lf 109963377180726) (lf 4228243499) (lf 4228243499)) (node (lf 1794139) (lf 8191120063133374562326) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 10330573015638421454868) (lf 8634112140179386712092) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 34638576050203) (lf 116556286296128) (lf 34638576050203) (lf 34638576050203)) (node (lf 1876132) (lf 7453340380972290916390) (lf 1876132) (lf 1876132)) (lf 3424633)) (node (node (lf 1302559) (lf 125351037157416) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 128657088397396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023603) (lf 837764092583575563)))) (node (node (node (node (lf 1204357) (lf 125353654517812) (lf 1204357) (lf 1204357)) (node (lf 8191210140627843104918) (lf 1026915279751774252) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490512009) (lf 125358956118106) (lf 13490512009) (lf 13490512009)) (lf 16577773750)) (node (node (lf 112711552868493) (lf 983051) (lf 112711552868493) (lf 112711552868493)) (node (lf 26940786663433) (lf 981896874993221684) (lf 26940786663433) (lf 26940786663433)) (node (lf 1744981) (lf 7969732107153134878732) (lf 1744981) (lf 1744981)) (lf 3178785)) (node (node (lf 83417800140907063963435012) (lf 8412490002516081475612) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959857203) (lf 1035930175722225722) (lf 3959857203) (lf 3959857203)) (node (lf 6241869909) (lf 6272613645666841002010) (lf 6241869909) (lf 6241869909)) (lf 3424597)) (node (node (lf 119309428072601) (lf 125351036878888) (lf 119309428072601) (lf 119309428072601)) (node (lf 69823350956063) (lf 8634031099575349706824) (lf 69823350956063) (lf 69823350956063)) (node (lf 8120999977) (lf 108859033698352) (lf 8120999977) (lf 8120999977)) (lf 83572212269080))) (node (node (node (lf 2483101701) (lf 1026922978950807610) (lf 2483101701) (lf 2483101701)) (node (lf 1335331) (lf 112161729380396) (lf 1335331) (lf 1335331)) (node (lf 129207314768067) (lf 15436021862) (lf 129207314768067) (lf 129207314768067)) (lf 3162371)) (node (node (lf 1302673) (lf 954846689523728408) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 8053768244) (lf 129204227498147) (lf 129204227498147)) (node (lf 14497259668) (lf 7969714097152671875092) (lf 14497259668) (lf 14497259668)) (lf 3178801)) (node (node (lf 30238247673875) (lf 10469507100) (lf 30238247673875) (lf 30238247673875)) (node (lf 1499191) (lf 981886979388653626) (lf 1499191) (lf 1499191)) (node (lf 14966964382) (lf 7969885240535582031904) (lf 14966964382) (lf 14966964382)) (lf 3211615)) (node (node (lf 120407060603027) (lf 1053944574500093992) (lf 120407060603027) (lf 120407060603027)) (node (lf 4765294659) (lf 8412670172889455689804) (lf 4765294659) (lf 4765294659)) (node (lf 15772434634) (lf 972888582535184458) (lf 15772434634) (lf 15772434634)) (lf 10470088732))) (node (node (node (lf 581639) (lf 1053952273028038728) (lf 581639) (lf 581639)) (node (lf 15235113123) (lf 126455380754476) (lf 15235113123) (lf 15235113123)) (node (lf 1695823) (lf 118759604838488) (lf 1695823) (lf 1695823)) (lf 3326217)) (node (node (lf 2214731785) (lf 83571339952152) (lf 2214731785) (lf 2214731785)) (node (lf 11068532857727317475340) (lf 128650914381876) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526426865737) (lf 828750302432985110) (lf 66526426865737) (lf 66526426865737)) (lf 3391803)) (node (node (lf 819742003734659206) (lf 1053928081825906716) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135801968320663) (lf 8634112156672061128762) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876069) (lf 7969849213937586257956) (lf 1876069) (lf 1876069)) (lf 3285391)) (node (node (lf 51129505521677) (lf 954875276826345512) (lf 51129505521677) (lf 51129505521677)) (node (lf 55531042021381) (lf 8634112166567665778764) (lf 55531042021381) (lf 55531042021381)) (node (lf 1007735) (lf 972886378545872966) (lf 1007735) (lf 1007735)) (lf 116553870016523))) (node (node (node (lf 106507) (lf 1053958870366240852) (lf 106507) (lf 106507)) (node (lf 1026915284114751620) (lf 102258876825652) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679561) (lf 891787497708224520) (lf 1679561) (lf 1679561)) (lf 3162391)) (node (node (lf 10403094675) (lf 10201579544) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 116560447045686) (lf 7449600047) (lf 7449600047)) (node (lf 51133398278219) (lf 82470754451478) (lf 51133398278219) (lf 51133398278219)) (lf 3342661)) (node (node (lf 101715094462613) (lf 85770363666460) (lf 101715094462613) (lf 101715094462613)) (node (lf 11585104749883086422042) (lf 14630469696) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6912794663) (lf 909818391576526886) (lf 6912794663) (lf 6912794663)) (lf 3187075)) (node (node (lf 6375612447) (lf 119855223881768) (lf 6375612447) (lf 6375612447)) (node (lf 927851487757353094) (lf 8634103163766457532500) (lf 927851487757353094) (lf 927851487757353094)) (lf 135255098540210) (lf 11543085063)))) (node (node (node (node (lf 1335431) (lf 9329164340) (lf 1335431) (lf 1335431)) (node (lf 35736342732817) (lf 8412535047308448284716) (lf 35736342732817) (lf 35736342732817)) (node (lf 58829979623499) (lf 14630764634) (lf 58829979623499) (lf 58829979623499)) (lf 1007707)) (node (node (lf 112711552966797) (lf 125352782102539) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288670245) (lf 112158239719476) (lf 3288670245) (lf 3288670245)) (node (lf 48933972254741) (lf 972878683977744396) (lf 48933972254741) (lf 48933972254741)) (lf 3326241)) (node (node (lf 117108525670547) (lf 774704906270769180) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959840787) (lf 8486403096093294919738) (lf 3959840787) (lf 3959840787)) (node (lf 6241820701) (lf 999900282681540634) (lf 6241820701) (lf 6241820701)) (lf 3408215)) (node (node (lf 7969822190145161576584) (lf 8456142888) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015911309487) (lf 119860189937736) (lf 105015911309487) (lf 105015911309487)) (node (lf 1621361843262521384) (lf 891817192172601406) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 1026904287253135384))) (node (node (node (lf 2483200005) (lf 102263037575179) (lf 2483200005) (lf 2483200005)) (node (lf 6644080675) (lf 918828890037256236) (lf 6644080675) (lf 6644080675)) (node (lf 8634058123378647646346) (lf 1032312) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3260675)) (node (node (lf 1433739) (lf 94568200896536) (lf 1433739) (lf 1433739)) (node (lf 129205167022243) (lf 1053962166686400564) (lf 129205167022243) (lf 129205167022243)) (node (lf 52232641470487) (lf 101165002260500) (lf 52232641470487) (lf 52232641470487)) (lf 3309873)) (node (node (lf 47832447049751) (lf 112160655638556) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512780695877238806) (lf 102263037804602) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6778806307) (lf 747687701318516772) (lf 6778806307) (lf 6778806307)) (lf 3391845)) (node (node (lf 120409073868947) (lf 5771886632) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624729795) (lf 13690912844) (lf 13624729795) (lf 13624729795)) (node (lf 7315742821) (lf 122058139615326) (lf 7315742821) (lf 7315742821)) (lf 1035913685531148316))) (node (node (node (lf 1630343) (lf 13690830859) (lf 1630343) (lf 1630343)) (node (lf 29140078338083) (lf 8634103141776224976940) (lf 29140078338083) (lf 29140078338083)) (node (lf 6375989319) (lf 6125057697579801018376) (lf 6375989319) (lf 6375989319)) (lf 3260685)) (node (node (lf 10805715085) (lf 954846689658306584) (lf 10805715085) (lf 10805715085)) (node (lf 11611226252) (lf 102266795671606) (lf 11611226252) (lf 11611226252)) (node (lf 103972048106303450790821912) (lf 8191075027137100775446) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3522875)) (node (node (lf 48929945346069) (lf 125354795368476) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076626847213796245654) (lf 102263038083130) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 55531981545509) (lf 101166210220070) (lf 55531981545509) (lf 55531981545509)) (lf 3359091)) (node (node (lf 88521223397517) (lf 1053954470104891432) (lf 88521223397517) (lf 88521223397517)) (node (lf 1630279) (lf 112158642733132) (lf 1630279) (lf 1630279)) (lf 1007699) (lf 327691))) (node (node (node (lf 1155211) (lf 14630871130) (lf 1155211) (lf 1155211)) (node (lf 88859811084653856798556166) (lf 1035930175722176564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113263389507728) (lf 972852293685411848) (lf 113263389507728) (lf 113263389507728)) (lf 3293463)) (node (node (lf 12013723795) (lf 918820090991149084) (lf 12013723795) (lf 12013723795)) (node (lf 104465350082726) (lf 119858981978166) (lf 104465350082726) (lf 104465350082726)) (node (lf 104576584825608357357961290) (lf 855766397136388118) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3260743)) (node (node (lf 119307817394327) (lf 918828887084204072) (lf 119307817394327) (lf 119307817394327)) (node (lf 102816351084699) (lf 983104) (lf 102816351084699) (lf 102816351084699)) (node (lf 135255434215622) (lf 999900283755282474) (lf 135255434215622) (lf 135255434215622)) (lf 3416479)) (node (node (lf 4228112407) (lf 983080) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 14630469718) (lf 1646665) (lf 1646665)) (lf 958517) (lf 100059182432267))))))
set_option maxRecDepth 524288 in
private def p26358 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cf4349474f8eba1d3a387c75d0e1d1d0e3ae87428c871e2c32147498f161d22372c6e50eb51d1e37287468e571b9439546f78dca1bda39dc73b0eb11ce63ab87388e531d5c394469d8eae1a7231dc7790c751bce3bc86f28c531e1c31447818f0a18a23bec77d0c511d9e3c186288ecb1e0431445e98ece17a23afc7650bd1190e3af85e88023190c008463f8c7e004231ec63d002118ee31d80108c6f18dc0084e258bfe39e2701c0831c49017e02f8e028873021421c40a580fe0292143c05d050d10ee042843a887f021421f428f80ba0a3a145c05d05150a2602e8288851b017414642c781060b1a160c08305810b0e04182c29bf3020c6fc42c581060b120a8c05b02a1055e02d815680df0164037407380b201ca051c07f0145028603f80a0814f01fc053415380b6054a038c05900e137a60408de8838702040e141c1810207020e3c081038d0fe602f83f887f7017c1fd4e0d877e38326efc05d1bbd3aae0b682229d5305647414ea78a920f2272fc553005d32d636386b38eba1aca648c05b040a05ec0a84c839922073c0e68c82992332440e88cb4861b0bac06d83ad06190ab603d81fb06de0ab40d546e38086037402c8e5e86230eb418845258a4e1494371839c87fb017c1fe42ad8d160ab2355c2090a6d1a2e355868a80db011403646858eee1a12752c205019d19a60a5810689fb0164023807089f313f427c8dfa816719a405944ed808e13b2751c4871bfd39d60bd805b02a6005c73a406d82ea01b2750c0cf0046054a110c3ad04413a7e37c864e9d3b3a1c11347078ef21c1a21ec0850879398e0598e63028511060428440811f00cc047466b816619ac39d87590ba910962d584248cc7198c059427984f209fa371c6e301651d863bf87610bd126861c789a08d77194c35d4e9b80a200e420880648dc719a43ab86e29d3319ec3444e57802202cc72b863a9d2f03d474b415580b6055274bc05b0426054a37ac7690de93a5612482de8e071b943814e6b9cd602ca749c04b05b6092413746658cca02ca72cc36f016639640d54e9183120daa747c6530cb90ece18283b29d1b0e3c1d74e8b840207fc72383731d131e3436bc77f0dad3a1e33d869a8d571d5c3554e858ede1baa734c6290eda1dfc3be40c3816e030c7344e8380b603d40aa46498c921c62740c78d0e5f1dfc3974ab58a4e2ad271cc60906760a641d746d59c721b523b7c7710edd39fe33580b28e2b1dfc38a4e7d8bfe0c5c1984e7b875e38f671e86d49cf30c5c19743ab841a0eaa73bc31d07320dca3c4c78b0f12391a338c6710ef2194273ac0e302f601b2336c0dd0cd939be2ff83171cdd39ce34d86538ed2194a738c1cd0441052602980b31cc60522737c32f1c660dca724c78b0da91ae607382328d4f1a9c35c830e9c2f011470b465b8ef2196a35bc6b7061d37ee2f486291bf61d7a319ce490c6539b62fc8e491c8d193632687890d8939ae33187770cb119b603f80430141191638180b30c8a19b2333c66701651bf63b486fc8d731de435c4e69808a01b2733c0851ccb119406746bf8d7e02ca33dc7690cf5398e33d87690ccd1afe334867d0281190632086be8cef1ddc33b4e6180a618e272fc15900d9393e0598e4f0c9d39763ab868a9ca7099c60046a19ca61a8272dc05900d91a1e3bc86868df31ddc37c4e598d0e395e3bc8664838b02040e246398166198c31c86970445395633b8e538eee193a728c7790ce1382e0428e0a8e971e34351c77f0e9509e635180b30c8219aa138c271003209e20e4c08101fa072235bc0b30d6e393e3bb86629c9b017417e8247050d392e3188e498f1219343bdc77b0c510e9604081c887470e9406483a28da7032c1d3464b8c961b4a719ce330da9094e12882530bed192632487729c8f180c3624e458eda1b0e3bf86c29c87039c1184e41842a0e9c06685369c7f09340174e3d8c9a1b9a71dc60f0c6538e632686e7076138de1d8833d0dce1b363c586cc8d8b186c31946478d8a0ec432386ea9c6b1e24719c78b0d8138c61988e0f8c52383c36246198bf21862717c13b06791d8e3b185e88e2f1dc438b46838c921a0a716c7330e7a1b72389c7130e5b1e2c39646d18c8e1b4419e471d8f161c72715c383070a0c9c1614e298ee21b12713c13b0989389617c82c29c47183c1ca833a9c43092c12483869c3f0e0c1c3808304920bec1614533877e14ca70ec08508d60efc2204e1b81ea04a270cc9d7177a165c5db4005825200a413a4001800a0004174827f061e1a843bb86b687ef017c1fb4e1780b2038c0c3806e9c2b1bfc33ec7570cf9384e06080c7005d384631487411c1f1dc43c0424d849609342fb4e0d80be11ac1fb4e0b88da1102704c05901ce065420c806e892b03ec24a4531841214c2276c0e300b2064c0364235831613b2117c235016e08ba703c0c9046114ce042846b087114be29980cb0a5d381623485349c07119c20b83f69c0318a41d7877d0efe1ba26ffc5190c3e107c2e08dfd89fe18a43968dfb8f161dea6fcc24f05811cfe3bf873e9bef0b546fac6290d661d743c14df38bea17b4105820d06b937c630f8519083e140a6f7c76b1bdb1e2c3c44deb8bf2181c26a86189bd304140e14de78bf2182430c4de5891a123c0174de38bf218642ee832e9bc3188418e838d06e1377e12782f9051d) (q (ReplayFast.packedGroup 6 0x1e163c2841a9f23176c2ee8f909f73081c7b34fb7886211527dac5450ad13ece2a382b30b713ec604f82de9f5f171c132830505b13eb61ca83b09f5717fc646440598ce358c2028d649f5335746b385ab1ad93e9e3b28e29065d1a8635080669f4b021404085129f470eec72b475f8ebe1c642514fa182263e7e1988f9d8d961dd430c4f9b80fe0054041802504ea0b827ccc07f01060b7a7cbc7430d8d3e5618a83309e9704240f5466b88ba19aa73fc73b1cfd227644e87e10b121f8a44ec5910b2e2272657cf4b0c5132367078e2499131db43618e249903020c6448c81039e07446574c81991201fc0418c81039a32327c9c41f0b59202620f84fe8f5302140408ca68f2f1ea44048797022a1e6a404c111021e20223d4c7950f52044c3d84e2f8c2638ba7c8c4a51f1f0cc4365871a9a2f01fc04081e8994f122c28a4157817a008c0ab46db8e9e1b6a644c07f010602046448d1703a6329a7c6c6210e793e2e3048f8a8da31b443c74f879f0e0cf27c5c33d1f1318647c3c64b0ee93a3e18b8e30811f00cc0328e8f011d3e16304831d06621df419e4f839e86128a7c0c64507cd3dfe17c824f05113a6e74d8e5502813df64f289d707a2272a7bdc24705113de6106837d03813dde30586309eeb08240674f7387621ba437586c30ede378a3c4c7890ed53dc629e85669edf3d9c0678081070d39a67348de69d033a042804f6d89f610827b5c04d025d3da6747808a9cc301047304f6781060bec0674f6585fa0a1a338c40f093e019433881189cc7014c7314e9983f206ac74c814281c7038c0ca806e9ec7153c7b0c6150bed3d7e04b82de9ebb11842b983e89eb7082c07e81569eb316bc1c582a507013d5e71486ea9eab0c841c045298a5217343174f53813e07b2099c0f7038104b6099801702593d4679984ae9e9f0bec1d44f4d891612ba7a5c69503b53d262f285669e8f03840524f45862a1b2c1974f438e321e027a0c48b09613cfe28e83d508a1141629385049e7b0e3c1ba4f3b813e06e40f54f39891612d2783c6031e0d3cde18a839506793cd63b3874f0b613cce2f885688d5f1d243574f3183723cbe21885149e5b148c7234f2b8db238a473e4f2985720e1a793c5230a213c962678f1b09493c8e2a385b69e430e2c1c14f1f8862143a78ec1b90a213c6e38c8f198ee6186278bc6030c313c5617d83a69e271db430c4f11836e00ba787c12709693c362a58549005d3c2e245850e9dd7145c7754f099d0a0ec2783c4cb0c313c1609184b09e0704540ed4f01899e3bba77fc74f0ecd3bf61c583b09df70ae42dc4ef98c52175c30c4ef785720e0277ac31706ed3bce03e807b1dd93bc63b7874c9ddf39a430c47318e621dbc30c4eed8a7a16c2775c4850a050eae17d837d0755198e03e845d0cc53ba603f80df019d3b9e00b826e873b0dbc1ce4ee580720364151841100cd3b8e2a685b69d3f00e420283e91d3e0192770c0430145142610580fd038109de2848de8849b17dc126802f0a9209da082c1c1038a04142874edf83e603ac25e814309be1cac3404edd83c608ba76dc41900e53b6610881529cbf155472f4ed788d214da1e1c3c3078217da72cc07b05de3962350c6a104fd3b5671082749da7016c10880ce9da30194767ce8f01193b3610981509d97151c2b44ea580b63a92764c2f10ccd3b1e1d48ec586420e1a761c3b707cd3b0637286a49d7f054c01583f69d7b088c046865b0d310d561aa834f0bed3aee23783fc9d730ba42ba85d29d6f151c2de4eb58ce61972759ce7304453ac634281ac9d5f0c5c1b84ead9c4a38cc1b84e8b805a09d2743c46707ed39e619786c30dd20eba73bc1430cfa18fa737c46708fd39b625d82231d0e050a2f4c6df0bd1398624f81188d4f036c3534e3b82863a640d6478b849a09da3c3c6430d811e1623383fc8f0738442b346a785ce1a9a3bfc6290dda0ec23bec6cd0d811a9e35382aa8ef3038c0c38777808a396a3b8c0e708fd0d8607a815286b30d642f783608ed307f4730427980aa09e2319c61b0c651d8e0fc8e8a855b0bbc156442580fa10923aec61b1cd900160268004811f01dc047475b8c4239ba3acc6211ced1d5e30d8e3a80cf0144033406380a2018a034c05100d1019602880648b6718742d945b18c3a16c22d7c61d0b5d16b630e85ac8a0b187c28244ff8c3e13fa2b3c5fb0acd06ae03c81aa812301dc04842ab80f60aaa0d6c07903590fae02b83ea87d3015c1f4408b80ee022a211c07d08450f9e02b83e687df015c1f743ed80ae0fb20d7c079035d09fe02a827e8287014c0a1414580a605120a3c053028d05060298140884301f4210408d80ee0232199c5ff06650cc62ff8330866b17fc19a44a78bfa129a255c5fd095512a62fe84a8894b17f4252432f8bfe0cba317c61b0c5d0dc631083708a07187c28145018c3e14021bbc62106ed0dd6310837486e718841b944a38bfa128a318c61b0c6118d630d863480db016c03647558ee21d8a390c7710e411d063b887408e7b1dfc3be470d8efe1c32358c77f0d611a463bf86908c7b1da431e47278ed21c9a339c7690ce5198e3bb86628c6f1ddc31b47058eee1d52377c7770e091bb637786ec8dbf1bbc36f46cb8dde1b2a35ac6ef0d691a5637786948e671cf439947238e7a1c8a38cc73d0e311c4639e87108d27) (ReplayFast.packedGroup 6 0x302e21680851816422e6669089210d302e2fe82a5083a4184600895f20ee30ca36dcb3b181e302c1c785cb0db52ae63038ab8900710b4152841d20b633344019089849215b22f4c61d168e17a461746db9676302c75785410db517a618b8eaf0a8218442f45085803a14442408ac7210a3012843c2c7018a00ba842c963187641de08a8f2498f3144424985f50be20e0c63c90769e4b181c7924c79856a0ac41528c78a0ff1db429e876098f310a4042842d08f617fc20e907f005e3dbc66683a1210241845f5895f18022c0463c8c32a1032fbc602896318762c1463cc4cf18f109161228de698f30c5408a8c791bcd3c267848de6a0ef144415a84930be20a945638509085a1074830880315863336136856c9007021401784771005332e6628ccd0c5a332a836ce29066141a63aa874c8a1317e42fe8aac86ef080c067401d834610a41528085083a114c834850920da41c400e90772102421c1bb893312ce421449b5087965a2fcc5b59085871e1d6c12d82e286ef04541bb8115169a2d3c843876d0d861a8c84250878c0618642678b38a10b0cc47ca85e506262b7c2d983630c2a419a83bc41d054a41dc5438ac714f60a945658ac9071e180c1ba86df0f2618c42e590839f6a2b1283bd05b0bfe42048308b4717d641dc4af508197de258c5a59077822a0dda834c42d010a41a483b907f9fee11dc42650738eca38a47ca506988520a94042841d20e641a283ec25b066941ee30e85ff20c21d9479a8beb12be38a42f2907aa0e722344079073110541ee08a83309e6b187479a5079871e1d6a1bbc3171e560dda82bc6290ece1b7c3a7905690073fdc4015077856a06fc017826d05c52a9e5538aab20eb17ec83050738bfe4182838c24f05f20b1a837c4150b05070600c8017058e03240e0506d817202dc1638029038141ae07b8130a0d311ec83250679692172c5a746db8db616ca82dcac320a2416c5635065856206f40674f799d1218c200ec2fb1ef2083400e80cea0c72a9c555905120b717ec82d50618c3a416e2df905aa0bf129482ec5e70661416e29e8f34995f17f408a8caea0b3186c3018eeea0af16c42f2853d06ee29f282aca811e7a2b62829ca8d0b7e2a22828c6210c3a2a02827c61b0c3a2b62817c20304611c2e22e870a9dbf05a476f4e6d83ee39b272cc1fb1cb13efe03b8fbe9d57035c755439d85de0e723b1c61b0ec540962df9024a047181c811500181da4002209c40b08253a660798e988a0b121c282442588ba1092128c251205d3fae1078feaa00700ec8014173840a05ca7b8c5bf1ee13f2607e8fc8a0970e543ab503b8412390a183c043060d09de10782769bf30be46fc488fa076028a357d04b00ee01ec3fc88850d5e223a81cd039208e0292826cf390879412e3fc82691109412621e843b005a0f1478e82c4a08f006400d90458586033421d50438372144a820c1b9207f14442fa8386a07b01e403d8ef4a077006c0248f39087d40e605c80bb058600b421d503784d20b5a81ac1b920313bce12382868d5f0b5c3578ef2a0670c841ad50318052005c13a502f86860a2a816c247051540ae2a3856a87d70edc1f5502981c2029a813c04d026140961ea8f70a047133c24184c6a0431844303860d1899407e30a85450afd27261ea83d31391018e01980629dc30374770501d94aa0f54521501b849209ca80cc48b0a2104ce10781329ed315440174e03849e380a031c0d11ed2018a7f5c46d1fd5241648290191216099c48b501984c60994493490591f2241413488faa02f2dac2678b7ea02b0ae416e44d189a213545f85013862a37ea808c1df0145403e28b8485094540363178def0c3109e611c82789d7b00ec0698ebca01707cc06d8e62a01309bc2b6500788aa11fa802cdbf1b7216ac6bf4f19840213040a147238c0e130c3918f18a007074c069808ca00300ec0e881189fff0464344c6730d113af60e98ebc9ffb111c0464eb58076034c75a4ffb8ad23fe62f884b49fef22542cd87dc9feb1c542534e458d960cd2637ce4518de103c6d44e45881210046364dcd8c0e186263cce45066131de63d840318f1101e203840d18ed104e20884131b9909e614882789fe706e47e54f9d9f3a39f27f8c5dd066109163b686c31f29090e12282430c85002637f86fd0cfa199c00481428b0b1b0c19a45838b0a17ac2c14eb583a63ad27f7c6030c5d3fb621885b69fd7142c29a4fe9871e391a7f3c3bb08413f963b68fe38d860cba75ac08d1d6a04627f0c03900ca3f7e1ed8fdd8de619427edc483094539e618a8e789d3f0edc74f46bb8f0e0cba187c6bb061d37661c5836298b731c40b18c5a9963056c62d4ca3996205840b38ca2996332c40ae8cd69af305846964d759bb235d42b98d789bb315dc2ba8dd89fb30e543ab8fd7875e3f5637687929fa706e40f34fd18d860cc27e7c297052635222dac5b50afd09e617482789c6f07e40fd8e369f9b0b1c7e5c32107053f26105818302a53f1e1db840107cd3f1602180dd00dd3f0e06580bb02fe08ca7e0c54d0afd3efe17680d50ccd3ef612982868e17108c2e9873b0e151b961e385f682e705cc0a946a58a1614ca183c0dd00e1090603e85ab04820c1c13f86e50d490c1e18386ad85561ab4372c6e50ba50c1e1838e7f9cfe174a7ddc7670e9e16b2750c05b1d41))) (q (ReplayFast.packedGroup 6 0x42a615882b521220084042847709d642a4220802f01960ca408e8383020e052c1d450a989960ac404283c7084e12d408481792142085c1d083790bee180430c876d0d860cc418a8b04a14311ec06750918036422623984408e63032c1d4437f856a3c24010808521123794784908906fe0ad401082a5215242240d18021010a10748509075212203dc01783c70bee12bc30084cb182e30cc60087311869424620e9075034612c42658c17186630048488c34a157416c84750a9856a021425a80f720a3414401750a18346107425784cb214123ce4b18c3d11e6043c66550a19876301460d8c3d2123181c398c7310a09422600b801b210b070c06584409e130214245842d0a223c240e0809f036e3c3c8485063899612ba82dc5f90bf62b4282ad05518f1070624585110382415607b84b48383122c2888f09010a10a40e09071085a0a9420e908718f2095c124856d07ee41542ff905b20c22e8c619858f0b0630ba82dcc3b186216545d35055883a416a784c429085a02140dc81bf012e122c0098c79109b3fdc4264ef59fee2162776c3951e11215e7fb885698f312bc25a84e30251025e0df82b509164194017809718f212d2747c61d0bfa1d9479a8e290a724282719c02900560b1c6c6c0cd0881309e06480cb2151309610683a696a7042473e468f83463bd200ec01d054a10743478aa50e6a17fc8424b439d5e3a24362468f803a1a3c3a88b4316a6309c39a85fd013e0a9420e8e8f0c0630948309062984f1cd420e82a5168630862fe906118652d4e5a182a5083a363482a8ac29687027c20e8c3b183630f430190a5168511e60848330818f11e406740218042031a3a8c01d0d1e2d4c15882a5083a1cd46108c271c663bb43a88beb0bfe0a9483047518c06027c20e87511c5a418e82b8b43890a2d0a82bc4cf18013bb620e8e8f8bfe418461a4e338bfe1074719906117f138ce20e8751186638b62df8eec985717fc8308c48984f1cd4612c5ff054a10748308c16984300743478c1b18422fba611c1a31dd53086242809f083a30ec61e8603214a2d0a5f1c5e7065d1d4604f8085083a1d443998eeb0346119422080210056006c5f14be98c1e0e543184be383d607a40978b5b81ce08a40674b57845604ba5a9c73501f52d0e30c876d0e2a1cbc2528eeb166304240d181ea818f031c220473588ca414a36ec3c7088103ee152841d01f51a3e00e868f0dba1cd24b7ce331d5d257631085ff1d1d1b762ff82a5083a415436e906117d6415436e841d054a17fc830895d12be107415285ff20c2309c5a3495da0e23874152841d17d225745a18c25022a39f4363874f0b0616cc61046dda0aa0a9420e8c2312de2cc45fd894f034a3bd436e873317c525be82a8c2320e238741528b5312d225cc2c4858312dd2d4e20e8c271c3a2d6c5a985890b062d5a613c1a51dd638b477a4c23a0e238746118c2b0b12160c61347358d1e007439a905595020b1c0669053888241461e385689503095c8444735854a107483185fd20a22a048308a7d157a249c56981a51dd61cd436f8375071e2a22540ca81157e24ac85581a50e6a1b7c82a9052a0a317f4828877b0e5a42ac830905714fa2af40d28926a1572a0455f892b034a3baa854c2c7005a11025f1c50517c5429e26b8ba6a14b133c60250a39c6a18c282fc6190eda1b0c38a905ea1431794199825b0ad9427e2678956a13b068c1c150998e3212a2845cf43095142061438582a0ef1d3471483349b1b17f48304cc59b32366c3168d8c997f150479a468f88e61a3a2c2c5850ed91c4e2428eeb0e26128a65dcc190a4e300a347c01d08820f1c2b482b5003a110400d8275083a007422080210056006c098868f05c602141588097019e0b8c04b82b505620a9465d8fb91f9a0d9407d85ff210a32fc83d85bf182e257c6198c01090a41da65fcb7d187a306c5828c05072a149c6d24cbb856a0ac41528cc5042e0e841438365211617fc84285ff210241844fc895f022a32fc65e82911975331615a82b1054a08447e6836501f617fc6629085a10a2fba662c5ff213a42648308c3512be2c0408a8395198942764b18c3113fa04541338cbaa12f41845bc468f803a11041e382b50d1e0b8c2b49096a137120c83b5099a0f616fc5bc50978882423600d82748d1f007422081a3078e0a9420e808705b615b4845908d0bfe41845f5868f1e06257a347c68f0e5a42567758c16a11b2fbc4b18f030d1e306c3968eeaa1170a9407dc509211e2b1a00ec0fb0039031600f80c5058d31e602682e281f7027c214842d054a021420e8c0b01f6068c0db908d18f2421c171825b04da4254553908b0bfe418459750959556422c59840fb9816027c0f581e90a2203ec848801908f604841639093819208ca848cc79210d4236042842d0852302c04f82a5083a068c0db8c79210e0b8c12d826d211a42442fe906121162d1a848d08b1695423684685fd211f4184561508d93362b5c2cb8acea1173bd47198e2498f309241714c0b813e0ac40dc8f3b03d2144407d81730bda17d423d83831f72081c119805d10070ea40c4835e803b007428885f1092631e4401842d054a021420e8c0b17de422c2ff9085a0c22faa3c4c7890c31302e1528085083a422c8314803803a31e428884930be212048428c0b100516ce2a085cb0b65) (q (ReplayFast.packedGroup 6 0x17f4827908f0bfa21aa497c02900564112435ca19159e2a742e483d501121e0438884508c4b411c312802d0f6f0f1c804462588762a0470940fba02e3f943db901701f611ec311862517e20ad415882a5085210b484d8085083a2fcc4358aa517de180c067802f20ca433c28883a1090217c457b8ccd062a2fac29e90691c591ede80b80fb0852147c3db8c0b12c91ede07d851f202e0214216847b0852302c3118625056a0ac484d89250f6e258c4b380cf005e419430190cf0a220e8424085f112a624bc66684cf062a257c83f8618a1c3165c48050c58096028a80bd0c501f632e65b1894916e314845da4b638a3a147c49f4a95a1ba0ea2434c315197103ee54a8bef003a431454a8949003a2a5407d8aa517e217fc30e886916c6170439e876d16e2180c30c901716d121a6862841d10d2278c2c890d99f6a2fb2434c5ff0c3a21a41898bb50b8218a4365832f20bf096c16e486d872a1dfa434c5ff0c3a0b241c0838b176a1704314877b1c021bb46f683b117e621a4436907b17d6391c10d821f05ce23cc23185970d6d2a5600e90c5152a258c61d8ac7022a3e468528f24952b00748628a950c3a17f44b28967127e180c2e090c11ddd3c967c8905e953717042df8a9a952b187400e80fb0bfa107454a90e1022a3c945e68c3f0b8218a43b386cb0e9e0cc419a85e504b616b486590738b9630da792c1150c3a17f4792860320be133c86c8bbf15f2170483950d98c3a0c841c38bbf0346170486c8cae9e4b045430e85fd179e170431486cb0662179c7928c08a1c318742fe8ac915962a6430185c11dde437e2678ab0a1bb02e4066843b05be006c05150db84b615ba545c5cb1515436604382de952b17f407d801d218a107454a8c31187a258c5e58ac70b8a186c1ea81150f02177c198871921ab179c2544a958bfa187486b90d518662a545e650d5a1ae187486a8925218225b286ad0d70c3a17f486a8629022a1b2c19a833104b60c4c1708387010e068c65750d78b8216fc5e350d58c3a17f45618a990b7e2a52840c5c10b7e2f4a54ac7810ece0f54388874308a22a547b8507d81c2028a4b6c5fd0c521e0439e8eef0d961c643b685db0c06378c251856512d932b62e085bf12812a5612d808705c11e462728d6881f7007407d8791054a3ed45f7841d152a17fc20e8bb518262fb254ac509152a304c55447918f2232b461d4e8f822a3e448584cad803a03ec3c88ac7218a32b44b14cb984b60cba656c2b5179632b40d18c3d0c36180c8528115197e18643b686910e2a076c22584aa995b426c04285110be20f144468ccd005d1e4607d801d0f224202643ccad1972073c6434791854a431420e8fb50f22170474789610bfa304a747c1151d1d1e467da82a5218a10745e6893f179204543028bcf0b9616cc3a687530e9e38a434a87910c620e2c86781a31e06021c83e82e2a19715142b5508181f6007486882b505620a9420e8a990bfa304c86590811589432e2fe8c13203e2b1284dc493037e14424aac4cf12a91b26232843a8bbf1b2436587190c52177c254505d95362b3c6098acc9e87417425440fb854a107407d90cb17d532fe2ff8eee9827170465f40fb81f617fc152801d218a107484d907512ae4324627897317b6304c30d811507aa1714241908a92af41d42ff8957022a431c6278bdb0c360f542e28f430955431e7c886190eda1b0c82e90c692af17fc4b9895712ea2514303861b21a9426e07d801d218a1074606cc0d0bfe0a9486b90c9186530366228c0d213625a286bc95f186618742ff81151f223bbc2e08bc6a1ab171477750d386423d8a868c3bf08d610ea56bcad71e69433e28890cd8bea0e0a865d07517dd43262678c0520c23002863c7150bfe12942518115218e25a41ea8944a18f1a8c30e8e2d0e7a17044a04ad78b8241d454d499b95a241d456b49999332267c4cd85cb1eed43160dc8511207e124c1e282b5087602ec0658e13013207ac0f481210465430e2f985689d8f070c76350c1899e254a85fc32107420e0285ec60d0c6542ee1c090b9841a070a613cc2704d60b72855cbeb212f2fc4843c59713c5007600e8fe588a60b7a7ddc3151fc93c265648e338b2e2652613c02f013a0b7a479c61d0a7a16fc7dd432b88ca12bc246848b08810abe85b8f09184e3c541579097212238cc47990711c3a13ac2328441005a0f1425a817903220d6419585f70b06185a501c109096923ce0428257078e421a2f4c59b0b1e280a157cf09216e425c7198c2720e242440108e1d054a021420e84e318f204a40a984810bda17c42fa8de50b0e0abc1d383630bd20dac4798ac6a12f3c2425786db891a42222f4d0b90bf242ac83a86db20ea425c5808c35072a17a236dc6db16e942e683a8c32a16f3c241bf802121220ad485780851bca42d625a8123216711dc27550b18b0a18622d8c5e50b6142be04290ad9bca12ba828c11f005d0dfe784837f056a021401090911bca12d4257847709d6047482850a98a4e13fa1bfc2b5010a3c2401090911bca0dfa850c60d0a4e18ca1bfcf0906fe424485484af004242840159088a143107415290752156132c15a82b1010a31e401784eb078e109c25a8109031605e4850821707420de42fb8601186618643b686c306620c5458050a99e120dfc56384af187642a4117818b0969) (ReplayFast.packedGroup 6 0x14f430e85fd062a183c48786c70d821d0c32184991ee102560ec8255085203ec04a822b213630c44b181b9208214442fa838305f60b0c00c801f089e3d9c1d090a514b22c1435bc26909433eec6f3422b845602540ec8255213610a407d841d16f224dc0dc90410a220a942fa838305f60b0c00c801f089e3ee40f480871c5a1d4c35a85bf206e289a115c09503b2095407d909b0852021420e822b094206e48208511054a17d471683830e9a1d4c1c582fb1c521bb416183b10032007c10c844f03ce033c08483a10d6d128686085bf0c3a25b44b389150c0609a4122c6190eda1cfc3618f7109420cd2115d09b12be06e482085110bea415c1c182fb0586006400f844f019e3ee41d081e7021209145804095958e076412a842901f6107404a8ac3124a29cc8208ab1054a133c7168ef11bcd0256190909b124a203c40181b920820e0c17d83a105863dbc00c8095025e08ac0f44803924a203c0dc904103ce0e0c0f580df1f71113e04a81e916ae07aa0ecc25501f6113c0ec8803022a147c2fe8c4514d209a42e38957189d200e08a851f1f21076607d8255089e07644018c330c3a17f428f85bf0eca1d04714811514b609a47b8833307a60c5423b8af09007147c2fe8429010a10746199061054a18742fe851f0b7e1d943a0832114b642fc1c08269073e3dc41e9847708f6216406746958c3a17f428f85c30c521a543b28e29022a0cd419885e51e6a0a9416782cb1e0638040d1838b07111fde2df87651c521c5c254c3350662179c2b284a883b3107407d8255089e187408a851f0bfa076431285bf0eca38a435bcf95127a2872312c61d022a147c2fe8b0114aa3e542e18e0e83b3187408a851f0bfa0c8431285bf20c223cc3b2862900f60a941788e290d2a40fc1c0893d03460e2c65781d901a6289c28f81150bfa18742df87651c5224f410d8a5d0fee0cd470085cd04ce1ada312c1150a3e415c792444f958e113c3124711952629cc26b8de68c4b413c28f85fd158616fc3b2876f159229cc86f8de68bc72a2c54845679596172c562444f8a3e17f4214841d1586418419082a507020e7c85f880f08f63dba12ac2552082113c2b3894904aa113c5b88567a0822d8a227c255208203ec2b3844f0bc624bc4a545e3a1c22542227c0fb0ace178c5238bbb01122fec555841d0b92186c2ff844e8bc703ec497856701f610742f18aad0bfe1074488861d14921e0438886251779178e48885e30c3a17e43c087110c4a38622f1ca450b2e2602227c7810e22113a2b3c255208203ec401886b120a25144ba891b0ace24bc4b445678b9209a41ea89730c3617f43c087650e321d042b385e3213e128a482c0fb125e2412485c44912c1241607d82552082200c435841d120a247430e841d128e11444b54905a082242c482491384d2243e18a832e92171874656890b08a225544b6490b8bfa187465687650e8218a4365894104d224f44b6849f1ee12416820890f122e247c30189050eda18642678912920b1cfc482486b921624bc495904f083a2484493845187aa17042fe87810eca4184388874108a20b3c812480384aa03ec4358803187a186c52c903f1796068c2e48089195d1b961e286e492af186c4a7ce450c51200e2fe904f153a28642e4880290d703ec435892f8f6e1b22491c7670e9e1122435c86b04aa03ec488892f124524f61348334925f17f430e86290d9640fc0d18caf0112045419a8269178d248e2fe861d12221e0438c86290d9628dc08a8331203a4352488c5bf12ad21ae07d84330c3a17f450a880390061e023dbc02d00361eda401c711083a2a64312c089089d11262a085cb0b5910ce2e185c11425095607d841d054a24bc312886b08662dc449182550892253a12ac92f208e40e4701808504a911263138911127a252c1348e2d0e9a1d4c3a086b51ee2112416b443390d614745e68bcb083a0a9407d892f0c4a21ac28e8bc71c5a1d3481c9047125e147454c8e03010a2a9c12ad049037207a406680cb0866384c28881eb1c5609542f6812f02e6200a553c76f1c52147c28e890f04d2378c24e833490d703ec497862510d62a9c4918bef054a107483a861d0bfe40e4042894b12ae2db482481b903d218a406682190dda0ec41c58e2a924703ec491846520912a9e43580fb125e18941528aa70bfe2f442ff8e03054a434420e8ad6954f107407d82a5125e18944358aa697a3291c5fd8bbb17ee266c1348c0a95af41d45db8c130b062fd251ecf450c51241648290249337266c2e385c51479266e52f85c917a1255e2e185c1147121ae07d892f0c4a40e470182a521a2107443589570bfa266c4b98a69189e2f6c62281b903d6172430d83d50a2204243c084812131266e84090611e6a25ac29c85410372266c620495790d603ec49786252072380c152841d15ae37d46108969213e255a6fac1b903d640240848f249843107415285fd20c2257a56bc5fd21a210748278ad714322a7449585c9037207ac3c085112012042438c848109492b5e2fe8ad720c214e4493905d0372266e2c385ed0a2121ae07d886b125e17f431282a5083a266c6108a69189e2f6c6fa8c4498430a9420e8c209beb09a42e48c0b8c3602246fa82d690d7107407d82a5125e18940e5886b022a431c2fe82a5181540262fe8c0b883a4322435c41d054a)))) (q (q (ReplayFast.packedGroup 6 0x25600e909b206a02542b38a91152b25942908bcc9523420420e8a910c3a30cc5839075147a0a9482f4a918c3a17fc840877b0e92122c20e832115220a9454a8921924230fa54ac3210916185486985f70876154405d8b631c252a4630e85ff0ef61d2461590610b663cd462085391ec1159e04a85670039271e27184b08b5b0e5418a8de71dda3e2c3b6876b0eea07cc36186a30d9a1bb448785ad1c460ebc2e680db04f123ce5c28597138d159e81a856711e625a42cb8a1393b614844814969978e14844af48f38c0617fc245861d21ae418c77745678ace223e5e7852112cd159e54885ff0c3a10743b28e29186a41d415282dd05be096c44783350176042482640959592007481a8b711596416c2458511037a159c04a8a8921a2107447990750bc60a9486e8a95070217bc2f9832712d102563018b71153643440de861d083a2b0c53983950b121cf483a8ac5054a025454a8a128acf007481a8b7120b6159a5b8ca990a4224922b3c321003a426c81a848b010a10744078ac311e641d42b382a50c2a434c2fb843b0aa202ec0178b63911e0b845abc48b15e3013425a4ad99c8e2b5e0d18f20947b17fc51e4acf872a380255ec3051c012ace2e584490e963dda540c5c10b7e2eda13dca8105850256367833b04f6160a00ec0950e6a007484b8ab2956b09a41ca8e78884f021406680cb084e00bc1d4832907012ace00e8bea955711243a587508e77171c39e47138a2e0f5438947018e761c02545c53d0c3a17f48098a1c92d30a1c2c34945822642c200ec01d012a251454589688ab7156c6fd4969954e17f46188c3d0c362b1c61d8a590c0625a42e382690c521d9c77786cb0e86127c7a4832e928b025400e8945154f145c60d4a918b8216fc5ea4a8b8f6e1104239843e925f295c2c889869257068c15283868fef0e2c7aa468d8c0a32fa00ec68d00391d462e5860b0c5d1a3604a87348c570c543b08f128c4b13fc2eac52718010cb61c58a130ea9007600e8625012a10742ea868d1256121428b861d0bfa0cb461985bf0a7a23cc83a877b054a1cb427f8eeb0c56068c3a8432d890a145c30e85fd0c0624bc2df853d0fee1d9424c8dfb093e1d04196492f94aa170c82b849892572a2c60e432d865a3dc2346c97315762b2424282550c3a17f43018ac30a7a3cd43bd8dfb054a1cb4189892e8bab10745658c1f12da18742fe85d5189229b461585bf04d20a943b2877b1c521cb44878eeb1626068c76245d5890a25b430e85fd06da30d42df88f320ea1fdc3bd82f1021a1cb427f8eeb08c607f40d5868d0e7616242ea4751925637ea00ec625012a249c00e8965183a145c3a88fb0803b025400e85171517291460b4a858b2e2702522c59713e9284e189838092eb16545c649738a2e2aea4b8c5170a3a2f0a4b6c517183d255e61a8597140125562678c088c4b0254312895512ae1edc21f8ac71876045428f8f2508ee429a4abc625012a25544ab851f022a25b461889698c3617f44b48a5892db17f46168c4714d6187c4b4c2690b8e253a4abc51f0bfa107455f904f15b22b3c50c84850b8e1dec3968ab509fd255604a851f128b00744934937987e296c2e1877b0e9224862248c368c4b025428f8921022a251400e87f7126e18923fbc61d0bfa1fda312c41d0c49252e1908387217e070a312c61d0a3e17f4312832114aa170c3bd872d12960a941c381a32129252e28f81cb20f5251604a8921039610f421f802b0196033448e83c7083a15a428f82a520ea072c606492192422b22497cc23070d24ae18983869243187428f85fd012a387420e89210b7e418449589410a3e17f43bd872d125d25062f785f30afd24be152838703463bac55d492b8a3e16fc30e85fd0ef61d24497858915a924760e1891c9243187428f85fd012a1074493801d12561dec3968921126f1edc844492f88922b12490c51f157a2b4c242892109fd24ae2e18a14924f119421e49218a4e2aca48ecec707091cfe2ff8fa689573e3c25545b184323bf212ac5bf0b86285a07dc6c30d4616c41984095923a02544908bf317e203ec5218bef01f6095423b85c30ade096c39f8b9109a62f8239fc603083a18643b686c30d46243c2248af70e7e2fb2490c0951549247604a90aa92373e5c19a4905a10e2faa24cc61b0c0632fa04ac90501f6095404a886b08ee126420e89671236189c49d896512c6135c30186190eda1a8c2248fb512c1246e48e891b09ae24ea48ec61b0bfa10744b9891d0b861d9c3a784491f6a25c248dc6030c3632fc48a85c312c5241604a849901f62494435c1b90a2217c42fa88599c3e15b2401c5690ade06e42f98e1e8d2b18541af449989322dfc401811501f6126404a851f0bfa107434a8a5b0c36107461d85c30c521d9c365874f1f2a1124583873f186d1a5608a851f0bfa30f452e861d0b8618a43658f9516120c8434a48039592126624c811504aa11dc28f8f250ea7133c26b8b9a8e232a142cd899089331264563904f0a3e02542fe8255083a170c3b3874f1596112423b85fd0a3e1d943b780fb158a1c4439fc545219618541908e1f0a1a17da24cc0fb142907662fe8f82812b025461d809503b2095484d842901f6107461989650372410428882a50bea38b41c1874d05f638a41618019003e113c7b383a115922c1c4898a5a8457) (q (ReplayFast.packedGroup 6 0x2592220c02100261cd461940218026008449344279f6a2b0a010c013004200b484442559c060e0207dc5f10bda161a010c01d0026008404290911bca03ec85a90ae81f700740428013004209548488de501f6187449290b714ae16fc25784b50996252c2138441005631e42fc873d0b2a1db44de4a579586021401090911bca12d44a5842720a5252e190894b01ee0e1a12ac01d002625d412a4a31870e0e0c17d82c292eb11941958441078a42d212ac0fb0026187439a825512ea28c2398c0cd0e6128c600e8735158617e449287650ede0cac23b84cb0b2a26f66f38a7092eb107400e80fb0026249430e873504aa2b0c83a82a512ea123c4a54975a0c624942fc8eef0c062ae2492c9250a362aea456c5f9115925862fc8eee9277180c13490b08bb32f3c28c8c1e81f7004c07d892684f72d9428c8b7681f709ec00e801301f61762312c595137917662df861d0db628b207dc62501f6180c2ec4625950a0e2436d8624923b165c4fd46258b7e155c357841d0b12180c29e84af096a132c08485ad216209a42328a57143a434c22045d98c0e30221c4c59508ee2eaa1bfc5f5091e0e2485c8386865b25d41c2427b80260dfc13d801d065a176485b8fb08bb3004c13d801d0bb21cd420e85f90c3a305c52a85c30ef628b439686248bb31cd461a432d92be3ed44b08591120509ee00e827b0e6a30d430180fb883a11947f28441054a0f1407d427b8bb2189c2fc861d083a2de45c08b771f6a09ec3018b7b0a8211245558ab30e9a13c419647f78aa218542c340fb8c4e12bc25a84cb0212186407d876c84f71edc6c6827a8b0f0a0c2c345d988ca0cac3fb8441099617642f283c5111f186425a876d02123f423fbc627083a119419584770e6a110426586af186a0f14485857121a624ea1bfc5f9002610740e5837f0b7e14f4447843d087e033406587f7005624744bac2a51e69223e00e837f002614f42df85f9083a223c79a82a51fca223c4ba43898bea12342479085071128b62fc87651c5212bc25a84cb02123fc465f49758bf216fc30e87650ede38a45b184cb0655223e28d8a4486ff004c1bf89268fef146c2908bc286ff072c00e888f0fee0dfc7f246258902189249bd031123924862f98380923f28042c88c38921730bc2c78ba2911f1fdc39a8c35171a11dc30e8603174625d465f47f78a361cd460b40978eca02567148a030665004e00e90350026025404b8a9515923ed42ff841d038318745e685c10fed025e04a8ac9003a122c2888477085210b404a8013213602140e08ef5012d07060e0841d0bfe3ed430e89368fef3bfc49041c18916144423b8429085a426c042888f091612d431381091f6a107452d81c120ee24820e0c26313fd0256009801d0916144484d8085083a02540e0842d08521fdc485848b096a042425784cb0c4e3ed448f876d0c32076e30181da923f3ed436186a3066a247c2248a5704c627ea48fca5d04c62802485c477111f213404b41c1803a40d4245841d1f6a223c301891f0382223c313890a923f180c313848b0a422f2422481c18e9a1dbc2d940958026187404a81c1123d025e04b8c26923f007424584b5021212bc26585f90fee22b665f87650bba41b23fbcfb508ee2b142c78a928383025423b80131f6a07042e181d594ae163c51641c1803a40d423b842d213602140e0884d184d025600e80130c3a02540ea848b1f6a418c24c8cbf03b7181461c41d58b822d942e0801d091610747da81d5179e2f240ed85b3a0c618620edc5cb0b821db43b586a31bda16cc5f48f77054a1fdc57941d58c0618145ec40958bf2004c04a861d0ef61d2420e8acb0892420a04ac5c11531004e00e8095002640d44b24013803a004c04a8ac903b630cc52d81d516fd075e706858283ab09a448f86e903aa0ecc4ff41d584d207540eb83350d8e1acc7d789fe83b7007400980951592076c52d82690b7e17fc245861d0d271d942c2ce290d25076e6198095915a004c04a81db003a122c81a858508ee12bc2658a3104d2247c3b686190c062a6e2ca8baa923f122c48f4a318b2a28b2456c01d206a004c04a81db0b0a11dc52a8ba3115a25d62698c00927716b458048ad915a246e13189f8915b122c61a860312ea18622c2c585091622b4257491592363dc2456c969115a165449d48ad92d2138c48a88ad12a609a46f589758eda247e361869394060cd22c2c9690a4228dc1348f4d12ea138c46e8bbf021e16146f541db803a40d45b88ac308ee165454940958026007454d809503b6007481a8693091617e430e87651c521dbc4af9063123d1a4e2df85c3122d076e23b85f90916187420e8bb70eca38a43b781db20c612646f182690b2a28c20edc5f9091614440d181db021212c42658bd083b718743c086930eca38a40ed8335066229542f282cf1e692f4624c8c34976f16fc5c6c5c314a9025600e903500262a6c04a85f9122218743b2876f1c52257c48f84cb1e99247e24c8de304d2247a04ac013153624442fc801d0c3a1d943c08e290ede1a4c04a8f4d09962d8e24c8de304d2297204ac48b0a22068c5e3809514a92a6e0098255003a17e430e87650ede122c5658f07095d02560448a0303b5004e04a801d0916144481a8429085a122c0428013012e3f92009c01320aa2132548c321073e0e022b3c59b1745) (ReplayFast.packedGroup 6 0x307c3a58a5c925700a461147878a0624ac830474b8a7a18742fd8b0918122b2c1348315090e184c3c3890e813706e4216809b184118d60d181e68b5f16bc3a58634994f09a418282d488a3107c2284a0384d2280a627d04b17f738d448745af8a7a16ba00ec01d0a252eee0dc8f1d0a2a0aec657409b8242026c0f5447182ee05f40f340c788e2031a4cdc1b9194d2446488899a957f0f0c1fe4a478c3a17f47089024946b18646f786309137032c23f488d8bf24162435ce510df5216639685008a8732bc28a424d870e3d3c1c141ab849a150c0d5462f8e7a1e3431747558c3618746274543837221ac42c85f50a2a1edc0e0c46d087506ae0d58ac9049a06ac0e08509038225c45528433157e090c55841ab849a06ac60e8543187612142ff8bcd187e24946ff454383822fc20d5c24d035607044b88a35145a07045f385ff04862ffa0d5c24d0356150a121c6071e0106ae3aa8b950c3e07044b88a47111a17fc30f87810e6612146f880790eca38a43bd86cd03960db442b84d9099e3a64121889b16120c54304833f065e06ac60642438bfe187c3c087331be201e43b28e290ef61b340e5836d0c062be418a833f065e303402a81ab848600fc0d54a9d862a0cf242bc5ff10ae4164584488d8bfe2e543b28e29146e22345794a47864207044b8861f0bfe2e543c087330eaa12145238df103462162523cbcf093228ce2678bbe8eab30f40e08971172a429424c45438382286430f85ff12e22ed43bd874914662fca0d5c61f1bfe1d546f881fd0a8603b40d54a3383822fbc20f844921b125c64b88bfa835706ac72e863e943328642e485c1148d28665dd85c3146510ce2198a9d143138760f381eb01be02925fdcbb50a322f9a42cce1d10b128b630e8a2c95572fec365832f0bc217747774a35955617042e18a34972b2e542e08e318b8628da5cacbcb0b9229624f3c9e70b1e16444e549e7972a166c4f34e2b8a9609ba70ec5f30a9628c25c8c5171839200e18283ae8ea7145c5bb424d9006093215dc0bd171909666108380803f007c12c82bb019d13365c8875309992e465f08bf109a62e42707c3f70b0537ee0408025146113365d484cd180d093623b824c9beb180c3048605161d093629781c1003a093422a4abf8c3e187455f4d8d92ea12ba657c46d0a6d31e646084d51561203e6058383040e079a0e0c1c10ad215bc2f885f30a96152425a8e1f023e049c040880f005d2a762e48a9c98930e0c1c28083184130b604080830709309e05a80bd0466345a611c1b51461236646c84d509b62e6a46cc8d909a62392610c327065200ba609c08100fe07aa573c6190c12181c5734c0d8bfe38c2605c1e703d6037c1194bfb8eea3be25fad08908a92f7628c8a3697b7181c3048af883830704535c48b0f5240d40dc851508da2e3429b4a4194d617042e18a4094d729ac2e48bdc97a315042e58f591eed2f1609184e3096d2ede6dc8dad088e3282555ca530b922f1223cc4810bce11e2279c41f155507060e08c3f187a29742e1861d176e17fc5e88fb50bb230e43b2860509e52f667eb863097ab1dd46f5488d862a276c3a7c263065d1cd62938fee8383070460d8a4f0b8630743018b771f6a1cd460c876d0ed615042e586a31bda16bc7bb8be9054a0e2c7aa8afe83832edc5e8861b0bfe22340e08a3714b6170428c86030eca13ce3b78734838317fc2e181c1083e2f34301841f0c363ed45e487350eda1dac39e8ded09e61d4239ac61909963d420e0c5ff0e6a0dfc7da81c08e6b3ed42e1874f1792146439a474f8b86186c2ff8aab0892149c3a787670a322efa5e8c45508ee093603f884d0499223661d888d14b222441268bcb0a32172439a424da186093239acf330e69093622a809b0ad215bc2f885eb1c3e06d41264bb7810a0abc2368feb0a6a2e3606482151c5511e623c84b496c72bfc28c8af295733f8c3c64a858346140a52bc487215128b630d861f1859280e2ff87650ece38a4359833305ae021c7a54927821208640f348ad84c6243a42bc609197d1cd625a84af0212132c2eb46db8c0e32fa2ebc8ad0bae17847cf42af855e004c56342af802630ec39a8857055e10fc1e28013003a306c6188bcb0c3e171428c8a2c855f004c563801d10ae249c36d87350026306c4b1851b055e3f9236dc01d10ae1b6c52b49278e6a004c00e8857187a30ec36d860314b230c413490631406249a39ac73510af004c5638013003a215c5428c3b206a122c61e8bcb1862258c30d85c50a4228b2542c48b096a12bc08484cb15092a4e136826b005d2a1661e8c3b0c06436c858493b8b8e1102493cc3b21622b1a42bc01d091612d408480130a2211dc42b8085085206f423d80cf0656132c216909b124e30f42758125005e0aec7f28c3b158e30c449d8a58924f122c25a847710ae426c4938125005e29c62a58568924f40d484d812916ae15ba04bc269012d00861348267130d004e0098021124d0dfe60e851917990086010837f1591295e00e90b5065525d625a812309d50dfe1bf801d002625d2220c26914790dfe00e802100260dfc220494b8bfe1d947148a5686ff161c20e9075054a0dfc2c385ff0c3a16fc3b28e29129612d40848a579f2a2c1a4a5c41d0b0e41d4152894a937b09a4133898c9297252c25a49258a4e301a2c3cc1d0a36))) (q (q (ReplayFast.packedGroup 6 0x247661f891d17e527f6114821692df2cd47128aae80c731c40318c9e925717d41ad4375871e3de41ba491d89ae2eaa469c38f06e1223e1c688d291132f842938be6910f23b429388e490b3357c7e78c6890af0e541c78ae48e9702ec06582328e870c941ad4741840e0e9a2cec59d1abe0a6c63446db9c4a0e3c4b746af862e0c5456f46a38fba1644444464d97f62fa2321c519214116b624985108b530e3473c459d85320a8c63342bb8c120aea280c4850a2e007a27bc1b90a2911462f684ae889f182c608438986d60d6212bc0b9016e0ea20d5cd431aaa16ac6a8409b8a4e026a063c395075d026e2438e26803b0f5400e40958d962f8a00fc8590ef500761e98b8e802706ac0098c33003a007c60084d309aa114200fc389003b004c0d58c33003a007c2fa831306422b0c5808609111d007e0d58013186630d4301801d14d6305c60086190a4e180c3b6876b1bda007c56b86c4803f37b46188a550b861a8c5e88c2f0e3a1cbc301861d0bf2121c2938505098a1b147f785a907161d841c083391c062eec580401d812a004c0d58883110e30cc5f58c350a3a145c3018bc7182e06e400e85f506261454561809b1f4223ba00ec013035602545f58517182e06e428e8bc7186a30cc4958e1f14620e1c00c8e03089e00740dc838704ae0e0c1c58603110e0e84063801e8883148c326401d802606ac04a8beb0a2e007460b4095812a132c00981ab1862187452a85c3186611042fa831315863034084905709622faa220c013035630c430e8a550b8630cc2fc844114d6305c61a8c010a4e1402278c8ef09aa3002228cba3178a23ba220c0950713004c0d580fb9866025e82b8bea812b004c0d58c310c3a29542e18c3315861b6c600401381f617d41908013158e30ec52c8b0504d2114407d8013158e29642e38321160a2fbc61e861b0882280c553401381f617d40099063012e025400980fb064217d40d583890a7a16fc30e85fb0d5e215c2788a1d149e2974513849b072a13dc55985ac89e316743a5874315fd025e719809581f62b242fa80130b7e296c189853d04d202543c78321160e18742fd8097187e183c1c48c1d096a042419986c10c862dfc278904a802727f448e801301f60c841c4874112da180c5458d5304d2145c5214a8b8c06091484347418b7e1d045218a1d149e18242428a8a8e8316fc30e874108822bda4fece330025247600980fb064224741c4853d0c3a17ec577826913fa12845d3caf70a2e2bfa577ca43143a391452749fd8b7e187442b491d802616fc30e80fb064217ec5398aa5071225cc7344787890e260a04bc5fb012d16be1c58f8a8713280c07dc0fb14b2171c61d85af14d6306c51685fb180a30f429385950a022e9c28c8477179503ee07d83890b2e16bc5358a4513da16542cb85fb090e149c6ff89cf08ee276a3a1c5fb15f2121c29385951bfe2bbc23b8af2871303ec2d78a6b07121e1a399c54f1ed103ee2d78a6b183a3c2461f89250a5e06ac52d826913fe1d0c07d4501890e1e0485087330716427428045af8b5e004c2cb89fc8e8316fc30e85fb04d21d9471487411c2116be0098c2b1e12004c2df85af194e24726a9cbe7149e09a41224ca78b7e180c2cb802113c6091424c4bbb8c2a2eea48ec5fb14ba25b448e45af80263c240dc8383070e0e2c15285af1857165c4aac9e3099e27b22d9c95517e516be2d786030b6516be52e8b81181209a430385ae97771c746f684870a4e131436281351bb12e360dc838295b3136445c49278a2e12143c4c5270d691d1626a88f68e8716645e28ba88457171c11546bb8bf6247235ac76d0ed61cbc6f68ad90a011a4e30187888b6718643b6876b0d4637b47168e47083a148c28945af9ee6249c85842bb84d217ec35d84810b3900760dc824d057600722cec26908a3182418a832f0d961dd42d9422b8bf609a434940fb84e20dac6a940c78c3210a43b590431bda3cb2009c1ab18661d545f88a69187e30ec52d8ac9002609a41908b07045628f2009ca5b159209a444c8895187630fc5348bf10bf61d540e58b7f00262e44228873d0c521dec3b38a47147a1e3435a87490e862c1c5e88f7107a60f5c5d4859d054a42fc1c0839f018d004e5bf892b187614f45648a5b113230fc5348bf10eaa06e47408383070e387c5188b0707160e841528e030032095c009851d179a113c00f84290a2a410c291846f0b5e03ec839401394b62b241348c3b14d22fc40098a47179916761348ca7206e0b542ce80d5011a196c3a24a038bea2eea009c1ab0eaa29a46fd892b03720e0c1c382a51462006450182571c060e2c70f85fb089e004c1d0801f08521454821852308de16bc07d85cb217a3042009cdfb037209345c680130a25280e0dc8adb140630ac18a841d1626410c1d08ed69d8f1ac43744a698b8e16fc5344e9986fa0d8a740c2690bf6244c18a860f189e1b04321852309023c72722c485093524761348aaa922b108c315c6ef0cb112762c4891c893718243154245848a126c24e89149c233dc424f83349be30a9416a44519876307452d8451179937be26c84cf11c9114630e84508e7302cc39c852c84ab0c8412a90328d770c5435d496d92da2fca60fc60d090e149c74086c48f0f16fc30e85fb183e30242ec8bcf090e1dec20f872d0f0d308e20f8a568e97) (ReplayFast.packedGroup 6 0x3b40e680d7035a21340324d4b84a20ff455f802d06960a2a6a3c20109762eea6a2c45f1f8d350e04182f9019d32c622c83bb07cd329e07681f10359328e20784471da1327e0fb8eaa8ce300d43384c9d8a8e16e2634cc690dd1326e3038f9c992f153477d4c958372433263dce351cf912260758489098931de67e8d7918e531a636b8c62938f048c4e34c63862e0dca44acd65098235aa3eec3151f120cfa351c7dd0d46225262cc31d071a0cea441c3211ded1a8e44186a2989b3fe42b64c4b9df60ae449048838b2e3ed4441439d83f60e725bdc15b16f530a604f8454945f186c5174ab38c362aca613c5ff20b505ce07a817297bb17fc809466b80fa19aa35fc0530d7d2e2e0f88e368ed301e43b4400980a600225bdc1f317752d9e0238e3e8e7717ec39d4b5d8a321d925a2c54f07ed01be022806e95db01fc0428454918b104c63b4853862e0e3c32340dd81ba0292425c5f30bd60d7226dc4d509b6212a426c6870ca1113e301844e87f30e3c46242978b56312a0eacc21052d06066ab8c4d1ab5016e7da818103aa0fe4171826b00b61f3c1368b7a8f9f304c0918c26852f3794576802e8363152c135856a83031f3c77a40f9a0e2160202dcfb503aa0fe402d8181109a0fe42b7829708f608cc0d8820703d60e0c07c8f6a909b0b8c135829705be3b2c16380b921251d2e10183a48303016c1fc856f03020a5e0f681e901ee3daa0c0c74b0ee1031619283a480c721345c5405b82b2075416483f90302016c171826d04d60b7c0418f7f08aa119427284cd00c615a42a485470dba03147884063839607ac0f48c291c2e0a5c031418183aa0fe402d82e304d63b2c16f82c70172033423f405b82b2075416483f903961394266856f04da016c16f8d891efe35a414c806301ca01c202dc1d507f20d946148321036a0b7c7bf837d0ad217ac2a4836300b606023e7cff710a61f3a549c02f036a31220c0c32116fa2a4c1908b7d05c215b415a8f7f0be217ac0c0802f036a046c334418186420484027819303023a640f24b25871e428c7124ad585520b520eac1d509963d4426681d48bb312dc26645cb994631746588c58887f0c5c631432b84c610fa0eacfb50b9607541fc8ecb065630fc5208a5d0bb2122c25a85690ade049c7154ab38c4218745ae45d98bf228b42ec8eef0c0a2b54506826315552a865508e25165128be30f8621168926be24684b48b973ed42e549999682146459149758b92170c59245cb83aa0fe476585cb065711543db832b17ea122c4ba45cb9d96004c5178ecb002607545298f170eea1bb43b58ded0eda1b0c2e58ab3135e15bc1c7825b13312ace2fc827b16cd172e2e58a26945f2acc5174b3585963aba4ccc8031c4a26622e5c5f914420e3c51a85cb17ba2cd25b3d0590b92170c5b34b1d9362166c58e4b7d8102020c1c341d583aa30fc0ea8ecb0026296c559cb7d16fe2d345648ab318752fee5f8851d17992fbe64a8d4b059a3512501cbfb1b851c466ce8dad0c5a36ba168cbf30a3a2f3a167c215070507567da8bef1f6a075478b876d0d863b2c00983f909ca0b3c12d87111e2e1dd4376876b1bda1db43618a3518d2280a167c56b0a960b141688d7b193a0b3c6a64c69946a200c4cc8e2513ed0b4663482cb05a2326a634cc97059a351a631c38f06e531363168d5898573b5c2894c2983d23a440f54c11960a10ea5fdcdcf0c5a37425f7cbab0b36163c50645ad836e16b244dc0b711352f8e1058152974b2e942c889ce82a3082c07e815097a300a47734bbb81d6050a5d9c2fb058d2df652d89ff04c62b2259acb9520b10f161e2843894e30d7c76c835a87f315bc538826b0126027c02583f90ad217c42a484b5023e2cd25bdcde51b19294e2458d8c87f30fe45298a508c8f191c1974a538132024c04f85690ade17cc2a4854b05b60e1c0da8b34852f31c46c482971ad1294676580128b97294c2e58a508a1317fc284444fa042113a589c2fd051129c60258a7087f315bc02583f914e329c41374a8b8c1e3cda426cb5f071a2c4a38dc38f076111c61ca8ade887f200c7ab8e2487f313342b485470a962c1404c809f00fe0fe458c884d005d0fe62b485470a9617ac2f985f1160a0264049809f1f6a0c1c21f856f04b60fe42728a8b0e362cd423f80cd01960a241d3847106ca2c7a59ace1308fd1c6e38d8bab0822100c63d4b1f9b4636ec3168dbc9633124c0db8b190382145258cc50f0a2210ec0db8e128efb243c3be8f36960b15242b44aef83661442576c9e7023e06d408381e702fe203a56bc6031f0e3c5a114c1b1074208a40a6821695670aa436d4a598bda160242bc85714b11c464d7838f1c4a1c424d7c9b30b36164458f49a3806a01924d0c9af1342268a148c29118c63f3c6a04aaf860a0b4a533cb4d071e2dfa3a1c2631c49040608085f688e31d0c1b1836b01fa11c2517ca2f14ce164c4c6485986462aba148c29110b12abe192802e951b11a423f49af872a0e644d747cf9fee1f3a51ac60314692a2e297851503663b5a120c2f5048129ae301900c94b32c641cc8aec90a716444294a0396fa172c5bd45e38bc62a324fbd06716950a764928c1c85230a741488c6693cf3794017811f09611c6e38d8a0f1766164c626471b93ce1c6c80789f70b2230a238dc71b0e321b2c3b98de31595)) (q (ReplayFast.packedGroup 6 0x1be072806e83530a7c150829518c9069e14c8c5e82af172416b4027890e130a012c5c50e79005644c8015004a155c26d861f09de009c3c087e30f9a432c12d87e90f8e02d430187cb071e1b6c83c8e25034a1b043d28ded00b618c423b88610b4a3c1a013c015004a009c05a8fb5107102d605f80bd1d8a0ea461640279132166c0128015004e02d42e08fb510aa11dc43340b59d6e3ed44514027802a136c44c859b0b4e009475b861f0bf2009c45190cb1df22062013c36d09b622642cd85a7004a005430f85f9017e02f41d38027114a432c12d8c8d103d009e26d88990b36169c30f85f90ef6392439e878d004a00543018529004e210c44c80b502b2136c00a80250b36169c0d281a704e606a430f85f90e7a1e34374808500ea0e3c715871b0486391c14c8303201613ec6818da11ade0d240ab42738c3e17e439e876d0dd21a341c78e2b0e363c5c850830b09ba1a7c11140278d1a0214040838f1e7a18c42d58d20804b22642c880150aae1e0426d858f0fa211dc3ea841f004a02fc2b882890182021401383fd1955005644c85d70b2e1f1c44c85d70b2e020c7808d9f0fca3e6c012801504e61f0c2ca885109b6021403f826917de107c23b88648b4f13bc2d3884e8e3317e470045d7908a1c642eb8ec5106d175e40b87e1002a009413a85d706561d1c3fe47198fc200540128275017e0a1c1b28d488d1b3ed442345d791320e3c3f485971141136e778887e894b120c26784a489530454719412f883e41d205ac813016a04bc25484db0b4f11dc43044db80fe02043d48d3f03ca1ee428f886e8953213c09780b51132008c00a859b0b4e01fc04081e50f4a01fc04081e50a3e12a43d487970f36136c2748c848953146c43f412f816a008c00a812f0f5212a40e581290d1a175c57687188f031f9475b87e08baf12a409780150046072c09480b51db6175c44c808311223adc6cf889c8baf043c2eb88988e332264041879d0f32107c3d18eb70f3d1a36042807f0102320c6548d1903a6322a254c0b5113212a468b879509aa1eca254c12f0f5202d444c807f010212a475b8aed0e3207943da87c10f5e187c2e085f915561a3412d90cb0f7d1c6605a8023002a169e68b8128895302d468b88990f7a165c3d2412f816a226403f8023002a020409781e50f2e12a43ca87b109b23c92254c015004604bc64380b500fe02040f28797113217e40418c8119523c4443985890f42367c43b861d0b4e1e0460687650e320c5c18a8e29095220c476288228f431e8426c88748f3f1e7c6cf85890f413c4604080b500fe0054011812f03ca1e5c2738c84990f3c4444c80b5002a008c0978eb700fe02040f2879710ee321c3ca84d90f6121de43b84d90f45321e6548c8100fe02042d58c869e2322647888591016a01fc0408015004604bc0f287a5010201fc00a8023025e07943cb8eb71e263c9443b4f13802a008c097807f010207943cb85d7995232042d385d69953021403f8081190632a2788c0b500fe020400a8023025e07943cb8f111f6a21d2788cf25113121ce3cf84d910e53c263018e4a90c3218428c887e9e0f17e464687ca90cb226443285970fa9214644c88510b2e1f42780c89d11313bfe1b5835c996f32dc8254d3f8f52008c00a812e816b02f405a82328e8f01fc04182e08b3f00cc2cf8d770e8e195a14dc29b05460a8469f4efd88b23e8a77cc25b19193b1604180811d893bd604280830b793bc604280811de2144a779c1cf04453bc606080bd0a6d3bbe24084b49dcf18742e085210e7924ce499851f16593b6e26584b69db33b4415a82589da300bc0df8c489d6f020c0428eb69d5b258c28d8c1a9d573a940ce45318a1614c274ec0eb0289246e4ca8ac304ca2852010c02112362952729ce5313d917962f2832e9d331be43924e918e020fb2740c65b20051a7e395869e9cf707fc5dd4e69855e143a732c965022a2fc2722c4d911e1221e44388f69c6f0a9416e4e3581260b8a719c51f181938b630e853d17b938ae3108e009c4f0c5c75641338a2a04cc2874e1f856a0e1a70dc46d1dc50b3e10782ce81bb010c06e437187320c741b84809890e20226cfc54d0b712e1e22980491e8d2c5e6cf85771ac124ae2f6892a95d72e1c58b839915d5374e01c83b9088e3f7c6bbc0d100cd35ce6f0838d1cf535266a4829f052a357a6a4cd490532350265bcfd51f5932ae6558d730ae635da655c5770aea374a642cc851956073c65b4ad1940e2674134898c9423098c1328ad08d7b1af453a8263143d1af6133826514210896112869d0d79316e62d816d02c233ea1a5c28d05120d2c1294e1781e6050a709c20d06fa04121f4c3bb08b20fa2708c03300c937ee18e83729bc707cc74e81408cc31bdc3304dd981ca3b6a6e8c0470ad209d217cc24f05f20a1a6e1cef3008e02e472d4c0b981608140f34be381fa2f8a6bdc0451c3535e623583bf07f9356e5c08967043a23da380c7010ba50cfe0298055067d356608a851f1e4928ee06c830f00cd19267ed86491b9928e62ff849a92ff28fc4bf85910b2e28ec7da8a38878f17c42888515078e070239bc46d087114b629681ad0d0e1cda6abcb4707322c026aac54d0b0102ce29580b28efb183c3be46d18c1e1b443ab4d53857a0ac40094d51840602040738e649a9b094c145484d806a) (ReplayFast.packedGroup 6 0x14b607b81c28a0b012483e44ff8092028a269cd5b045e34aa14ec29d187d13462d384610c89063e0c7806e89370ae417043bd8bfe38021cdcee31b3e14cc2da433f8056006c094423f89a208fc26c8be086731194229843c866739145f64293810a11b47ba423f89a2301a0b8c17111e908e606b8e9a818b0c8406241719bde23820b7cc7d18fe18b463a413d97c60d7204dcc5b0c61009630085ef0bda15c42698817004a05bc3f48171013604f411c84cb09aa3c14476423989a615c42f685ef0c02205c012816f02e2026c09e87e91f6a305c35b8aba827b0b2400985a1090e149c8318f170d2629ac3b6876b05260e2c1cd872f0e3a14641c184c3034614141dd870a813705c42f685ef02de1fa4012881709a608e418a809b149e04f426584d51e0a22fa09ec527002617bc5be86a30bda3c5c349876d07161b0c1c08331057e042478787cc8137205c18a81710bda17bc0b78025092e134c30d81cb0bf218048318f170eda1dac361872f0d9a1c7419f8333090e149c04d849b098a1a4c261813d07160ef41978331070608fc01f8119034619bc282807d0c6d0cce26985ed0bde00940b787e902e2418c78b87750dda1dac3668ded0eda1b0c64b8817062a18042b8887d18362ddc5f4890f1e6e388c77680c701b6173409f82788527121c3c44239804a17b411c84cb1e0a31e211cc17109a617b42f7816f0fd22aec29388170d260e5454341719562205c2f680250c0205c418a90631f3d05c6084817082df009430085ed02de2ce40b881091562418c7ce41718bda12d20b7c025102e134c30085ed0ae20ce427f88cf027613546f5876d0ee61b0c34184b51b1a04241ff816f02e229ec06b83150fba0ccc56b82f304720a4c01b86a089ff00942f6833b938e363219cc025092e205c26981cb0bda0c741cc883706720cec78284cb1e2e3e2c349876d027e04f429386c30dae2aec64d8c631c4a06b401f8ffe86770e6444387570d261e3426586c30962042473e88c08673205c2698399004a17b419c87570d261e3426586c31e0a12c45a98c788673205c2698399004a17b419c84cb09763c142588c7902123e1219cc5ed09a6205c78b876d0dae20c2012c3390bda134c2f78615004a1fa409c8beb168e355c82b8f170d261db429186d70a22068c6318ac286730ce401284d30c2a17bc09c8beb182e415c2938f170d26355c5f58927182d0ce60128c01027317ac2b44025804a1db42cb89ed0c02186426789e2826f0cf425d8756804b205c269861b039617e430086d7103e421c19c831d0732009426784831e2e2b5c3498a350ec21dac09f813d0a4e14f429f86cd06760bd41b8875905561a2c0d64025902e134c19c8399063a421c36b81cb0bda00945ff813702b21d640d185110272148c36841398ec603cc71d4137902e134c1cc831d039637bc4728ad70d2628d409c813708c614b43ac40258c3617e428b871500490ce6269881f210e1c5430d85f90ffa0ce45ff8517004b13fc2668477004a2efa27fd00f07a60f545cd8477177d0ce638a87fd09a617bc26784831e2e0ce45278a210a4e145c35a43398906133c38a84a30e5e205c269861b0bf213fc64b83390a4e306c29e849b15750ce62678f170ed61c74241861b0bf218042f78693098a0ce43b0853d154e1ad460d44ff89062d0459185270a2e13fc20e8c288ffb205c269861b0bf217bc2f688390946133c24187e916461ff45a5853d093629ea41cc7e9167120de1cc831d0276135456b481f8d86205c4898aa5103e205c36189130dae134c30d8ab11532133c41b89730e7520de164881709a617b43fe8831002629ea418c7590732068c79386929047165c4f6481f8e2a165c4f684a313c520661ca88028947133c25148178c2a3ed4409cb010b2e269a3fec5ed1e5e3c7c0d987fc8947120c1ea851d0945134e56585ed0c02302426989570c321db436188128fd33c743f484f690271854584886921951ff670d85368fd30b3c65747e584ce2802269c4cf09a613545f98bab138e23da3f1c2b90b791f861a383a88fab10c42de47d192ca147c5f847cd9bca12d23e5cb9117e11f1e22a87c381c20282280c61f0bfa1402346c5f30bd60d6a139c2730d1a0e541cc88cc885710ac77147c188d21aaa3dfc17f02a5094e12982888a6311b429847bd8ae235e22bec57b0afa17da3dcc615050616023dac0d702da019235cc17f0d71002600483e68f6712e45cd47b18d021c0c1f647af808e09d42a28dd08f4b38540a347a3882a3832120c4c107d9040622e824081ff03fc08047a1842a14da3cfc07b05de199a3cec3c300bd1e6e1df805e8f33081473a46ad85e21ab213fcec104fd0c367958c62844b0c341d681f504491d3e4018f570e9d1e5e5b6838f165d1e565758b59071a2c3a3c0cb0d170a0e345aa46db872a0e3c570469f95d60e541c78ae28d1b09cc44788d684e709cc46546319a5631740b28cd680c7215c031424384862ba41cc8b148baf2dbc49c8115151d169e1db8f5c8b4b07cc25e81468a6b03ac35f408f81a2023a294c0490261136e13389fe88e3133c5ce43f9859e0aba1a4ce6300120c2e00783e685370e1c1068380852b22bc4a68113125109ce1fc88c6843b087445c4243871e11c210ec9c1043a240a0d4c5351de2033a0d3c1a90536069c0d4829b18c1))))) (q (q (q (ReplayFast.packedGroup 6 0x69460f4059852e04d4123804716ce40b41448b130172396c02c81990c590166335810508c20a5c26884bd048e2d9c8168047051202e472d827502b202fc19b83ff00b2374478680e9028a1a04381857307d904165b3902d008e091c14482e516260a5c09a810504de0b24316816309da105c33f8d311b1e370432080db06210416082816389a22d9c8168047048e0a2405c8e5b04ea056405f833716260a5c09a80590c5a13b420b8dd11e1a03a40b1814103fe34ba082c4d1048e2d9c7bf902d008e0a2405c8e5b04ea32740ac80cd019202fc5898297026a016433c8e51082e2d4c31684ed04a237442f885491e1a03a408384770d9214dc08281cb1cc233046598ccf01b621a2335c4d1048e2d9c7bf902d008e0a2405c8e5b04ea32742ab8159019a02fc19b8b13052e04d41ff805916a618b427682511ba217c478684b31a9603a408381a30cd6330c6938d931b2e127c1db84bd16563b7c35a8aa317ca27445b4466b8cd6371c35f8d388cd712f40a286790d021bcc3818cb10cd6371469a86bf875a036c6f1466b876e22bc5c88cd119a6142c36e44d1848e2d9c7bf902d008e0a2405c8e5b04ea32740ac80cd019202fc19b8b13052e04d402c862d09da37442a48f0d1a9603a42688d9b1b96360c6eb8d3d03fe01ec06d86bf08be14dc6ee44d185120b9406680c916263dfc02983ff08ee1b2429b8b590cd637546cc8dc91b9e34ec0ff84d08cd7080423186bf02821a04381866b01b636542d38d908cd734dc2d38d32847f107c3894171847e05c214bc24716c20a5c3d78247008e01648168289029609d405f8f0d1ba118b64258dd0852f106412387af16c2105c23a8477048e40b47bf82891626032429b82e5017e0ffc023805904de09d46e88fb313860b7c2f8854910963b84343843b09da06342d6866b19b2335466d8ce119be33742b9862d052d19ae5c28b9d0dc2339c6748ceb19de33b42b980db00ae18b43354b9d83ea07dc6834b859a22344c67b8d091a2a12e41d68b728dc31b846788d011a1e0eb43168b808dc301ec02b86e1187a2e1467a8d0d09a3036c2684b858c5a22246828cff093e3292370c05700f62e142d580db09a2342a343c8f709650e760fd839d06de1b8434381ae9723127c02083dc970b339c67b85ab19e52dbe2fb8b6d892612440174b67848e1eba5b0cb671b86011c72d80b916c23dea5b3c0471cb602e47bd82470af637420b1c1f302c605025a9c24716263dfc5a94b61848e407c13a4b5980f601f46c047b188c21ec25a9c247008e01646168259160a09d25a5c04b04e92cbe30d862116bd2c6605d80b70a6d0ade2aa82b70b712c3e15c82de961b17fc28f8115129d000617480d9000228ea187c0d905460c3c7724aeb9596149c55845d58baa30d2571c2af1e152b5e30d8a3c95ab28444dc424d874630841264aab8be216da554c4bd19612a9e15c8c9c94d317bc2f98580947f28fc5e985c914c128fe2e385c5147d291e5348a610b863112334c1a3148d0c96192866894f7138c7a646d5871a1b544e34a59853e3a32523cc690761277606d8222938727742b441318056006c0984625938618924f4c2a51b3d270e2cb859b16c1189631289c293bb3c34136856e93a33fa4744843e9393338c2b28cf8938f0e346fd49b5986e30ec3a88c3e907326d42df89b685e720e478b42ef85e60bbc6ae425386d6094a4a6cc7b1fd124e612d90789253073438d4781871e1a4a0e3cd570f0103e62f985ef01f1040e08181c6924f121c29384c291ef0474092802e90eb07c443a472583e21c92341c0390d05090622f82408b4b058c2d248ed8b862b52404c5191011238e1048232912300a444848d78be22962466c51f1e05232e22c8fe690fb105443e485189c62142463c2050d711efe10287be82eb05d46bd48c381a23842460c0331aed22e60af8d46915f12e46a248a5839a329a02ec05d1a85063e20c818e8393082c0e4486d8c3621b2451c05916cd1d7e2fe875e914317fc555489d8b8a291a2efc5fd0bbd226628f8e8e9123005c58c488f8b8e40da080c055020117a62ca85e890ff0f0425a487d88ce1dc206fc0df202121de0268e3e90eb034c779487383f2385a35fc28b05120cdc17286be86af0d441ab83c290df142c705486982c639b22d3c4030b4d219e093811f0e650a3617e828c90cb27a42cb8bf6909b0e344264857960a15a42f8854b096a3c3c82848558916271a428c1250965213e7bf8380909b0c7471748478c1a0e3c7468fd50d89211628d81a5003d18d6084863490733a1438d4831851e377c1c042c78a9a1544163425386ba0d7c17e8252903f0e8c6d141619a4633940b08c66851f0bf41474661807a0f64330808c902f1f542f88f2e8ffb322478b47dd80ae13423c4c14b06c51a3634685808ee7084c29b476384e23a5413a47599cbe16f2393c1691cc11c960b3884c8d6f151c3ea902b1f6e012c16d87c2852b0a5435b89dc8da30f0c1fb46b79efa0a541e789d0852b27247be4111852a1adc088811511851ade471810f1551137626e87250e4e1be434d83e7016202ac11146b588be12e41f386a19d321372150c2a10aca01a47ee83dc8d17119421c4683881e327c73987b48c8b03b4338463788b63db2318c1e90092079a300c04d009607aa2e6c07d1df914fe2e285c1188d) (q (ReplayFast.packedGroup 6 0x18542b8835b06be35a45f182111a3a3c546de81fd1b1204046be44718c2a11c41428071094f0e84067447186420d6c1af839f1da504f6301813c87eb0fd423885970e462dd2238c723137d0fd639183f50b2e03e43c08b3a87eb27cc3c089b0875b26fc2cb8b7486af26442cb8a88827b181c07ccc0f0b2e27ca02fc551094d0036006862500be17d41908a6912820d341a18e0d1dc603e409e846f052b14bc29b819d841e145209ec7451e1604f46d29005071e2c842cd89b680bf003430a8015033a017c141835709d60eb42378294875b185402f828307e90d5e00a835708e211bc26b4357802a0dac46c8a7906ae2d742bf43578be2219c258419d801a189430a801506ae06741d684cb15360a0c14a87451e2e1dac38e860307be38342be8f0b090204f4261878116390fd600a86d1052b15fc2f8854f05290eb60ce8615001a0eb41418471002a135c00a83f5092b23dc25b4471802a129c2bf83f70787123425743ad8b0616042388b44833b0034275819d1e9a04f21abc35708e6003430a835716ce2b8c09e87450ace132c349838b0c4a0f0c1ae8fc31a5a0eb46c543c38786064424a8ff90afd159e30a8357001a0f0c23884730506185400a849509af15fc253c5f10a9e1a1a24ac0bb1cdd11c600a85830b020fd42f885510d0d0f0e1b584eb11b2067453c903502790d5e0068615002a1b442bf87f70be215342a78ae3027a067414ac8f7096906761b584eb11b236ea09ec74516de04862cd859513f101c6190813d07050036238800d0a4601c41c586930e8901c60068ed70c2a129c272800d00be01c42bf854d08e2148c3a286250f020054104820f16c220e40f3812102361cca038c46f07ee14dc00d8357078602dc104807103030d0c0cf405f8b0616042378b44801b1394253815908e218542b883370e8a06041c5869315020a141a68353068a33ec02f8db1098200342cd859513dd017e70683c30da215f402f80bb019606740cf83a7092a410c11841818e8a13942388615163e2a6c1a18a7d0e8a0a5423987450c2a15fc2a6829509ca11c458f8a9b06860a0c142801508f6033c0c084e909ae41c2274c2dd16960b7a26bc47b0a9a0abc1c181bb200e027439941818e8a139423882710042060214ac4e508e2280c2b3829488e3135c274859708e113a64e684cf1395129e312836b099a13a453c87450ec2148c29786930f020e2c7f98797119e129c5a3476186d613342748a9b050a1d1430a8b1f069a0d4c67d8a7d06d61d146dd8b1f0afe36c42f8854d09821d845b7859b13d92a6e30a8a818b0629a453ec3c31d0d258e7928115195a258a41ccb470b2e20e253cc22f1a5608742b3c5970acd24ce28b8b40907324cc41c888c93cb2a0443244d78b36165426b89e48f2f1e5c2ca8b1a91cb21dc25a48cf94f2165453e47618a1e14441578c2487e70fcc2c14745953630d22aec7451811129e6f784a711ca30243018760894f181c253855d119d2fbe10a80ce8abb188424184cf0bf237342ae876c8ec3044c30c90b11f3e1db42b285e71fe9157636183171c4a15743b044a78906044c3038dcd0eda1c542538565216116c62d88fd28a0f188418b850697cb17d47878858975f047c43b40bf8a3602fa5d6cc25074e1d0410a819f0a2201ac5a94ba39c4a3d5c7464a5994b21ff24cdc12713352e7e08f802e973b147c4af4b9981ee04aa5c9c9cf175111c62388b92970b18c47a34b6f973e149c5cd49cf9746165c4e74b6d813e07a25b4c3991bda39243ab852316d237ea36accb70daa148c5b4c1a32031075e17c81d696cf3f042358ee296c30c84107838296bb11bc36842bb8a7a0aea5adc0b91c0d1c4e38981ea8d4714644b041638d46058a5acc6a316dd2d4e3518b6c8d0f1a8c34348778d4621da47bc6a311ed270e35189c2849b1a8c12648678d46219a42bc6a310ad1d66351875885271a8c14947338d461cca595c6a31ccd1f3635187cc95d71a8c76c4abb8d463b42551c6a31e1906a635181a895271a8c85642598d460962505c6a31aa1279e3518a9293ab1a8c5ad41d58d4607524cdc6a313cd2166351885892cf1a8c610495b8d4631224a9c6a31ecd24863518ee8819f1a8c067402f8d4600ba48dc6a31bc915662e385588ebf1e9477d455984d22c32283c5070ab215843af45db854a3ec20ecc1d90bb62582170c09f05c10c462cb858913a5021e04381e4857b1a8c79781bd1e3e10c418882bd0b7521a6797843106fa16ea3d8c2b912421f8a3d7c6a30372266c21b8c4889ef325427b401d973200745d647a58d46397a3a5c2a519391c4e3a581ec8dc3187c6fe40ff81fe054a35fc3b707b119fe2e2862c8cd717047c94641976e023c650462d8c3e2d722f0c09f05c5177e05480648ab7395443945078ab60762276cfed0be23c7a268c2bf070d0fb679485f31df50dde2458de886930d241bb8c410b322eba1bbc5930b1a2eb21a4c9d5140e162c505431188e611ec0d442978bbe0cc42f085e7211509462a582470ad5090652584cf14850086010891a8333256c4a9852712cd058e0408376828f2bac55d4059808e091c02c807101721ebc7bd4145897a1ec40a3400d840213043d2824080130d240068008820b141c23683c480b301645b0818d052e04d41238b67205a2c4c31640e99a5a32840e78d1e817f) (ReplayFast.packedGroup 6 0xd7c0a7835c83332c147fd85690a9623da0c0c47b08e6033a0bbc59b0b1e27ea0a7c251162505367da8004828b3c5c3ba86ed0eda1b5c1c787fd166a3a32081c109020504f61c790a08267170420f8922820716c47f94005800a026a061c0c30205026e24e809b13f104762ea8c16821f14745f541039412164462140c38b12165c506409b8b2230ba038c5e90622242a035c48b0265017e2df898a809f14744ed400d891617da002c071001a013c002809b029a081c2718615002a017c1a68345033e066c3ce806b023a1ccc2bf405f89c6005402f409b89c6026c00a816e8137185400a828500bf017c2c04071800a003402784e30c2a005404d800d000a013c038828309c600541f884948137017c2bf40718c2a00542c08a690be20d8c428814b0e6500161b5800d009e001430a84750f4214bc29b848b0426212c2bf8415095d00160068475000901762e58886800b0014006804f06d601741a98285027a185419b801508ee11f40b7810103de081c106901900e215fc2f8809b0996106425a8109018633f46398dad1a3e34b463b84d6818728bc0a390b11f3a26644b08563168d026e80c81ef07fe15c408180c30136221c67e8db31b7e05146dd41038be212ca07cc5f110ce12d2038c417082a026c4438cfd18e636b468f84d71a59017630a858114d217c41af821102a603d483784b2800b0dac02e8283050a003402783ff0c2a005423b816f01f225042bf835d0be215342a78be3040a053c038843b20323f340178f0f000a12d40248957027a18643ba86ed06d605dc0ff80e9176e24fa002c015029e00bc5f190190996001402284b281f3003400a836b00ba0a140b784770506013c1ff861507e2105c20a8f4d073614cc038907101f20604269800506ba040c10b4005802a2f8c0a7802f0aba31e438880051996043c6bf8c731b4a401468f816b06de2342087c887021e0662002cc79145a04240028049045208e4164823f110e1904639423f89aa301472981aa847331e42fc89110eca38a40108334845325a47568565035506064cd84b681f308bc1028be506b9017630a868c809f00341148285009e017400a821502dd01760068475001a0174027852f026a08a429b82090426148c30a80f90a9a3b8c2bf84450f3610540c083f481f30034027813508ee08a41428537041e08241418b611f9a03e42748b8503d108a60278229042a00341f985368453003402783f314d2129a0b7c47508fa033a07cccb9027a2acc11f89610a7e2f3a027c05d001a013c0b78353068a0a0c14281350c2a0cdc00a847708ea11f408080cf03de03e42a68229073503e609e907101f213a416840f9984a056400a80f9078e08a65d684150afd05be4ab800d00ba04d423b8475009e0a1400a847d019e053419b861502b205bc114823919720a0c11f854d1dc615fc20a8a03163e0d0c2fb850d042e0864446856116f20bcc5a3423fa0e232e444684e9122108e60d989fc84530e6c0f7895701f304f430c87750dda1dac38e876d0e5e1c544b880f902ee07fc11c88651c3220245f341ff828e149c5a089f514b22dda0bbc6190eea1bb41d68b3913da296455840f9827a18643b58ded0bf215ec53580f90e6a051c2418b410a0e305a0b7c00d08ea013c142801508fa033c0f7847700ba04d40ac8615066e0c84114816f037a0e0a0b7c39b0706068c4ab813d197205dc0ff823f028e05bc444423f8c321dac38e876d0e2a32e42fc823910ca38647738948847312942418fdb0912130c26281411c2a169a0ffcbff177e3004602823f17c105de09e86190ed637b465c8a6b01f2051c0b7c963093104d60ff8904809f18546aa8015001a0fcc23e804f02022acc1c58477027a16042c185f10aa243442878971026a05bc17d82c6826b07fc09a89e512e222243ae404f8b0629a4027416f89d211c209ac1ff17e503e64448fee809f003423b86151aaa434420a841707be11f402e83f3002a0d6c1b18135029605340bb80cf0b0217c429c85510e6608e409e86190ed61c7417282ff0a1e013c5168971058a0b240b780f9204627944b04239802a033c0ff88651c3227942fc82ff0a1e0a944b88f35083e2f9a0ffd057099e208a027cd53056240a4138804e80bb003423a805d001a185419b838902e2139c24085f306a20d0c1a68cfb0a6e08241078d1d01e6368c67d81ff0afe34ac67d841718e2026c11c8daa89030e24142805d001a185400a847d0f42033c1098efe87eb0f7c2be848107e90e2602e87a10a6e084c1c444a78c2a1dcc1b1405d801a11d402e42d185a2129a2bdc0f9075a28d41c78b3b0b2e26c2253cab308e324444b0416f82de280c1878cc482030e7c253405d801a11f423b813d09ce05c430a836b0c321dac38e81010a9a367c7718d55073601742bf879b1b56111423885f5069a2bbc269cb1f09a511c663886150afe0f7c0f78285066e17dc2408df31a3a11c41a9874119f634ac04d84d781e608e2238c13d0c2a0d7458f8135098e03e2222c321037a0e841c14101827a05c4273836b1b76003423e847707fe185400a84710202135c83884451af9159e1c78b38888b315c2b88dbd0afe0bc48688db71b5616ac1dc88650e161474222896089af18542c041018ae217cc2a786c91b6e116c08090710af635f46d88dbd05e216ac38083e88203))) (q (q (ReplayFast.packedGroup 6 0x874117815500ba34b2126c4e31d5606820f6c01503aa246c1f883c912820fe2074c88701d236e445488ab083e22c20e2c005074616441638d61053236120c2c2f9050e091c16e413580be04d40d880050242071400a89c308ea3ed4145847d0ade096c0f68185000a0e8c1b2812105a2105420c859d13f62c5c17f825083db00ac00b8259036a0ca41268387040e0b6c0f441358136017c0908135038900060008c6a826b04d400283650622016416481ed038e0e8c6c28c6b1b4e0bb41878d9c83db016423a847d059200540b1876304ea0b6c1938247053641bc0678d8918e236ac172830e82c7006430081ed09d2354c0b143118592001416e82f920de160c6a4841712aa0c42199c4cf15f1016620b80590b050716090847d024211d40e242c5a1ae30c20dec1bd058a144c2fa82ce858b06f428a41c5800a2f6c02f8015038a270c162833304b20e2c3d0891f030a001400a805f0c321dac6f68365138600ac1fe81b1051628d4362909b197615d42b98d6484b300ac00b825912b60ac40dd80ce8667061448f800517b6048402f86190ed637b41b283a3002a270c01583fd03620a2c00b82ff0d8a2c5c2918cbb16a611dc364850e85ff0014163859113410b167da81c58136048402f8015038a0b1406782b105ba0b7c23b90c4858b048402f81c5000a04d41b282c9058a0bfc20b83119b7a36246d58c7105da0c3a17fc41505890bce1578512838b04d4002836500be04840e2906f05f20b7412384e885a30e8c6b48da31b7a15d4163c69f0f290b164a0858305f20a6a0e2c005038e207a0a5c58911cd017e0a582c704de071402f891e84df005442b41c5858a0b4402f81c5172a2232087c10f178d052e0a582c70ad2152c2b7814d04dd0b1e02f809a847f187461e414b858a017c48f800500be37d41688cb9111a08fc2c882c70296277c2e4898a858f23fc2e08906858b017c0c2423f847e0b140a58bd680bf3ed402f42bb954a147454c425595e6147457b405f80be004c00283a3038e001413883650042353a0e3c005038e0aec2cb88f304aa0e344d642bb800a26842cb81c684ab26ec2cb8b5480bf3ed402f41dba1be2a9202fc05f03b60bfc4c341db8242076c2cb847712d109165ce8bea83b709544fc812108ee0b1c0ed88fb0a42264a0edc6090c4609a415d824503b50b1e4ef8521120d017e16382f300be0bfe2cb8a5480bf017c4c442f38b86171c61842c7858e0bcc2fc82d112fe0bfc2cb8917142e297c5148ee7062a1b3c3748e39072a298a17fc2f30c1223e44c48979131638b418a861d029612a460684cb021226047a0878713090bce0028a1f0b2e25ea163c00506ca09c42fc82d120520bcc163859705fe2b1c1ab861d060a1c641ca8ad285ff22b413186cb18a218a2163c00506ca0b4481482f305fe265c502861d058d0bfe002836505a240a41798271132a24ec1348c5085e709c400282ff0b2e1af457a82f312610bfe47e898f1352269413482f38112324a168c47702410b1e49d89f8858b17242e08a648243048416241778a323062090c12102ed052e2fc861902961db20ffc1ff05b90b160908ba4850b147c08a84aa82433ed44e78fb502410a0e6d8840b18e1095600289a684a71b043668e2284a326b4250899e8473290c28b8a4e84533dfc16e41ed809601340f6420d93aa07b20f7c0c901fd076e4eb85211201053e2f58788829b005c2b78b05002a15a42f885eb11c9052e30e873d1dce38c2088c11f0969001600280150222053c0a58569160a17c42f58baf0969052e0028ecb029a07bc0a7825b022200141148477002a430c0a58013138606c4136802b036a279c1c382fb03230e840b7414b83b6064430c876d0d86139c1b58c57038a00540a589c300562244297820d1b7625bc0a38945110d052e0a58a4112c1052e0a5888d086628643fe811312ea22f20f7c11104522f140028ecb029e096c088814d000a08a423b8015218607bc4e1802b1122046c11c81b5070e3a4c0f5423983b6061430c876d0d8628b40e2820d12c230f42e08aa0841b061410687fd136616445a4420d83b618643b58ded158e051c53586930ea2178c1c78a7e83df06140ed81c500262acc4b0843314821ff44ba897d0b22288a0e2c255009e14742c88bc88297180c44690b1086504460a68005029604442b485f10bd6071411c84b4838b430c129411182960534273811103230ccc2c88ad904a9052e11480050296063627181ee829705340a5818584aa133c601859113d9052e11484750295053e2b78004829708a400a8005030a270c0a5802b002e053423b90c30ad23b2c2f885eb029e10ec0c6810703220d8c0e2847d020106461a581910172028a0e2c20d038a390428741919efe0b7a0c6c191031a1e120c2c005045205341288283002a430c2b4856f0be217ac2a48bd111461e140c2847d0202213c1b14283800a08a423b8cb9029a3b2c2b78ab304b6076c30c89610eda10cc50c86c3113238944ba890c84ab2fb42c889e284a3053400280150452076c23b85691d9617ac23e825102020952128ccb915662e544b0423f923217244a14229829a08a211cc0f5025201342b7422982ee2e9210bc1c1055d07fe86282de83df2c1400a85690be2152c343414f8be617ac0a7411186d608bc0968cc91a5604442c8821c829f) (ReplayFast.packedGroup 6 0x96c71b8eae8bb719a40848e7d0d8239242ed8eae8cd3027c7a981eb043219a235ec38f013e1af437486c30dae39f45988c628d7b1c6c10c8b6d0bc2068c49c42978bfa0a5a34fc2b105bd11160df84448d2b186c56746938bfe3e32346c50b0e6d18ae1dc84470c6e18ac046468788d22fba083c5f10be6041a338c07b1d911916277852e8c832b443208a11137a286a320ca071422298231ac4d713d626744848559131918be10a89528c4b118c17681f7061218e2311c52108710d9e182826311da32d43a1434186820d9a1a2c6ed0d961b7c1a2457f84da09ac0174549938a26e41c78a0e8a8f15a42a485470d91093e02b807d08b2199a088c015000215346cf8ee3004a35542bf824f077e0444254839a8223122c7878111005d18662df86018b8a2f2a099c519026517de12d816288bf17fc4a7430b8cee1be4260845f06163c6216ac30505a917a66b2845f1ad5178e78a82de8bab17c4666891a8b9b0284025856e8ae318542b845cb8c2a367c6fc8d548b63107437045af93c6145c4fa459b916a0f5445b4595867e26ba227c44f0d89129e5f184a70af9075678781d48b1f383422a42d185a2290a2bec48b06b915ee5198bb48ae31a5407a8a708ac71d4c5b5455d8a72004a2a8c61f152d12ce04c84b28a9f14745b5454b88ee150e2ca89ce8a1b1b0c36b850c8a7f0acc7d845399e6217c47f6452d92e62a92290c02d2119143673e863518c5141e3d781271e7114162fd85c704d237da26bc21b095316542ab8477139d0fd61fa904a85430ae41f9421f88621f8c3d885f110d1025e56b8b0280bf017c252821f178d017e00284a90542135c252821f12d2017c5808315012e30d226bc4a5043e2b0a150c4a5043e300209bc1370d81025e2fc861b111a0e5409b877a80bf001425480010b92087c252809700be405452a405f894a087c4af8c3500be1b6c150861909962c045618315168e300409b86c10dce3e547d68109039a3d0408e89d0826f37b4366813685431b6c3b582a11bda1b1408e8b69168d0a863ba86ed0eda1b5c3618a75068a2b8204bc4a5043e025c1508ac28953129410f8b78811302247d7421f800a086e2cb89db000217142c489031382284c2d089a714021f6c3ef85f90c3621b41ca8e010436087c254875d05da118c73f435f8aa60d7a099c61d02650836609820c89a7100c3ee4037882200da262c435055d033606686d28967005c0938712895317e478444a784264062252d02b000112765518b588933126452d42d585aa3b1c40143499e720d2224cc8bf09aa292a24ac95513fd1226551856889073b2c000438997e20f545e6401d87120072240c5fb0f0511c62dc85bb0aa610e2228cbf500921f0a222c02f086e1d62203c7a9080d102e4e3840b1bc110ce18e838d1f15104e28e8b2c875b1714314424384860eb2205c2a50346205a203c7a500190b0e06482c305350fe65d88b8f083e2e821fac52309d90fce1c0829b07510fc65c4839516210f467d28b530a210f3e0dc8491086e14521e4c5ed0bd60f221d6cb4f17020e3458443938c3618ba1c4c38917f20f3c1e98bd287130f441e98bbc847f186c11f435b8a5e0d6a1afc42f0b790d762a1851086b70a746dd4357918a104c20341d79dc6075c6cf41659ad20594672428398de0a0a1a9c3530aea15dc6da43539aca15cc6b643518b7216ec04287a4869b2dbc5d5434b9b6a15dc6b64349869231320bbc17717910d2657689af17ea012c3e681b10f850d1621f89291cf90d0e0dc83c6867b0c1c63343338e8e38d4067431197d6145c60b42ff8f522182168c51d146d0b1e23b805a85432fac6ac895e850f048c5be828711ed04fe1c9813f06790a1e19382b5070e0a6c29642599c160aba08fcc4d0ada049c08f8aed154507b606881ec8047008c12c407180e20d22140c60d124d09462a887b8849b039c471422f8056224209bc60d026d08963108844806f00dc150421d80ae17320f6c03d1945071e0b58644838b036c112418d985a2aea0c2c16b0ce1058e3108faa829b147444e4135985a2baa090c13b0b5d013e02789e281f30ccc57b40e982123ce202fc6070c122bea000c001026a017c137809a80bf03a4090847708fa00141b28163218a0004816813500be0b241ff81c501360634136822f043a396c6928c8f18ba348c694803d01f103a602f812108ee11f4002836502c64314000825b1bea11d409a801503fe0ad4158816f030a270c2b4818d029a123c0dd83c70dba08bc72d87cd0a5e3a0c25780e90212132c63b90b1028d0616000809a82c700042b7809a81f30ba451d405d8bea17bc7de8a688003048402f8135000a005400080f91f6a011c0c282f9050213a2023d06f08a21602000c00500ba017c1d181211f6a071c1b2847708fa15c41ff8163218a361416481ff0ec60be4023859d0001058e002805d00be0e8c0908fb5038e0d946c2847708fa15c41ff8d4f053e361416481ff05c60be477080018002358202ec12108ea11f409a805f1f6a01740f6816304ea1d8c710824703c241bc25b41ed802a03e416e82e305620ad404c81ed02dd017602f8121026a00141b2847508fa11dc7da801503fe0be415882b5049a40c413a8047009a2d5c2ce805c849b005423e847703fe0be423a82e31a9214140518ee11e72005c02ec52f049a)) (q (ReplayFast.packedGroup 6 0xcc08784a719ca13046b587a11ac20d6430b88770f16008c1394147825235a40c78c670066125c6b18067021e119423f84151aca0edc01b8d41009a151c745412d806614bc4438d6a8253019c23284cb1e9a0f1425740ff8b4200546b2810f019e0b946b6835308c23a42065c19d1dad01be4398d1a80cf110c03380cb031601bc69140cb9ad20f0c6b18f4d08ee3a1c6b28401173612f425c8ce51ad6084c70240b391d2052c475406f892e063c6338d630822035c03780390066019432886f30d7e0f646b283b51d0d01be01c803307fe10540328d650ca21bcc35f406788ee01bc63380331ac6167420888b2806700cc69180cb18ce019c0658c67016610446b140b381fe00cc69180b30252163c43e41298196160c1a9859d13a503fe20a8d631aca0ffc0598c990196319c6b685a70e06195c1518d5e819705646ec80331a46032c3bc8cbc819735a40198d2302be1e6467240b38066348c05981e3197a032c633815d19ca05ac4638d68819700cc69180b303be078c65e81591f8a10646b4815f18163392059c0331a460564087822d0dc6319c0198d2302b20814672815d1dba32f2045cbe319c9019e6b4816502d605cc65e403382b2043c0198c6700ce33940ad87771979019e0198c6702b2019c65e81691ad21064039c10f00e5019e0198c67021e01b2019c21902b201840b3816d02c232f46b480f50066019c0aa81530ae2032c20a83fa80cf00cc030821902da35a41228d6b02ce32f40b080f501ae05646b2808b1a3603fc033812d092e40646b1840500720edc094833f009232640e7862b0cc2359c221868a80cf08441c180f500c2358c2028155066e24ac57784e71a3617a46b5821903d2125c0e582111ac203246b281f701ae014403081470166071401c80d700c209240f786510522019a0f7c2491a820edc379856507b9051e24b8d65076e00e46b081f701ae01440308ec306221bec38181c5028e1bcc32b824907ba019c1338d4081ff018410c82388117018410c82a902c100ce0308219048a35ac0b38cbd02c2035c0ac85ef0be603fc64c803305d60cdc1a783210646358c18e832b1aca17a40f782bb1ad607dc06b81cf1ac200cc6b5805105aa022c059cd5d05de02ca045c07705820b246b6808b05ee39aa195cbe31a36073c3158d670b0235e218ecd63006601841ff84051c1a3a1c5f18d67067e346c0e5862a85d7018410c8167197a3aa40b042d59ac6358403b80511d861bf433382eb1abd03fe0308219048a059c65e816101ae01440ac80ff05aa3a0a188cd651aba39643cf800f0dfa10141f342d58416346c03c82111ac20324024807f1ad607dc07a833706420c8c42c8129076a072c1e881c51aba0bbc1b780b3166e13ec6b383bf1aca17a42028f8081670dbc03c852506de01e40d7839d1cba02ca0e2cd6105820b2416d8d5f0522071207fc5f30bde056407f8160848b348c1228c6685470a8c46042bb97c6346a154c15917c509960f881f31a363f24672425583063392087c10f1ad909160ac816102ce3a5c65e410f821e039c69181f701c232640728c6708c6357c6b180511f7e194c772423982b205840b383611979043e58c8d6a809f09541228239021e09941548d73060a013a11cc239150d013e02782a7800227fa132c239009e2b1a11cc245009e0004087823916fd0916122810f0592013c00980011699013e027810f05920914132855d1d960c4425487ca84cb013c12a82a705aa099415d8ecb1869099613282d5854e095408785630dba0c442d783050e9635ca153c255066e043c16482450396155c16a856312da1b741c6860f063a0cac1b889c700f60a9c5c5852d0db6244c134864706121b04627877d0c9a1b3423184f500a61da442687388657158c12a810f0dae1ba440c85ae85ab095402784311dc6099415d8c390b1a280215dc431073213b42dd8523054a1d5c744837084cb0954027810f162a26cc5a788191faa0fd212ac255048a013c08782c9174e157456f8b0904ca0e3c4d3832b14e50996574825584aa0914027810f059215740028c3f14ce2d3416389ff186609942c682a9186e172c61d4265821e189c5bf8c3304ca0b5212ac0050f9508e661d836713fd013e087804f17f60aec1318239000a095211cc10f093a013c1828971048a189c45685a91cf21b1c209838b0d6606e46f88384821f043c11c43ed83d60a9434742d183720fb2087c245021e2fec1638c33021e2dfc168824517f62b242058b4d0d7a30fa205cbfb0f9609140dc8f3b1fe62db4084838b04320ec437486c309b60cd2168c10f0f962fec5bf8015048a2c1c16881b91e762db4084821915923e5436186e907620e2c5c684f70bc217d42f78329085a21da168c10f160e09145fd8b7f169a2b241c685da821f0914087849d058e152c5bc410f848a043c4b882c709520c42087c00105a2102c765810e88170b442cb804e85a300040028245058e12a41228539160230d41fa8b470f1a1b5c205423994b608e41688a5d0a9e148c27680008a9f296c301824504720b442ae8a21144e0e3c362878d0dae001450e840b000112762a78b6484db09ac136849c8827104c59146dd92662cb2122c6dd0dce091426b87d08dcf120c3e846dd800a1f4236dc2390622158c2968ba7156a25b2369c5ff0c4219a631486df02c6) (ReplayFast.packedGroup 6 0x4c47e383eb01622eec33c86810de61cac5c8858909bd04c624f86a0825722e470a88ae823705ec0394067883a03fc0018cbd1ad200cc06981f703a6088c34d8d630dfa22bc03340ff98ce034406540f59c1a105c63380f381b2357a065cd671ad2000c65e8c67006a00cc0878465019611fc1ff80650c9e1be433b8705117233942328d69000632f40198d63093e22bc6b290d10a663d0407981a111c103ce2d08085021e3a941728d6d08c61ef42e940cb800632f401a8033021e110c2298c991ac6103c01181cb03a60744691902f1a3501160018cbd1a36074463380d10066358c0e38d690f46359420283b7008902ce08782328117000c65e803319ca07cc04584431d79022e672808b0ce602cc0018cbd01d6074c0198d631cc235a420c810f1cde032a045c003197a197404540cb951a2252059c003197a2dec33c865b0117400c2238d628073114c0458c990cba197c32d807701a619ec34e80b31a361e6c01c40b3806621d201ccfeb1aca015c0018cbd0066043c6b585e903ee00e43328bbb05ca33941058b2a80c3119408780610166319a030cd6500c2193c37c8d630b4e35b2030c0d7000632f401a80610066101403240b3883211fa055c003197a073407680331ad239846b1408b800632f4221845320063262037cd5f03e200cc4ee406d838e358a033c79b1ac9012606d8220807b22bc4358e608073130404584b9098209546b4400980721ed2001c033021e019c1ff8d63000601240e580090886114c64c803d0046319c0c7841700da35a46b28ce5097a01bc046865d0cb219ec18588731ad6023e7f58d1a80df019c01983ff0092072c00484430006114c64c8d63007a008c63384171aca063c6b4810f00da339425e80ab01a63f1c69186ff03ba19f403740239186034476740098006358c01180330012348c04787791ad2167424a408f831e062c2a3859d01e90026001808f193201246b1806707fe008c0848033016635941db80091ad2063c63380459186193c37c8f5d1ad900266b181090046019c0018049011e02cc265841b021e008c0368ce503e6359425e80451ac60edc02b808f1932034c01e80770092000c042806707fe00cc0b884950236026c0658e7701e6346c7f580091abd032e11b825d091209d46a040b39932034c01e81cb07fe013c0198c55082a105c2998d6918ce13bc46186830c9e19446b586850cb61a940468d1b089607c40d781ad063e303404dc1db1591023e02480031ac6019c5c381e303c20b246918d1b03e2357c03c8d6d01b60bb418784d301950126001810f0092114c27f40498092319c0c78d69004612546af810f0092319c0368ce50ef2348c64c80d300ce105c0c78d6907fe023c004c1f31aca12f40198d6b0bd20c2c00486970606089a047c04918ce1de4691818f00ce105c6b28d69021e008c0368ce5097a3264001846507fe023c765858301fe026c61b820f0b1a346c0e7896a811f11dc09886c88093019c6b1808f01660124033800308ee151c81840f58b3622ea059c0610b39023e0308023011e409c148408f9ac6019c011902700930ffc64c8d410aca11dc02f859e8007358c03383ff0046043c6b3800301ea01b4633808f1ad205e4059812b009201340a18c988167358c087800300da319c01c8d6700ce0ffc01981cb0166326446180d1088e3b3a059c003011e35a46b38067082a359422c810f00da319c6b1803303c604b4691408f9ac6043c001806d18ce00e403383ff0296023c64c810f000601b46338d631ace0ee432786550dde1a740598213040a082c6b58d231a36327c31b81cb088613fa059c08f1932008c00180b3021e000c03684cb00ce106c233808f1932319c6b181cb03c6348c34185371ad502ce07a8528811f043c001806d00ce319c6b18d6707720ffc01980d1088e023c7f082c90aae15946a0804d203635741668d5e8007359c6b1806707fe02cc6b48003009201140268c9918ce050e6a082910aca374a096c0d706a63a7a059c067082a35946b1818f18ce00e41ff814b0c9e1be41a983e88007339403380230996000c25d84bd1ad6359420b80b302e240ec0cf40b398ce132c6b38d63004600cc0e581ed1932078c096400399ca359c6b1806707fe00cc05984171aca32c437d86ff0cb619f44398d1b0006072c0ee81e11a46326401e80d31ff9000e019806707fe105c6b28cb10dfe19f44398d1b1ac6008c5cc81871a4607cc2d28143066e000c0a38443088e3b8464c414780ce0ffc65886ff0e521bec3798d63077200cc1ed84d709c102ce6728d671ac6019c1ff80230066319c01c81470296193c33b88730165052e633803300d3167403441479ac600e403383ff0066072c0f68c9903c607846918d1b0ab61ed2096c19f02e1003e37c867707ce003c0a14129862a094c7ca40b3a0d6346a033c023099a1e42011c10f00ce358c01180b31cde2a346b58f0b0252063c202834c825335ac6b28d6908021eca059cd630046359c1dc8067092e00cc08783ff016635a4094812309fe326401e844707b21bc437b86f90cae230c633841702ea35945548ce4825302cc7a6812c8197359420b8c668167008c25684e3025a032c78540239ac6019c24b8033021e0214232847f025235a40c784e3082a319c2a38d65076e00dc6a081470d16160c059804d095a)))) (q (q (ReplayFast.packedGroup 6 0xcc0218ee101be38240e58d1b1ad207e420084bd1cc2003c3374007800e07dc0118d67000632f40198d6300820124004803907fe106420a8c671aca035c0328653049d00e601c849709ca002201cc003197a358c02080070046359c01980391a3603b40e684fb00a2046201ccd630046359c0018cbd006600e4105889b19ca03ac0338c9900da000c65e80eb00a6110c02480231ace358c1dc800708b607dc03e80331cc6199426087071aca10847438527135e2fca01cc00900720114272406d81ae0cf2022c00306ee12d201cc0070046000c02280391e7212d42f885b700020a72022c1cb1ac6319c2088044807300246b180231ace00cc01c8473060e3264223808b0306236a01cc023021e11fc1838454801301240118d671ac6001c22d81f700fa000c65e8d690012319c0368d1b014e00e403f840d1735029e0118d6700fa358c003845b03ee01240048c67000632f424f83b900660ffc20b86b51ac902962218e6e80ff082c291802309723d6c6b284671d0e0fec1e08f630a1e0312036c0ed039a13ec39380518d122292024cd5f05da35b2022c00703ee000c65e8033006a035c7598064800f008c6b3800708ba35b201cc003197a35a424f82190046359c0198ce5033603ac7e280671931001e6b68d63008a358417b81f5007235a40118d6700fa000c65e8033093e00246338049000e015c6b280671932014425b84171091019e2238eb48093008c6b3807d007235a40228d6103ea0bdc0048c67000632f402480511932034c2238e810cc901461ff8306809300e46b480451ac2012406d8d5e8093008c6b3807d03ea0bdc0048c670772000c65e849f008200cc33386630dea1a5c1ec8443088e326477081cb0092357a004c051081e035c7278008808b00e46b48d6b0432008c6b38003197a043c10a846912a635746b18041093e0ee40228c670342014420780d70012193c32886530dde1bcc1ec8447193201fc6b68671084a07c40f984ef1a3633940e480fd02023b32022c0451ad901860768d1a808b35ac10a810f08d2254c01c8d5d05e2008c6b385ab000632f46b48d63093e10340228d65082e12dc2dd8b96808b169c2b98700807301146b580391aca100c6b140459ad6011403080d301ae0cf464c406188d2008c6b380391aca11641dd80451ac6018434c86790ca2000c65e804100ae01f4019810f00ca319c132866505ca019c67280eb028201b403f80cf0d0e083c6b08d1b072239c2036c10f08d2008c022900680cf084c0c18ea080c31c1c0118d67021e11a423f84430c8a1082022c0231ace00e46b284590066358c20c812d18cd00e60018038807b12d4272403988de10541fb887f09c9008e01e87a300ce32640228d23000632f40e98d63008200f40198061088600e463384050045019e22980451a4600f43d18060808b358c01e8033008a3264232845310fa1dc46b2841900ae319c03382e51ada41bc1a985a708c2222c74f80a918ce1bf4079866680cf00f423280451932114c3b883ff10fa35946b18085000632f4019810f0526282c7528d6b0bd2346c67284c101da01b478c4045807a019c02280a1832a3762033cd63007a000c65e803300ce339407585311ad602846b285e91e321304340870308063b0a050c7a3007901be78c84c100db1a043818ec280cf03f43df403d9ac602840e5803d077e11ac0368d1b00de35ac0fe8003197a03b40338c991ad200cc730866f0d0a06b42778453087102860338c990142010c08780a4807b019c64c80a10086043c01e80a588a6028a01ec06f1ad635a46b28003197a01b468d80ed0066072c01e8d62814301bc6b5841d18ce03cc065406f80ce3264229846d000632f40368d1b01da019c64c8d690066043c6b1806f014e029406e81cb0036319c73081c7087219bc05484ef1d6101be0018cbd1ac60104236806d1a3603b403c8067193235a4019810f059201bc00d8043009610e40e08c671a8213bc2d08051081e1c94691829305ca0acc6ae823b05561aa4329863d00ca0edc07a8d6480df358c082846d000632f40368d1b01da019c64c8d690066043c05181cb1cc219bc342806f1a46028421e822f078e13bc0d680a903f207ec0c28ce51ac2319c1aa8c9080df000c65e8d6900da346c07680331cc219cc03740a1820a11b4001810f03ce0a4c10482b306ba11c2047c01706523ca4050406d80ce326420e810f08a601b46b5808f03963b8463380cb01ae40bc691408f811e000c7a0810f00ce32642298d69197a02ac8628d6300be127c4a840ab811e043c0338c9900da35ac22984651ad2021420e81df0b5a348c055843b0162319c06b80ca8163010c06e82b7005d02ae0018cbd00660ed41df8d631aca127c20084b909b9023e0878067193201b46b5845308ca35a40018cbd006614cc21c8d631aca0ed424f84010d6901b6229850b041e1a3419c802b0036154c1d28efb0149019e0368d2300ce35ac047806d1a46000c65e81d300de19cc055406f8d3601ba036cd69000632f40588c6701a203fc68d81d100d903fe20e80b101fe14c46b540b18f36358c6b28d690262046c6728401016104c66b28d69000632f401983ff1ac6127c0588ce502f604c46b584b9115e1bec37f8e510e52400426f8d1b000a0542098c17b049902c66b283b7000632f424f8033097a) (q (ReplayFast.packedGroup 6 0x171c07a809b111903d630d804f0b8e001449d80f9111903ce00284d681a3034400640e39296003206fc02f12ce387a06ecaf104e9035e12582492176388206ac2f905b9034e16290d70c01034673e8066819718a424080c58d96179205cc113052d02de58380b389ae16240888b028163318c0e68e7c80bb017454940ab802e16542288348815317fc33440a78c122a72030c061042d029623684c48073181401c40a195da0662048c2ff009d022e309813e80ff0c542508137121d01ce81881c280db150433540698202220a006c00d00da2b147da8ac309522b22006c06d158a109c034806d158a01cc03f8acb1532325c03386211b3e0a942fd85c5001a29cc1b886df0c522dc40888ac8801b01b456280730c2a0e6c0368ac50c2a01a4039807f1596325c0338d9f054a1534543848b001a0c4c25788d309961b643b78f17159101fe54c806d158a013c0198fb515860f542e285fd00d201b45628073192e019c3108ee3083a1d9c387844c80e70004564406d80da2b22037c2a1074501a60348ac880db120c036406980d200045628ecb00db162456140698bf2285440688111f6a2b0c2e3800514e6135c30481cb150e2b2c30d83950222013c019888d0c661a54725877f09b21892033c06713662d342cb8fb5168d019e4d98b490b222d32032c26902c50176271805d11e9018600b825880bb138c0008ecb11de014600285890952086c022c11111e100f617c8e4d05b900ee08a82968073182c3088c1480472a7c56d8039158100665128a6d071e28aa00bc017007a01740118019064228c401d803d00ba006400b802306420b0c77880650aba115423b81810b9a2a4470180451dae0142022c8d700e100f621884ed037a3b5a011c061002e157477880010eaa017400c80650046115433685cd009600f40d38635186500f67018f650079008e02e801b003200043aa801700c2142402782af0a4621bc51883130be6008c52387650e7a38a43c68641065e011461f904b151d019605c80b70301008e7da80230ad9018624584af1e72018409290b280c3122c15e805d802e15743e382af1de210c4214842d10de1e844b3838280a33c7c7344023800240b41538365186e011413e8022808b0004583403d80020d943208d4f03560fc461f403b8a160aba00bc0171de200ec01e8051013e0274022827705290146234803c808b14542fa8e1f16a5005e00b842d007a142c04280431c4215fc27482b108ee11ec0c08687059e3f2c02e807080870b8c16e809d056a00ba00bc03d085a10a401480170f42063201ec21f055e143c2488fa5213600ec04e802f2086144c09a8e1305ba091c135847708e6383c038403b837a1a7c0c0403982662b1a01bc09f07da0b8201ac09905bd00ce4f1803317d6165c5f8403389062fc2007c9ff16fe30ec52d8b4d06ce2b22004c00f0aea0d2a003cd6300720ffc0018cbd001e319c01a8033000e19440344007800632f40048d69093e00cc0078c670046359c1dc8039006a0ffc01b8d41000e348c08786f31ca20f642218447193243140e581df00c23982004c039082a002201cc0071a4600f401d8038807b002402183f70782358c0078c670006103c01e8d688077000c65e800f18ce00cc01d80231ace116c0228d630772193c377842109de0d32022c009021e0292021c4670011003e0038d230142002420b8467000e348c0078ce5040a05ec75f400f801e000c65e8d691ac6127c0118d67077201040048417000e348c20683071932111c1ec86f10cee22e481d8d6a801f000c65e8d691ac6127c0118d67077201040048417000e348c019810f0396003c0bd8ce51cde03ac22181190cea1bdc20683d8801f002420b80728013001c6918003197a00cc004800f008605ec6b180451ad212dc24f88de808b05ec6ec4043800e348c00482051aca319c02184090d7235a2021c003197a003c0118d671aca00cc65887030cae00ee07989a2801f001c6918009040a003c0bf80070166348a007cd651ad212e46b58009000e348c1028ed680133594672800f001212f46b480070142348a004c00f0012000c65e8ce50046359c6b280071a46011465880430cf21c1c32d88cb09de01446b584fb1a3601940e581df193200ec04680d51abd01960038d2304060ffc0018cbd0386005c0718d690256358a028cd650046359c1dd845919ca002402283ef008619e438384230a82232c65883ff001e000c65e80eb00ae01f40878c5318aa35b42bc85a309fa350401f863b047a014427c8d1a80a3015c0118d6700fa000c65e80eb077600fc31d80071a4608240878231000632f401f8e510cb6001c69180330396077c08b8c9904be0242024c37d1765010e0118d671aca3394004804519620ffc1dd8459001e000c65e80eb00ae01f4019810f1d3a21cc73d83371a36358427e8d41007e010c21187090c7a08ec1d58d5c8087008c0214045800632f40118d670776116401986fb0dfe1c1c33e84231d3a21cc73d83371a363584021c3ab1f51003e6728d650046359c0018cbd0066319c01a8043080a003c658404399ca35942608d6b000e1f046914009800632f467280eb0046359c6b28459000e348c01984431ac6111c64c8009080a01bc01cc7c11ad5003e37f87030cfa195c2ef8bba8013000c65e80eb0046359c22c80071a46) (ReplayFast.packedGroup 6 0x225c02f812d01fe04aa02ac8970ff20154241888480ef225c02280fc80e7003403986d7207a225c3618077121e001441040778dae40f4039889704b6129407982670f9101ce05b872f0d861ac403c807d00ee01ec039810301ea096c19a832f0212179c79c80f902360b5c08c885c81f301e403e87f102221fd207ac10300e6225c05b876f0e5e1b0c35885f900ee01ec252805f08f203d407c888f0fe219fc3fa40f5821e01d407a4103816e1b0c420810304b60cd4084832f0bce01cc358807700f63ce408281230fea2abc3ec41238e5e1ac403c807d00ee01ec28186270a360b5c3d3410580ea215c138410382060c54087902b022e225c2548828820702dc36183310212313444b84a9110901ce3ba86ed0d86043c0819015021e087c4208ecb0572096c19a832f02120c4c7948ef705360e2c1d882191ea601ca081c10f0d8602dc44b807502060b4402f825b16ae0cbc1898f29037e1d7a081c10f0206096c80a4103821e1b0c765876f0e5e0cbc48785e701f2217c44b85f90b8a0014316882481f301e403e88630222220205bc6d7021e040c07c80b7020a20bc0918aa710e1048e44b80b7020612a442d41198c4e140a05bc10301f21cbc44b807900fa3bac0918131016e12a444040b7821e087c08c810f043e10c461480b6826301f403c872f1dd61b5c348810f00ee2174402903d119a20b416887ac82572174168882d207a2012094c6d7021e225c10f84a901e5046636b884100f201ec09540f98232048412d8131025201f403c872f1dd6096c36b86b1108201dc03d82d3060a1f143e987d9207a005c07c41318d62210403b807b0fe60b4c18287d682331ac44208077023204c43f98faf0fad04c608c86b1108201dc03d8129111e3ebc3e241298fe21fac03e80790e5e3bac3fa86d70d22043c03b903d119a1fbc29c87a6824340ac08741198e5e1b5c420807900fa01ec43888631dd6220400b889f1e7a20d2081c7750dda225c2fc8119024214740948103094a1fec2e4873d0c36227a081c07d00f21cbc77586d70d861ac4348884100ee096c08d87f50fd6243c81e88cd066a1fb43f781030f4d04b60878897094a017c44082d101e504a6094810f1d962052095c8011e7a2072094c12100fa01e43978eeb0dae1a440878077119a048c44080f305a21eea091cecb021d04860878ecb10e1046e03b807b02ad046644b8045022f001444b41118a32140a087c001112d041681e880681ff01f403b85c51e7d02de36b869100f201dc81e80b681fb20a4487881481e7205481e883481671cbc36b807900fa02cc07e903d01e503f639786d7105e40f405940618f6e018207cc7ef0e5e1b0c358807900fa01dc03d825b05ae0cbc31385c30b92179c41d882d0a063c8c218883281e73bac41940b380f201f405940b7919a1eaa059c8071dd6202a053ce3d1d19026e2fd83ac812f3ae42ba829904fd01fe0f49019041215f2032c9c70ffd017615c85ba80a317c4247848b091a0adc77d84b3005d011602285570a85011602e8051008a12a403f8b6480bb014402284d700ba13545e288d480bb014402284a90002135c02e827b012e2154574806711aa20dc5c0405d808a12a45b2804515ce1dac366876d0e5e014400084d700aa1714513884315d22f1446a813b001a029c349838b00ce1ec428382b9083a2ddc04d8487150901465b9804580a22be402884a909ae00040328045012e2d8c3038bc515e62bfc464800d0b8a187c26a8cbe80a302cc02e8f5b008a135c0008065012e12a45e28369001a01445e188dd0c3e121c26a813b147212842af8cf880a3165c4fa85c50c12187c28c896109aa0142059c0450002015452582b90b12367c601405d8c12135c0008065008a025c3e780b3016e171407982b700ba2a4c5ff84cb0c3e1a8a079c5c509ae12a402a8e1d149e048c30f85190932258202ec2b9056e026c02e864b17a902de26b8065008a12a40008055146e2efc5e282b91e5223741c2831309aa0482059c1271e1e17d45e2880e81370e1c04d85f51e1d026e1c2838707160c4c1938e2f00b9025e3e780f4808b208c03380970136019426b8bc50b12011204dc4d5027610ca04bc0b300cb12a42cb80650af6276426b84a900aa25fc2c4804f0002025c168809b1b9a1db438a8fdb0ac2159445085511b9a1db438a8fdb0ac2181c4b0409b992e2ee204bcdcd0eda1c542548597009e17e404b873d0ac23f6c4eb40978c36188459440658b2e1624032807f80fe00ca032c9e100ca171402780010bf20f5404b89b10c52076436f80f91bc227a460140978c36188459f4065806601fc1ea800100ca325c601407f8c0e128c2678f1a80cb013c02a82410c92260a02ac0f30b12026c02a811118710156002809700ce026c02a84a900ca09ec54382691c4a1b045b480b680cb015404b85c700fe03f40328a6e81fb186c49d800c80ff186c56e893b14ed015604b805500ce171c032800c80ab026c04b80f30952162407e80551e8204440bb4055812e0014033838f0136180c084800d0d5e02dc1348129061a2c945d1894d00fe01541748079171613d423183090e7103f62658067028a003204bc0f3013602d4164801301ea171c002858909520034134811102ee025a07ac48b079e1fa478789668137013c2e3809b0b661aec006409b809e))) (q (q (ReplayFast.packedGroup 6 0x4d40b280ab02d503a60a580c703323a8a03fc22f037240d442a807f00ee3b340d38369070a04ec16d89c8816f003409981670c1a02dc0b081b102fe019c245838f01d203fa0d8c14b01aa06b42df80b702c218740318066816f0354613814b02ce0c8405b80c7033206be2438dff02b1035606a826f014900060008e6480f7000403d41ad800230ca0d5c00115a9069e00088f481c7000407140238002008a007c001001d006600080188343000461b419f800215220cec00106b5066e0008388803b000400e419980020a720c7c001165d06360008a3e831700044da41858002175a0c1c001124905fe000837e82f700042c3417980022a520bbc001103505d6000889282e7000443d4171800221e20b6c001114d05ae0008afc82d3000459e41678002301a0b2c001156d05860008b7e82bb000454f415b80022f020acc0011799055e000894682ab00044b2415380022a0a0a8c0011559052e0008c3a829300044ff41478002283a0a2c0011491050e0008a5a827f0004583413980022f7a09bc00116bd04d60008c148267000461f413180022ff2096c001164d04ae0008a2482530004572412580022cca091c001107904860008ada823b000449a411b800226e208cc00112ed045e0008a4c822300044f840e58002286a061c001125901e6000899c80eb00044e24047800226aa022c00112b1009600089ea800f16b406340058916031a000c0011d96011461a800700ce01145bc804515860e3c0888317004a1b3c37480051c72204a012c38f008e0b2401280010b42044402286c31c4a0a7c002859101ca2c2a023c483004a030c0238483000e0094088804500ea01e45a88acd062e0e643a78b8280f31644088407589060014409400780023b2c0028025008a0d9403a8f7f000d01d603a800506ca09c4012811100f217d42f78d4d1a9101e61c0828d1a9101d60028025008a01e41b2800780ea001a023c92f004b3ed400281171026009402341178002153400285b905f2160206ac47701a904460008ecb008a27e2028c5f11dea0142087c2d1018d041657687cc80d33b1423980688207143c0634101a032031a024c2df0092079203dc07b09b6003207fc30d1cfa068c36084410a2103f616e82b3066503ee2ff877a81f3045418640a7814e10fa022c005008900de7128e7d04b600da07ac2bf06a103ce115800c81e33a3416588d28157186c2ff80aa818f031c60e80011d96305a063ca45183903162e2861b0902031404d40af9d960152056c3d3019102ae05680ae80c3015403080ab069204943e34047866e135c0238b7880df155401482bf064e02f43ea90ba808f0cdc26b8c35066e000426b80f1018e0e5461789f90a9a367c0eb830505320be452a8a69008e41bc159806f01f635c2063c0c71fb20cdc26b8c2f066e075c375876f1bce0cdc26b811d09e229ec07d40f1866e135c2c889f881cb180c5ec8ba31ae63f64231823b0d5902de24587e881170e5436786e90f1a388c717808b075e412c5f482f501b614ac05b40af8e7a18a43c680ae815b17ec31486cb0e7a1e34367860b0a762f745f48f95072a2a2c825877f0d2a03c42e885cf02b612fc05640e181320c847948efb036a1e9206acf510143028427540c9819200045d440c99d962e4a060c2b91f6100ee28f803a80bf3b2c02f407d8402130403e40bd864e134205dc0db0165007e30f801e814b0294002805e814b029407a8bcc814b2a5402a800d00ce436c0b14063871e02a202fc1b100be3ed4145405f80aa0d940008fb5000e30dc1d180630aea369a02dc0011f6a3b5c05e805b1d7600ac4e1405b9dae30dc0d880c90512085410990c306a60d9409c836280ab0154297801700b6030402a852f002e3ccc02d80a50a2a06fc02f85f30bd609b42b7405f837e15ac582857e80b73ccc608829480ab15a42f98b7d00aa0e0c1c082b100b6270c0dd816e80b715140008c371752164c4ff4055855e017c23385f10a1e1cc405d81b108ea11cc02d81ff009215bc2f98b7d0be213f402a405f8be62df42a285eb0be20abc0d88abf0a1e03cc02f839f020206040b780e101ca0b8c16f804900ab03541ab8055095e1332079c3a100bf0004418805e81ab0c8413584e509d61754079828701a903d62e08c3a815f2fa48258463072a0c5437686cb0c960ebc1d8890f1c46036c0fb80ae81e7123475340d5864a15fa005c00b0a6902de00586388167002c72b40af801609e2056c00b2015025e005863e8023002c008407d8016052203dc00d1c4e019a03cd02d01a901de39887a080eb30bc4fc827d160101ce2bb8db280cb0ae42228f28806f042401b405f853a35d461b4055869a14bc6ed800107f1002e44b80050fbe043c44b859700163b2c44f400b912e210402a88270b2e043c2c8888b0a9a002c37488191df63b2c3fd400b801620fc02a86cf112e210403d882b0c1231646b982990fcd002e033882700f201ec42088970c060dd402a86cf021e168400580af015a316404b8d7280ab043c03b825b00aa405436b884100f2045c02f80651001017e08b807704b6017c02a80730dae1b0c087889700ea40f441788211bce3e542658109094a03cc26b8051096101de08b810f0d863b2c03b405f892e0154087812100be04a480a80b280bf01f403c872f1dd6015438686d7021e) (ReplayFast.packedGroup 6 0x1c40198485009e02640098087035a171c2fd80750b623b8a03ac1a100e200cc0d680870b1a01e4005807480e311dc04c80b5002601c42158d9f1dc60afc21781d50bda17d436885b4808f011c027405d810a0172023c099002601bc0488046811b03d401740498b8e17ec13480090c860592023c0051e1e012402380bd173e3872043c0990285002e02f85170b8e002c1c5808d012d002e2e3805f0a2e025c2e385fd00be187c28b86290d961d9c359877b0e5a1cec38f8269147a1214190808d0efe0ef403e845f065e086406d830107ae0f34084810d0226127c2ee8319010e0e1c0d185011dd607dc22d821d001602cc2638170810f0a941be8087111d0236190805f0a2e17f430f809903960e0c1c081a3054a02740d685c704d201f4282877b0ece14041ea83d7079a0c2439686b31dd6223c009845b011a168448a409d8132294202fc049016a0264009809d00be0154555805c813b354c1c385f30b71017e04c8013008e02f402f863113ce259c0178387000e2c64317405f813a1aac02f409d81ce033c1498207219a0192023c0470096017204cc099015e06b4051814b0a7a027402485fb0c32000c1c1807f0bea013c02e841d0659028e087809d8132056405781ad0b8a02640378003026602740a58883012e003204ec0af035a171404c806f0c36027439680fb0019027620f8a5702cd017e024805e8133000c625813a812f04cc0b080ab027d024e05681ac811f005c4ae40838242045408c407d8bf6032a03bc1ad04ce0032039c183026501be28c815880d7068c032405980b2017a034c3e10191019628880c680bf144c063405d8a2a031a02cc431018d015621a80c6809b06cc063404b886e031a024c1b9018d011e24880c6807b124c0634017807a05ec0bc804f0d6e052c24584b5021204cc31380171f6a019c03581a1083a11243a68e291cfa003201ec1ad02f2052423b80358b32032200ec67d012d006e00680670042058a004c15d04d225fa001c01d01ae2c3c004801d006a000c1908387073e0e8476280e1202a3b84025801b037e019420382470fc216740a4401b8012000c76280e1202a3b2c1cf83a1126d000e004801d006a1cc412b8077007a006c168805d000610e200dd0c52029000e6cf8d7900ee185c12b81a1005a006c24684370dca0a3c051833b096a06641a08073000500f600e8731001200d434f849b07e617cc1bd85bd2032017c311403586be40547af806900ba017c060806f006a1a7c1f985f501b900d60378085013a00bc08280f7011d008e02181ac803b002416e801d0012008c765803d035a00d4021c5c502b100f630d8132806b06b46cf81a10a76096c027819b090100ae39f81208047007412d814b00aa06b40ac814d006500760048fb108ee007405781ac803b0324004801d0296367c2c581a0803b168401540098572052c1be82a5003a01540d68035018e00240bc9075083a06f46154009806a031c00e837d0012008c0f440358572007402a81ad02960a94277817f025e056200ec01d01920ae41be800916da00ae00b817b0296187402a8043035a309c2df87651c521c5c006803300020f4c7a1402385720de415a837d05f6020c1a1822f0126026417980df16b208540d4846d08de0f2200ec4770572052c02a81ad0a7a16fc613837d05f6020c152802302f2052c79a847d0d0e0bcc00e80c680470ae40a58055035a16fc15a82fb01060024015807f009e064401e83651a92008c03c402b85b609d402680488047011c03a80ab028d00261038009006a002401581ad0bf6081c78a83a30bc63ec416e81df04b613a42908251056e1b240d080d300fe30ac011804f01c50026004836b001201f416f837d00b206240f5407d80fa0e7c00480591f32081c04989210466064c0cb816f08ce0d5c064407d86ca002202cc2071c8500ae0578009040e039c1198231031205f41638f99074e0e8c06685e313860bf47d9834703be00ac117810700b616041fe81991aea068201acb5b074d007620f81588013081c073823304623e64004801d030e065401a816f0d0e2cac82185d9033900d60578034803b081c0738231001202bc00e803585f61a7c16e803503be3b5200ec20701ce08c400480af1f3205bc0c086871656033c1d48457066e007402e807e803b039c73780c9003a361c6d48daf1b5a0a0c63682ed118e08d406c8cf9198e03ac03e40098012081c10c83a71e2a0bf416e825b0b3a01d403c814710a6046a004c20701ce08c41d38f15019a0bf47d882dd0ee2016420b80090341038e0b1858d0235035e03f804302f2052c06a81ad0b7e309c30e876501c6059c00680d70916161407fc2670291038e2918ae30331035e06381af0295010e06a8c27029606b42df807f002e05ec7cd81990a5e0abc22a809d01c600a401680d70085038e0a5861d0e7a1e3423b81051236042425784eb11ee038c869818a80ff01fc07f813b802e14bc1578c2881ff01fc05bc0b702c103a60db80c6816f019c00686bd026500de36186d7006d01fe0a580d5035a16fc61380b700fe05840b38159001a04cc045c2430c86031c09f824303960c540ba80670daa0864286808a80ff05640b080b7029603540d685bf184e01fc529817f01d203fa03fc161016e052c06a81ad0b7e04cc0b3813f001a02ac03f817e81ff)) (q (ReplayFast.packedGroup 6 0x552002c0070002001400588570005002e040805c8013001c0018001000a12bc23b80a0800f001c0a185c30016052a003c007001204cc0ac80730342002c279814a80173b2c00140099f6a000a003c0070026005c001800108ee187c7da806100e60684815803904b6003422f80fb02121c7425b84cb001e059a003c0070006000409b816d026a04840398857090e17fc1128118800f0024033861f000600041c7800702e605942ff802910ae0112003c38f017e04f42ff8007018500260018001002e1464004811712fe04ac00c80e50c1a149c08f86c5062e096c55c4009802e000c00080090246215a004c01700060004003803b04b6047c0374007800600040bb8856800706b401381610266005400180110016001c28c800912fe04b401d815c800f04cc00a80210a4e121c30680030022002c01181610c36001c0d685fb0c521dec850813d0dc2007c365871d072a0e5c00c815303560cd414084c901da0072010c0030022002c011801502c204cc01381ad02b600ac08b816902ca146402481628023000c008401d80a617ec31486cb04d224f403e832f02be01041dc8319003a0502001c003004600540b081330c36009c037802e802b00940018015002e0584099861b004e06b40068155005a019a00ac001004a01fc0068003026605840338167071e0014306802104b60b7400a82a50a462d0a017c06700c60032012c143004a00340058161026606b4134803b00cd009600b8001000a04cc30d80250359008e0138022804b009400640218eb600840d1878f006d00ae2b38134804b00041158142800f00ac005803d016e056401281330c4e001c0b3802b001600340d685fb0002022c0b0402582b2001c00681ad0b8a025a003c02b007a00041ef807f004a0004015803d00fe01440b38031178a3c3c0d38161056e06b402181a107c60f94000802b0f9e00fc0068057035a17ec0998159006a0e3c0198643089e00dc29180e9005e001a01fc02b0016019a01ec02b0016019c099800d035a050c13481610077000471286c11bda0c5c1c790790e9e068c08880378c1a1b142918527020100d642380a70a46149c0d1810080671e343c986c30dae1bb47128e7d1d5e318c38d8261007e042c17381f1017500ae0b08011001a000c0c78027002e06b4015811902ae04742e28062805700440068027002e00ac001818f035a00b409c85c50fca058a016c34501360562015c011001a000c0c78027002e0f7c0d685fb000204dc0b4812d0b8a1d943bd80ab0e5a04a408d858d00ee06840108c23004a052a014c6290dbe1d9471480b10efd00460a181330c3600a4013818d002e06b42fd8001005601140ab87670eca1dec3598e290e5a030c1348021065e00b452b852718460c6c18c844700220ab4447402d84d20312015c02702b206b42fd80170266186c013818d0ece1acc0a4808902c100a609980270286058430d8017031a06b42fd8abd0222186c00b81ad0bf60004850800501e5009e23b81ad006a0522012c6151f81008600285848037098c0a1400f80d2009a003c005020500060068161000e003c027800102c61424310877b1c921a4c3748317028603c40994007800e004c0334007800e0004019803b02a9003e01e800102c2001c027800f0172069c001818f062e006c0b6802b0152096c1c58243033e01dc2b590cb218608a40a789c280370e3c369400f8006058400d8124800f05840108013000e04940988151062e0e3c00d800f0289006e098838f0002013c369400f8e9e0092003c00d0042004c0c78001001e013c07d87490052006c1ea81ad1f6a15bc76581a10bee052c4fb812300da001a014c2c708ee024a00dc18f0272018c096400f8042004c0078001009e006a007c0131d96003a010c02100660034099861b02aa050c0008559161a436c0d640218006063c00680170002019c04780630059001e02d80a5000e270a00ac10300ca015402680fc8003000401081588003011c0258477002a06b42df814b0c4e003418b8001026224740568285095604640848113013e14fc0d3847304190006025836d002a06b42df814b005200040d08d9f054a01ea014c04b071e0582000c60b001a011c025836d002a06b42df814b0b8e000402c86c50f1a1e4c36186d7006e1bb40148e7d1d5e06141d7871b04c2099c35340598346148c0b080590d7a06940aa40018096003418b804706da0dcc3ad86d904b638a42f08000809700540d685c7007a050a023c015035a171c0a1403d8006019a00ac2c70066011c765814b0b8600340a1816700b60054099815502c2019c4e1838f017e03e401e806a808f3b2c0a585c30006050a018c1a100d2059a014ce2500520cd2000c00101a100be025802e8007000c11f8099015e06b40a585bf001a00c40aa803301fe2c32018c0d70007000c625402d810604c2014c11d022a0492010c5c50b8206b4765814a80270264528800a8023187c2ff8629012a007a005c087013206b42fd85c700e2011c009803100be187c31487650d961c84005812700423bbc0ba8159001a04cc197893d00fa177407783190796004425b807302ce1c0c26583930b4e130a009c099002602d40148075001700cc0d6808702c2002c0064029805200b4046407580e2011c0d6808700be187c05a800d123608aa038c05f00e6) (ReplayFast.packedGroup 1 0x2800300023b2c06a400582c204cc0068143000a00242e48158800b186c0a18005002e17fc31486ed0ece1acc0a4801b08be0c141d982d903a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26358 : (runProg 6 (evenMask 217) (s26358,get4 s26358 0) p26358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h48 h52 h64 h84 h90 h98 h104 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u116 := (R u52 Z2666 52)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u128 (R u120 (R u104 Z2912 104) 120) 128)
  have u88 := (R u128 (R u120 (R u104 Z2924 104) 120) 128)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have good : Claims4 f s26358 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4259 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z723 7),(R (R (R (R Z5177 u48 48) u84 84) u112 112) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1820,(R (R (R Z5796 u48 48) u107 107) u112 112),Z1820,Z1820⟩,Z3018⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4627,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z956,(R Z5336 u90 90),Z956,Z956⟩,⟨Z2083,Z6889,Z2083,Z2083⟩,Z3430⟩,⟨⟨(R u65 Z428 65),(R Z4911 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1184,(R (R Z5488 u48 48) u112 112),Z1184,Z1184⟩,⟨Z2318,Z7258,Z2318,Z2318⟩,Z3649⟩,⟨⟨Z580,(R Z5063 u84 84),Z580,Z580⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R (R Z5637 u48 48) u96 96) u112 112) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2661 u116 116) u119 119),Z7674,(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4315,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z779,(R (R Z5228 u48 48) u112 112),Z779,Z779⟩,⟨Z1893,Z5823,Z1893,Z1893⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z294,(R Z4692 u127 127),Z294,Z294⟩,⟨(R u52 Z986 52),(R (R Z5372 u90 90) u127 127),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2154,(R Z6998 u28 28),Z2154,Z2154⟩,Z3498⟩,⟨⟨Z477,(R Z4941 u90 90),Z477,Z477⟩,⟨(R u121 Z1274 121),Z5528,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 Z2368 62),Z7364,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3719⟩,⟨⟨Z598,(R Z5088 u84 84),Z598,Z598⟩,⟨Z1591,(R Z5685 u124 124),Z1591,Z1591⟩,⟨Z2719,(R Z7735 u28 28),Z2719,Z2719⟩,Z4032⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4443 u48 48) u96 96) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z823 1),(R Z5267 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1923,(R Z5855 u124 124),Z1923,Z1923⟩,Z3326⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4792 u48 48) u90 90) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1070,(R (R Z5395 u90 90) u124 124),Z1070,Z1070⟩,⟨Z2207,(R Z7121 u88 88),Z2207,Z2207⟩,Z3563⟩,⟨⟨Z514,Z5006,Z514,Z514⟩,⟨Z1368,(R (R Z5559 u48 48) u112 112),Z1368,Z1368⟩,⟨(R u57 Z2518 57),(R Z7491 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3778⟩,⟨⟨Z646,(R (R (R (R Z5120 u48 48) u84 84) u96 96) u112 112),Z646,Z646⟩,⟨(R u65 Z1700 65),(R (R Z5723 u107 107) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2780 62),(R Z7769 u98 98),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4108⟩⟩,⟨⟨⟨Z141,(R (R Z4528 u48 48) u112 112),Z141,Z141⟩,⟨Z873,(R Z5301 u124 124),Z873,Z873⟩,⟨(R u7 Z1996 7),(R Z6795 u88 88),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3380⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4861 u48 48) u112 112),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5425,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2267 u48 48),(R Z7201 u119 119),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3608⟩,⟨⟨Z551,(R (R Z5037 u48 48) u112 112),Z551,Z551⟩,⟨Z1392,(R Z5592 u96 96),Z1392,Z1392⟩,⟨(R u52 Z2572 52),(R Z7588 u28 28),(R u52 Z2572 52),(R u52 Z2572 52)⟩,Z3835⟩,⟨⟨Z683,(R (R Z5148 u84 84) u107 107),Z683,Z683⟩,⟨Z1773,(R (R (R Z5754 u48 48) u107 107) u112 112),Z1773,Z1773⟩,(R u57 Z2944 57),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4276 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z740 71),(R (R Z5182 u84 84) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1827,(R (R (R (R Z5801 u48 48) u107 107) u112 112) u127 127),Z1827,Z1827⟩,(R u57 Z3022 57)⟩,⟨⟨Z267,(R (R Z4654 u48 48) u112 112),Z267,Z267⟩,⟨(R Z966 u84 84),(R (R Z5346 u90 90) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2099 57),Z6920,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3445⟩,⟨⟨Z440,(R (R Z4919 u84 84) u124 124),Z440,Z440⟩,⟨Z1196,(R (R (R Z5493 u48 48) u112 112) u127 127),Z1196,Z1196⟩,⟨Z2334,(R Z7264 u119 119),Z2334,Z2334⟩,Z3665⟩,⟨⟨Z584,(R Z5067 u84 84),Z584,Z584⟩,⟨(R Z1499 u125 125),(R (R Z5648 u96 96) u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u52 Z2668 52),(R (R Z7693 u28 28) u88 88),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4347,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z785,(R Z5241 u96 96),Z785,Z785⟩,⟨Z1899,(R Z5831 u127 127),Z1899,Z1899⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u7 Z304 7),Z4740,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1032,(R Z5377 u90 90),Z1032,Z1032⟩,⟨Z2161,Z7062,Z2161,Z2161⟩,Z3521⟩,⟨⟨(R Z487 u90 90),(R Z4947 u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u121 Z1280 121),(R Z5541 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2415,(R (R Z7445 u28 28) u98 98),Z2415,Z2415⟩,Z3729⟩,⟨⟨Z618,(R Z5096 u84 84),Z618,Z618⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R (R Z5691 u48 48) u112 112) u124 124),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2731,(R (R Z7741 u28 28) u98 98),Z2731,Z2731⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4473,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z843 65),(R Z5275 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1942,(R (R Z5862 u124 124) u127 127),Z1942,Z1942⟩,Z3337⟩,⟨⟨(R u71 Z330 71),(R (R Z4806 u48 48) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1076,(R (R (R (R Z5401 u48 48) u90 90) u112 112) u124 124),Z1076,Z1076⟩,⟨Z2215,(R Z7133 u28 28),Z2215,Z2215⟩,Z3569⟩,⟨⟨Z519,(R (R Z5014 u48 48) u112 112),Z519,Z519⟩,⟨Z1375,(R (R Z5567 u48 48) u112 112),Z1375,Z1375⟩,⟨(R u121 Z2541 121),(R (R Z7512 u28 28) u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3801⟩,⟨⟨Z651,(R Z5127 u84 84),Z651,Z651⟩,⟨(R Z1706 u98 98),(R (R Z5733 u48 48) u112 112),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u62 Z2792 62),Z7791,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4135 u84 84)⟩⟩,⟨⟨⟨Z165,(R (R Z4561 u48 48) u112 112),Z165,Z165⟩,⟨Z882,(R Z5308 u124 124),Z882,Z882⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z6829 u28 28) u88 88),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3386⟩,⟨⟨Z387,(R Z4871 u107 107),Z387,Z387⟩,⟨(R u7 Z1135 7),(R (R (R Z5436 u48 48) u96 96) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2292 u107 107) u124 124),Z7229,(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,Z3615⟩,⟨⟨Z559,Z5043,Z559,Z559⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R Z5608 u96 96) u107 107),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R Z7593 u28 28),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122)⟩,Z3854⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5153 u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1788,Z5762,Z1788,Z1788⟩,(R u57 Z2948 57),(R (R Z4188 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4287 u48 48) u90 90) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z748 71),(R Z5193 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u52 Z1834 52),(R (R Z5809 u107 107) u124 124),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u57 Z3032 57)⟩,⟨⟨Z272,(R (R Z4660 u48 48) u112 112),Z272,Z272⟩,⟨Z971,(R (R (R Z5351 u90 90) u96 96) u127 127),Z971,Z971⟩,⟨(R u121 Z2126 121),Z6940,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3452⟩,⟨⟨Z453,Z4927,Z453,Z453⟩,⟨(R Z1206 u56 56),(R Z5504 u124 124),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7277 u119 119),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3677⟩,⟨⟨Z588,(R (R (R Z5075 u84 84) u90 90) u96 96),Z588,Z588⟩,⟨Z1558,(R (R Z5665 u48 48) u112 112),Z1558,Z1558⟩,⟨(R u52 Z2675 52),(R (R Z7708 u88 88) u98 98),(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3884⟩⟩,⟨⟨⟨Z35,Z4384,Z35,Z35⟩,⟨(R (R Z808 u96 96) u112 112),(R Z5257 u127 127),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1905,(R (R Z5839 u48 48) u112 112),Z1905,Z1905⟩,(R Z3233 u64 64)⟩,⟨⟨(R u7 Z315 7),Z4747,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1051,(R (R (R (R Z5383 u48 48) u90 90) u107 107) u112 112),Z1051,Z1051⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7072 u28 28),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3528⟩,⟨⟨(R Z491 u90 90),Z4960,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5547,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7461 u98 98),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3737⟩,⟨⟨Z628,(R (R Z5106 u84 84) u107 107),Z628,Z628⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5703 u124 124),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2744,(R Z7750 u28 28),Z2744,Z2744⟩,Z4084⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4492,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z851 65),Z5287,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1949,(R Z6363 u28 28),Z1949,Z1949⟩,Z3352⟩,⟨⟨(R u7 Z335 7),Z4822,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1088,(R (R Z5406 u90 90) u124 124),Z1088,Z1088⟩,⟨Z2246,(R Z7162 u119 119),Z2246,Z2246⟩,Z3575⟩,⟨⟨Z540,(R Z5019 u124 124),Z540,Z540⟩,⟨Z1381,Z5572,Z1381,Z1381⟩,⟨(R u121 Z2548 121),(R Z7525 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3808⟩,⟨⟨Z657,(R Z5132 u84 84),Z657,Z657⟩,⟨Z1724,Z5739,Z1724,Z1724⟩,⟨Z2843,(R (R Z7814 u98 98) u119 119),Z2843,Z2843⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4567,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5315 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z2057 104),(R Z6844 u28 28),(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z3413⟩,⟨⟨(R u1 Z396 1),(R (R Z4884 u48 48) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1145 7),(R Z5452 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2296,(R Z7241 u88 88),Z2296,Z2296⟩,Z3632⟩,⟨⟨(R Z570 u28 28),(R Z5049 u124 124),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1469 u30 30),(R (R Z5616 u96 96) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2613,Z7601,Z2613,Z2613⟩,Z3861⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1794,(R (R (R Z5772 u48 48) u112 112) u124 124),Z1794,Z1794⟩,(R u121 Z2961 121),Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4300 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z758,(R Z5204 u90 90),Z758,Z758⟩,⟨(R u104 Z1862 104),(R (R Z5818 u48 48) u112 112),(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z290,(R (R (R Z4668 u48 48) u112 112) u124 124),Z290,Z290⟩,⟨(R u52 Z977 52),(R (R (R Z5366 u48 48) u90 90) u112 112),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z2141,(R Z6961 u28 28),Z2141,Z2141⟩,Z3470⟩,⟨⟨Z462,Z4932,Z462,Z462⟩,⟨(R u57 Z1244 57),(R (R Z5519 u96 96) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 Z2356 62),Z7301,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3713⟩,⟨⟨Z592,(R (R Z5083 u84 84) u90 90),Z592,Z592⟩,⟨Z1566,(R Z5670 u124 124),Z1566,Z1566⟩,⟨(R u52 Z2682 52),(R Z7727 u88 88),(R u52 Z2682 52),(R u52 Z2682 52)⟩,Z4008⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4404,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z814 1),Z5262,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1919,(R (R (R Z5846 u48 48) u112 112) u127 127),Z1919,Z1919⟩,Z3318⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4761 u48 48) u84 84) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1058,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1058,Z1058⟩,⟨Z2194,(R Z7081 u119 119),Z2194,Z2194⟩,Z3546⟩,⟨⟨Z499,(R (R Z4989 u96 96) u124 124),Z499,Z499⟩,⟨Z1353,(R (R (R Z5552 u48 48) u107 107) u112 112),Z1353,Z1353⟩,⟨Z2507,(R Z7473 u119 119),Z2507,Z2507⟩,Z3754⟩,⟨⟨Z635,(R (R Z5113 u84 84) u124 124),Z635,Z635⟩,⟨(R u1 Z1666 1),Z5712,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),(R Z7756 u28 28),(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,(R (R Z4096 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4506 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z859,(R (R Z5294 u48 48) u112 112),Z859,Z859⟩,⟨(R u7 Z1990 7),(R Z6738 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3372⟩,⟨⟨(R u7 Z340 7),(R (R Z4842 u48 48) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1102 u30 30),(R (R Z5414 u90 90) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2258,Z7193,Z2258,Z2258⟩,Z3593⟩,⟨⟨Z546,(R (R Z5027 u107 107) u124 124),Z546,Z546⟩,⟨Z1388,(R Z5580 u127 127),Z1388,Z1388⟩,⟨(R u52 Z2561 52),Z7561,(R u52 Z2561 52),(R u52 Z2561 52)⟩,Z3824⟩,⟨⟨(R Z675 u30 30),(R (R Z5139 u84 84) u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1734,(R Z5746 u127 127),Z1734,Z1734⟩,⟨(R u57 Z2939 57),(R Z7831 u119 119),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4159 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4613 u107 107) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5328 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z2069 104),(R Z6859 u98 98),(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z3424⟩,⟨⟨(R u65 Z421 65),(R Z4904 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),(R (R (R Z5474 u48 48) u107 107) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2304,(R (R Z7249 u28 28) u98 98),Z2304,Z2304⟩,Z3642⟩,⟨⟨Z576,(R (R Z5057 u84 84) u90 90),Z576,Z576⟩,⟨Z1484,(R (R (R Z5632 u48 48) u96 96) u112 112),Z1484,Z1484⟩,⟨Z2630,(R Z7631 u119 119),Z2630,Z2630⟩,Z3868⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5172 u48 48) u84 84) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1815 u107 107),(R Z5777 u124 124),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4227 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4266 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z733 71),(R Z5178 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u52 Z1821 52),(R (R (R Z5797 u48 48) u107 107) u112 112),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4650 u48 48) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z958,(R (R Z5338 u90 90) u124 124),Z958,Z958⟩,⟨(R u57 Z2086 57),Z6895,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3437⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4914 u48 48) u84 84) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1187,(R (R Z5489 u48 48) u112 112),Z1187,Z1187⟩,⟨Z2320,Z7259,Z2320,Z2320⟩,Z3651⟩,⟨⟨Z581,(R (R Z5064 u84 84) u107 107),Z581,Z581⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5638 u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2662 u116 116) u119 119),(R Z7684 u119 119),(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4332,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z780 u48 48),Z5230,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1894,Z5824,Z1894,Z1894⟩,(R u62 Z3182 62)⟩,⟨⟨Z295,Z4696,Z295,Z295⟩,⟨(R u52 Z989 52),(R (R Z5373 u90 90) u107 107),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2157,(R Z7043 u28 28),Z2157,Z2157⟩,Z3505⟩,⟨⟨Z479,(R Z4942 u90 90),Z479,Z479⟩,⟨(R u121 Z1276 121),(R (R Z5535 u48 48) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2401,(R Z7413 u28 28),Z2401,Z2401⟩,Z3722⟩,⟨⟨Z599,(R (R Z5089 u84 84) u96 96),Z599,Z599⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5687 u48 48) u112 112),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2722,(R Z7737 u28 28),Z2722,Z2722⟩,Z4036⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4444 u48 48) u96 96) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z825 1),(R (R Z5270 u48 48) u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1924,(R Z5856 u127 127),Z1924,Z1924⟩,Z3327⟩,⟨⟨(R u71 Z327 71),(R Z4794 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1072,(R (R (R Z5397 u48 48) u90 90) u112 112),Z1072,Z1072⟩,⟨Z2210,(R (R Z7127 u88 88) u119 119),Z2210,Z2210⟩,Z3564⟩,⟨⟨Z515,Z5007,Z515,Z515⟩,⟨Z1369,Z5560,Z1369,Z1369⟩,⟨(R u57 Z2524 57),(R Z7502 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3780⟩,⟨⟨Z647,(R (R Z5121 u84 84) u96 96),Z647,Z647⟩,⟨(R u65 Z1701 65),(R (R Z5725 u48 48) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2781 62),(R Z7772 u98 98),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨Z162,Z4531,Z162,Z162⟩,⟨Z875,(R Z5302 u127 127),Z875,Z875⟩,⟨(R u7 Z1997 7),(R Z6796 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3382⟩,⟨⟨(R u71 Z365 71),Z4863,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z5426,(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨Z2283,(R Z7205 u28 28),Z2283,Z2283⟩,Z3610⟩,⟨⟨Z553,(R (R Z5038 u48 48) u112 112),Z553,Z553⟩,⟨Z1393,(R Z5598 u96 96),Z1393,Z1393⟩,⟨(R u52 Z2573 52),(R (R Z7589 u28 28) u98 98),(R u52 Z2573 52),(R u52 Z2573 52)⟩,Z3837⟩,⟨⟨Z689,(R (R (R Z5150 u48 48) u84 84) u112 112),Z689,Z689⟩,⟨Z1779,(R Z5757 u107 107),Z1779,Z1779⟩,(R u57 Z2945 57),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4283 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z742 71),(R (R Z5185 u84 84) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u52 Z1828 52),(R Z5802 u107 107),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u57 Z3029 57)⟩,⟨⟨Z268,(R (R Z4655 u48 48) u112 112),Z268,Z268⟩,⟨(R Z967 u84 84),(R (R Z5347 u90 90) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2115 121),Z6926,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3446⟩,⟨⟨Z443,(R Z4921 u90 90),Z443,Z443⟩,⟨Z1199,Z5494,Z1199,Z1199⟩,⟨Z2336,(R Z7266 u98 98),Z2336,Z2336⟩,Z3668⟩,⟨⟨Z585,(R Z5069 u84 84),Z585,Z585⟩,⟨Z1553,(R (R (R Z5652 u96 96) u124 124) u127 127),Z1553,Z1553⟩,⟨(R u52 Z2669 52),(R (R Z7694 u28 28) u88 88),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4367 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z795,(R (R Z5245 u96 96) u124 124),Z795,Z795⟩,⟨Z1900,(R Z5833 u124 124),Z1900,Z1900⟩,Z3228⟩,⟨⟨(R u7 Z306 7),Z4743,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1046,(R Z5378 u90 90),Z1046,Z1046⟩,⟨Z2162,Z7064,Z2162,Z2162⟩,Z3522⟩,⟨⟨Z488,(R Z4948 u90 90),Z488,Z488⟩,⟨(R Z1282 u90 90),(R Z5542 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2418,(R Z7449 u28 28),Z2418,Z2418⟩,Z3732⟩,⟨⟨Z620,(R (R Z5100 u84 84) u124 124),Z620,Z620⟩,⟨(R Z1605 u127 127),(R (R (R Z5692 u48 48) u112 112) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2735,(R (R Z7744 u28 28) u98 98),Z2735,Z2735⟩,Z4067⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4480 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5278 u48 48) u107 107) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1943,(R Z5865 u127 127),Z1943,Z1943⟩,Z3339⟩,⟨⟨(R u71 Z331 71),(R Z4812 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1077,(R (R (R (R Z5402 u48 48) u90 90) u112 112) u127 127),Z1077,Z1077⟩,⟨Z2242,(R Z7134 u28 28),Z2242,Z2242⟩,Z3570⟩,⟨⟨Z522,Z5015,Z522,Z522⟩,⟨Z1376,(R (R Z5568 u48 48) u112 112),Z1376,Z1376⟩,⟨(R u121 Z2542 121),(R Z7516 u88 88),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3803⟩,⟨⟨Z652,(R Z5128 u84 84),Z652,Z652⟩,⟨Z1718,(R (R Z5734 u48 48) u112 112),Z1718,Z1718⟩,⟨Z2836,(R Z7793 u119 119),Z2836,Z2836⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨Z182,(R (R Z4562 u48 48) u112 112),Z182,Z182⟩,⟨Z897,(R Z5309 u127 127),Z897,Z897⟩,⟨(R u71 Z2016 71),(R Z6839 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3388⟩,⟨⟨(R u1 Z389 1),(R (R Z4874 u107 107) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1137 7),(R Z5438 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),Z7231,(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,Z3616⟩,⟨⟨Z561,(R Z5045 u124 124),Z561,Z561⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R Z5610 u48 48) u96 96) u112 112),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7594 u28 28),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3858⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5155 u84 84) u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1789,(R (R Z5768 u48 48) u112 112),Z1789,Z1789⟩,(R u121 Z2955 121),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4288 u48 48) u90 90) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z749 71),(R Z5197 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u52 Z1838 52),(R (R Z5812 u107 107) u124 124),(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u57 Z3034 57)⟩,⟨⟨Z287,(R (R (R Z4665 u48 48) u112 112) u124 124),Z287,Z287⟩,⟨Z973,(R (R (R Z5356 u48 48) u90 90) u112 112),Z973,Z973⟩,⟨(R u121 Z2128 121),(R Z6949 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3456⟩,⟨⟨Z456,(R Z4928 u107 107),Z456,Z456⟩,⟨Z1235,(R (R Z5508 u124 124) u127 127),Z1235,Z1235⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7289 u119 119),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3707⟩,⟨⟨Z589,(R (R Z5077 u84 84) u90 90),Z589,Z589⟩,⟨Z1559,Z5666,Z1559,Z1559⟩,⟨(R u52 Z2676 52),(R (R (R Z7711 u88 88) u98 98) u119 119),(R u52 Z2676 52),(R u52 Z2676 52)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4391,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z809 u96 96) u112 112),Z5258,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1908,(R (R (R Z5841 u48 48) u112 112) u124 124),Z1908,Z1908⟩,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z317 7),(R Z4756 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1053,(R (R Z5384 u90 90) u107 107),Z1053,Z1053⟩,⟨(R (R Z2186 u98 98) u122 122),Z7075,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,Z3531⟩,⟨⟨(R Z492 u90 90),(R (R Z4972 u48 48) u112 112),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R Z1312 u28 28),(R Z5549 u124 124),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7464 u98 98),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3739⟩,⟨⟨Z629,(R (R (R Z5108 u48 48) u84 84) u112 112),Z629,Z629⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5707 u124 124) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2745,(R Z7751 u28 28),Z2745,Z2745⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4494,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z853 65),Z5288,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1954 104),(R Z6409 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3353⟩,⟨⟨(R u7 Z336 7),(R Z4825 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1097 u30 30),(R (R Z5407 u90 90) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2250,(R Z7171 u119 119),Z2250,Z2250⟩,Z3579⟩,⟨⟨(R Z541 u107 107),(R (R (R Z5022 u48 48) u107 107) u112 112),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1384,Z5573,Z1384,Z1384⟩,⟨(R u121 Z2550 121),(R Z7528 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3809⟩,⟨⟨Z663,(R Z5133 u84 84),Z663,Z663⟩,⟨Z1726,(R Z5741 u124 124),Z1726,Z1726⟩,⟨(R Z2848 u56 56),(R Z7822 u119 119),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4568,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z913 u84 84),(R (R (R Z5320 u48 48) u90 90) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z6845 u28 28),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,Z3415⟩,⟨⟨(R u1 Z398 1),(R (R Z4885 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),(R (R Z5457 u48 48) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2297,(R Z7242 u88 88),Z2297,Z2297⟩,Z3633⟩,⟨⟨Z573,(R Z5052 u124 124),Z573,Z573⟩,⟨(R Z1470 u30 30),(R (R (R (R Z5618 u48 48) u96 96) u107 107) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u52 Z2619 52),Z7612,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3863⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1797,(R (R (R Z5773 u48 48) u112 112) u127 127),Z1797,Z1797⟩,(R u121 Z2962 121),Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4308 u90 90) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z761,(R (R Z5206 u90 90) u124 124),Z761,Z761⟩,⟨(R (R Z1868 u98 98) u116 116),(R (R Z5819 u48 48) u112 112),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z291,(R (R (R Z4669 u48 48) u112 112) u127 127),Z291,Z291⟩,⟨(R u52 Z980 52),(R Z5367 u90 90),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2147,Z6978,Z2147,Z2147⟩,Z3471⟩,⟨⟨Z467,Z4933,Z467,Z467⟩,⟨(R u57 Z1245 57),Z5522,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2358 62),(R Z7322 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3715⟩,⟨⟨Z595,(R (R Z5084 u84 84) u90 90),Z595,Z595⟩,⟨Z1571,(R (R (R Z5673 u48 48) u107 107) u112 112),Z1571,Z1571⟩,⟨(R u52 Z2686 52),(R (R Z7729 u88 88) u119 119),(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z4012⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4407,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z817 1),Z5263,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1920,(R (R (R Z5848 u48 48) u112 112) u124 124),Z1920,Z1920⟩,Z3319⟩,⟨⟨(R u71 Z322 71),(R Z4762 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1060,(R (R (R Z5390 u48 48) u90 90) u112 112),Z1060,Z1060⟩,⟨Z2196,(R Z7085 u28 28),Z2196,Z2196⟩,Z3547⟩,⟨⟨Z503,(R (R Z4995 u48 48) u112 112),Z503,Z503⟩,⟨(R Z1363 u28 28),(R Z5553 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2509 57),Z7483,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3756⟩,⟨⟨Z637,(R (R Z5114 u84 84) u127 127),Z637,Z637⟩,⟨(R u1 Z1672 1),Z5713,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),(R Z7763 u28 28),(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,Z4099⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4515,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z864,(R (R (R Z5296 u48 48) u112 112) u124 124),Z864,Z864⟩,⟨(R u7 Z1992 7),(R Z6754 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3373⟩,⟨⟨(R u7 Z342 7),Z4849,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1108,(R (R (R Z5417 u90 90) u124 124) u127 127),Z1108,Z1108⟩,⟨Z2262,Z7195,Z2262,Z2262⟩,Z3594⟩,⟨⟨Z547,(R (R Z5029 u48 48) u112 112),Z547,Z547⟩,⟨Z1389,(R Z5582 u124 124),Z1389,Z1389⟩,⟨(R u52 Z2563 52),(R Z7563 u119 119),(R u52 Z2563 52),(R u52 Z2563 52)⟩,Z3825⟩,⟨⟨(R Z677 u30 30),(R (R (R Z5141 u48 48) u84 84) u112 112),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1735,(R Z5748 u124 124),Z1735,Z1735⟩,⟨(R u57 Z2940 57),Z7837,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4161 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4616 u107 107) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z917,(R (R (R Z5333 u48 48) u90 90) u112 112),Z917,Z917⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6865,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,Z3425⟩,⟨⟨(R u65 Z422 65),(R (R Z4905 u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),(R Z5475 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2310,(R Z7253 u28 28),Z2310,Z2310⟩,Z3644⟩,⟨⟨Z577,(R Z5058 u84 84),Z577,Z577⟩,⟨Z1485,(R (R (R Z5633 u48 48) u96 96) u112 112),Z1485,Z1485⟩,⟨Z2655,(R Z7639 u88 88),Z2655,Z2655⟩,Z3873⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5173 u48 48) u84 84) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1816 u107 107),(R Z5785 u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u62 (R u57 Z2970 57) 62),Z4231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4271 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z736 71),(R Z5179 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1822,(R (R (R Z5798 u48 48) u107 107) u112 112),Z1822,Z1822⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4651 u48 48) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z961,(R (R Z5340 u90 90) u96 96),Z961,Z961⟩,⟨(R u57 Z2089 57),Z6897,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3441⟩,⟨⟨(R u65 Z431 65),(R Z4915 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1193,(R (R Z5490 u48 48) u112 112),Z1193,Z1193⟩,⟨Z2321,Z7261,Z2321,Z2321⟩,Z3661⟩,⟨⟨Z582,(R Z5065 u84 84),Z582,Z582⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5642 u96 96) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2664 u116 116) u119 119),(R (R Z7688 u28 28) u88 88),(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4339,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z782 u48 48),(R Z5233 u124 124),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1897,(R Z5827 u127 127),Z1897,Z1897⟩,(R u62 Z3189 62)⟩,⟨⟨Z296,(R Z4708 u127 127),Z296,Z296⟩,⟨Z1023,(R (R (R Z5375 u48 48) u90 90) u112 112),Z1023,Z1023⟩,⟨Z2159,Z7044,Z2159,Z2159⟩,Z3506⟩,⟨⟨Z481,(R (R (R Z4945 u48 48) u90 90) u112 112),Z481,Z481⟩,⟨(R u121 Z1277 121),Z5538,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2412,(R (R Z7434 u28 28) u88 88),Z2412,Z2412⟩,Z3725⟩,⟨⟨Z609,(R Z5091 u84 84),Z609,Z609⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5688 u48 48) u112 112),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2723,(R Z7738 u28 28),Z2723,Z2723⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4448 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z827 1),Z5271,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1930,(R Z5858 u124 124),Z1930,Z1930⟩,Z3328⟩,⟨⟨(R u71 Z328 71),Z4799,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1074,(R (R (R Z5398 u48 48) u90 90) u112 112),Z1074,Z1074⟩,⟨Z2212,(R Z7128 u28 28),Z2212,Z2212⟩,Z3566⟩,⟨⟨Z517,Z5008,Z517,Z517⟩,⟨Z1372,(R Z5565 u127 127),Z1372,Z1372⟩,⟨(R u121 Z2535 121),Z7506,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3794⟩,⟨⟨Z649,(R (R (R Z5125 u84 84) u96 96) u124 124),Z649,Z649⟩,⟨(R u65 Z1703 65),Z5728,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2789 62),(R (R Z7775 u98 98) u119 119),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨Z163,Z4532,Z163,Z163⟩,⟨Z877,Z5303,Z877,Z877⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6807 u88 88),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3384⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R (R Z4869 u48 48) u107 107) u112 112),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1129,(R Z5429 u124 124),Z1129,Z1129⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R Z7217 u28 28),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,Z3613⟩,⟨⟨Z555,(R (R (R Z5040 u48 48) u112 112) u124 124),Z555,Z555⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R Z5601 u48 48) u96 96) u112 112),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u52 Z2576 52),(R Z7590 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3840⟩,⟨⟨(R Z700 u110 110),(R Z5151 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1782,(R (R Z5760 u107 107) u127 127),Z1782,Z1782⟩,(R u57 Z2946 57),(R Z4176 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4285 u48 48) u90 90) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z745 71),(R (R Z5186 u84 84) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u52 Z1832 52),(R Z5803 u107 107),(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R u57 Z3030 57)⟩,⟨⟨Z269,(R (R Z4658 u48 48) u112 112),Z269,Z269⟩,⟨(R Z968 u84 84),(R (R Z5348 u90 90) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2117 121),Z6934,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3447⟩,⟨⟨Z450,Z4923,Z450,Z450⟩,⟨Z1203,(R Z5498 u127 127),Z1203,Z1203⟩,⟨Z2339,(R Z7269 u98 98),Z2339,Z2339⟩,Z3672⟩,⟨⟨Z586,(R (R Z5071 u84 84) u124 124),Z586,Z586⟩,⟨Z1554,(R (R Z5656 u48 48) u112 112),Z1554,Z1554⟩,⟨(R u52 Z2670 52),(R Z7701 u88 88),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4379,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z806 u112 112),(R (R Z5251 u48 48) u112 112),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1902,(R Z5834 u127 127),Z1902,Z1902⟩,Z3231⟩,⟨⟨(R u7 Z309 7),(R (R Z4744 u48 48) u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1049,(R (R Z5380 u90 90) u124 124),Z1049,Z1049⟩,⟨Z2166,(R Z7067 u119 119),Z2166,Z2166⟩,Z3525⟩,⟨⟨(R Z489 u90 90),(R (R Z4950 u90 90) u124 124),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1296,(R (R Z5544 u48 48) u112 112),Z1296,Z1296⟩,⟨(R Z2423 u48 48),(R Z7450 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3733⟩,⟨⟨Z621,(R (R Z5101 u84 84) u127 127),Z621,Z621⟩,⟨Z1614,(R Z5696 u124 124),Z1614,Z1614⟩,⟨Z2740,(R (R Z7745 u28 28) u98 98),Z2740,Z2740⟩,Z4079⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4486 u48 48) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z847 65),(R (R Z5283 u107 107) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1945 u40 40),(R (R Z5868 u124 124) u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z3341⟩,⟨⟨(R u71 Z332 71),(R Z4813 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1079,(R Z5403 u90 90),Z1079,Z1079⟩,⟨Z2244,(R (R Z7136 u28 28) u119 119),Z2244,Z2244⟩,Z3572⟩,⟨⟨Z525,Z5016,Z525,Z525⟩,⟨Z1378,(R (R (R Z5570 u48 48) u112 112) u124 124),Z1378,Z1378⟩,⟨(R u121 Z2544 121),(R Z7518 u88 88),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3805⟩,⟨⟨Z653,(R (R Z5129 u84 84) u107 107),Z653,Z653⟩,⟨Z1720,(R (R (R Z5736 u48 48) u112 112) u124 124),Z1720,Z1720⟩,⟨Z2839,(R Z7799 u98 98),Z2839,Z2839⟩,(R (R Z4140 u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4563 u48 48) u112 112),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z909,(R (R Z5312 u124 124) u127 127),Z909,Z909⟩,⟨(R u71 Z2018 71),(R (R Z6840 u28 28) u98 98),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3390⟩,⟨⟨(R u1 Z392 1),(R (R Z4876 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1139 7),(R (R Z5441 u96 96) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2294 u112 112) u124 124),Z7232,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3619⟩,⟨⟨Z564,(R Z5046 u127 127),Z564,Z564⟩,⟨Z1447,(R Z5611 u96 96),Z1447,Z1447⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R Z7596 u28 28) u119 119),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,Z3859⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R (R Z5158 u48 48) u84 84) u107 107) u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1790,(R (R Z5769 u48 48) u112 112),Z1790,Z1790⟩,(R u121 Z2956 121),Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4291 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z751 71),(R (R (R Z5201 u48 48) u90 90) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 Z1849 104),(R (R (R Z5816 u107 107) u124 124) u127 127),(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u121 Z3059 121)⟩,⟨⟨Z288,(R (R (R Z4666 u48 48) u112 112) u124 124),Z288,Z288⟩,⟨(R u52 Z974 52),(R Z5363 u90 90),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R Z2131 u107 107),Z6953,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3458⟩,⟨⟨Z459,(R (R Z4930 u48 48) u112 112),Z459,Z459⟩,⟨(R u57 Z1239 57),(R (R (R Z5514 u48 48) u96 96) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7291 u119 119),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3708⟩,⟨⟨Z590,(R (R (R (R Z5081 u48 48) u84 84) u90 90) u112 112),Z590,Z590⟩,⟨Z1560,Z5667,Z1560,Z1560⟩,⟨(R u52 Z2680 52),(R Z7714 u88 88),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3976⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4399,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z810 u96 96) u112 112),Z5260,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1911,(R (R (R Z5842 u48 48) u112 112) u127 127),Z1911,Z1911⟩,(R Z3235 u64 64)⟩,⟨⟨(R u71 Z318 71),(R Z4757 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1054,(R (R Z5386 u90 90) u107 107),Z1054,Z1054⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z7076,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,Z3534⟩,⟨⟨Z493,(R Z4977 u124 124),Z493,Z493⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5550 u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2451 u112 112) u127 127),(R (R Z7467 u98 98) u119 119),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3741⟩,⟨⟨Z631,(R Z5109 u84 84),Z631,Z631⟩,⟨Z1659,(R (R Z5710 u48 48) u112 112),Z1659,Z1659⟩,⟨Z2764,(R (R Z7753 u28 28) u119 119),Z2764,Z2764⟩,Z4092⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4496,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z854 65),(R (R Z5292 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z6411 u28 28),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,Z3355⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4831 u48 48) u96 96) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1098 u30 30),(R (R Z5411 u90 90) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2252,Z7190,Z2252,Z2252⟩,Z3589⟩,⟨⟨(R Z543 u107 107),(R Z5023 u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1386,(R Z5576 u127 127),Z1386,Z1386⟩,⟨(R u121 Z2551 121),(R (R Z7530 u28 28) u119 119),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3818⟩,⟨⟨Z665,(R (R Z5136 u84 84) u124 124),Z665,Z665⟩,⟨Z1729,(R Z5742 u127 127),Z1729,Z1729⟩,⟨(R Z2850 u56 56),Z7827,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4148 u84 84)⟩⟩,⟨⟨⟨Z194,Z4572,Z194,Z194⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5321 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6852,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,Z3420⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4887 u48 48) u112 112) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),Z5458,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2299,(R Z7245 u88 88),Z2299,Z2299⟩,Z3635⟩,⟨⟨Z574,(R Z5053 u127 127),Z574,Z574⟩,⟨(R Z1471 u30 30),(R (R Z5619 u96 96) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u52 Z2620 52),Z7615,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3864⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5165 u48 48) u84 84) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1803,Z5774,Z1803,Z1803⟩,(R u121 Z2963 121),Z4223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4311 u90 90) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z770,(R (R Z5215 u48 48) u112 112),Z770,Z770⟩,⟨Z1871,(R (R (R Z5821 u48 48) u112 112) u124 124),Z1871,Z1871⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z292,Z4676,Z292,Z292⟩,⟨Z982,(R Z5369 u90 90),Z982,Z982⟩,⟨Z2149,(R Z6988 u88 88),Z2149,Z2149⟩,Z3472⟩,⟨⟨Z470,(R Z4935 u124 124),Z470,Z470⟩,⟨(R u57 Z1248 57),(R Z5523 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2365 62),(R Z7358 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3716⟩,⟨⟨Z596,(R (R (R Z5086 u84 84) u90 90) u124 124),Z596,Z596⟩,⟨Z1579,(R Z5674 u107 107),Z1579,Z1579⟩,⟨(R (R u52 Z2691 52) u56 56),(R (R Z7733 u28 28) u98 98),(R (R u52 Z2691 52) u56 56),(R (R u52 Z2691 52) u56 56)⟩,Z4020⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4416 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z819 1),Z5264,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1921,(R (R (R Z5849 u48 48) u112 112) u127 127),Z1921,Z1921⟩,Z3321⟩,⟨⟨(R u71 Z324 71),Z4770,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1064,(R Z5391 u90 90),Z1064,Z1064⟩,⟨Z2198,(R Z7097 u28 28),Z2198,Z2198⟩,Z3548⟩,⟨⟨Z509,Z5002,Z509,Z509⟩,⟨(R Z1364 u28 28),(R (R Z5557 u107 107) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2512 57),(R Z7485 u119 119),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3763⟩,⟨⟨Z641,(R (R Z5115 u84 84) u96 96),Z641,Z641⟩,⟨(R u1 Z1675 1),(R Z5715 u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7765 u28 28) u119 119),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4100⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4523,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z866,(R (R (R Z5297 u48 48) u112 112) u127 127),Z866,Z866⟩,⟨(R u7 Z1993 7),(R Z6783 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3375⟩,⟨⟨(R u71 Z361 71),(R (R Z4852 u48 48) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z5418 u96 96),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R Z2264 u48 48),Z7196,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3595⟩,⟨⟨Z548,Z5030,Z548,Z548⟩,⟨Z1390,(R Z5583 u127 127),Z1390,Z1390⟩,⟨(R u52 Z2564 52),(R Z7568 u28 28),(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3830⟩,⟨⟨Z679,(R Z5142 u84 84),Z679,Z679⟩,⟨Z1736,(R Z5749 u127 127),Z1736,Z1736⟩,⟨(R u57 Z2941 57),(R Z7850 u119 119),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4162 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4623 u48 48) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z926,(R Z5334 u90 90),Z926,Z926⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6878,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,Z3427⟩,⟨⟨(R u65 Z424 65),(R Z4906 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),(R (R Z5479 u107 107) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2313,(R Z7254 u28 28),Z2313,Z2313⟩,Z3645⟩,⟨⟨Z578,(R Z5059 u84 84),Z578,Z578⟩,⟨Z1487,(R (R (R Z5634 u48 48) u96 96) u112 112),Z1487,Z1487⟩,⟨Z2659,(R Z7648 u28 28),Z2659,Z2659⟩,Z3874⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5174 u48 48) u84 84) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1817 u107 107),(R (R Z5788 u124 124) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u62 (R u57 Z2971 57) 62),Z4232⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4275 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z739 71),(R (R Z5181 u84 84) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u52 Z1826 52),(R (R (R (R Z5800 u48 48) u107 107) u112 112) u124 124),(R u52 Z1826 52),(R u52 Z1826 52)⟩,(R u57 Z3021 57)⟩,⟨⟨Z247,(R (R Z4652 u48 48) u112 112),Z247,Z247⟩,⟨(R Z964 u84 84),(R (R (R (R Z5345 u48 48) u90 90) u96 96) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2095 57),(R Z6900 u119 119),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3443⟩,⟨⟨Z436,(R Z4917 u84 84),Z436,Z436⟩,⟨Z1194,(R (R (R Z5492 u48 48) u112 112) u124 124),Z1194,Z1194⟩,⟨Z2332,Z7262,Z2332,Z2332⟩,Z3663⟩,⟨⟨Z583,(R (R (R Z5066 u48 48) u84 84) u112 112),Z583,Z583⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5646 u96 96) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2665 u119 119),(R (R (R Z7689 u28 28) u88 88) u98 98),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4343 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z783 u48 48),(R (R (R Z5240 u48 48) u96 96) u112 112),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1898,Z5828,Z1898,Z1898⟩,(R u62 Z3191 62)⟩,⟨⟨Z297,(R (R Z4732 u124 124) u127 127),Z297,Z297⟩,⟨Z1025,(R Z5376 u90 90),Z1025,Z1025⟩,⟨Z2160,Z7056,Z2160,Z2160⟩,Z3519⟩,⟨⟨Z484,(R Z4946 u90 90),Z484,Z484⟩,⟨(R u121 Z1279 121),(R Z5540 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2413,(R (R Z7443 u88 88) u119 119),Z2413,Z2413⟩,Z3727⟩,⟨⟨Z615,(R (R (R Z5095 u48 48) u84 84) u112 112),Z615,Z615⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5689 u48 48) u112 112),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2729,(R (R Z7740 u28 28) u119 119),Z2729,Z2729⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4452 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z840 65),Z5273,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,(R Z5859 u127 127),Z1931,Z1931⟩,Z3333⟩,⟨⟨(R u71 Z329 71),(R Z4800 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1075,(R (R (R Z5399 u48 48) u90 90) u112 112),Z1075,Z1075⟩,⟨Z2213,(R (R Z7129 u28 28) u98 98),Z2213,Z2213⟩,Z3568⟩,⟨⟨Z518,(R Z5010 u124 124),Z518,Z518⟩,⟨Z1374,(R (R Z5566 u48 48) u112 112),Z1374,Z1374⟩,⟨(R u121 Z2538 121),Z7508,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3800⟩,⟨⟨Z650,(R (R (R Z5126 u84 84) u96 96) u127 127),Z650,Z650⟩,⟨(R u65 Z1704 65),(R (R Z5732 u48 48) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2790 62),(R Z7781 u119 119),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨Z164,Z4536,Z164,Z164⟩,⟨Z879,(R Z5305 u124 124),Z879,Z879⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6808 u28 28),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3385⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4870 u107 107),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u7 Z1132 7),(R (R Z5434 u96 96) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R Z7227 u88 88),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,Z3614⟩,⟨⟨Z557,(R (R (R Z5041 u48 48) u112 112) u127 127),Z557,Z557⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R Z5604 u96 96),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨Z2585,(R Z7591 u28 28),Z2585,Z2585⟩,Z3841⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5152 u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1787,(R (R Z5761 u48 48) u112 112),Z1787,Z1787⟩,(R u57 Z2947 57),(R (R Z4187 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4286 u48 48) u90 90) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z746 71),(R (R (R Z5192 u84 84) u124 124) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1833,(R (R Z5806 u107 107) u127 127),Z1833,Z1833⟩,(R u57 Z3031 57)⟩,⟨⟨Z270,(R (R Z4659 u48 48) u112 112),Z270,Z270⟩,⟨Z969,(R (R (R Z5350 u90 90) u96 96) u124 124),Z969,Z969⟩,⟨(R u121 Z2119 121),(R Z6936 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3451⟩,⟨⟨Z452,Z4926,Z452,Z452⟩,⟨(R Z1205 u56 56),(R Z5502 u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7275,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3675⟩,⟨⟨Z587,(R (R Z5073 u84 84) u90 90),Z587,Z587⟩,⟨Z1557,(R Z5661 u124 124),Z1557,Z1557⟩,⟨(R u52 Z2674 52),(R (R Z7705 u88 88) u98 98),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4383,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z807 u96 96) u112 112),(R Z5256 u124 124),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1903,(R (R Z5838 u48 48) u112 112),Z1903,Z1903⟩,(R Z3232 u64 64)⟩,⟨⟨(R u7 Z310 7),Z4746,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1050,(R (R Z5381 u90 90) u127 127),Z1050,Z1050⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),Z7070,(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,Z3527⟩,⟨⟨(R Z490 u90 90),(R (R Z4959 u48 48) u112 112),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5545,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z7454,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3735⟩,⟨⟨Z623,(R (R Z5102 u84 84) u96 96),Z623,Z623⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5700 u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2741,(R (R (R Z7747 u28 28) u98 98) u119 119),Z2741,Z2741⟩,Z4080⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4488 u48 48) u112 112),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u65 Z849 65),(R (R Z5285 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1948 u40 40),(R (R Z5871 u124 124) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3351⟩,⟨⟨(R u71 Z333 71),(R (R Z4819 u48 48) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1082,(R Z5404 u90 90),Z1082,Z1082⟩,⟨Z2245,Z7155,Z2245,Z2245⟩,Z3574⟩,⟨⟨Z531,Z5017,Z531,Z531⟩,⟨Z1379,(R (R (R Z5571 u48 48) u112 112) u127 127),Z1379,Z1379⟩,⟨(R u121 Z2547 121),(R Z7522 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3806⟩,⟨⟨Z654,(R (R (R Z5131 u48 48) u84 84) u112 112),Z654,Z654⟩,⟨Z1723,(R (R (R Z5737 u48 48) u112 112) u127 127),Z1723,Z1723⟩,⟨Z2842,(R Z7812 u98 98),Z2842,Z2842⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨Z189,(R (R Z4564 u48 48) u112 112),Z189,Z189⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5314 u90 90) u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R Z6841 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3412⟩,⟨⟨(R u1 Z395 1),(R (R Z4883 u48 48) u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1143 7),(R (R Z5447 u48 48) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2295,Z7235,Z2295,Z2295⟩,Z3620⟩,⟨⟨(R Z569 u28 28),Z5047,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1461,(R (R Z5615 u96 96) u124 124),Z1461,Z1461⟩,⟨(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),Z7599,(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122)⟩,Z3860⟩,⟨⟨Z705,(R (R Z5159 u84 84) u107 107),Z705,Z705⟩,⟨Z1791,(R (R Z5770 u48 48) u112 112),Z1791,Z1791⟩,(R u121 Z2957 121),Z4199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4292 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z754,(R Z5202 u90 90),Z754,Z754⟩,⟨(R u104 Z1851 104),(R (R Z5817 u48 48) u112 112),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R (R (R Z3069 u107 107) u124 124) u127 127)⟩,⟨⟨Z289,(R (R (R Z4667 u48 48) u112 112) u124 124),Z289,Z289⟩,⟨Z976,(R Z5365 u90 90),Z976,Z976⟩,⟨Z2136,Z6955,Z2136,Z2136⟩,Z3469⟩,⟨⟨Z461,Z4931,Z461,Z461⟩,⟨(R u57 Z1242 57),(R Z5516 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2354 62),Z7295,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3710⟩,⟨⟨Z591,(R (R Z5082 u84 84) u90 90),Z591,Z591⟩,⟨Z1563,Z5668,Z1563,Z1563⟩,⟨(R u52 Z2681 52),(R (R Z7717 u88 88) u119 119),(R u52 Z2681 52),(R u52 Z2681 52)⟩,(R Z3988 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4400,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z811,(R (R Z5261 u48 48) u112 112),Z811,Z811⟩,⟨Z1914,(R (R (R Z5845 u48 48) u112 112) u124 124),Z1914,Z1914⟩,Z3317⟩,⟨⟨(R u71 Z320 71),(R Z4758 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1056,(R (R (R Z5388 u90 90) u107 107) u124 124),Z1056,Z1056⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),Z7078,(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,Z3545⟩,⟨⟨Z496,(R (R (R Z4984 u48 48) u96 96) u112 112),Z496,Z496⟩,⟨Z1341,(R Z5551 u107 107),Z1341,Z1341⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z7470,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3752⟩,⟨⟨Z632,(R Z5111 u84 84),Z632,Z632⟩,⟨(R u1 Z1663 1),Z5711,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z7755 u28 28),(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,(R (R Z4094 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4498,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z856 65),(R (R Z5293 u48 48) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1977,(R Z6555 u28 28),Z1977,Z1977⟩,Z3359⟩,⟨⟨(R u7 Z339 7),(R (R Z4837 u96 96) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1101 u30 30),(R (R Z5413 u90 90) u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2256,(R Z7192 u28 28),Z2256,Z2256⟩,Z3591⟩,⟨⟨(R Z545 u107 107),(R Z5025 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1387,Z5577,Z1387,Z1387⟩,⟨Z2560,Z7535,Z2560,Z2560⟩,Z3823⟩,⟨⟨Z667,(R Z5138 u84 84),Z667,Z667⟩,⟨Z1732,Z5743,Z1732,Z1732⟩,⟨(R u57 Z2938 57),(R Z7829 u119 119),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4576,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z915 u90 90),(R (R Z5327 u90 90) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z6856 u98 98),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,Z3422⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4888 u48 48) u112 112) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1149 7),(R (R Z5466 u48 48) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2300,(R (R Z7247 u88 88) u119 119),Z2300,Z2300⟩,Z3641⟩,⟨⟨Z575,(R (R Z5056 u124 124) u127 127),Z575,Z575⟩,⟨(R Z1472 u30 30),(R (R (R Z5625 u48 48) u96 96) u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u52 Z2623 52),(R Z7622 u119 119),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3866⟩,⟨⟨(R u7 Z714 7),(R (R Z5171 u84 84) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1813 u107 107),Z5775,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4225 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4312 u90 90) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z772,Z5216,Z772,Z772⟩,⟨Z1879,(R (R (R Z5822 u48 48) u112 112) u127 127),Z1879,Z1879⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z293,(R Z4691 u127 127),Z293,Z293⟩,⟨(R u52 Z983 52),(R (R Z5371 u90 90) u124 124),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z2151,(R Z6997 u28 28),Z2151,Z2151⟩,Z3475⟩,⟨⟨Z473,(R Z4936 u127 127),Z473,Z473⟩,⟨(R u57 Z1254 57),Z5527,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u62 Z2367 62),(R Z7359 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3718⟩,⟨⟨Z597,(R (R (R Z5087 u84 84) u90 90) u127 127),Z597,Z597⟩,⟨Z1590,(R (R Z5680 u48 48) u112 112),Z1590,Z1590⟩,⟨(R (R u52 Z2692 52) u56 56),(R Z7734 u28 28),(R (R u52 Z2692 52) u56 56),(R (R u52 Z2692 52) u56 56)⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4419 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z821 1),(R Z5266 u124 124),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1922,(R (R (R (R Z5852 u48 48) u112 112) u124 124) u127 127),Z1922,Z1922⟩,Z3323⟩,⟨⟨(R u71 Z325 71),(R (R Z4777 u48 48) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1067,(R Z5393 u90 90),Z1067,Z1067⟩,⟨Z2202,(R (R Z7118 u28 28) u88 88),Z2202,Z2202⟩,Z3550⟩,⟨⟨Z512,(R (R Z5005 u48 48) u112 112),Z512,Z512⟩,⟨(R Z1365 u28 28),(R (R Z5558 u107 107) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2516 57),(R Z7490 u88 88),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3776⟩,⟨⟨Z644,(R (R (R Z5118 u84 84) u96 96) u107 107),Z644,Z644⟩,⟨(R u65 Z1698 65),(R (R (R Z5718 u48 48) u107 107) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2777 62),(R (R Z7767 u28 28) u119 119),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4104⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4527 u48 48) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z869,Z5299,Z869,Z869⟩,⟨(R u7 Z1995 7),Z6793,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3376⟩,⟨⟨(R u71 Z362 71),(R Z4859 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R Z5424 u48 48) u112 112),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2266,Z7199,Z2266,Z2266⟩,Z3596⟩,⟨⟨Z550,(R (R Z5036 u48 48) u112 112),Z550,Z550⟩,⟨Z1391,(R (R Z5586 u124 124) u127 127),Z1391,Z1391⟩,⟨Z2570,(R (R Z7578 u28 28) u88 88),Z2570,Z2570⟩,Z3833⟩,⟨⟨Z680,(R Z5144 u84 84),Z680,Z680⟩,⟨Z1765,(R (R Z5752 u124 124) u127 127),Z1765,Z1765⟩,(R u57 Z2943 57),(R (R (R Z4163 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4624 u48 48) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z940,(R Z5335 u90 90),Z940,Z940⟩,⟨(R (R u104 Z2078 104) u112 112),(R Z6880 u119 119),(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,Z3428⟩,⟨⟨(R u65 Z427 65),(R Z4910 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1177 u88 88) u119 119),(R (R Z5481 u48 48) u112 112),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨Z2316,(R Z7257 u98 98),Z2316,Z2316⟩,Z3647⟩,⟨⟨Z579,(R Z5062 u84 84),Z579,Z579⟩,⟨Z1490,(R (R (R (R Z5636 u48 48) u96 96) u112 112) u124 124),Z1490,Z1490⟩,⟨(R (R Z2660 u116 116) u119 119),(R Z7649 u28 28),(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩,Z3875⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5176 u48 48) u84 84) u112 112) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,(R (R (R Z5789 u48 48) u107 107) u112 112),Z1818,Z1818⟩,(R u62 (R u57 Z2972 57) 62),(R Z4255 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26358 ok26358)
