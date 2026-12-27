import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s35226 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178801) (lf 155653) (lf 155653)) (node (lf 33538393350157) (lf 7822257251347178405932) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893214411) (lf 8560009900915381501960) (lf 13893214411) (lf 13893214411)) (node (lf 107598678076771388835266596) (lf 8560262136579375169606) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1695919) (lf 3162479) (lf 1695919) (lf 1695919)) (node (lf 12550856883) (lf 131953610063926) (lf 12550856883) (lf 12550856883)) (node (lf 1008919579920498832) (lf 828753600296828940) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 136904835899593)) (node (node (lf 102814874558611) (lf 7822284264148849655836) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405495) (lf 8855473093253559795784) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332287348809) (lf 7969786155846221561878) (lf 53332287348809) (lf 53332287348809)) (lf 16175177905)) (node (node (lf 123705863938193) (lf 109963645616186) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377247941) (lf 9150666047623862812768) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305045) (lf 7969849213937586257956) (lf 15101305045) (lf 15101305045)) (lf 2105565))) (node (node (node (lf 2483101701) (lf 3440961) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693907596) (lf 8855355984270085161004) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15906480331) (lf 7231979435594699227144) (lf 15906480331) (lf 15906480331)) (lf 61029942616103)) (node (node (lf 11879587985) (lf 3408249) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091763) (lf 131953878499386) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698569923) (lf 882787994900283412) (lf 14698569923) (lf 14698569923)) (lf 129757540335786)) (node (node (lf 51129505521691) (lf 8486421093999130017820) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115691389105) (lf 119860458373196) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709622509781) (lf 8560262110191096102934) (lf 123709622509781) (lf 123709622509781)) (lf 1859763)) (node (node (lf 15235063971) (lf 112163608428616) (lf 15235063971) (lf 15235063971)) (node (lf 12027736550504854519879) (lf 720652914447876108) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 123710025162911) (lf 8560262118987189125158) (lf 123710025162911) (lf 123710025162911)) (lf 3350935))) (node (node (node (lf 9664798852) (lf 3244363) (lf 9664798852) (lf 9664798852)) (node (lf 12819243183) (lf 8855464070661142249516) (lf 12819243183) (lf 12819243183)) (node (lf 6375989323) (lf 693631310173995020) (lf 6375989323) (lf 6375989323)) (lf 135805726941383)) (node (node (lf 5838725143) (lf 100066027552796) (lf 5838725143) (lf 5838725143)) (node (lf 9076626847213796245654) (lf 9150539929242110165056) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120960776315076) (lf 1044923081459761172) (lf 120960776315076) (lf 120960776315076)) (lf 15906676941)) (node (node (lf 2214846487) (lf 8855419025868775440412) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 119860995244116) (lf 5033730115) (lf 5033730115)) (node (lf 1794139) (lf 8191147090228696973344) (lf 1794139) (lf 1794139)) (lf 16577781943)) (node (node (lf 15369281669) (lf 1671244) (lf 15369281669) (lf 15369281669)) (node (lf 40136939708425) (lf 7969624018563054534664) (lf 40136939708425) (lf 40136939708425)) (node (lf 15101321437) (lf 891817192172601406) (lf 15101321437) (lf 15101321437)) (lf 3244303))) (node (node (node (lf 112711552966797) (lf 3490139) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030849709) (lf 8855355989767643299894) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101190349) (lf 6272568601973985820684) (lf 15101190349) (lf 15101190349)) (lf 66527500755017)) (node (node (lf 5972959255) (lf 7527046286976412385308) (lf 5972959255) (lf 5972959255)) (node (lf 104466155454618) (lf 112163608428616) (lf 104466155454618) (lf 104466155454618)) (node (lf 122609976631447) (lf 999917870841004052) (lf 122609976631447) (lf 122609976631447)) (lf 1080995317645164718)) (node (node (lf 12819095703) (lf 117659287601196) (lf 12819095703) (lf 12819095703)) (node (lf 55531042054213) (lf 123159664394326) (lf 55531042054213) (lf 55531042054213)) (node (lf 999919527894007962) (lf 8560172043696106668064) (lf 999919527894007962) (lf 999919527894007962)) (lf 136904835801273)) (node (node (lf 10994520702001000833058) (lf 131956697071716) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 128107668906183) (lf 7305586267904576503816) (lf 128107668906183) (lf 128107668906183)) (node (lf 15504023779) (lf 1071975470918910040) (lf 15504023779) (lf 15504023779)) (lf 3440925)))) (node (node (node (node (lf 548899) (lf 3309873) (lf 548899) (lf 548899)) (node (lf 90673421238059478307602444) (lf 7822284272944942678060) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698537163) (lf 828753600028393480) (lf 14698537163) (lf 14698537163)) (node (lf 125909316706469) (lf 8560262138778398425162) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 2214731789) (lf 3309935) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 7822284280641524072506) (lf 12550824083) (lf 12550824083)) (node (lf 1080987069563076752) (lf 7969786150348663422988) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 1080992019110461640)) (node (node (lf 120407194820755) (lf 8855301932278463594524) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911309471) (lf 7896161338824648720460) (lf 105015911309471) (lf 105015911309471)) (node (lf 5973401673) (lf 891813891356016662) (lf 5973401673) (lf 5973401673)) (lf 9445818464107210014896)) (node (node (lf 1008894837821505680) (lf 125356808634426) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670172896167502018) (lf 9150621013826612281444) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832803997) (lf 828759099599880230) (lf 14832803997) (lf 14832803997)) (lf 17249018081))) (node (node (node (lf 2483200005) (lf 3178821) (lf 2483200005) (lf 2483200005)) (node (lf 3288719403) (lf 8265096202707324796972) (lf 3288719403) (lf 3288719403)) (node (lf 112713566560397) (lf 8560145008904202862600) (lf 112713566560397) (lf 112713566560397)) (lf 131407277777123)) (node (node (lf 1543675923) (lf 3506553) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 8265042170506912530496) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972254741) (lf 101165404733460) (lf 48933972254741) (lf 48933972254741)) (lf 7584194637)) (node (node (lf 85837127663781805736280076) (lf 7896161312436369653788) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 141300197744801) (lf 125358016593996) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904298930391) (lf 7305631313796454940698) (lf 136904298930391) (lf 136904298930391)) (lf 958565)) (node (node (lf 12013887651) (lf 125357748158536) (lf 12013887651) (lf 12013887651)) (node (lf 127008023060679) (lf 792721503602212896) (lf 127008023060679) (lf 127008023060679)) (node (lf 8265145767599913156766) (lf 8560081977201117233194) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3178761))) (node (node (node (lf 13422952585) (lf 3457357) (lf 13422952585) (lf 13422952585)) (node (lf 16040452267) (lf 136350985551916) (lf 16040452267) (lf 16040452267)) (node (lf 7449862223) (lf 765688905285664780) (lf 7449862223) (lf 7449862223)) (lf 9076870068535266394310)) (node (node (lf 118208171532435) (lf 112160655638556) (lf 118208171532435) (lf 118208171532435)) (node (lf 16711622839) (lf 119859653066816) (lf 16711622839) (lf 16711622839)) (node (lf 48934106488855) (lf 1044931877552914452) (lf 48934106488855) (lf 48934106488855)) (lf 1648379043718676526)) (node (node (lf 4228112411) (lf 8855446047466539712540) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 9150593983432754987092) (lf 14161584323) (lf 14161584323)) (node (lf 104576584816600607743361050) (lf 891813892027105312) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 13872496543863466164312)) (node (node (lf 1324114368627269666) (lf 131955623329876) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 57730333745221) (lf 792708304429285384) (lf 57730333745221) (lf 57730333745221)) (node (lf 15101321377) (lf 1044939579503476798) (lf 15101321377) (lf 15101321377)) (lf 3211543))) (node (node (node (lf 918828892453732493) (lf 3408225) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 132503030833297) (lf 8265096208204882935862) (lf 132503030833297) (lf 132503030833297)) (node (lf 16175079631) (lf 7010456379322219577356) (lf 16175079631) (lf 16175079631)) (lf 66528037642313)) (node (node (lf 5972860937) (lf 8412490002516081475612) (lf 5972860937) (lf 5972860937)) (node (lf 4362575931) (lf 9150539933640156676168) (lf 4362575931) (lf 4362575931)) (node (lf 135804116066455) (lf 828750302432985110) (lf 135804116066455) (lf 135804116066455)) (lf 13577312605488510992432)) (node (node (lf 1318945) (lf 131952938975276) (lf 1318945) (lf 1318945)) (node (lf 112713432342723) (lf 9150666042126304673878) (lf 112713432342723) (lf 112713432342723)) (node (lf 6241869901) (lf 8560181050895361425440) (lf 6241869901) (lf 6241869901)) (lf 1121531562716496056)) (node (node (lf 102815948431523) (lf 136354877866086) (lf 102815948431523) (lf 102815948431523)) (node (lf 13490495625) (lf 5903651732698609958920) (lf 13490495625) (lf 13490495625)) (node (lf 1892579) (lf 7305793463174249873470) (lf 1892579) (lf 1892579)) (lf 3162407)))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 105564659515436) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710789) (lf 7969786148149640167432) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307497435301) (lf 8781695136252470034526) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 3288604689) (lf 3482023) (lf 3288604689) (lf 3288604689)) (node (lf 12349489316) (lf 8855355991966666555450) (lf 12349489316) (lf 12349489316)) (node (lf 6107619411) (lf 999900281742016524) (lf 6107619411) (lf 6107619411)) (lf 16040960171)) (node (node (lf 981871590655615122) (lf 7896107269240841109532) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 864796144299262110) (lf 8486457149184428113996) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510288981) (lf 7231979443291280621590) (lf 6510288981) (lf 6510288981)) (lf 1007715)) (node (node (lf 1008911880453062800) (lf 112163071557696) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8412670172895966150788) (lf 131956831289446) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332690034775) (lf 909828290939273254) (lf 53332690034775) (lf 53332690034775)) (lf 17248821441))) (node (node (node (lf 11074084997) (lf 3211591) (lf 11074084997) (lf 11074084997)) (node (lf 3154468903) (lf 116559775957036) (lf 3154468903) (lf 3154468903)) (node (lf 13758931085) (lf 7969885227341442498568) (lf 13758931085) (lf 13758931085)) (lf 131407277777095)) (node (node (lf 12013723795) (lf 3391869) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841255) (lf 8265060184905422045248) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400518164) (lf 972862187813158932) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 7315497005)) (node (node (lf 121506840682637) (lf 8855392004271011168284) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197630113) (lf 136353133035596) (lf 141300197630113) (lf 141300197630113)) (node (lf 136903762026697) (lf 855785094605422618) (lf 136903762026697) (lf 136903762026697)) (lf 8121147447)) (node (node (lf 1315075282931302404) (lf 1638472) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 963883583378350274) (lf 1044931878828441648) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1004422578034032798) (lf 1044936280431722544) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3326217))) (node (node (node (lf 9887797112474236461060) (lf 3473749) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 8781505959783715651750) (lf 7379562420672666271798) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1958095) (lf 882782497342128140) (lf 1958095) (lf 1958095)) (lf 9076870068535266164902)) (node (node (lf 117658348609682) (lf 123155772080156) (lf 117658348609682) (lf 117658348609682)) (node (lf 1531963) (lf 9150593972437638709312) (lf 1531963) (lf 1531963)) (node (lf 119311441748119) (lf 972881979022753812) (lf 119311441748119) (lf 119311441748119)) (lf 1648378493358686254)) (node (node (lf 6375858207) (lf 126454307012636) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 126458065109076) (lf 15235342531) (lf 15235342531)) (node (lf 122610245066955) (lf 1044936279357980704) (lf 122610245066955) (lf 122610245066955)) (lf 141303956299993)) (node (node (lf 127005875298467) (lf 125358687682646) (lf 127005875298467) (lf 127005875298467)) (node (lf 12101532535098123534404) (lf 972852292208459784) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 17248821465) (lf 1044942878038360132) (lf 17248821465) (lf 17248821465)) (lf 3326231))) (node (node (node (lf 647199) (lf 3391845) (lf 647199) (lf 647199)) (node (lf 1080961229026328720) (lf 117659958689846) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16175079629) (lf 828750301761896460) (lf 16175079629) (lf 16175079629)) (lf 132506789404901)) (node (node (lf 50031738724379) (lf 7084369465202851627036) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362575901) (lf 117661166649416) (lf 4362575901) (lf 4362575901)) (node (lf 9076770979996205891734) (lf 7969714098252183502870) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141303419363561)) (node (node (lf 53330676293661) (lf 109963377180726) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311491) (lf 9150593986731289870426) (lf 125907840311491) (lf 125907840311491)) (node (lf 6510321693) (lf 8781623044573571514400) (lf 6510321693) (lf 6510321693)) (lf 1007725)) (node (node (lf 12550791339) (lf 2031736) (lf 12550791339) (lf 12550791339)) (node (lf 15638012041) (lf 6493974564656153624584) (lf 15638012041) (lf 15638012041)) (node (lf 1859747) (lf 8560181067388035842110) (lf 1859747) (lf 1859747)) (lf 3309863)))) (node (node (node (node (lf 106663500726404) (lf 3309887) (lf 106663500726404) (lf 106663500726404)) (node (lf 130304007577741) (lf 7822338316140471222316) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939107644646129676) (lf 891813890416492552) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1062975421309026468)) (node (node (lf 1187981) (lf 3391859) (lf 1187981) (lf 1187981)) (node (lf 30239992635415) (lf 119859250413626) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916691) (lf 720658405899026452) (lf 14295916691) (lf 14295916691)) (lf 15235375275)) (node (node (lf 1286173) (lf 7822338307344378200092) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 8265105227498765598796) (lf 35738356162593) (lf 35738356162593)) (node (lf 66526963769417) (lf 8560172038198548529174) (lf 66526963769417) (lf 66526963769417)) (lf 2023651)) (node (node (lf 2886000675) (lf 125357211287616) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 1044909888193232904) (lf 56630687899719) (lf 56630687899719)) (node (lf 12913148743045081579550) (lf 1071957877524906022) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3219847))) (node (node (node (lf 13221798021) (lf 3342663) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 8486511174787770613804) (lf 7449468967) (lf 7449468967)) (node (lf 130305886822541) (lf 8560262102494514708488) (lf 130305886822541) (lf 130305886822541)) (lf 128108608413863)) (node (node (lf 945853788618670227) (lf 3506557) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 135801968320663) (lf 7896161332227578953792) (lf 135801968320663) (lf 135801968320663)) (node (lf 990910679573217476) (lf 855771894291628052) (lf 990910679573217476) (lf 990910679573217476)) (lf 1941677)) (node (node (lf 120956816408716) (lf 8412679153700431380508) (lf 120956816408716) (lf 120956816408716)) (node (lf 1153027620231053472) (lf 8855401042256591503444) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1117015867454570708) (lf 828753601639006240) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 16712130791)) (node (node (lf 15369281699) (lf 125358016593996) (lf 15369281699) (lf 15369281699)) (node (lf 1035945575865442498) (lf 5903588682303826657288) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 12986944728738600517664) (lf 7969885249331675054128) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3260685))) (node (node (node (lf 112711552868493) (lf 3424599) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124826914795126800) (lf 8265042165009354391606) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14966972615) (lf 999876089398591500) (lf 14966972615) (lf 14966972615)) (lf 66527500755045)) (node (node (lf 2214780949) (lf 1277980) (lf 2214780949) (lf 2214780949)) (node (lf 94905178115550791936065562) (lf 126456722931776) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135804250415303) (lf 1044942872669356052) (lf 135804250415303) (lf 135804250415303)) (lf 132507192058063)) (node (node (lf 14966595743) (lf 105564659515436) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 8412724221582542372950) (lf 1613893) (lf 1613893)) (node (lf 999920078253867210) (lf 8191210140623480274976) (lf 999920078253867210) (lf 999920078253867210)) (lf 136905775325369)) (node (node (lf 126456052375714) (lf 131956428636256) (lf 126456052375714) (lf 126456052375714)) (node (lf 110514274869385) (lf 6493929528659879837704) (lf 110514274869385) (lf 110514274869385)) (node (lf 9445746397716005191840) (lf 1071965575314260038) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3244315))) (node (node (node (lf 1433745) (lf 3539301) (lf 1433745) (lf 1433745)) (node (lf 1499315) (lf 9150611981338590085174) (lf 1499315) (lf 1499315)) (node (lf 15101141137) (lf 7969714092754625363980) (lf 15101141137) (lf 15101141137)) (lf 132506789404873)) (node (node (lf 10404369013426501148690) (lf 7527109337371195686940) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738356244511) (lf 123158724870216) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332287348821) (lf 7969732112650693017622) (lf 53332287348821) (lf 53332287348821)) (lf 141303419363505)) (node (node (lf 106113677910173) (lf 125356540198966) (lf 106113677910173) (lf 106113677910173)) (node (lf 112713432342661) (lf 131956025983066) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101305051) (lf 8560054952304818077732) (lf 15101305051) (lf 15101305051)) (lf 892989)) (node (node (lf 26941055131685) (lf 8264961094718503436332) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175256455500821782594) (lf 7305631303900850290696) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 57731139018789) (lf 8560181070686570725444) (lf 57731139018789) (lf 57731139018789)) (lf 3309867))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 286725) (lf 286725)) (node (lf 59926672416781) (lf 8855274919476792344620) (lf 59926672416781) (lf 59926672416781)) (node (lf 120410282221763) (lf 8781370829800298774536) (lf 120410282221763) (lf 120410282221763)) (node (lf 107598678076773038304034852) (lf 8560289158177139441734) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 113261375897744) (lf 3244399) (lf 113261375897744) (lf 113261375897744)) (node (lf 12282388643) (lf 136351656640566) (lf 12282388643) (lf 12282388643)) (node (lf 1080977173958426768) (lf 7969741114352389636108) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 136905372803273)) (node (node (lf 120407060603027) (lf 8043645193033766928412) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405487) (lf 9150620998433449492552) (lf 106115691405487) (lf 106115691405487)) (node (lf 66526963769431) (lf 8560081966206000955414) (lf 66526963769431) (lf 66526963769431)) (lf 17248952553)) (node (node (lf 123708011454621) (lf 112162668904506) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111747289221) (lf 131956428636256) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101305037) (lf 8191327236412815376420) (lf 15101305037) (lf 15101305037)) (lf 1941725))) (node (node (node (lf 4630585349) (lf 3506497) (lf 4630585349) (lf 4630585349)) (node (lf 1062944631225090188) (lf 112161729380396) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980237) (lf 7305766411889671651336) (lf 13758980237) (lf 13758980237)) (lf 57731273252903)) (node (node (lf 1319057) (lf 3424633) (lf 1319057) (lf 1319057)) (node (lf 101717107957927) (lf 136351925076026) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569875) (lf 891795194289242132) (lf 14698569875) (lf 14698569875)) (lf 130857051963562)) (node (node (lf 15944730714125) (lf 8855355975473992138780) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389089) (lf 9150593979034708475980) (lf 106115691389089) (lf 106115691389089)) (node (lf 119311441764553) (lf 828750302701420570) (lf 119311441764553) (lf 119311441764553)) (lf 1728691)) (node (node (lf 11476983971) (lf 116561655005256) (lf 11476983971) (lf 11476983971)) (node (lf 12027736550504854511682) (lf 1044912087619141644) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 122610245099727) (lf 8560289140584953397286) (lf 122610245099727) (lf 122610245099727)) (lf 3482023))) (node (node (node (lf 109960827576452) (lf 3293515) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040468655) (lf 125355869110316) (lf 16040468655) (lf 16040468655)) (node (lf 7449731147) (lf 720652908340871180) (lf 7449731147) (lf 7449731147)) (lf 135805726941351)) (node (node (lf 5838921751) (lf 102265050841116) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 116561118134336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 855774093314916372) (lf 1761367) (lf 1761367)) (lf 15906676909)) (node (node (lf 4228128799) (lf 9150566931048665137180) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 8412724220483030745172) (lf 5033746499) (lf 5033746499)) (node (lf 52232909840411) (lf 8560081971703559094304) (lf 52232909840411) (lf 52232909840411)) (lf 16577650871)) (node (node (lf 1026915284114751620) (lf 117661971955796) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745223) (lf 675614712372822024) (lf 57730333745223) (lf 57730333745223)) (node (lf 15101321433) (lf 909831590682116158) (lf 15101321433) (lf 15101321433)) (lf 3260687))) (node (node (node (lf 774704907479523460) (lf 3277151) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 132504104607919) (lf 112162400469046) (lf 132504104607919) (lf 132504104607919)) (node (lf 16174932173) (lf 6493929530858903093260) (lf 16174932173) (lf 16174932173)) (lf 66528037642341)) (node (node (lf 5972877321) (lf 7822194192156302082076) (lf 5972877321) (lf 5972877321)) (node (lf 104466155389082) (lf 7896161336625625464904) (lf 104466155389082) (lf 104466155389082)) (node (lf 118211661586583) (lf 1044953867785797652) (lf 118211661586583) (lf 118211661586583)) (lf 1974385)) (node (node (lf 14966579351) (lf 123156845821996) (lf 14966579351) (lf 14966579351)) (node (lf 55531042086981) (lf 125358687682646) (lf 55531042086981) (lf 55531042086981)) (node (lf 1810525) (lf 7453376406470775062560) (lf 1810525) (lf 1810525)) (lf 1153058410315186392)) (node (node (lf 1342097980676988962) (lf 136354743648356) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 128106595147913) (lf 7969669054559328321544) (lf 128106595147913) (lf 128106595147913)) (node (lf 1876195) (lf 1044957171689521246) (lf 1876195) (lf 1876195)) (lf 3490077)))) (node (node (node (node (lf 1161964990027153412) (lf 3359031) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 97318390292645) (lf 8265006130714777223212) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504387) (lf 7231871349203642138632) (lf 14698504387) (lf 14698504387)) (node (lf 130307766132933) (lf 8560289168072744091736) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 3288473613) (lf 3342703) (lf 3288473613) (lf 3288473613)) (node (lf 12416606373) (lf 8855301948771138011194) (lf 12416606373) (lf 12416606373)) (node (lf 1728595) (lf 8560081960708442816524) (lf 1728595) (lf 1728595)) (lf 1117020816129425608)) (node (node (lf 120409073901723) (lf 105563585773596) (lf 120409073901723) (lf 120409073901723)) (node (lf 7084410014100092207262) (lf 8043735291414593568844) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 8120901719) (lf 972878684648833046) (lf 8120901719) (lf 8120901719)) (lf 1007735)) (node (node (lf 1008911880453079196) (lf 131953878499386) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7822338331541218279556) (lf 9150666049822886068324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832738461) (lf 855785095410728998) (lf 14832738461) (lf 14832738461)) (lf 17249018049))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (node (lf 3288719399) (lf 8412670155297269645356) (lf 3288719399) (lf 3288719399)) (node (lf 121509793849485) (lf 7305793433487435923464) (lf 121509793849485) (lf 121509793849485)) (lf 128108608643271)) (node (node (lf 1812111379) (lf 3539321) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 9150485886046581620800) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 855768595756695572) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7584194605)) (node (node (lf 85837127663780156267462668) (lf 8265096193911231774748) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115288670369) (lf 8855473095452583051340) (lf 106115288670369) (lf 106115288670369)) (node (lf 136903762043081) (lf 7969714100451206758426) (lf 136903762043081) (lf 136903762043081)) (lf 958549)) (node (node (lf 15235113123) (lf 126457259802696) (lf 15235113123) (lf 15235113123)) (node (lf 127007486173379) (lf 855771897982861344) (lf 127007486173379) (lf 127007486173379)) (node (lf 1008928926708973726) (lf 8560262121186212380714) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3211529))) (node (node (node (lf 1155085) (lf 3490125) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 7084387493895012302902) (lf 12819226791) (lf 12819226791)) (node (lf 1695947) (lf 792710503452540940) (lf 1695947) (lf 1695947)) (lf 9076870068535266394278)) (node (node (lf 118209782145171) (lf 116558702215196) (lf 118209782145171) (lf 118209782145171)) (node (lf 136902151184567) (lf 8412724209487914467392) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232641372183) (lf 104465953177620) (lf 52232641372183) (lf 52232641372183)) (lf 13503521126143398363182)) (node (node (lf 6375596059) (lf 9150593952646429409308) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 123159530176596) (lf 15235326147) (lf 15235326147)) (node (lf 122610379350219) (lf 909828290536620064) (lf 122610379350219) (lf 122610379350219)) (lf 1693419988264583272)) (node (node (lf 1324114369164140578) (lf 136353669906516) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 48933166948361) (lf 101164196724744) (lf 48933166948361) (lf 48933166948361)) (node (lf 15101305049) (lf 1071961177267748926) (lf 15101305049) (lf 15101305049)) (lf 3227927))) (node (node (node (lf 918828892453707908) (lf 3440993) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 132504104607889) (lf 116560447045686) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101173961) (lf 7231817308207136849932) (lf 15101173961) (lf 15101173961)) (lf 13282160193960349040712)) (node (node (lf 5972959241) (lf 8855211860285916020764) (lf 5972959241) (lf 5972959241)) (node (lf 4094124077) (lf 116561655005256) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002144061571270) (lf 7010483406417541988374) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1657386792527921200)) (node (node (lf 4362346525) (lf 136350985551916) (lf 4362346525) (lf 4362346525)) (node (lf 117111478853827) (lf 131955757547606) (lf 117111478853827) (lf 117111478853827)) (node (lf 6241869853) (lf 8560199065293870940192) (lf 6241869853) (lf 6241869853)) (lf 1153058409375531192)) (node (node (lf 11611234467) (lf 1884262) (lf 11611234467) (lf 11611234467)) (node (lf 119310502109321) (lf 828747002958528520) (lf 119310502109321) (lf 119310502109321)) (node (lf 15504007363) (lf 7969876249829001691198) (lf 15504007363) (lf 15504007363)) (lf 3211559)))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 130303739125925) (lf 7822320301741961707564) (lf 130303739125925) (lf 130303739125925)) (node (lf 42336231399437) (lf 8560081958509419560968) (lf 42336231399437) (lf 42336231399437)) (lf 1062977070778040516)) (node (node (lf 9731940489) (lf 3506545) (lf 9731940489) (lf 9731940489)) (node (lf 1458340) (lf 112162668904506) (lf 1458340) (lf 1458340)) (node (lf 14430150867) (lf 7969849200743446724620) (lf 14430150867) (lf 14430150867)) (lf 16040878283)) (node (node (lf 981886983952629915) (lf 8412616103305648078876) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 864796144030826654) (lf 8855392030659290234956) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 66526426865737) (lf 7969849206241004863510) (lf 66526426865737) (lf 66526426865737)) (lf 1007699)) (node (node (lf 1335331) (lf 116561118134336) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167501956) (lf 136354877866086) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 53332690034767) (lf 972878685722574886) (lf 53332690034767) (lf 53332690034767)) (lf 1157561459784024256))) (node (node (node (lf 13221568645) (lf 3227975) (lf 13221568645) (lf 13221568645)) (node (lf 4228243499) (lf 8265105209906579554348) (lf 4228243499) (lf 4228243499)) (node (lf 14832738445) (lf 8560181037701221892104) (lf 14832738445) (lf 14832738445)) (lf 131407277777063)) (node (node (lf 14161207443) (lf 3416479) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 8486421113790339317824) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307530437) (lf 1044919782924828692) (lf 119311307530437) (lf 119311307530437)) (lf 1974509)) (node (node (lf 87971467575436) (lf 9150539909450900865052) (lf 87971467575436) (lf 87971467575436)) (node (lf 869299194036617376) (lf 8265105231896812109908) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 136904298930377) (lf 7969849208440028119066) (lf 136904298930377) (lf 136904298930377)) (lf 7986798679)) (node (node (lf 10773348923200854310916) (lf 116561923440716) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035941177416278210) (lf 630578715964833800) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1843297) (lf 7969849220534656024624) (lf 1843297) (lf 1843297)) (lf 3178765))) (node (node (node (lf 9887797121270329483268) (lf 3490133) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1450033) (lf 7822284278442500816950) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 891789696731086860) (lf 13893198023) (lf 13893198023)) (lf 9076870067985174806694)) (node (node (lf 117659959222418) (lf 125354795368476) (lf 117659959222418) (lf 117659959222418)) (node (lf 34638576050203) (lf 123158187999296) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610110881991) (lf 999903577189629972) (lf 122610110881991) (lf 122610110881991)) (lf 16175194343)) (node (node (lf 10805829787) (lf 131951865233436) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 9150666041026793046100) (lf 14161633475) (lf 14161633475)) (node (lf 122610245066907) (lf 1071957877122252832) (lf 122610245066907) (lf 122610245066907)) (lf 141303956299961)) (node (node (lf 127005875364007) (lf 136353804124246) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512069) (lf 1044909887320129544) (lf 13490512069) (lf 13490512069)) (node (lf 15101272225) (lf 972886383511928902) (lf 15101272225) (lf 15101272225)) (lf 3522841))) (node (node (node (lf 647215) (lf 3424613) (lf 647215) (lf 647215)) (node (lf 1080969475564880016) (lf 119858981978166) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15101173905) (lf 7010483400919983849484) (lf 15101173905) (lf 15101173905)) (lf 136904835916005)) (node (node (lf 50031738740763) (lf 9150404801462079504412) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094009373) (lf 8486484168583169130568) (lf 4094009373) (lf 4094009373)) (node (lf 9076798002144061472918) (lf 8560009908611962896406) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16175194345)) (node (node (lf 6510092321) (lf 116560447045686) (lf 6510092321) (lf 6510092321)) (node (lf 125908377182403) (lf 123159932829786) (lf 125908377182403) (lf 125908377182403)) (node (lf 6241820749) (lf 8560289137286418513952) (lf 6241820749) (lf 6241820749)) (lf 1007709)) (node (node (lf 12550758563) (lf 6863008545114027376684) (lf 12550758563) (lf 12550758563)) (node (lf 128107668906121) (lf 828750301493461000) (lf 128107668906121) (lf 128107668906121)) (node (lf 1876069) (lf 8191327250706466537534) (lf 1876069) (lf 1876069)) (lf 3326247)))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 7896125292435443646508) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285601103884) (lf 972878683709308936) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 1062977070777794724)) (node (node (lf 10805715081) (lf 3506547) (lf 10805715081) (lf 10805715081)) (node (lf 34638307581975) (lf 123157785346106) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698602707) (lf 792716001010696212) (lf 14698602707) (lf 14698602707)) (lf 130857723248842)) (node (node (lf 18143888236565) (lf 8043699236229295472668) (lf 18143888236565) (lf 18143888236565)) (node (lf 1441187619047702576) (lf 117661435084876) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510288969) (lf 7969885235038023893014) (lf 6510288969) (lf 6510288969)) (lf 2023635)) (node (node (lf 11208532131) (lf 126456722931776) (lf 11208532131) (lf 11208532131)) (node (lf 12027664488512367419458) (lf 1044909888595886088) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 123710025195735) (lf 7969876236634862157862) (lf 123710025195735) (lf 123710025195735)) (lf 3252619))) (node (node (node (lf 882795696314450053) (lf 3457353) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 7449600047) (lf 8855446056262632734764) (lf 7449600047) (lf 7449600047)) (node (lf 8707854107422429315212) (lf 8781623031379431981064) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 131407143526599)) (node (node (lf 5704491029) (lf 3539325) (lf 5704491029) (lf 5704491029)) (node (lf 7010591510958326464662) (lf 8265096213702441074752) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120960776315090) (lf 882793492458504212) (lf 120960776315090) (lf 120960776315090)) (lf 16175177957)) (node (node (lf 120957017759884) (lf 117658213859356) (lf 120957017759884) (lf 120957017759884)) (node (lf 1153027619828400288) (lf 9150548947436481200212) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1117012018962530504) (lf 7969741125347505913888) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 16712130775)) (node (node (lf 11611185285) (lf 126457528238156) (lf 11611185285) (lf 11611185285)) (node (lf 1646665) (lf 6051162634893771505672) (lf 1646665) (lf 1646665)) (node (lf 1585320401457348640) (lf 8191327243009885143088) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3293453))) (node (node (node (lf 95118293049477) (lf 3490135) (lf 95118293049477) (lf 95118293049477)) (node (lf 91882494649641645491191824) (lf 109963377180726) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16040714439) (lf 1044912086343385100) (lf 16040714439) (lf 16040714439)) (lf 57731273498697)) (node (node (lf 1543675913) (lf 6862963500321660567580) (lf 1543675913) (lf 1543675913)) (node (lf 105015911276715) (lf 131954281152576) (lf 105015911276715) (lf 105015911276715)) (node (lf 119311441649815) (lf 972886377069330452) (lf 119311441649815) (lf 119311441649815)) (lf 132507192058031)) (node (node (lf 10671579287) (lf 109962706092076) (lf 10671579287) (lf 10671579287)) (node (lf 55530236715075) (lf 8486511197877514797142) (lf 55530236715075) (lf 55530236715075)) (node (lf 999920078253867162) (lf 8560145022098342395936) (lf 999920078253867162) (lf 999920078253867162)) (lf 141303956185305)) (node (node (lf 126456052433063) (lf 136354475212896) (lf 126456052433063) (lf 126456052433063)) (node (lf 14564270279) (lf 828744803935240200) (lf 14564270279) (lf 14564270279)) (node (lf 1859683) (lf 999910180299456586) (lf 1859683) (lf 1859683)) (lf 3277083))) (node (node (node (lf 1695889) (lf 3457383) (lf 1695889) (lf 1695889)) (node (lf 1532083) (lf 125356540198966) (lf 1532083) (lf 1532083)) (node (lf 16174882961) (lf 8560009903114404757516) (lf 16174882961) (lf 16174882961)) (lf 136904835915977)) (node (node (lf 87421711769747) (lf 7822257242551085383708) (lf 87421711769747) (lf 87421711769747)) (node (lf 96111964126363120197550110) (lf 8486529204579442917448) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 48934106603593) (lf 828753600967917590) (lf 48934106603593) (lf 48934106603593)) (lf 16175194289)) (node (node (lf 123705863954589) (lf 126456051843126) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377215173) (lf 136354072559706) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832853205) (lf 7969786163542802956324) (lf 14832853205) (lf 14832853205)) (lf 761917)) (node (node (lf 26941055131661) (lf 100067101294636) (lf 26941055131661) (lf 26941055131661)) (node (lf 1486230763086635074) (lf 7453205256490795139080) (lf 1486230763086635074) (lf 1486230763086635074)) (node (lf 107598678076773038304280644) (lf 8191327254005001420868) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326251))))) (node (node (node (node (node (lf 548869) (lf 3244337) (lf 548869) (lf 548869)) (node (lf 90673421238059478307651620) (lf 102266124582956) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980291) (lf 6272631650169745866760) (lf 13758980291) (lf 13758980291)) (node (lf 128108474425541) (lf 8781650087062056714310) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1187857) (lf 3260783) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 7379562422871689527354) (lf 12282388627) (lf 12282388627)) (node (lf 1080987069697327248) (lf 7969759128750899150860) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 9150666052579048063176)) (node (node (lf 120409073885339) (lf 8265006121918684200988) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405471) (lf 9150666034429723279432) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510288983) (lf 855785094336987158) (lf 6510288983) (lf 6510288983)) (lf 16175145137)) (node (node (lf 123708011454609) (lf 116560715481146) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840311429) (lf 136354475212896) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101304989) (lf 8560262117887677497380) (lf 15101304989) (lf 15101304989)) (lf 17181802716))) (node (node (node (lf 2483134469) (lf 3522881) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693858444) (lf 7896161321232462676012) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121509793849541) (lf 7969849198544423469064) (lf 121509793849541) (lf 121509793849541)) (lf 61029808136231)) (node (node (lf 1450129) (lf 3449251) (lf 1450129) (lf 1450129)) (node (lf 101717107957911) (lf 7822320312737077985344) (lf 101717107957911) (lf 101717107957911)) (node (lf 8043744303020015894674) (lf 972859988789870612) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1941613)) (node (node (lf 18143888187405) (lf 9150503880653881835548) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197744825) (lf 123158993305676) (lf 141300197744825) (lf 141300197744825)) (node (lf 136903762043093) (lf 7010483408616565243930) (lf 136903762043093) (lf 136903762043093)) (lf 135255098540210)) (node (node (lf 12013854883) (lf 117661166649416) (lf 12013854883) (lf 12013854883)) (node (lf 118210990497987) (lf 792716006044074006) (lf 118210990497987) (lf 118210990497987)) (node (lf 122610245099679) (lf 8781650069469870669862) (lf 122610245099679) (lf 122610245099679)) (lf 3514795))) (node (node (node (lf 109960827576452) (lf 3342667) (lf 109960827576452) (lf 109960827576452)) (node (lf 11745452199) (lf 126455380754476) (lf 11745452199) (lf 11745452199)) (node (lf 6375989319) (lf 738667307118788620) (lf 6375989319) (lf 6375989319)) (lf 131407143297191)) (node (node (lf 10256777044239291965458) (lf 105563585773596) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 9076653868811560468630) (lf 117660629778496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232775721031) (lf 101166210138132) (lf 52232775721031) (lf 52232775721031)) (lf 15906480301)) (node (node (lf 6375612447) (lf 119857237147676) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 8486511196778003169364) (lf 13356277955) (lf 13356277955)) (node (lf 104576584825608357357961290) (lf 855785095008075808) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1117028512710705334)) (node (node (lf 56628540137507) (lf 125358553464916) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933166964745) (lf 693629111150739464) (lf 48933166964745) (lf 48933166964745)) (node (lf 123710025179297) (lf 972881985465417790) (lf 123710025179297) (lf 123710025179297)) (lf 3293455))) (node (node (node (lf 918820095555379332) (lf 3318163) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 106114751766673) (lf 7896161326730020814902) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101190345) (lf 7969669056758351577100) (lf 15101190345) (lf 15101190345)) (lf 62129454227529)) (node (node (lf 2214764553) (lf 8043555121041219354652) (lf 2214764553) (lf 2214764553)) (node (lf 102816283967642) (lf 8265096218100487585864) (lf 102816283967642) (lf 102816283967642)) (node (lf 122609976533143) (lf 1044957166320730132) (lf 122609976533143) (lf 122609976533143)) (lf 62129856913457)) (node (node (lf 14966841503) (lf 125355869110316) (lf 14966841503) (lf 14966841503)) (node (lf 97926090784102505085681668) (lf 9150621006130030886998) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510321755) (lf 7969885240535582031904) (lf 6510321755) (lf 6510321755)) (lf 1153058410315186360)) (node (node (lf 1342104577880973346) (lf 1867876) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 14564270277) (lf 8559964864919107715080) (lf 14564270277) (lf 14564270277)) (node (lf 15369789635) (lf 1071978769453793374) (lf 15369789635) (lf 15369789635)) (lf 3277089)))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 8412580083304722071596) (lf 97318390292621) (lf 97318390292621)) (node (lf 981897982156300482) (lf 6494019600652427411464) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 130307766132901) (lf 8781650096957661364312) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 2214731785) (lf 3408241) (lf 2214731785) (lf 2214731785)) (node (lf 12349489316) (lf 105565599039546) (lf 12349489316) (lf 12349489316)) (node (lf 5839167571) (lf 855785093665898508) (lf 5839167571) (lf 5839167571)) (lf 1117024664621465800)) (node (node (lf 120409073868947) (lf 7527172387765978988572) (lf 120409073868947) (lf 120409073868947)) (node (lf 864796144299327662) (lf 8265096220299510841420) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332287332425) (lf 999900282413105174) (lf 53332287332425) (lf 53332287332425)) (lf 974947)) (node (node (lf 8265006124671624773776) (lf 1523770) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8412634141899923931268) (lf 136354743648356) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8265136760400524181660) (lf 882806693175001126) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 17248952545))) (node (node (node (lf 4630814725) (lf 3342661) (lf 4630814725) (lf 4630814725)) (node (lf 4228259887) (lf 8855392013067104190508) (lf 4228259887) (lf 4228259887)) (node (lf 14832738501) (lf 7969876220142187741192) (lf 14832738501) (lf 14832738501)) (lf 128108608643239)) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 109964048269376) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632852) (lf 882790193923571732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7315693645)) (node (node (lf 88521223397517) (lf 8412670146501176623132) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197695665) (lf 126457528238156) (lf 141300197695665) (lf 141300197695665)) (node (lf 123709622493385) (lf 8560009910810986151962) (lf 123709622493385) (lf 123709622493385)) (lf 8121147495)) (node (node (lf 8338730055520019054755) (lf 131954818023496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 972865488697360416) (lf 127008023044291) (lf 127008023044291)) (node (lf 1008928926708908190) (lf 855785096081817648) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227913))) (node (node (node (lf 42334217805837) (lf 3391829) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452263) (lf 9150422830154240180278) (lf 16040452263) (lf 16040452263)) (node (lf 1695943) (lf 101164465160204) (lf 1695943) (lf 1695943)) (lf 8781695141208057757862)) (node (node (lf 118209782210711) (lf 117658213859356) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711688377) (lf 8486511185782886891584) (lf 16711688377) (lf 16711688377)) (node (lf 103367511432038939215151126) (lf 118759604551700) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1648379043718479918)) (node (node (lf 4228112407) (lf 123155772080156) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 125358553464916) (lf 13624729795) (lf 13624729795)) (node (lf 122610379350171) (lf 972878685319921696) (lf 122610379350171) (lf 122610379350171)) (lf 1693419988264583256)) (node (node (lf 1324114369164197927) (lf 1736788) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 57729259970569) (lf 855758700151996424) (lf 57729259970569) (lf 57729259970569)) (node (lf 123709890961569) (lf 891820490707484740) (lf 123709890961569) (lf 123709890961569)) (lf 3277079))) (node (node (node (lf 253969) (lf 3490145) (lf 253969) (lf 253969)) (node (lf 864788446912544912) (lf 8265105215404137693238) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16174915785) (lf 7305604284502109274124) (lf 16174915785) (lf 16174915785)) (lf 13282196222757368004680)) (node (node (lf 1261056276323024916) (lf 94568469331996) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 4094124061) (lf 8265105225299742343240) (lf 4094124061) (lf 4094124061)) (node (lf 8191327264458147414166) (lf 7231844335302459260950) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 132507192107241)) (node (node (lf 6509830173) (lf 1409068) (lf 6509830173) (lf 6509830173)) (node (lf 125907571876035) (lf 136353804124246) (lf 125907571876035) (lf 125907571876035)) (node (lf 6510321749) (lf 8191327234213792120864) (lf 6510321749) (lf 6510321749)) (lf 1007707)) (node (node (lf 12550774955) (lf 136355548954736) (lf 12550774955) (lf 12550774955)) (node (lf 15638143177) (lf 8559982879317617229832) (lf 15638143177) (lf 15638143177)) (node (lf 15504007331) (lf 8560172060188781084734) (lf 15504007331) (lf 15504007331)) (lf 3227943)))) (node (node (node (node (lf 1597587) (lf 3244351) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 8265042159511796252716) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124504285601153092) (lf 855785093397463048) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 1062977070778040484)) (node (node (lf 10805715085) (lf 3539313) (lf 10805715085) (lf 10805715085)) (node (lf 1507492) (lf 116560715481146) (lf 1507492) (lf 1507492)) (node (lf 14698586323) (lf 7969885229540465754124) (lf 14698586323) (lf 14698586323)) (lf 16040878251)) (node (node (lf 981886983818403986) (lf 9150485866255372320796) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 860289795624386718) (lf 9150539935839179931724) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 5973385289) (lf 7305793441184017317910) (lf 5973385289) (lf 5973385289)) (lf 811091)) (node (node (lf 2617548835) (lf 117660629778496) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 136355548954736) (lf 1630279) (lf 1630279)) (node (lf 105784551419033653416149022) (lf 999900283486847014) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 3260743) (lf 11074117765) (lf 11074117765)) (node (lf 7449468971) (lf 117659287601196) (lf 7449468971) (lf 7449468971)) (node (lf 15906480269) (lf 8560199052099731406856) (lf 15906480269) (lf 15906480269)) (lf 135805324288199)) (node (node (lf 12013756563) (lf 3441021) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 8855355995265201438784) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330785989) (lf 792721498568917012) (lf 121510330785989) (lf 121510330785989)) (lf 1941733)) (node (node (lf 120957017759898) (lf 116558702215196) (lf 120957017759898) (lf 120957017759898)) (node (lf 1153027620231119024) (lf 8412679184486756958292) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9150593986187843240136) (lf 8191210137324945391642) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 7986798647)) (node (node (lf 11611185315) (lf 117661435084876) (lf 11611185315) (lf 11611185315)) (node (lf 1035945575462789314) (lf 5534653800828964536328) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 53332690018337) (lf 7305793455477668479024) (lf 53332690018337) (lf 53332690018337)) (lf 3195149))) (node (node (node (lf 95118293082253) (lf 3539285) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446957) (lf 105565330604086) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972619) (lf 909804095509004300) (lf 14966972619) (lf 14966972619)) (lf 1908841)) (node (node (lf 117659959279767) (lf 126454307012636) (lf 117659959279767) (lf 117659959279767)) (node (lf 94905178124558541550665770) (lf 8855464081656258527296) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135804653084887) (lf 1044939574134423572) (lf 135804653084887) (lf 135804653084887)) (lf 16175194319)) (node (node (lf 10805829783) (lf 136349911810076) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 131955623329876) (lf 15235375299) (lf 15235375299)) (node (lf 122610245001371) (lf 7231979448788838760480) (lf 122610245001371) (lf 122610245001371)) (lf 136905775456473)) (node (node (lf 100067236438178) (lf 1753174) (lf 100067236438178) (lf 100067236438178)) (node (lf 119310502125765) (lf 5903633718300100444168) (lf 119310502125765) (lf 119310502125765)) (node (lf 141302345441441) (lf 999907981276201030) (lf 141302345441441) (lf 141302345441441)) (lf 3162395))) (node (node (node (lf 1216014783430770704) (lf 3457381) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1080969475564863632) (lf 8486511180285328752694) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16174915729) (lf 7231844329804901122060) (lf 16174915729) (lf 16174915729)) (lf 128108608659657)) (node (node (lf 10404224882845128286226) (lf 100066027552796) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1564735) (lf 119860189937736) (lf 1564735) (lf 1564735)) (node (lf 9076798001593970114710) (lf 6272631657866327261206) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 132507192074417)) (node (node (lf 53330676293649) (lf 117659958689846) (lf 53330676293649) (lf 53330676293649)) (node (lf 117111747322053) (lf 125358956118106) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241820701) (lf 828753601907441700) (lf 6241820701) (lf 6241820701)) (lf 1007677)) (node (node (lf 837765199746654370) (lf 7084369473998944649260) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 8560262138234951729288) (lf 7010483398720960593928) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 59930162520133) (lf 8560262132181328658494) (lf 59930162520133) (lf 59930162520133)) (lf 3162411)))) (node (node (node (node (lf 872488965) (lf 3375425) (lf 872488965) (lf 872488965)) (node (lf 792728653582860428) (lf 8265060173910305767468) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13758980293) (lf 999900281473581064) (lf 13758980293) (lf 13758980293)) (lf 1892455)) (node (node (lf 11879456905) (lf 3252619) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578662) (lf 125356808634426) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430134467) (lf 101165136265236) (lf 14430134467) (lf 14430134467)) (lf 130857723248810)) (node (node (lf 18143888236557) (lf 8265060165114212745244) (lf 18143888236557) (lf 18143888236557)) (node (lf 1441187619047702560) (lf 8265123241897275113548) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 8120967257) (lf 8560181045397803286550) (lf 8120967257) (lf 8120967257)) (lf 2023603)) (node (node (lf 11476967587) (lf 136352327729216) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106405347394) (lf 76973665845260) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 123710025195727) (lf 8191246172719034187814) (lf 123710025195727) (lf 123710025195727)) (lf 3318163))) (node (node (node (lf 4899086345) (lf 3162443) (lf 4899086345) (lf 4899086345)) (node (lf 11879702699) (lf 9150593961442522431532) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 8560289124092278980616) (lf 1695823) (lf 1695823)) (lf 131407143526567)) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 8486457142587358347328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118761551708356) (lf 891800691847462932) (lf 118761551708356) (lf 118761551708356)) (lf 16175177933)) (node (node (lf 1302559) (lf 8265123215508996046876) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 117661971955796) (lf 1597507) (lf 1597507)) (node (lf 1117015867454570696) (lf 8560036935707285307424) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 16712130743)) (node (node (lf 15369347237) (lf 131955086458956) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964805) (lf 6272523563778688778248) (lf 48933166964805) (lf 48933166964805)) (node (lf 1585320401323098144) (lf 8560262124484747264048) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3162383))) (node (node (node (lf 112710479093893) (lf 3391835) (lf 112710479093893) (lf 112710479093893)) (node (lf 11216124835161333678096) (lf 7822338321638029361206) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040845519) (lf 1071933684510261260) (lf 16040845519) (lf 16040845519)) (lf 66528037642343)) (node (node (lf 5972877333) (lf 7084324429206577840156) (lf 5972877333) (lf 5972877333)) (node (lf 105015911211163) (lf 136352327729216) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804250415255) (lf 1044943972181000212) (lf 135804250415255) (lf 135804250415255)) (lf 16040911055)) (node (node (lf 12819095707) (lf 112161729380396) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 8855446079352376918102) (lf 46734412161093) (lf 46734412161093)) (node (lf 999920078253801626) (lf 7305793446681575456800) (lf 999920078253801626) (lf 999920078253801626)) (lf 141303956185273)) (node (node (lf 1035927981531652258) (lf 1835104) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15638012103) (lf 7010438362724686807048) (lf 15638012103) (lf 15638012103)) (node (lf 6913040483) (lf 999917876880851032) (lf 6913040483) (lf 6913040483)) (lf 3293467))) (node (node (node (lf 1433759) (lf 3309929) (lf 1433759) (lf 1433759)) (node (lf 1466531) (lf 126456051843126) (lf 1466531) (lf 1466531)) (node (lf 16175079569) (lf 7969732107153134878732) (lf 16175079569) (lf 16175079569)) (lf 136905372803301)) (node (node (lf 102815008792731) (lf 102265050841116) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732417495893667069982) (lf 8855464086054305038408) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 66526426882133) (lf 7969741119849947774998) (lf 66526426882133) (lf 66526426882133)) (lf 16175177961)) (node (node (lf 123708011454623) (lf 136351656640566) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853765) (lf 125359358771296) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832853197) (lf 8560081973902582349860) (lf 14832853197) (lf 14832853197)) (lf 14020074998952721350716)) (node (node (lf 24741897609229) (lf 7084387488397454164012) (lf 24741897609229) (lf 24741897609229)) (node (lf 1486237360290627659) (lf 7969714090555602108424) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 107598678076773038304280612) (lf 8560262135479863541828) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391789))))) (node (node (node (node (node (lf 286739) (lf 3260721) (lf 286739) (lf 286739)) (node (lf 90673421238057828838834188) (lf 7527136367765052981292) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698520779) (lf 6493992579054663139336) (lf 14698520779) (lf 14698520779)) (node (lf 128108474425509) (lf 8191327257303536304202) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1140957193) (lf 3285391) (lf 1140957193) (lf 1140957193)) (node (lf 12550824099) (lf 7527136375461634375738) (lf 12550824099) (lf 12550824099)) (node (lf 1080987069697294480) (lf 8560054939110678544396) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 1117024664621465828)) (node (node (lf 102815008776339) (lf 8412580074508629049372) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911309487) (lf 136352864600136) (lf 105015911309487) (lf 105015911309487)) (node (lf 66526426882121) (lf 882806692101259286) (lf 66526426882121) (lf 66526426882121)) (lf 17248952497)) (node (node (lf 864779649745649808) (lf 117660227125306) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125908377182341) (lf 8855473108646722584676) (lf 125908377182341) (lf 125908377182341)) (node (lf 14832804045) (lf 828755801064947750) (lf 14832804045) (lf 14832804045)) (lf 17249018097))) (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 8043735273822407524396) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 8191210127429340741640) (lf 130305886871749) (lf 130305886871749)) (lf 108203214782563847118798918)) (node (node (lf 1204243) (lf 3473785) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 7896107289032050409536) (lf 105015777091751) (lf 105015777091751)) (node (lf 1744981) (lf 1044917583901540372) (lf 1744981) (lf 1744981)) (lf 7584194661)) (node (node (lf 85837127663781805736280084) (lf 112160655638556) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115691323553) (lf 8855464088253328293964) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709622509769) (lf 7231844337501482516506) (lf 123709622509769) (lf 123709622509769)) (lf 991349)) (node (node (lf 15235080355) (lf 123158724870216) (lf 15235080355) (lf 15235080355)) (node (lf 127007083520195) (lf 792721503199559712) (lf 127007083520195) (lf 127007083520195)) (node (lf 1008928926708973774) (lf 7969786166841337839658) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3383707))) (node (node (node (lf 13422895236) (lf 3391821) (lf 13422895236) (lf 13422895236)) (node (lf 12819226795) (lf 131952938975276) (lf 12819226795) (lf 12819226795)) (node (lf 7449731143) (lf 747674506507747340) (lf 7449731143) (lf 7449731143)) (lf 135805189808295)) (node (node (lf 100615985488019) (lf 109961632350236) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526455) (lf 8265123235300205346880) (lf 12953526455) (lf 12953526455)) (node (lf 52232775720983) (lf 1071947978161569812) (lf 52232775720983) (lf 52232775720983)) (lf 1957999)) (node (node (lf 2080595991) (lf 8412724189696705167388) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 8855446078252865290324) (lf 13624713411) (lf 13624713411)) (node (lf 104576584825608357357961242) (lf 882806692772347936) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2039929)) (node (node (lf 1324087980348203042) (lf 126458065109076) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 57729259986953) (lf 720650709317615624) (lf 57729259986953) (lf 57729259986953)) (node (lf 17248821471) (lf 999903583229689918) (lf 17248821471) (lf 17248821471)) (lf 3326223))) (node (node (node (lf 918828891648401540) (lf 3375457) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132504104607917) (lf 8043735279319965663286) (lf 132504104607917) (lf 132504104607917)) (node (lf 16174932169) (lf 828747003226963980) (lf 16174932169) (lf 16174932169)) (lf 66527500738633)) (node (node (lf 5972959253) (lf 8264916049926136627228) (lf 5972959253) (lf 5972959253)) (node (lf 855786745484361882) (lf 8855392028460266979400) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 135804653068439) (lf 6493974572352735019030) (lf 135804653068439) (lf 135804653068439)) (lf 1657386792662171752)) (node (node (lf 8191210140627843104918) (lf 126455380754476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115941660810297348) (lf 126458199326806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6241869909) (lf 8191246169420499304480) (lf 6241869909) (lf 6241869909)) (lf 1153058410315055288)) (node (node (lf 11745468587) (lf 131956831289446) (lf 11745468587) (lf 11745468587)) (node (lf 15638012101) (lf 8781325793804024987656) (lf 15638012101) (lf 15638012101)) (node (lf 15369789603) (lf 1071984267011932264) (lf 15369789603) (lf 15369789603)) (lf 3195173)))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1335429) (lf 1335429)) (node (lf 130304007577771) (lf 8855301941074556616748) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 7305703361494888349704) (lf 1679437) (lf 1679437)) (node (lf 128108474179749) (lf 8781695132953935151192) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 3288473609) (lf 3457393) (lf 3288473609) (lf 3288473609)) (node (lf 1507506) (lf 109963645616186) (lf 1507506) (lf 1507506)) (node (lf 6107603027) (lf 972878683977744396) (lf 6107603027) (lf 6107603027)) (lf 1117024664621449416)) (node (node (lf 837756402579759250) (lf 7822320292945868685340) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 864796144299327646) (lf 8412670172889455689804) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 66526963769429) (lf 1071957876451164182) (lf 66526963769429) (lf 66526963769429)) (lf 974931)) (node (node (lf 1008911880453079184) (lf 109964048269376) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670170696942895236) (lf 9150666050922397696102) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1826911) (lf 891813892429758502) (lf 1826911) (lf 1826911)) (lf 17248952513))) (node (node (node (lf 9463472261) (lf 3162439) (lf 9463472261) (lf 9463472261)) (node (lf 7449485359) (lf 9150539918246993887276) (lf 7449485359) (lf 7449485359)) (node (lf 15906480325) (lf 8560172030501967134728) (lf 15906480325) (lf 15906480325)) (lf 135805726957799)) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669463) (lf 7822338327135587500096) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726246480931749908) (lf 891797393312530452) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 7315693613)) (node (node (lf 121506840682651) (lf 8486457122796149047324) (lf 121506840682651) (lf 121506840682651)) (node (lf 141300197695649) (lf 131955086458956) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904298930389) (lf 828753601236353050) (lf 136904298930389) (lf 136904298930389)) (lf 8121147479)) (node (node (lf 1351717) (lf 136352864600136) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 101166881923120) (lf 127008023109831) (lf 127008023109831)) (node (lf 1008928926440472734) (lf 972878686393663536) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3293449))) (node (node (node (lf 9887652997286160605188) (lf 3424597) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16040583343) (lf 102266795671606) (lf 16040583343) (lf 16040583343)) (node (lf 1827023) (lf 855760899175251980) (lf 1827023) (lf 1827023)) (lf 9076843046387410583718)) (node (node (lf 100066162565266) (lf 119857237147676) (lf 100066162565266) (lf 100066162565266)) (node (lf 136352328261814) (lf 8855446067257749012544) (lf 136352328261814) (lf 136352328261814)) (node (lf 119311441748167) (lf 882809985133166612) (lf 119311441748167) (lf 119311441748167)) (lf 13503521126143398363182)) (node (node (lf 6375596055) (lf 125354795368476) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 9150621005030519259220) (lf 14161600707) (lf 14161600707)) (node (lf 121510733373595) (lf 999900283084193824) (lf 121510733373595) (lf 121510733373595)) (lf 1693419988130267224)) (node (node (lf 10847144912193109418018) (lf 119861129461846) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57730333745161) (lf 882780298318872584) (lf 57730333745161) (lf 57730333745161)) (node (lf 15101304993) (lf 972885284000301124) (lf 15101304993) (lf 15101304993)) (lf 3293463))) (node (node (node (lf 647185) (lf 3514795) (lf 647185) (lf 647185)) (node (lf 1080969475564880044) (lf 8486466144289054965814) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 13758963857) (lf 7969687071156861091852) (lf 13758963857) (lf 13758963857)) (lf 13282196226605860028488)) (node (node (lf 1269787) (lf 6863008536317934354460) (lf 1269787) (lf 1269787)) (node (lf 4362575917) (lf 9150548940839411433544) (lf 4362575917) (lf 4362575917)) (node (lf 9076798002144061571222) (lf 7305631311597431685142) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16175194349)) (node (node (lf 53328528777233) (lf 105565330604086) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747289283) (lf 8412724223781565628506) (lf 117111747289283) (lf 117111747289283)) (node (lf 6510321741) (lf 8560262115688654241824) (lf 6510321741) (lf 6510321741)) (lf 1007675)) (node (node (lf 11745452195) (lf 1966192) (lf 11745452195) (lf 11745452195)) (node (lf 14564270217) (lf 6125039683181291503624) (lf 14564270217) (lf 14564270217)) (node (lf 1859779) (lf 7969885257028256448574) (lf 1859779) (lf 1859779)) (lf 3260711)))) (node (node (node (node (lf 1597603) (lf 3277119) (lf 1597603) (lf 1597603)) (node (lf 130304007577765) (lf 109962706092076) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124504285601153036) (lf 882806691161735176) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1044961022799544484)) (node (node (lf 11879456909) (lf 3359091) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 117660227125306) (lf 1499191) (lf 1499191)) (node (lf 14295916739) (lf 8560262104693537964044) (lf 14295916739) (lf 14295916739)) (lf 16040681643)) (node (node (lf 981886983952621714) (lf 109961632350236) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1581121) (lf 116561923440716) (lf 1581121) (lf 1581121)) (node (lf 8120901717) (lf 7969876227838769135638) (lf 8120901717) (lf 8120901717)) (lf 111830139851395718072385586)) (node (node (lf 2885984291) (lf 123158187999296) (lf 2885984291) (lf 2885984291)) (node (lf 56630151028807) (lf 74775045242888) (lf 56630151028807) (lf 56630151028807)) (node (lf 12913153249393756454942) (lf 1044936279760633894) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195139))) (node (node (node (lf 13221601413) (lf 3293511) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 119858310889516) (lf 4228243495) (lf 4228243495)) (node (lf 121509793800333) (lf 8191327221019652587528) (lf 121509793800333) (lf 121509793800333)) (lf 135805324288167)) (node (node (lf 14161240211) (lf 3473789) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 112163071557696) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510599237829) (lf 101165807435796) (lf 121510599237829) (lf 121510599237829)) (lf 1941709)) (node (node (lf 990879889489084556) (lf 8265105201110486532124) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1153027620231119008) (lf 8486466160781729382484) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1008925627905638600) (lf 8560262112390119358490) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 7986667575)) (node (node (lf 125905692565667) (lf 119860458373196) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035945575865450695) (lf 5682227753418909384712) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1585320401457348696) (lf 7969876242132420296752) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244301))) (node (node (node (lf 112710479126669) (lf 3359063) (lf 112710479126669) (lf 112710479126669)) (node (lf 11215908654132681342992) (lf 7896107283534492270646) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714443) (lf 972854491231715340) (lf 16040714443) (lf 16040714443)) (lf 62129454243941)) (node (node (lf 963870386419851410) (lf 136349911810076) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 94905178124558541550665754) (lf 125357211287616) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610110881943) (lf 972885277557686292) (lf 122610110881943) (lf 122610110881943)) (lf 16175194287)) (node (node (lf 12819112095) (lf 100067101294636) (lf 12819112095) (lf 12819112095)) (node (lf 8338874188302428700867) (lf 136353669906516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 120410684874907) (lf 7969849211738563002400) (lf 120410684874907) (lf 120410684874907)) (lf 136905775456441)) (node (node (lf 126455515504802) (lf 1785946) (lf 126455515504802) (lf 126455515504802)) (node (lf 128106595147973) (lf 6124994647185017716744) (lf 128106595147973) (lf 128106595147973)) (node (lf 17248821409) (lf 1044943977549987910) (lf 17248821409) (lf 17248821409)) (lf 3195163))) (node (node (node (lf 1302673) (lf 3506533) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 123157516910646) (lf 3959873587) (lf 3959873587)) (node (lf 16175079625) (lf 7305631306099873546252) (lf 16175079625) (lf 16175079625)) (lf 136905372803303)) (node (node (lf 10404368998033204142098) (lf 7084387479601361141788) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738356244535) (lf 9150593976835685220424) (lf 35738356244535) (lf 35738356244535)) (node (lf 1777753) (lf 6493992586751244533782) (lf 1777753) (lf 1777753)) (lf 17248952559)) (node (node (lf 87046201075363972919820304) (lf 123157516910646) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907840344261) (lf 126458467762266) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241755165) (lf 7969759141945038684196) (lf 6241755165) (lf 6241755165)) (lf 893021)) (node (node (lf 1417261) (lf 7379517379178834346028) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 7231844327605877866504) (lf 1663051) (lf 1663051)) (node (lf 59930430971973) (lf 7969885260326791331908) (lf 59930430971973) (lf 59930430971973)) (lf 3195179)))) (node (node (node (node (lf 1409359877) (lf 3408193) (lf 1409359877) (lf 1409359877)) (node (lf 1062946280693907620) (lf 8412634126500250615852) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14832738507) (lf 1044936277747367944) (lf 14832738507) (lf 14832738507)) (lf 61029942616135)) (node (node (lf 1187977) (lf 3375481) (lf 1187977) (lf 1187977)) (node (lf 11437512784544503578646) (lf 126456320278586) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430134419) (lf 855766396733407252) (lf 14430134419) (lf 14430134419)) (lf 130857723052202)) (node (node (lf 33537319477275) (lf 8412634117704157593628) (lf 33537319477275) (lf 33537319477275)) (node (lf 1441187618913386528) (lf 8855419052257054507084) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 8120901705) (lf 8191327228716233981974) (lf 8120901705) (lf 8120901705)) (lf 1859795)) (node (node (lf 12013838499) (lf 1572928) (lf 12013838499) (lf 12013838499)) (node (lf 12027736550504451858498) (lf 76974068498444) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 123710025162959) (lf 8191327237512327004198) (lf 123710025162959) (lf 123710025162959)) (lf 3326211))) (node (node (node (lf 1188989885118226436) (lf 3195211) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 11879702695) (lf 123156845821996) (lf 11879702695) (lf 11879702695)) (node (lf 5302214727) (lf 675616911396077580) (lf 5302214727) (lf 5302214727)) (lf 127008828350631)) (node (node (lf 3691241495) (lf 94568469331996) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651925142) (lf 8855392024062220468288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120960574963908) (lf 972865486348091412) (lf 120960574963908) (lf 120960574963908)) (lf 16175177901)) (node (node (lf 2214846491) (lf 8412697168098940895260) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 8855419056655101018196) (lf 4765294659) (lf 4765294659)) (node (lf 1117015867454554312) (lf 7969786161343779700768) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 16577781975)) (node (node (lf 125905692565637) (lf 136353133035596) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259987013) (lf 6493884492663606050824) (lf 57729259987013) (lf 57729259987013)) (node (lf 123710025212121) (lf 882809992917844030) (lf 123710025212121) (lf 123710025212121)) (lf 3211535))) (node (node (node (lf 112711552835717) (lf 3440987) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751783085) (lf 8043699250522946633782) (lf 106114751783085) (lf 106114751783085)) (node (lf 13893214409) (lf 6051207673089068548108) (lf 13893214409) (lf 13893214409)) (lf 62129454243913)) (node (node (lf 2214780937) (lf 7379472334386467536924) (lf 2214780937) (lf 2214780937)) (node (lf 104466155454634) (lf 8265060189303468556360) (lf 104466155454634) (lf 104466155454634)) (node (lf 122609976631495) (lf 1044946171204288532) (lf 122609976631495) (lf 122609976631495)) (lf 16040911023)) (node (node (lf 14966579355) (lf 116559775957036) (lf 14966579355) (lf 14966579355)) (node (lf 55530505183301) (lf 9150593984532266614870) (lf 55530505183301) (lf 55530505183301)) (node (lf 990912328639266970) (lf 7969876233336327274528) (lf 990912328639266970) (lf 990912328639266970)) (lf 141303956054201)) (node (node (lf 1400875) (lf 126459138850916) (lf 1400875) (lf 1400875)) (node (lf 13490512009) (lf 7231799291609604079624) (lf 13490512009) (lf 13490512009)) (node (lf 6778806339) (lf 1044953873154637912) (lf 6778806339) (lf 6778806339)) (lf 3391773))) (node (node (node (lf 1695903) (lf 3342697) (lf 1695903) (lf 1695903)) (node (lf 1466515) (lf 9150666024534118629430) (lf 1466515) (lf 1466515)) (node (lf 1080987069697327304) (lf 8560027917512914272268) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 132506789388489)) (node (node (lf 120407194837147) (lf 7527136358968959959068) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732412989545260630046) (lf 9150611991234194735176) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 5973401685) (lf 6494019608349008805910) (lf 5973401685) (lf 5973401685)) (lf 132507057856689)) (node (node (lf 106113677893777) (lf 1490998) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907571875973) (lf 126458870415456) (lf 125907571875973) (lf 125907571875973)) (node (lf 14832853149) (lf 855785095276511268) (lf 14832853149) (lf 14832853149)) (lf 2105581)) (node (node (lf 26941055082509) (lf 7527109346167288709164) (lf 26941055082509) (lf 26941055082509)) (node (lf 1486237360290619458) (lf 8191075019440519381000) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 107598678058756990325784612) (lf 8191327255104513048646) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3457325))))))
set_option maxRecDepth 524288 in
private def p35226 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e760528f989f3720c441fc8af107d3e6611e80828f7b01d43de88ad0f5200fc0018ee884d309a40414f978c4a2dda7cac44f01053e4e0528f91847e020a7c6c1491f190bf618b82fc9f1f130c3e54f8d815a3e2e14d87ca9f130b4c0cc81e49f0f01ec1394f85814a020a7c1c5f303853e0626180d49ef3023c21f8f789eff023c22286231ef11f063e080749efb130c0684f7b88ea020a3e0c7c10f5a00fa3e3c7c700e93de61e3879a9eef07e45024f7586e218627b9c255133d3dc618c890a9edf1ef403a4f6d83323ba27b5c16d12893ba677481c8913322cc44c87169ed31eb44024f67863209727b2c07d1db53d8e30e81d69ec304f403b807d0d9e0bf4371831704e51fc63f881cc902f221c40b4f5f8e0a09c23fcc8650ff13d7604084869eb7058c26b80d09eb31c1472e4f578dea39727aac2d305fd20e640d88388f431e8403a4ef983363be23dbc7ad0f6d3d4e16981e09ea3159424885910a8d3d3e2c88b7c9e9b0904188480f9166203a7a5c2c7057d3d263fc88650f753d1e38282729e8b228c4104f43835e0a4a7a0c23f03a93cfe3a58f3d8efa228445988b08e9b1c9c24785170ace1d323d2c7a510a53cee11f8eda9d1b12242dc485d9166217240ec1730b79203640688bd1039228e45288a28f8b1f1403a484d916621323fac7f51d1a095a79cc4411dc51e9e18d87a710193cde0c183389e6b057418a4f338cb238da798c1c305253cbe0188f1c9e5b11440414f2b88ba16b277dc14f1df53bae0b08eea8fef057405c47bf80ea1efc3fb4f29915a1fd274ac0311d293c9e2e184f09e4b027c791c3df00910c3e017830e9e43066431281ce9e3f22743f64f1d813e01023d6c89d0f593c6e04980408f9701d43e580c49e33028c2e9818e9e2f01fc18a4f038fee3c0c12c47b5915e1ed278ac099006a018a789c29703993bfe0cc8f0d03c61fac77ec8af0fed1fc677f87ec8fd3060c19d47a18f7a22b43d9479d907201d43d087c68f2b1fa43f887950f3a1ea441b8efc90671f0403a479b80ea1ef43e087950f361ea44198efd9dfa00fa788c89d10653c3e3f88865106d3c360cc81c89e1718941a183a29e130d0c26583a29e0f00c47324f05809e095c3da8f03915e200a780c44b01051f2e3e58eff913a1f02404c79d10113bf6002839c9df7132c0624ef984960a9c0ea47db910e1f6a77bc8ad0fd11f5e45787d6905f22b441747bf915e1efa77ac0f70f331f5c3cc8ef38f7e01d2778c07704d91f363e688870fdd3bbe09a80629ddb1e743f84eeb8552033a774c7f100ea1e743e24ee78332071a772c0af022d3b8e12b8075100222b43de4ee180ee3b7e03c83149dbb092c76dc19b03a9223e0cd81d68f471e8c4474e4b8066392a187c09300890c36187807d06193b6603f83109daf0dd42c384b89dab14943b34ed3834a069c3924ed18cf61d8a3a6c4ad10a61d343d2c7a511513b3e2b8816d0b71207640e831c9d9b1cb433087489d9703c40934eb19d622032764c25306353b1e051818c9d8b09e41474ec38e7a0b243b342cb8e7a1e2c16587669d5f1e1c75747a78f4e2072760c19d006a070a75fc4930a4a12ea75ec4931d77162425d4eb9903a202e45e880a9d6f02042d74eb582ca0c4a759c7270e99213e2be8784853f030c14f47e18fc222944274eb1917a227a757c6770ec53ab6341876290af22f442b4eab86723aa6135826301051bb637687849d4f1cdc28280c309993a9612381f49d4714bc3c487629d431d2474fc5b70913228c452886a88ff11fc03d84889d3b184c3c184b89d37003400a838a833f067c0ce82e49d33139426f80b89d2f02740204e9587e6011a749c7810b06062c0c481570669395e1a68e569d231e243b54e8f8f121e343474e8d915a2002745c07700f616b2744c07b00fe0622743c3b30e7e0ec2742c8351d07221c3e64e81876639fe31586350e4939f613d828c9cf71df443988a5116939e60cf81a10e4913b639f84ed08a60eca73bc453076139d639d85a68087028c1f780429ce705540c34e7188ba020a737c7190e3e13ba736c1590b5139ae3c5876a9cd3026c733c1550311064604d80408317064403b818a9ccb0fc40224e638d8a1e12730c5c9089e121a72fc68f0d121ce43924e5d8142396e19582729cb3090c3704e5788a61032279c4f30e3613b22ebc5d70b9e1e122e3c5c70b821e1272ac4ef09da1cfc7294e49868e3922729c44d07a616ae1a283b28b4f16ac03f85a69ca305642e48e4f889e16b2726c44d07be0eca725c09f07d2010a724c41d1c8f112c2064e45889a0f7c1d84e43893a127c3918e3f051939063be831b116222cc40f4e3f838206e400c4e3d8e6214743a64e3b8b161e1271cc1a303e938de393874b0bfa38d64508871916621c23ffc77d0ffe224445b4e338d8a38c62c187849c5f1c8c1474e2d8aca151a715c0b7026911e62328479010538a6393872f0a161d32713c0b70221389638f871b0c9e1924711c24d03a92d1e7118b4709fa2d72711c5030a1e2ce2710c7270e621d3270fc2f105e6283a70ec90905de23aa70dc4970932006270cc6ab04aa1baa16ac76f04ee0bdc17482d49c2f068c12281dc9c2b15943b685910922151252cc6a90ade105252bca5914ae14645364a598a06141c52c420584aa1aac10247498e4e1d22709c39907a1) (ReplayFast.packedGroup 6 0x156a74ec37b1d39436e2f38018a1b3214c4548eb2a1af091c18850d58f1e1e12869c6a9082d43461c084bea19f0d642fd50cd8bce179400c50cb8a1e04ec0b485bca16b12542ac426984c209a27a2c567216906067a2831c82f706040bd8082a19307b434e50c78bc6185279ecf3d0e9143160f682dea18707b4860c27b05bd42fe2988eac82530bc40b88128a17b3d4442f90bb91463aca85cc44f08fa020a85bc7910f0942d62478548a167091c16e8f34a163110c43750af812a020a856c57d0abd42ae1a283d5076142a601b8064a14f1ed441850a586860f1c7d4c39d1f5200fa851c15901463e52742c4cb114a3a1406250a18046023c1e6803ea13f17a434d4db9845a0c643e2881905f5009e0458413004e014a6dbc585027536d66db8db9079636d26dbc3c1078a36da84ec02f00c9426e0578fdc8b47168c24d8558a133056c057810ea12f1b1421d50958aa6389a849c15b019d424624d85790b361562847c1c304fa0a3a810c34509ca4082813c6b5204d42360878113016e1562845c1f9032e3c0a844c271210f0204241508582aa0c9c0c7508387de012283dc4db07b6034c83d9018a10305942d7507f8be23f9a320c243209118ee31d86410e4941f62c48784a0f70a94157907986a20d3c39247bf84660b4c3df50778bae062a83aceff071541ce1988784a0e311341d9506f87b60eda812c32d0f09072e81281caa0db09e4146506b813a41a61f88048a0cf09c43c783369e8f02947a3506585a20c52831c459077141861eb83b2a0bf0d1426d9018a0bb058404147b78f6e014282dc5c9031d41660b180cea0af1adc35050558dc61b2a829c00d008141462f18612a09f159444b504d84861bd4138504b80fa061a383c7070e021e12824c6fb04e5411e0408480a08b1af43c250438b0e1e123eac2d304661f547949041000e0792820c2d3029203d281fc31106260a04172503d860a020a81dc2170d421c841475039848205943d050378d7a38ea738c1651ce140d637085e90d4140ce29184931dad40c636a8082a05f00e41c54fa782c23e9a816c0d1002a0ec2815ceff071d40a622e90069ce3093c73850278bc61a82812cf0f0741408e35986a0a04311641d8501f8c0e1c92732c09f1cc940762c384baa0371d841675019889a0ec280bc28b0e49405622684808e071c0c37e8784a02701e403b8310a023086c3c2500f858e0c52806c3450715402e00b838ca01339e40e1466d83921fac3f9882b107221fc1b3839f09fa19b2803c24f0dc1401626b80d4a007066477b8f29038e079414b900185a20c2a2d5c45b0b553e367c680ce9fff00c40204ffd8c460cfc1ce4ffb849e3fe622d80829fef055c0c34f0384523c0c0f14ff587be1f0a7f9c6a711013fc6033858b02693fbe12783109fdb1adc3c24f8d81620a3a7bfc34507193dbe04c843100cd3d9e1a2838e8feb07e40cb87f49ec3028c0c44f098efa209418e4eff86960d243924e93806a086c21c80669c5b093c1894e1f8f0e1daa70ec8b510da16da45ec0a3090122ee26d82c387c20eda15dc2bb0e3a0b0a45cc1cd116f3c3c1ce48b388923d823fac2290fe922c61158f7e89db13b427748af845a3d9a2ccc4490b3122b611b8f8c914b110478448918b163a4a445c2311dfd15163b685448bff1ca42ff46018e521802258c72b096112be39584ae895b1cac256474b8e4e1d2a2a4c76d0a91151e3b6854691131db471642d98ede0b6216bc76f05ad1d3e393874e89571cac25548879c3e3872102c2ef0409180e39486028bf71ca42fd45fd8e5217f242cc8a510b121ce4528872910322cc45848479166211a3fec8b30ff91f7e45987de90df22b47b7483d915a2202413c8ad1079209641388249027209c40947d3904e1f4a436c86f10d92186437886090b721bc42d485390de214a425c86f10951f8e43787e290f7224443d48499122212241dc891107521d644888748f3f22f43cf481b9036222a43fc81b10fd20b640d882c90cb2194444487d90ca21f2431c88710c51f9644387e48f2f22bc3cb482b915e20aa3f3c8af0fcd1df645d877c916b22e43be48b191621df244dc8b70ef9225e45a877c8e2f226c38b479f912e1c5a005c79f00151e5e3cb800a9fd70b4c0a4823305f53d463b68f509fd3162475f4ed58e763b52756c7871d5939860518e609d5f1ce47574e77869a39da783c09f1e0d1fd63fa81e29fcf17bc00c4fe58f261e127f1c4350bad3f8619787850d82070a7efc7911c613f760aa80ce9fb714ac39d876284af08b4048831904ad3f663c88e329faf01e43704fd58ba6062a7e9c6f31fa3174c2434fcf8b9a17543c24fcd82b217140c44fcb8b92062a7e4c5c503153f1e051818e9f8b16b42d78fc38936157a7e0c6b904413b9e05184829033219440c489d8f020cd240ac23702920b4c77382ff0fdb1fb444e8814908b206c42247d5915a1f527dfc15f0f413ef60aa82ab019d3eee0aa80829f73066c0e147bf8f7e07923e1c031008901d63e180749f6f00c40c84e9780623a5a7dac15902693ece0528fb1889a020a3d0c0a51f29014e3d080529e3700bc78d4faf813204ea7d6c5c509e13eae14d8ee69f5320bc3d44fa7849e3cb244ac895104e209418f4fa58fae20c2034c09900d13e8e26185b09f430d0c1ff47f18fe201d27cfc2311dcd)) (q (ReplayFast.packedGroup 6 0x49ae38d8723058917462e885cb0f0949a612a82ef063d499e30992658e3e12fa931c53f0a7a49862c38493097d497e306868ea4bb1784309525b914e1d3a92cc5cb0e05495e3d2874ea4ab1c8c38e84f49b9b495460c83cb1b9949561e283bd182d494e3978eb2a4a305c42de524f87860f246154df7a49e37dc1e78df8a49f0f2c1e68e00a49b0f041e383c51bf93c361188f0ca49730cc1de8c2ea4931afc3c2520d820a4832923c5d11c751e7e3a4879f113d49162f08614a4871c7c38c84f0a4831a3c34685e10c3148fe41f87eaa47b17742fd46518dee1e12326c6510e32193291dc58721d948e66218141187d341e1e28dd698ef341c06f8d4698db31b4694812318ed31b6092811b18d9345668a80df1ab948de3049016a1a3124c2c390d0a46b101c34d52338aaa16b2918c323031d48be2c484be87f30d0c1fc522d8af61e12915cbb7178e2ecc5e2c11d17892ede5db8bb902462fa25dbc12502362eda914c00900063ea2913c6bb0c254896133833aa4471b0c3c25221891a12aa7b4cf6904b1487e60d80e117b5384606c8bda9c0b381406f80e51939381665b80db19d1380e06f8d4e9b4b1af42404da38f0e121a6cece031b46367430f8da49c07384470186211c09384631186251c2137566ea86251bc9219e4338ea6a43b082c136521b8afe1e12888d111051948662f0864e90cf215c433521787e6012290ac041001e0752909c6970d321922908c22b1dd11e563ca81c89d733ae418e520f8e3e1c8c0d6520d85020b82905c33f077a0e6a904c195240f08e40e452058022005c901ce1b0979480622d83b2a3ff01fc03d818e8f7310a42a9c347081907862a9811681eb3b4c0ea400185a607ec3dc80f50002001c0f047b98fba1f6c3fc87b91ea6000c02751fd8a8603e217fc15104760bfa0f0c22903c102b60a380ad01890d561aa8724a3f708c40e751f9914221c42fd51f7892647d63a18724a3e31ab48f851f3892e0e328f8c35f0cce17ea8f7c15722c147b6353856d0a1a19941b09104a3d71e0c09a51e9880e10ea8e9c5e123a5445e30a86130072445a8f3c74309d5479613f8292a3c71b140308220a3c30db41bf8018a3bf00dc03551dd8d12475a8edc1af0bf9476639c91d78f161d928d7c575017646ba8eac5830f223fb28e9c6750c25474630a87210519473e29591a6a39b1ce43b251cb84e20cea8e4c58f0b6d471e29491a68e2f1c5c8e2c8530955470e35d8784a38315b42de51bf8da61c22654ccb71952047462651bd8a5a12e28ddc16d0a3a16f28dcc783044145be2c0916ea36f110c8dac6cf10ca1f1285dd0bb112d46ce3918292a3630c5419c429f8e6e0a7a8d7c48d09fe12b28d6c67d0ec546ae31487249137226c3d186e6a347226c43a85faa14b10fc8524d258e420a4a634cd2518d1324e6688123192534968d18cb9024631ca634cc691a4946a63d284aca34f1cec3b3510fa21e12aa8d2c7270e922284655c87111021c442fe4c699956049463451a38236047462751a1824631e28cfc2450346075a8cec3cd0bf226a28cdc23f111d27164e289b323330d7c4d141a9835206ac392519784521f128cac5af00ee12128c9c43f06860e8c7cd83fea32317142d75061868a41828c7c0a1065609b2785c4431e15463631283a0a31708dc0a88832a313022c0488bb8a30f06540d85185812e0834033518382ae020a8c0c705065609ba8bfc0a102b2020a8bec5d30a6d45ee22d83b6a2f31c142268482a2ef08f48bb4f8383ee3e0a8bbc20b22eb06740fa4b018cce198c5804afd8cba198432c8afca2e7198c3018e350e95437624d90dca2e316148b7c52121d945b601c902a9e933d241674e4185de095472051298f46229a7a4c30d04f644a41868157031e061c29482e502023f7418980811e921724279516b98ae038c61f51698d461adc2064f49831e1e240c385850f0a1cec29487630e060f7435b8482998f08ac1178cc683c307ec0278f4903c1459e03c818ea2cb0904136516390da22d28b0c2470105457e35b869ca2bb092c0ea40a9815202b4620515b816a045a3cbc7970f55456601c8018a2af17ac8aac7410e49454e13286c500b208828a8c229032e07e40f1514f888e187c1ce514d82b602bc06b511f88a6447a8a5c15d05ba091c185514985ba3a928a3c5210a4e0e2a8a2c21904eb025c033426f84ea01e413751438b164506030813aa27f090418a513da0720cea47dc8fb05e22a2289dc5dd0bf944e63c58784a26f16043c251358b0242da899c581097144c63c38764a25f126c2ad512d86ea1302895c4b90e3e184a76bc4951dad44a60ab9127848e0c4a892c4950971448e2979108a2431acc3c2511f869a0eca1c9c7870f090e261c480110725447644d87a30dd5446e04c8066a23300dc2149117868e0e2a88ac7630e321852889c67d218d44463908618a21f214c45a510d8f121e12885c7190ec544262bd84950975441e2039090a20b213443885fb0e2a12aa881c495097d44060de8292a1ff19fc30950fd84f60a4a87dc105027143e63a184f4a1ef1d0c15f50f586f643ce24984bca1e30dec26050ef8e3e1854309803906920e2a876c493097543ae1c08618a1d307b417250e78bc61a6a872c79103060cda871c2f505c143862be84070ab1437e2bf90dc8fc71f8c45a50dd820a) (q (ReplayFast.packedGroup 6 0x49fa74fce9f1d654eb62478888a75704d409c809500cd4ea6007801707154bfe3878854a2ab17848aa4b499696146457547ed8a3a2d2a17dc7ed05f52bbe55d85191549140622a85ae89f713ec57792ff0a01141e9c882de89f7141c9d484fa8a0f2ccc5a4850715c94ea627e851315d92bde1d8864c89f72bdc27d8b5e8a032cec2808ae8a74f1cc43968a7ca74b1c9c85d53a38a7a12e29d0c4991c7d4e7e2c484bf273b1c8c24b84991c7e0a4a9cdd38d05c24e660ab8134a72f025c1385395a7220b829c9c50b0a3e2bb29c8c287051200629c7c08100f609c29c6c135027202540c7538b8e5e1cc453653898efe1d8a9c3c6730ed14e160bf8338a7071c6c2598762a703193c325937f88b60ec298bc6c1262d15260778548a6ab05a409a531d8eda4d5220bc04d082d217e249931c90b3216442f52e78ae24b9a9bec6af25154c76292931ca6f71e1c33b86db0c9a2dc611f870892971d042f687249287250c5b8856b1295250e2b2857112854dde38f871b26ed241648285650ade2c829bcc6bd0b0e4352482cb250ad22dca481c9030aca24129bbc1d10ca53cf63938f3ca6eb1c8416f537386b212fa9b8ce350e914dbe35d85e10ce2184a0f4c1e904454db639f8724a6d70a0418382dea55b1d049565369a6d22c942bb894ca6d315bc2b88926a6cf15ec24a9365807212fa871c0ef21c54d8e5a08569162d4d86140873d0e4924662b48918a6bf1abc44051c5a38a21da9aec6ad06c621529adc50d06c212aa9acc5670ae62c829abc039071d4d562478854a6a70d8c88253518f0e1a0c3b5534f8e761c9290ac09d24294d0e43e883690f74d0c43b4627873219842838eb3114e21ec3134f338bba1cb479950db8c3618541c290da9d930bd476451ad8e820b02887c73b0f0e46b242ac72b221d1f4e33b876481db030c42a87d301d94cf6396933ca69b00d403552d98afe4b621aac35306a9081e3ff82068833013445a884b08314d2e30c86150cfe0e2a495d34b269a24642b7892aa69b15c42bb8b0ca69715cc2b6857512394d2601a8064a68f05c4784534584a6087a9a1c85309614d063978ac4a67f17843388614a67b19643a5533b8d5a4a2a980c67726014ce639f8648a66f0a0418482dea66b0b7c0ae8110a66739ec2fe53318e72194a997c66113bd4cb639f8652a657386c25d532982da241a993c07f06254c962c38383097d4c8e0ae8310a61f1a9c98750cb8a1e432c3a7532188de020a98fc70d0e91432e2c588a910da432a98ec73b09d512be257931b90a621da98cc71f0e3213aa98bc37723a54c560ad80af02214c4e0518486a623198c374530f8cc64c36440930b91421d3a984c6730bc24c02983c5dd0cae1a9c8d1525d8ce64972982c88d0dcd4c0e0528272a6031ce432452ff8a06146457152fd80320a2497dc49f0e4943e624f80cb21f14be688288a080a708ec029474d81761d3297bc07d031d1226244874ea5eb194c325867b07614bce33d864aa5e3060471052ef870a06fc30c52ed82a6020a975c23d04e54ba64508748a5cf05c4093529787da0f6c3264aef8a1a143c27c8aee800308b400047bf82921efa782c08b1e094a2e32c928aa32b113c8ca4e85829e3a127aac2331ea93b2e1768ecaa49b1ae494b50858142421290ac23f242937de9268df6a3fb052c8fe51e98afa47a28c3c021230d4636223918c960319645805179814a45e28c8c15923214b960528f5e9ea708cc7a948af812222ba971c43f1f4116660a885989e4308d479051bd8b0246f296dc57f25b54b1e0d292c6a467057c919527782be49da7abc2431ead48963c79224a5c305540685189811e462286ec57f21b9424e0579092a2271aec8894e3d8e4e38f2873c6b521cd07860af81e0a38f1e248e3509582be425271cc2451c714b7e3128794a5bb1c542a452db820a157296cc10525af156c39182e4a5ab092404152d388b2134c8554e298f4a38a2968c8a30e954b3e14082bca59b148c25c52cb8a5a125489952c9847e076a963c2a303b14b160cd81d8a587178c35a8614a2d345a434e52c18dd644a43a752bf811e1e527a4c3231e914af613d82e0a3f70cfc1cf51a183f2095a3cad2290f2934ce22e81650b5924060cc91fa91f723ec17482ed120134ae49d82ed152d324e6498d3298df31bc8d08d2aa577160425d4aff8cca2bfa95cc7430e820ed25c4c6650cbe19a45c452b78e82178432452b5935e19744d54b0393522bfe33489e293430d8c1b089a095fb195c332866316052bee57f8afd15f5078605b81e0a567065411b81c6a13b024c84e52b1833a070a957c4950ab53b2e2b58ecaa55b1c9477f92ab8bda0062954c34520314a9e1728314a54b18c490052178136485a919c45524654a8e0578eeaa5431adc2f784050d354a7e0508187031e09b4139929d8b0a4a6e3c692488573193432482b90e7e035a94cc16106254a5e0f6821ea52b08fc0eb52938fce1faa948c4ff0a0a142c5a4528f8092011c03d801107614a3635685faa5171cb42ee91f90e954a263568e36a40f189490352878b1604ea942c60f250709e414952818b0e12fa93fc567091e12aa93ec1952421458e8b185bca4f7170c2a085a8a4f31b4c32652778aaa044293ac5c30b5d49ce1908312a4e310cc381526f894a1c92637c125023631ba936c6c11c75) (ReplayFast.packedGroup 6 0x41f43c786bb0f0a3aac0bf858b29aa1202a6dcc1b199a036c68554d58daa112c8734f3586464af2755cad11d5653543c7900f0382011ca6d83370676098c0998ec51e69536e29f82c70266424c652504780f2411aa6cc15d022d3aae80794d9204e439c36a878f02660b7475554d98a7e178c2c586bb222e19c42bf858b1cae09ec099828f01fa040491982c7019e13cc3a2872506a61292a6ac78f0d7653543c254d7868e0062a6ac6bb201e505c2bf858b21fa0a4c39094d38c32532ca68c3471c8d51362c5857f0d76178ca658619068e3a6ca26840ca997439c35d85e328fe4d2e00780172695513603f9454994b532c65f8bd101be3292a0bc2670449403ea26878f282e403aa66c24f0629505e35d907ca01f5334a26878f0d76534480781310f09403e0de80350f1e1aec3c2878f0b16019c03c807700f6025ca0b900f0671534635d82930e42186430a9119299f1bcc87354cda89a09ec9fe93c7052606f488d54cba9922f8c0728cf0a993036406d8bfca98f357ca62cc2d2983039466b548386a61032a26d483289a5302a61d3df2959530635d9050a7bf52049ef541b80ee506aa5fc47122351406280855ea97b11641d954bb9ade30e406f8d20a96f03eca5b8134a97305540c754b782aa02e2a26d4a7289952d655182f715055136a5a8035289a446aa5ac6bb290652ce6928618a61b1c9c98654b18bc61aec87386a1033a51faa57c57f0e0552b613c91f4a95730946ab80df1a2552a620590e6a94f162c381544da89a52963909100a9470efc618544d8d76520ca2654a181fe156aa4fc1bd21f95276080939aa9371ac44e05471a8e21c22a2fd45f19a1526617582ef1519525ea3e828ea92b1d04a49d46f0e4952461a28018a91f0d14a3e548d92fe263417b899ea9171aeca3f90e6a72714749c954898582521e0598724a90b273493f89d6a90751ac7b754818e864beaa3fc6a10dae07d2a3ec27d04fe0062a3dc37328c142ee39393a7217551be141946e9edf00dc7b7547980fe0ecaa3bc4dd28eb13443925473947e28dc2c88a34a8e31144240546f850a0062a36c44f090151ae0de8ac0a8d309340eb5467889e16baa32c70f0955518e2b785bc9f6b3ed49c64e03983a380c6865461a3ca0a4c13e8018a5e30bdc17492f096af03ec0994b498e86127c142872495df16249954ad196ae145c5a44ac1852a0a4c13c82ce955706f4112450d95de2aac560850d15a12bbe57785130a1e2aa25abcb0716ae14345c2545f9a26036c6124ae38a222b8aa2ec5852219516e0588724a8b305642d7431182ae0c42a2bc58b212d515608b8132a56b4ad44d654538afe1562a28c0b109e11efe0cc87bea89f015409b52d78e5e275281fc4a30ab52ae612182728df3178c35c81ed0d3a2ae437c81050afe4b5c171824f02ca40fa37cd44f1572178c35c81ed0d421a74030858b24da4bbc8f184050446090c37c81b704e6028400c8101026d513e2f186b903da1a743508457081a0d1ca26c1bd0c3140f6181903ca8971ae4a24c585216d4d8e02a826504412ae60f681bd04f64304146832124992a9e55c8515154d2ae655c850915494d669ac9362954f13fc55354478a2e2732a22cb5309fe2da2509c5170a3e284aa21c51714612bae28f851715d5289628b850b144951062108784a87f1cfc325543d84f60a3a574cae90a2a13fc5784ae996761424574543b89e2416427554398e622a02a1bc1050abd50d638d84b8a86701e403b8312a8630d141da4b8f8cb62e3aa17d11b027550b63338663135950ae13d93faa7df1e440c1858527de04ea52fc5670ae6297aa14c0c31a15509e3a0864aa61f1ca498753ef8b0a4fba86ec59b21b9347e0c1942499c3347c61b80db19c1509621a9286a8431e34a105423859e0a32a10c5850f09507e1668336a83b1ce43c485331da1506e03d85b0a83311cc230808296b3142c5ac54178f1e3aa419d54158e3e125c9c054138e7e1c94955c5eb255550464a58018a81f0414170540d86de12faa05c49321da12fc291940980720e34a03c0170385496e92d85fca80b140c2878a24a17b140c85e5403820a275aa00c52321d921662488858a7ff00e480453fd8f1e40da92dc87524b5216639b80c310b14fee167828e90b3164442c4adf86c62b7a42cc8590a8d2b7e1b08adea7f31e1c3b1459580ea218c2ca53f780ba4a1a9fac58b27d94fce1b08b168fa71e1c39e82c90fa53ab639d852b1d594fc629587688c030d6430053ef886a1e129f6c6bd0725225644a86ea9a07030c6815305813604ea8f6d1ed26094fae26f9330a25b14c4896485990b21332990c45f26414fa677f838ca7cf41e41dc53e589de13c422c85aca7c7093407a4ae38a3614145714aed8a2a13fc57650bd8e5e42f29f0c07f09014f7e24e8e3ea7bb1a047ed53db8166034a433c8670b6d4f66051818f27af01fc24253d584aa264a9e9c49d074a0d5a9e8c73b05921da29e7c49d0e494f361fb8f44a79709ec166828ea7930b2476253c783820a4a9e2c7650ed61cec29b53c3a75600dc09c4ea78922164475353c19c3225729dfc2a705bd449e172912705c11ba612a86e8a77b0dfc30b53bb84aa265a9dcc19b0c9d4ede2f093b2a6ab03bc9aa50ff8d7643fa9dac5e10c2d4ece1d49338a7631aec99f4eab81fa04bc75553af86ba)))) (q (q (ReplayFast.packedGroup 6 0x2d3e5b284ff169d22e6311823711714b7e22392de8c830cac32055c7810e00faae2c44d076d570e2c384c0ab830d7c9464d278146176263ac72b0aea2202635c1630b61046e6358123023631d2635cc6b024a349a657ccaf18a556fe00880449963315c658811d197d56f6656811d197532be65e811d195d56ee6288c4718a6111c0ca833f077a22da633cc710236319a691c1231a4556de90f95b6ab7304940918d2cab6f278c4f6865713d144a689486eaa43f487c4f0865d13bd487e32c866313cd342e90f80eb01be342a5eccbd901d6037c6804bd997b2038460842ad83b6075c1568ed2835306a40fa55b582ba0b7484655b388aa154aad8c0e1178556be8b785810b86058c25d849901a156b62a08110ab570d2c1c655a983523a92ad3c785085e1c1cad2c0a509054aa61e992a8ab4701dc03f8482ab4302cc06b559d801a5672acfc015001a1adc35a838c85af09dc16b550f82be043a64dc16301a92f2664d950f17911fd66258c450fea3122acec0150719566e06c8c4ca107027c84155998d725172a5cc09b2971565e0b18e4eab2b17843398614ab27068c12281d4ab2308fc139558fa71a055409a54e5815e5392ac6c0d501a601dc0068044ab17114c1a683b8ab13188490487f310fe19aa3cec79d073a561e0048ee8ab0b5614569816d121556160b9816b129939661218f871cb1553e35a954eab07112436855818d7e087aabfc407215955f612681daaaf7058406a55798a2e15d49d24f69811e3da401f5577a4421e9492955298f1254a29f8c73b27e144c61649130aaeb17ac1d6864ea34b1ca48d2870d0e164ccaab9c455081928f6391871d09dd28be5178511147955c628e8517145155be35b9138aadb17a4325556b88961b5434d556988161562ab3c49f09e155961638ec4aac70bb44405561858e41b2aafc78f0671557601c94d69baf18943108dd6a57f08ac95f555b82a6043aaacc6bd0d8a09ba6d1ce911b461daa905c4452415555e04f955582ca3e52aa9c2450105554621f8343073540861e99020835707d40d5869a86530ca43c24365867e0ef425483649937039406f8c9aaa9f178c34e52af8af64aba8f6c6a723d95536047803eaa9717a486455498e3a0b82aa3cd0509963702aa2c56f1101550e6e586251b8155062238195116d54fe1fb869aaa7b15bc2db553b86f643fa73dce7b251944a6894874aaa73036ca9bc0d918011e5e3cb803ea35346a43a4429d84ee0bdc14e553585024312a99c6bf0f1e099c38455319142213491050c98d724322a97c37b23a554b63229468a5cf0bc49734f5582923d52a94c73b2a5153b62bf94eca9ef1acca7b545780c2515aa1bc57f286d4bbe36292eea1d71b0487551e98d6e47a28bcc3dd22f138462bc8e10a07f15fc81f550b8d86542a892c57b224922ce11d88b29b73050c6dc503b841640ea801c231200500a601483c3067e17e425483669e1f18947858f0f039922de31288b7240d4d7e394935e99571ca4655552b8ad2225aa94c5290ec5549e13f828eaa4b028c7964ecb835e180a0c0c1810e951f862b5848f017612b43f08ecaaa4705c42b885b8aa4300dc099551f8d3a38e4329551da9ce09c2a51cdf7185a528c61c551b89e25466a5e84eeaa2f382c6ff83c7186d5456a379480aa270ebc36c9338aa231c6c38e80b88127024c033408b8bca0dcc3094001811600022d1c57f0b454c762b3931caa1f039406c8bd88c87190c39254cb8d76178c88b94ca8b47514c2af85a302be020aa86c44b090152763a0864ea8f74e44a4e4eab870e51ea6bdcd7b037a3aac560549d8b12527400c550b8bce06dc30a52f780f24bdaa84c153022d52d6a5a8adcaa0f055c099534b8bce4d2aa82c01902024e52a81d3e10b594f3e3a193ceaa030704a4b54ffa57a055c893515784f2455aa7ec51d161953ee15787249c23166c8974e059c0a2fcc7088bcaa01f0e645b64fc78eda1dbc54c4d7b9af63aac7e3900f0d7604e409d815329f60e1ca3d81b91e322bbaa7dc4bf0e3e53e425f93a10c3153e61b98497097d53de369869ca5f71cfc97d54cba962532aa7ac1572026063a9a5c6bb269553ce0a9818ea78f1aec8634da782d204ea6bdc5e30d76369c6bd86150c2652c420e91169b4f3f1c35d87850bc6403c13d8c89278e35ec30a86130372535c37b90e69af73f1c3814d7782ca0b82644c101027132162b689cc98fb31f46d38c8903fa35ea63ecc7d03f207fc6424c7d98fa07ec6bb54f1a8de47d2a77c0a1031d53b60818138a9d71934a1f8e76a9d326c433089eaa07f040c81f51f5893647d257bd43f15ed09b6040826ca9cf08f4121869ca67f178c35d933f0da653568bb869ca9a7445c873544d847a07d27e3c58b0b0a16242bf86bb0bc63f1ca6a944d0372539aa26c5e30d76534a7e3d44d025e3aac2c292bd02ae3f1aa70c033008d5136a2681b929c216142c585890d76178ca6a94e7a962445c379869d090201e40fa544da9c21624807944ca7c301dc9f054e1a9c250f2a72c15b01a153862c285e30b12403ca708281278e14fc02394e5026603f408094c309f6034465254e585020a4aa71c0390c25538675582cea37f1aec33891bea8ab09fca2a4ef180fa3bc2a6fd15b05254596809916484db01ec1364eaba01e3aaca6ec585030604ea755c78f0d76) (ReplayFast.packedGroup 6 0x396c62552c780fe01f430e861f03ae4b1c1568c53034e55c49f3565d80fa59740ea5687852e0752364c08322c2092c1208c49188e1b24625564f88b60ee29a1d343189e08a4b278c48acaf564cb289214a68708b411d9342845308a411a93439896317405284511f21485661f81911886420c0708c569e47075400980d285670acc3928eff0166386c252466d87c6316a0c8cf2318a619b4b2b8c5b2106315c7258c51067e31347db81911f4a003c0068fbd187e132490a968703ae51a411f8c5d2686312ab43c1d3276a428c27989d0a42b0644007965718b6392c7db8fa50cda564c90a81d9276a596a791c09b1e4556fe1ef95bf1c99412614d8f9f0fe620e426491fa8cdb311c04d904918ba19b46258e970092010462280332106315c1ef95ba8cdb19b4629965718b61b9404d80491f6e0eec1ec9589988a3e94ac45049988e026c8248c4b0cda3c8c629466dacae316c8418c571c96314419f83c30c4608ac04d80411f6e006c6228fa5032a19b2824c2430136595482453438dca4d0ab42c3bb079a0ecc1a28c50a32f18741228c49047e312c1268c5d044e465c368c8650da1073e0a6829b10661f2c78f8007039d48460cc9210ad07089c11f8241188e313c0cc829b2d03073c3e680acacff08740fc895aacfb05040a1967b987e0ad462756798162521ab3bc19704620722b3ac0df2ce7033c61f565f8986132cb2f509b829e052c0a28c3f1882426c62156718146027c1ed8c43176603ac62b566f82ca1a5c60685b0acdb0274041566b878a170c62b5669846620ca7cec22b0462312c7ce8c48a4eb114493a4e45869a39128acceff22b1599e0a69665989a598e1558c3eacc301e403d86e0acbf035c61f565d83360694149565b98923114625821d03f22592aabc4452aae3162b2cce5d1899595e04d9068acab0cac6265653889e3162b28c2ab18991fee8a887fb1036589a9a1c61f18a23e941df914f268619aa9f3c7230e36187430f93e718a5593eac9964d854e3132b20c7c71dd2211400483fe9e0f027c78383bb0f853c1e7838c5b0dca08e422386252c82592e31284471e223c7c1ce8009240d592620e8c508d93188478687f310361b94310822b0d9158a63109628a5474a8c6265647a1461b6c730815908b20ea4b22c5c90b5d590eb1c8c4cac83220c367563f82c2035406784d7001a315c1e283c3176658f67328c5aac77093cb0b5639827a58e46218fdd015e03546208149189e0c8c7a4d4331e9158e609f9093188158de312833f088e0e8a7d6cfad09e946ae31791aaac6b015409d55e38d5e1ab45114ca98926578a5a1c5170a3a2d0a3f3c7e7195158ce56c8a9f05ee29f256bca7b15ae0bdc54e557189b2133c3924e21942227ec17b8a0499ef35345f980e319d132667108a7a98c7038c07480eb1931317e62f81fd03f2318a62fcc5f03f633da517d571145d58c62748724ac5f0334a50c74309dd31de2bf94a0982f31dc60b562d867e453ab15c44910dd0e4601c8390ac5308e43de5627846a1b32b12c10b2579588e39c956d8da655b2b10d2c92b26319ab0fc2e502ba0b7ab0ec5cf117915360af854d0225586e05d88d8ac33196c4d856178e421a5495356158e420a2c13e827f06ae00ec00c492983ae0b12488d6151252145448856158a1213fc487561394d62a5417b8ac2ac232a5c53882f71589583e35994e70dae1c22b06c09d009156ce88b83888a9710942a595b2ac1706e49615609801e005c1c74b118aea15dc588536d89264db2b03c3d30c25581624684fd0959580e2479601817612b2758ce211d620b52658c78d226d31be6378cb0a59b0dec96650f18b0214b487855ff8a5a4aeaafec5790f0957ee3628e3a90ff1c7439086488cdf007433795c710fe1ec2720c6ab1c8144c6026841a995f351406f8d0498db036c6654c07803a3c125e2c73d22612efe5e28bc6977b31b46574bbb977a301c5dd81f9177d301e0fd81fd180d3e9662285f918a130362d785790abd30164528fa523f92ef65de8c0503fe303286dc6c121b557e638e828c8c03122c38a8601245d543e3608612a4cb1afc1c950eb8b0e0e0493290ea96e7005425090ad2a1e1562106c20d04820b940ae8082958f25142b88b729207240c2b8856b158d57de2f1801503da0a24864902705ca115c086840cabeb07b49268223012e0192988c6a7262157ce74b833aabe3115c8034e6d8aaa39b28b9c6a722e557be382868eabdb060c2ec55eb84560722af4c3f52bcf026421890a8968b028411241818e6206021b2c51d168900ae015836485f708dc14d82fb039957963a082c4abc713d4277852324014cb6a1f932d07521a3aaf0c6b92bbf17a434e55dd83da07cc0e1556f8b0e55ba9a2c2e905ee0b5418d81df2689576ea28943aabb3092c76e81d5034a0a32a44c4d31ced0b0615e82c102c252248fb80d0a20b441497442b18e4a194c76982b0abaf1b1c373500b801e402a158c24b05620752aeac6c3037a4912ae9c6c30c295456a8a8018a5b7101c96d4d7782be35daae8c49b290557261c8852d071953de24a957e9d431cbc2c88ea0812700bc0494d23806a446a633c5e929ed1f9eae48d2318cd06c63f587e70361573e360861aa59b124c96655cd8da6427aae5c2492a4934d609f8145028634d2ae4c12518cd2d966e086231b15)) (q (ReplayFast.packedGroup 6 0x548318c59228e18943108c531da6316a8a3c1a32b05418e74c801520c6314c64d8fd3188e18940578c410346052414b87f09d3302c40578449088e110c62c8c5318aa3a64ac5507b800e41ec39f874101a941ee05980b120cb17a43924fd3aca23f4a323c63f0c8e1c927c4c64318ba111c30e800701aa1cfc392862d18b60f1cb21879a8347089c0098f890346075282fc0a3013e08ce621822981be2eca0d1c23318ba068c6298f89014e001c14b828520be187431e86dd0c86520405984a3187e16c462c8e8518aa1a5c1148c48a0bf3e241138ffd8026075a119cf89044e004c0ea823b20be313a0d1cf891ffa068c1428f89002a08ec1198c5d1892191434a94812c9d417eb268f889ffb3e241138fd3802607527ced1fd18a9190e31e86429f1f59bc25185b09f13311c118c23918ba001c2288f9c845308a41188c469eef41948fe4f49800e315c8b580eb189a310c15483231e9203527acc14f0296054461f8c412546313a7aac00701a13c8e0688c3e9da70f7480c4e5d8d0e56dc62d4e4d85064ddc4a54b9f8472132c3129680973b03ac6214641847a19020d2c61d034922e6b2c8c4291370a1405994fa8fcb116c00382432cd90fce127800724e50fae1218f2c85871b1c1ca864d0e0a313472e9181047a578212bcfbd1899078e6248193034f08d40f141a58c4a467c6234177813e012208fceed120102a60118c5080e70eec1f983eb18b63ff46284007800e2ecc0c88c43034a315c03980e1187d01ce0398c4b000e2ecc08f817718b602a4623807702c23a5c6278c45008208dc0ca8011034e07220d2c0731896001c5d983ef2c19047e3f98839023e05dc62d8007176602a462383bb07de0f7c1f48c5718a6314431191fb098a13240d28c5880e705dc62d80071766064462180a9188e04f41158091023e0eec1f783df07d2315c6298c510c460cfc3ce8073088a1fcc62c883902c60e7c2648c3e834f18743118e4d18a5047e003811f176506960b18c3e817b111405e8c5282ef001c1618bb2823f01dc0244007800e069205ec4490882317462a834d2549001e45c8c3f02aa310c046815b1882058c62c80a9188e08dc0038c5b027a01fc03b8b9d173e02f40d38c5d07da313437984870ec216cc7aa8c53088a01d443787e510023b4c6258257115e0c6435581770242047c44d4ed38de60fb4ad1807f00ee121c82686c50ba122e60038c5b00fe01dc05e81a701be31741f68fd31885190610592e4800f02a46238641000e02346218155187e056462c8157189e072c629808f189601fc03b80bd034e31741ed85d30fa31bec24341cb8536188c1e384cb117200240e540078c8202a4623813d000e314c31183c70f3a08dc0d2c7d1189d001e0548c47034a3164320813d1da602f40d38c5d0fa2313c8c58f1f000e30fc26d937f002a41ec6264007846e0a6c3f881c70c3a001c7c7917a9da70f6c0d348b38bd21a5c325464180fe01dc4598c5d034a3164222844118a6315432083bb079a447c628841d0da6120a320c8b318ba01bc0d28c59088a314c32087a9088231541a6803f034e006c01183db18a239dc20e914727c101ce03980a9188e188c22281cd18b2058c0b28c3f0536313a320cef700e602a462386410c3a3c340e68c491e4630fc14d8c4f02ae3b4a791c16318b2110434b8c548c833ca43e88c4f0c8231640d2c16302b20692769c0df18851f460ab8161034b0694621464180e602a4623844118aa447c1ed916b02b6310434b8f8918911346048808f188606445d940a981525944b2e40a9a42a02a20d1d64d189d02a60548c5d017a2eca054cc3f00fa068c0ea952d052e314c90a8bb301be310c626815302b2055c62080a918b2313c2688efa834701dc007804103462ecc0d2c0df187d068e0cd81a31892069403b8c4302a6055c62082e7189e313416986410c6f31246228c4b043a3dda268c7c90fa23bf441c84d10326066c0d18c4518923d4c0fb81f9231e312a268c1d72a5a18743198c5318b611141e3968a858701dc83440bd817a069e62b916b01d6055462140bd834e02f462141a7834e316c03e80df187e31341618c470556076c79181d50c6e134476942c380fe22cc0d38c5b01be30fc046813d02c2313c11d87c510ca058c62c82c32b053d561f084db21560ec429e853b069e22ee2c084be8587187431288bb18a502f645981a718b601f40aa815302b2055c61f8c4118b2313c05e8c4d188e5a24161808f1eb2312a161c23b027a01fc3e388ad1036130c26586cf18a6187416141a79eaa310c0aa916b034e31327aac0eb189a069c62b48b38892396c62c816322d5069e72d86550d8e01f44598c47017a30fc15581d503b63c8c0d384db2671396e22384490886314c62c8c5507b65222459c621027a22cc61f815518860234b1483bb078e0f34629905f18a122ce11c813d01be310c0ac815718b2313c14d81cd0fe21fbc3f9808f102e206c4598c4a817b037c621815918b2112462680bd22d601f47aa808f007a312c1958f4718b64b1c72d88831e225a2c4d883db18a55a2e26583a09eab055c627823b02b231642248153188204f403e80750f8e205c40d8e5b18b65a24367861d03b6467c14b8f5518915a2603f80770dc64f9e1f68fd09cb7055c627823b02b23164224807700fa4b1c36786e30dca) (q (ReplayFast.packedGroup 6 0x68c0068243189607243118c5b015e31041278c4f05a6134405882e7027e02cc05380130c6e02a407c87dd0fb61fe403a8f53088a07dc62c81c309ce407a054c00d00de01e412c8c5d049a311c1218c4b049231243358199034607240208bb309a204fc2a084650f563bcc21f839718aa553472480a888cb01bc12c8c5d049e02bc1248c41189e3124169824d08c919ae037825918ba093462380af1882093c627824918920b4c0cc81a3110909660378259189608f411f8c49188e19ac3f5866d0c3a3c32336c66b0fd601bc12c8c4b047e311c11e8c49033219b49038c528cdb01bc12c8c4b047e311c0578c410482313c11e8c4905a602c41738081002a0ecc1ee8c5b0c422a7a335c0af188201bc12c8c4b0482313c11e8c4905a608fc232cc470332068c3df425980de020405980b1002a004c12c8c4708ca314c32383b901960762232c259188e13442328bb3189a02c405981a300260aac7c481d888cb01bc03c905284b3134409f806f0102068c00a825918b211242328bb30cd6314c349861d0c4219b41d946938cd6314c0c88c4309a21f14404807924fa3db46228c49048e313c45786e50cda1f0a335c4d10c4a49f47838c4488cb04fc0d188331e221f14776800708ca314c31292070fe2002414b8f810745119609f81a300de020405980b1002a001c16183bb1d0240b462d84db079e315a161c7bd0f8258a430e802318b64184628425989a2068c00a800d00260b0c22384431d32314c62a861d09ca40648108e451da60eec6288bb318b61b9485095890f5e202443e82591f0619aa161c4d1027e01bc05980b10346005400687c510123bb41618c4f08ca2ecc0c88c43115e1b94b1e4465827e068c419806f01020054003846518a61894b2587f1078a0a5c8028c5688cb13941dc83b10c3a0eec3de42c3810201e41238c490332481c1618c52827f01bc0408079015e310405980b103460054036814b027e052462c8c43189e39c40c8824b18ba2ecc62382c318a64b7c1dd83c5078259ac62b8c5128da135c20e90ad18d50b0e00386c909ca316c73f83b880df001c1618083181a1194629806f18ba001c1618083002a1a4c2248c5909ca406423c932108f64652349c0af188204fc349806f18ba001c1618083010a0ade0d182b68d271194629806f18ba0b0c7e98c47002a187431083b309d30f7462d446580de317400382c3010602147e98c47015e31040d18625088e028c621813f056f1b443e2406f800e0b0c041808500de313c7e98c47015e310405980b1034600543498c550f3a0adc40387250d2a585c6248297019606647cf87eb1e3e3bf441f883303ca03cc27442b785861e7437086e3000e02bc05880b300de313c3498c550106021462081a3014e0adc232831506260b4418b8ea91896097440187d723fa31642738f8e8f3b001c05780b1016601bc627869318aa187431d879d18a51a4e349869708ca1c923cec0070586020c042806f189e3f4c62380af1882068c053843f15e631643ce813f181b028c621479d8fe21e7414b963e95e7052c3f88075052e1f6c7bb44e98bd20ffcb27834318a5119615b92a6858713a40378c4f1fa6311c0578c410166001c07b8c5d089a113c2258c5318b2158462a86250a8630345d9808f011a312c62183271e32315c1e282c315e611948424c0d9882112c62a844f18b2150c2268c5d0322310c0488c4b181a41ac3264c0d988e11347cb8c5289d301bc62784e9189a0aa4b1c44e9889602bc62081a3087a1f1c422816f00de313c62a843d03461f1c42290e709d2150cb2944e9887a005400683ff07fa0d0c1a0840f18a631441c683d907aa3d245d9416f887a116c22e845718a631642748c5480df02bc62081a3029201bc07b816f087a116c22e84570f8e314c62c8c55108a13a62a18fa082df01bc07b80af188205247e98c47016602c40d1800702de187431d8c53181a3124274869718b2315422285432c8130360d1819905a63c34442c7eb0f7f3bf40f244e98d2a1a5c392873f181a13a20b7c007010601bc07b80af18823f4c62380b301620054403816f110a31520b7c01500de05bc2cb8c5301ee02bc62081a302923f4c62380b10166001c04188070f8e21141a1800707fe150427487250d2a1efa274c4e70b6105be03780f7015e31040d181491fa6311c00a80b10166001c04188070f8e21140b787db014e31647968c550a8647f41698c490d2a1c941ff834318a613a4b274f2d9882221634b87bf8f7e3122403c80718b211142208c5318aa2196b2786932c61201e003859718a6201c21f8c54900f1b8423e86930e4a139c2d7459789ca593a0b7c015016202cc03780af188205240d18fd3188e03dc03a8007087a020c2cb8c59100e1fbc05187a11886312c18c825d0dc605bc629843f18aa1b8430e8f0d0d2e31222cbc44518a605be31d9671240103de00380851e5901be0578c4102923f4c62381a3014e001c62e8865010a020c226844f18a63164312806f110a560a037c44f18b2112c62a854300de1f6c43180f70b2e04642d9816f1d12310a432cc5d015e31040a48fd3188e068c83d8e9900ea20cc4318f1110ca130c8318c530c4a451eac383a2a0c7130c0578c41002a001c2728c590b3215042a18c5520e24c8472b4865815e31040d181491fa6311c74c87c510ca) (ReplayFast.packedGroup 6 0x19ac06287c9107e0762001c0f9188e01cc62c813f18a601bc61f80070986132462b800309a203dc62580810b8619ac121823d0b5231746248625120248fc0ec4003827e314c0378c3f0992315c261807318b2000c0a08c43214602048c8400380de30fc07c8c4704b20a5c0018c4f027e314c2648c5700e6316415b80f9188e01d462081a300263db47748c49032a0b748a4914b188a45dc0fb83171dc6312a15bc4c3000e189415b4259827e314c0378c3f0992315c261807318b2001c12c82b7a4ea3172001c13f18a601bc61f84c918ae03e462381a3053620cc3d68f1f057e188c1cc8c5b2566000c15b8c44857f068c07c87f1188d0ade74a8bb284b303e4623813f18a6068c15f40f981f2096411f8c4b09a201bc61f824b189e05348cb425980e6316407c81a3047e312c268806f187e092c627814d0f8e21140ec8081014e004c0038fa305cd076603a8c41027e314c2a0855525c631520b7c4551cd903e60398c5900de30fc00390a3089e310c041809f045103de00380851f2901ce0398c47002603dc07c84d1189608fc7b1825881f304fc62980a700de30fc07b814f0996068c3e540f780e6311c2328c4b09a20a5c0378c3f029e004c0ec919703a901ce0378c3f00e60a6c0b78c4e80e701cc625813f18a603dc62e862501f201bc61f814f0996068c05382590f9505be0398c4b027e314c07b8c5d0c4a03e4003829724e6313207cc13f18a601bc61f80a7047a09046248c4f053618dc77d40f780e6312c0378c3f029e04fc62984cb00ea31040d180a7000e090c07b87cb01f20a5c14d8c43189e0c9c050830b0202061a07cc0731896090c07b806f187e053c09f8c530996068c05387cb2b360a5c14d83f3189d01ce0378c3f029e04fc62981a3001a134407c8bb30322310c3e380e11072315c0398046828f189405440f989a201bc61f814f027e314c26581a30152188c62d806f187e068c0a78c4d027e314c26580a70f96037c8b582970536310c6278323203502a63e38839228d01d603a82b718ba001c1218f85056e114462e4075856e31742288c4b00de30fc03a8c4701f20a6c6278297015203bc00a800d000e05bc0378c3f000e03bca8882b718ba312c05480f9052e01d4623829b189e0ffc62c84d1028e068c1cb8ef30fae029c00383150d2e0b447ce43ff802a0034009963b062a4e4497e8f8f05c90e5e0378c3f00ea311c07c829b189e0a5c62580a9056e3174077813f18a600540068007087e315434b816f862a4e4495340f9989602a409f8c5300de30fc003816f189e0e5c21e955701f2020a1cbcc4b09a20adc62e806f187e051c09f8c530346029c00387cb0986132c2648c5924ea315a0b7c0a909a20adc62e8075188e01bc61f8147027e314c0d18007072e3bcc456863d107e130c2658c4918b205bc041869718aa0d0c1ff854128350e5e0378c3f000e0e5a07cc0a3046502a626882b718ba01d4623806f01de544461f8147027e314c0d180a7000e02041278249189e312414d82d3015218f407c84450a8231642d88f2b093e3c9a15bc075188e01bc61f8147027e314c0d18625088e0adc3ce8c4b09a21e6414d8693189d1e7615b8081027e314c03a8c470c4a01bc61f8147014e001c11e82411892313c0cc968305a60a6c5cf84c309923c8462c8c570fd61f5c93d80f8856f04fc6298075188e18940378c3f014e001c15b879d010a134412c808318960a6c227844b189e313462c8c5506424004602479d827e314c2238075188e18940378c3f028e068c3e287c71dda20e43cc92070012030c1d14799827e314c223806f187e051c0d18075188e0afe31287f0856f04fc629844700ea311c312806f187e051c0d182970fe2096609f8c5300de30fc0538007010a020c227844b18b23a1462a4075802601d412c84d1252a312a12cc0ef00ea0adc00982bf048a092c11f8c49189e312c12c863c857f01d47fe42b7827e314c0378013000e10f4223844518ba316412681dd01060a1405c84a3093e506a03ac01300ea092cb2681d480eb01bc0779511002601d462d82b709a2312c7a0823f20d63d1c14282bf17660cac0468c42856f01bc61f861d00ea316c3198c5d027e314c2238147056d18f609f8c5300de30fc0a380a703461f2c2648c57099631643e288191de61f5c82082d31fd604646dc83171f92310a03ac0ef027e01bc61f80070caa1e641268075072f10f4056d05f010501d6037813f01de19543cc824d01ee18f461f814718a6068c0538015001a004c00380751d060e5c77d80ad18b2130c22e85b1094652540ea4799aa2221fc324871f01711a4e1208247189631242688f6c8cdb313c8b08c488cd701bc61f8007207202946278f910536311a09fc44d001a04fc3358047176519ae09f806f187e001c33580df189a310c05185d31e32121c2408189065e40da335c06f22d5000e001803e838f5534001c003038d04fe03783db07be04fa31bc7cd1201165e0038fb288cb08fc1cbc0132d0d0b9e3e58259852e076209fd16b176502a63ec8f1f1f5501be0d180a7002a02bc05880b3188201bc09f825918ba090c12782491896313c62484d105a641ec0548c530b2e31644328c5523fa11043cc40a980de096462e824d188e19ac1248c491f3e0a5c00380d500de096462e824d188e19ac1248c490332))))) (q (q (q (ReplayFast.packedGroup 6 0x598cb2f40f780ea001c310862318ba314c1218ff880eb119462e865503222ecc00384c900ea311c326823901ee3e640418c49027e09047868c4f0fde205c431811f187e45ac0a6829b1cb61fc203ac46518ba06445d98003000e3e4421e859718a6112c227934318aa316403a8f3b188a0e8406780f880eb06445d9834300ea20d440b83c7047e001c14b82ff0f36023407c8c43056a068c94f4597847e165a264c0070992311c169823f2336311412b83a10571095e0c88bb30006023407c825718850e860c88bb3078e008421e8003000e429401f8c550f5211544178c5907425a2cb32965e8993119462e81911766001c11c80f71f32020c624813f04823c3462787ef1dee205c43187a90992314c223821c899306445d9968503222ecc01f8023023e31448b5834507aa0eca07bc23903222ecc0038081087a03dc10e82b99f66314a10ec3c70f2903de0c88bb30006001c07c80f7106e3bb478980ce8323027c15c861d0322314c10e8c5d07e6316c001800708a2392c0418c51049a092412783bf067e311c6248c4f21063c3462b87f3209220e461f8f7d073d0ae604f819118a60fcc62d82b9188e188c10e8c5d0006001c2288e4b01063144124824f077e312462790831e1a315c3f99049107230fc7be91fa88cb001c03643ff8066010215cc21d18ba51a40078f1c8323027c10e8c5d0fca312c22d81911886001c0418227049a09241278c471892313c0cc82b90c3a072478f880523423fd4622421d87e6316c10e861d0c3e314c15cc09f2b7d08767928e4b2106315c10e82b92b76311215ccf2518a6111c1f98c5b1c9631441df833f073a20dc7768177043a311c04f80071e0e312c15c8f0d18910ae67cc823d0416119c138421d857205dc7928c53088e0fcc62d8e4b18a20efc19f839d1072027c0c88c43000e467c6248235043a59f43e384d118963e4411f919b08ce075c1ff950b04e108768cf8c4925924b14625821d188a07e44b342b99e4a314c22383f318b6392c62883bf067e0e7478886c70322310c00180070c9a1194018819b003217ac32482b90e8230fc79d95931dba05046258c49189e1344b3444658d8e0fcc792864d1c964ed4b2b83ff87e6316c7258fa5188a05dc7928c53088e31441df833f073a20c477e809f000e3124b2d81971f2208fc233827103ee069a1f9c3f102ed0fae0018f54872f0514621430ba1360bfe0a781512cf50b4e0038f92857f037cb3242b78042021401f41c78456000c00387ad1e3e071c8b58297019d09661e283cb18a63144226906084530084268803f0f523ca4003822f22a24b7c6249553188d01be037809f176608a46258c5b189a09646218003000e0adc314862f057e315c06f9675187e0a94a3a80d0857f316c037809f176608a462582bf18990ade0378c5b08a21bcc7eb406f88a2001c15b8229189608ac62d8c4d04b2310c26886f308a2000c00382d318ae0fb43b084870d1a170c30e863118b2314c03782fd828a02a426184cb1e450b4e62d8c4d0452312c8348bb3057f09645ce42b7988e0934041425985ce315c05184d108a20adc1698c490f523ca415f8c47049a0962173c0a30de611449f342d383222ecc05186f308a2000c00384f705a600fc8b5801b004600847ee80d118a2311415782a507ce183c815916f090d0b4e1e583c518a2314c3189060857f000c0038ef71f3e0a5c7ee8c3f0536313c127832320050ade00395ca84b3001c3199553111e31248a88c448453316c3798451014a090c114848303b231340528f47204a1b141384229a0d62ecc1f68c57189a3d5c5ce41d98906160c24341a5852e1c1415a930303470bf46274193acaa310a09fcbb3011a310c2688c4b010a000c0038081048608fc11e8c5d188e31243108f0d0fe620e409f8c53078e01d48c68343067e130c62a8c5101a210748b585d307ca120209fcbb309a2312c11f8c4704863174310823d18923c343f78863102e090462780f9023f000c00380d1019e130c272829718b20bfc2cc881505a2150406240f9811a310c2688c4b000e31341958f1922d503de003808509a2312c1f58c5d1f66020c629844b00ea0d0c62a40bd8d720892056c343088620bc1ce8625188e1874aa884c3104e3ca40018007015a31249718541017a312c11f81d70326079416882d3018b045c62040bd8006001c268886f029a3c8a056c343088620bc0d2839c80eb0f1c8a74073800e554c62487a9107a020c7c8824d1896317437284432c4d01be2228c5307ba02f2036c0a507d5000e00a806f187e04fc62980751882000c21e8445087e316462a8555081a39449198c4308d605dc114400380de30fc003807318b201b40018c5d08ba02b2001c13f18a603e4623862500e6316403680f7000601bc61f81a3015205048518c4280db000c07c8c47027e314c0378c3f03460764036825918ba18940e78c4f048e312478687f310723c2cb1b8c551c923142036c081000603e4623807318b204fc629806f187e029c03684d1189619ac121823d018a317462487cf0c4a047a12cc00301f2311c0378c3f0346029c15b41d9800603e4623806f187e068c05381d904b2317415bc24f189e05347c5425980ea31040398c590aaa31542a0800301f2311c09f8c530c4a464a0ecc081000601cc62c806f187e029c03684d11896) (ReplayFast.packedGroup 6 0x31247cf8ef70f525534850801b18a251bc9568e52800b000c003807300e20012039c003000e030414b9673015a03040398c4f03222ecc03a8021188e08ac09f84d10f2a001c0a7814118b2310c626966b246102fe14b8003000e02fcb3940c1815a06445d9807509a20084623822b027e08740378c5d0f2a0f046288c5b039a1fcc40d80c11e1e315422590550461030600180070986030479140ad8006001c002c0ad1efa001209fc625027d00160a3843f088a31540028c58828f01d40108c4704561344054c0a9028e04fe311806f18b9001622781911766001c780800507760f04b3596490901001603a8021188e08ac0c88bb309a24b7c62e806f0492188c6248f0d0fe63bdc41c87a9073e0014aa640ad987e01d40108c47045613440568c5d0c4a111c0a380c30fe102b661f80750042311c11581911766001c03784510c463de44588c5518b208cc2e495cb18923c3477b87a9214245ac62883e5083a1202039c14d03450086010807500e60eec1258c4f049a317411384d103222ecc09f86e518b60f741f38c5318a2111c19f8023007e1f043d481510292050c41780ad18b23104621839b18aa1724261816e827f089c1268c5d0496313c26881911766000c003813f034e2004457825d189a310c18b8f191f7a45aa0d3c83d0d9904fe113824d18ba0914624824b189e06445d984d1088e110c2248c5318aa31641ee83d318b6314485087a90f5e2024457825d18860c5c2e48fcb02321f549198c4080e700841228c49049a317403a84d1027e316c372807321163112039c0750042093462e813f18b61b940c88bb3048a000c0cd80732aba31441e689ad18ce447c4d5861f18a501ce0cd807503222ecc0108245049a02040018c5500e64284628803900320d2c351413f80420914126813f18a618e4838911f06a21a8a09fc021048a31241268c5d034e04fc223824b189e020403a84d104a606445d98239188a1fd43fd822906321b8c0d98c428473183c9628235a7921a2a0d3c191176631441e0813f00420914624807504a6069c962967f1889069e0c88bb318a20f040118021049a3174223824b189e089c03a84d103222eccb3387c0827f00841268c5d088e0914040807509a206445d9861d0c5a04fc62a81a518a2008c19f83c11f5106966338230827f0fdc351411f85164562010c0071e02315408f802118a5047e0038fb08043001c0108f9518b1008603a81911766000c003802107760f1c1e2806f18ae317408f8343087e08bc268819117661f1c42290b11002000c00380f918860afcb3a40f9845e174c78c831704ba1b8c23f840f07f5008621f807509a206445d980f900de3174117830b0f361f0430e8021111e311208fc2ff029e59ca07cc07503222ecc003808308a2317430f822f1eb23de207bc29b2ce501d6625800700ea316c07c844d1f22311c08f8f991892066438283dd090e07640378c5d22f203dc137955903ee04fc3f58efd034d04fe1379677188a44340de868e823f01d462d870501f211341ee806f18ba001c7cc8c49046a07648bc840f01ee047c210842f18aa3144221834107f61b4442140f981ee01d462d8c5301f201bc3828c5d034a04fc24181d90472103c22381911766047c210842f18aa31441e083fb1f360e7211cc343067e31541188c50827f06445d983ed027e315a0f1c48303b2121c36290b6834b01d462d8705034a564462341a580ea316c38280f918a606445d981a518aa08c462883c118a601d462d80f90e0a069462a823118a20cfc03781e318b908c61f3820f883a120a0d2cc5300ea01bc62e844718b61c1407c80f703222ecc1a181a5011a310c0d9839d10623bf4139826f047a07dc6248199034d078e22388b72a8206646228641189106ce0c88bb307760f1424385d318ad069603a806f18ba08e4629844718b61c1407c80f703222ecc00180070f2a0eec1e2848718ae59ac2e98c5905fa310a0d1c2972c8630fa0c9c23d243903e6629807518b6020407c8f4701ee01d40c98c4703222eccb2a8c43011a10f40408003000e01bc3d0844b0462317462c8c55028a20cc7888f0b114a130c79141938326099c3c18081034a068c45c41a5ab263cec11141a383220afc5d9419380ea02047af8c5a81f303e4629411fa04a313207cc07501ee10f40408c5b03222ecc003806f0e0a3d1c3d0844b18ba09c462c8c5501f2008c0108c51188a0f9c307821722721a3a07cc1f71e8e1c1407c8c47023e3114320888b1891047e9049293023d03e61a18f4703222ecc07c83a3106220d477e8817034a068c61f80df032506967a0959303c5068e17f81a5056a08ec62740f98006001c07c411f868607dc90481952a821fac0d983bb1dfa17cc34781a72272083c62440f781ee311c30e807518b6047c12b8c5d0c4a314c0d1911f0e0a45e4729844d04de076484b42578dea2ae208fc07518b61c1407b8c470c3a01d462d811f209a09c462e80810c4a314c83081a30d12447c8bc81d90d8210ea0d1c07509d104fe0758192823f03dc623807504be001c0378c5d0c4a0ae207bc61d00ea316c11f919b233e4b243828f4704e2088c36186891cba0fb4165407583222ecc001800700ea187407b8c4705a6466c12b8c4500421134629861f078e317401f845708ba1ea462a8c59105e554407ccc4d0996)) (q (ReplayFast.packedGroup 6 0x1c743b347f38a5e3a423f8c75b0f091fbe07882d68fd7177415247e584f2530a3eec6b71c751f6e35a94b28fb31dbc13b88988faf1e2c16691ce8fab02b438f957e8f9f140c92947cd960e2be42818af08f973aa4aaf47c984f21c923e3c78f22411f1639082850506478491347bf8bc602b436094b323d200d410880628f7b1e2ca0f47b98c6655f23d7c7af11ba0ba446d47af85de0bac47b4799821e04540af85588f2b1e543cc89b88f5b012c62f8cf503fe33fa3d0d07907611e7603c904a8f37004c00b93a921b60e3a3ccc9c50f2a0d744d4479593422712368c76f2ac51b3e33f86148d9b0bdc55646cb87ba4052208c4111c391b2601a81388d27225c38885fa8b3f167c336c44d09e519ae35c91388c8309e431ed157282118e635f922c8c6f43340de81b28c2f09fc06945eb8b2227722d4d0790769166687e8a928b2f559455b44e9837a13963c18eab2965134e80b876489a3128c2508e3e89931e348904465ab0a062c6a64447a8fa1c9220cc6a10446115c3dc43fd87fa195c32f89a887fb26ac33289de8743196c4f0402180422e241d086670cc22e1a1d0cb8907422e2a1f5c6b724690e862f98b89171d0e7e00b81f504924a821cec5f101590e5e009800d03850d96018804686971dbc17693a4867b1ae40f682228617161c9f642ff8d7a1e3471842fd838243f2169c67d0d66444c01c905085870bdc0b58180857f1accae68c671cae484a15cc6d32a950ade36b9030856b349430b42a586c64a3212fc7111c6d09762f08675277909662f48011001e194c0ea9593010245a212bc3a92431094e13c85e129864ec2128c1bb21f9091694882450a2e147459941f98a2e0d92038c071191631fc0fc8c86848b4a445af92910a222cea11cc59116d508ce5be86a7170508c6a6d8231193a03a45ed423181c603745e5422984ce0cd210ec5e90bc61a12103c6bf0d8a120a0fec6b321ce56ac34d41e989a6116484041e59a1633da0e7c2f30d6210620e6c2f30d6201342bb8206838f0dd4ae141b38d8618620d3c6c72a9d069627e80f883471c7438d922f03230a4c0b7c3591d95051e2c493a2828314f425d413f9fe204ca07cc48d06c615cc25540f78cce180a079c3750a790316177935e818300349d540bf8d7207b435040ad880e415a054c1b503d102160dd829280eb1e043bf843b00c702640314073849e460a038c0711b5207f46be407183fe07ec6bc406f8f0204ea01fc15d2a0d008657d8b0115fa2c12004c6e108ae1a82003c401000b1adc84f4003800630fc82f80048007001405283eb0006314c26d8c5703222ecc00280a31739000e625806f188e08ac1f584c300061ea44178ef7000e04fc0e48009073d001e00187a9189601bc623822b07d606445d983c518ae135c0108c588007000c00380cf03222ecc625806f188e0fac2618005010a000c3a1807118b2138426b8c57078a0adc01f8c45004601cc73c915918a101c61158005088a01c40a28c0c80e3001404280a880df000c0039651019d00862228005010a028c1cb886e80370d141d840058036001462980750042311c115819117661344003844d00e201bc0418249189202b44198f6d0f5a18748508e5318a102b6038800518a611340038083049e0302038c00518a611340108c47000e03dc0609161189201c44208f1f017e3e7a038c0ad000a314c22680c50c3a0ecc19e95c500e2315407b814118b6006c1fd840f0906405437e80f318b205142eb8c4281e713942e49238818b01c462a8c5d000a314c2268007015a03dc0609161189200846238199003601d411580031e1a1fac3f98efd107e206c0f286cb05a21b8c241840f07fa150407980c481ef0014629844d003601d40108c470456134400380f91eda03dc33640f980ea0084623822b09a201c462a81911766006c3e3884518ba42c4400800518a61134161814118b602b4003861d0766571412c833d18ae136c61f80df01f2310a07bc01b00ea0084623822b09a2000c00387f1052e03da0a0c07118aa31740028c53089a01d40108c470456134400386e50c421b248db80c1989e1134003814d02a2050c61f8c5918861394b2240ad98ba0014629801b00ea0084623822b03222ecc1dd83dd07b6071c62d88830dca1884367407198ba006c0028c5300ea00846238191176613440388c4f015a562c88f83bb07ba0f6c62d916b2c5213940a88c58815b0084003800518a63c0403a825318ba01c412881911766000c30e80ad252e0ea41ee916b01ae1d0445940ad80420014629807518ba01c4627801b188e08ac0c88bb309a239dc26181cf187e136c2728c5718b205440568c5b079e58a2056c071189e00146298e77003601d42688021188e08ac26181cf187e138c1a6844d1d0201ce0018007019e0a946264071800a314c1a6844d003606445d980750042311c268800722c21b246248c5b07ba3b4c88f861d034a3c349088c511dee008c3d4954d0796315c26d9489187e053c62c401b83222ecc00d916b003630fc21e800518a606445d980071cb631740388c59088231541ed8f01223e037c36d8fd1188501c672d8c5d003630fc0028c530322134c1ed82332c8e45ea00dc00518a606445d980750042311c0018007019e034414b84e309b6139462b8c590892110462e8c5500de0d3478083cf0492) (q (ReplayFast.packedGroup 6 0x1c9207cc2a5263603e27d5c3631549069e0ef81a69f530ff44d64fa58d6e213a7d1d50902753e8616e81129f3f1ae474281ed017e1a7c390961f00d93e7605092ea9f370744a134f99acf203427cbc5e90d721a8c71c93309f2b0b3414a4f9381b633127c8c78b1f1f1d9c7c5c71d051d3e262c0853a9f0b1c2c38991a89f0706f436191d09f031b047ef4f7d9ba6364c3128de09ef71ab479e47e98f221fa2765c8711d953d4e7a982929ef30a4c391922e9eef0a4c39184ba9edb1ae434e4f638d7a43527accf590525153628b80bb0a993d7e27f92209eb31c8c95d4f578af2132269fc57b22052eee5f88ce701c634fa3d6cbbb18fa038c3d64f559d4614bc38d92ba9ea71c8c25f4f498d8641f20e5c44503953d1e5ea80dd178d3cfe35c87849e7b1db4a954f2d80c21b141124f298d865172439c6ad10e539ee35685dd1cf50b5e17482d69e4f09eca074f259c5e48ba791c7390ecd33be1e08cee9e4315ac3684f1f8bba195c2fd4f1382fe513a788c1f305c93c3e0f690e905c61c8414081651c5a4322786c729260d3c2e24a8e269e0f26bc4f1865b13d121fe390871d0e46193c9f1887e9dfb00e484741a98d361a8412481a89df7020418a4e9d88c63dea581c68106f614c43b1877f0f0244aa57fc589098128ce38c871b0a623a720f0c1e10171179e2f3819b0c2928a6a028a3309fa28a24f6c5790b0212922a8c551285a2c0c4f0455193da2bfc4d744558aa21154a414ef78e8613c49218ef38e463b02626c72f18993bb63a382449dd3095445f4ee58a5a3b8e2c084c09d9f386c25f4ec1a79e545274cc41f288134262628d089d2b1c94748c4a3094200624e4c50f139131fe1a9915698b71c7c62d499d93da25ac12a899c970315e43c4849b0e76166c64384ee96d3178c5a9cc7f103110de21b90a8968f02fc22b90c889f32d1c5c08b6909f22d4a746c6b90be207ac34e4c6d98da3052742c1ed1f813a0e3938f3e9cff01dc03f848698b3316447e4af18b222bc2645d1c921c1053e6458e6e828b05140a78cf29bcf1e546e84685893613ba010c0210d0a377a6ebcde71bae365a736c5ef08161a8a2cec4090b393976204855d0abe39c438f86a28b3b15e42ce855c9cb701f403b816102aa419c7784e518f220cd2722c133027615fca6c4e31a87a3b141864e29814a121a43dc50f12e50fe61fc8f9b2aa11f8e97385710fc515362b9836310f60a920f0c1e10a9a12ea70ec71d0e42192a3f0c16d0a221f8270bc7290d4e1b426dcc66523d9203617b880d05ad36a61a294bc9afb51bc00c85f123ed218633386ad10c135e64a6850f12692dce333925716e5349e22b840c9a171684b174cff979a038c64f4917926a144c48b4cf78d521a9c5944cf583ce1a7a657c0cb017132760ef8c66991752f49214c878bb205546304c7f8dbe427a63bc3dd2c0d16562a184410b290006091800098b331644854c6b892644ca630cd27030e176262fc571268d317617b8f0898b702e495542d785ee0b5a62cc2f711e9315e660953919e513b624d84ec98ab145ca7e4c53970214445a944ed89da1562628cccb1a8a036468244ed893644bc84c84ec83bb385c0ee824d2a9d0a86150830c8f331e642af4c4f816a0452626c73114e12a0e2c390448e6f1cdc54146e98d561ba243ec6ad10f9312e2b396028743197c1d04b738ada4d6a201c40316e531260ac905a988f1accab541298ae204a2000c14900010fe621f83f895db0f6c57648858b0222123e8c0a50fa121be3c8886e988b1e3c31c4c438d8a213a367c6bb0d9d31061088ec0987f19dcb114c0d82aa3c62602c58728192f6e2c3912c9797099cac04bb3803a571a5cfc73f2ae92e76262920a971f148c87a4b8b8d7e505a5c4c57b21692dae35a905096771accae6415b82b63b92431c0a310c52cce13c93de8e2f1cac38b4b058d6651fa20bc571082d189e397862696031ce497a4afd811e4292575c0dd29912ba65758ae8929715bc86942838506252a57dc667265d2bce1a2834f097d2bb6226880695cb1a6c350845b25a9025604a90a895c700dc1a384290719083e225820e95730efcb16415182a246d23fcc78b0ff12ab67a1860290e715bc1b1850f220921ae28e84891d9d218639388971e7a21cc38691f08a8b1464a9e886910d621c4451931f23e1104645a931d10c210442a249c590e21c9c2b791f10d5a1c4444049a1a5f21d3a4b3c73b0a4a1d8a480c6bf20f923de216902491b73a3492948b98e724c2490c9245049a3b6a45bc72f0a1e15b474f48b39e7a1d2438891f8916319ec8ec48af889e01dc2d748a5a12a13c244cc6a90dcd0a7e13b829e910b14bc25d48838f2244f4872487d8ae64d4a275c3a90e7e124c275486f8b0a57b2432c513275d218e2288072908b15d405d8e292c09210e24a9367201108a63c782289083349c241483f96f203c44a947ff995e30523e8c4510fa106c60ca81ff004a06c22d1c5a30812020c2d2c5a518ed0826179804d0aee1ffc104483d8afe04149d54837aba21c9241ac5e31af620ce1bb90fe9037145c59e48198d421a6c40bc2490dc120565718aed15ca142459948078ba622f23d6c7ad18be3182125d59303b6092c16f4805848209c403b913e9007564c86082e5049605741894801859241b23fdc60b0d111fe616687f5851a) (ReplayFast.packedGroup 6 0x467c0eb4d0b806a04ea63bc5e124320d149c049cf86e631da232c3812a1d0ace55a86b1141d08fe232918f056608fc4e790f10cc1273e159823f22de16048c786550bc21ad45b589cf0116342c2599494939f178432a86b516d654bc045913303a231da11fc23f139e1ad48c749cf939a463c9468655248a07040dc925724f6206c98b874104f2178474a861306b2273c42988a924a627524e7d27f139e26dc2b98f5ea51b11944f78669136149f64d9857711952aae2b988c893b31b0c55549c99392276290ec65d13d50ace159823f88ca48720ebc1d7047e087a933c0a504e148764f5865d13dd40be03c808109091986330874725691986334866113cd3f96a4d896c98ef17841c391b48567463c23287470d6a0aca29ac44d08a24ada159c535262e17843a08655248a184ca978c771e5e0dfc1b683e5256e4864a37845103a2121492b8e9524f6028c1598245194914d62f0865508fe1b04a87842d2aca3f92232c46508ee14d2685c3871a1514d6232918f205e14d4a744d0b8caa499a29ac46908fa1aec32a808b0e824dbc9d885e100724874041853509261484685502fa31e119481794e8a0bb11f4234905ca05f4dbc9d88039205e00541a48640a05f178432a8471205d49ee2f18b489633143c27e8b1888cb19548c7846524f60dec5b5527ba31e1194236865525862dac0dc836d23c249ec0dc81bd0382119c23d8d2329da391ca5891a92a0949ee3a3918f08ca559432a92c30bc61f9429c81b916d647843f687c5031649ec0598725055e56146a6527ba31e11943a395650316195496185e30fca14e45b587ed07d2329293ad4e518dd49ce46c82f1133d495e32a91e1219a184a91fc6d50aa52dc60eb946916e11fb628b87eca47305949f252358ede2a52918c0b3194948763a086db03a6192a90ac17128c540be35d9227205e1852909c4b30e493fbe0ae8fee9d8f4f847635211a6920882232c46529d1482e63e88be999b306c66680e51a99482671f85e50fc9481ea998863045147ee2f2814e88cb463c35d86550e824dbc9d885e1007247ec232808b0a6b4e040e891b488cb47ec3a3918f0d7635ec9b793b10a6a4e4c29e956500721d0432a838b21de0d1490c91550546119229ad1fb0e8e463cab2936f276200e42f087411af619541c083710a6a13ec9c0946f03a23cbc74a82b323fb062c6524d6dab0a35b20c6c07b00fe06328fdc253231d47e621691c2966b142c28b8b34a3e70bbc17888e8966f145c2858b36924315cc49051f19e5e0fd28c8c51d1d6622a443681730ae216f24fec6ad2a891ebe3d7919105da0bcc4fe51ed802e00440e151d98aee2c3a8c7d18f23a32d0c4f25005892613d25a1c65913d5169624d85a483f307e432c8b4295f712ec1f284be93532bec8028afb135106ae0d5869e9e9709e47a551cfa032528a8e4c7e11319471604c9470a10b021484251b7892a1c928dace1b2929466e233919aa31f463c8bd8467231e1d048bd865508da11ec13c85e918ce1b4cab682bf2aa63e6c8da8e95010a38e28d4c307235146d6140810b06120b828d4c30901054686a4c896ca33711ec041519788ee45ea8c9d4e5257944ce3a09381293a125c1a29132a3230bc43d7518f9362199c4f2518d8e3e18fc27a518b8f061e04384481b8a16206a8c1c50b0a3a2d828c0c44d0f41236e2b288daa2f727948b5c66313dd434e3b790d2a2af1624391946f06fa12fa5aec51d0a162d7277bc0cb1ded08263588208a2a30a0417094e50589452e0e8949ca29317a4a4a51478b12500289ece910c8144b61788c74a2571274a09510d86b206bc7bc510580b60e32828c27b04a243a40809050955b0d8c556510382ae3b7c0c44c6b8a4231aa3ecc579216d17d62fa87d8a1eb166c34250d385d64d7a82fd05f257542d6030858b026d3cde3c98e3a951f564ca754a858f223cda441c183110621ba2a4c58b0a91294636e86df01051b365478a51151e1b345424a8f951e0bdc52d504ba096427a858d0791d0142b6ace8ecea14b14741a550a18ae23a0a84dc0391c3542662c4912091b7140c46d485981e2216284bc4bf1ea6126424b9095837606d400c508780f2421a314d59d22b10b063198629058142360aa80d4830f01ec03f8186a11704ec01b91449f473e8c09c507b897e41ec57f5085836a386a83dc4930a793ae62c48f7715fe4aec01c91f2853f0bdc0b98eb9053d3a862b28ea0a0db15446ef506ba0c64e32834d4e52b1d419e849958ea0c705749cc505f8e464fea82dc111072e43f282ac1af2275414e2c284c8a0a341fc86448db8b22236a486c3631219412e73b8652a0930aa4abd5041a11a157281cc8550e1e4e92439c57306c621cc386870f238a4a32818c87d25d1400e28b9002a05b1cc49d2502187ee2cea2a4c06128ae04e41fb8548a03f17a4a8f501b8d8a018411150178e623a0a802c6591355400e43e930a9e1b0ba478650018132120a7fec10b08ea0ada738d57f21c2101c35982dd0d3e11d47384ff983da4dd405f4ff5850e07cc16f4ff19fd60b74abf4fc588ba3f127f5c6b7080e02b434f85e920513f4e87092db0e3e3f4a7ebc6b522193f262bf8fc8974701345d14fd38afa101c05695b50ab93f460d790fc9f973a44ab480189f9343f413d810525b61b2487493aa9f7b0d1c1c64fb1a0fe)))) (q (q (ReplayFast.packedGroup 6 0x8e45bc4f1781023c5a9d7c37b0cea0974a9793af276955367c591d69ba7306c1e08dd29df73bec2434b3f9d124c4a402c33b100a0cda498cb3f0ad624c249ec56f0ad215dc49e5545926a15ac5a0554191c615dc50c55398a162d8aa96c90b0aea2b0a48ec56b0ad22472079d10901e634fa55dcab106c62aea52fca6b0aea23d252eca5f14b923c617888f491df23bc47846938e96228445188710d2554ae28791c08a93152493f4f75837a1b14149952b0e423dd2a95c1bd0526518439092eea6ff19d49bf4fab86be3eaaa7ccd7b0f252dbea7c8f53070e5182586cb6f0ad6251a584cb0d0a062c22a8fc1b528c113a627481bd0c6e4404a7c838728f949063608293248254561b8947caa1343c471f90daaa0f1b0492095ceaa0347ec14752cd8b024b32a7ec3812b8553ee0de837b0c6d4a6e2bc929aa9d74f7c1475413a8fe3bf29d1d413052943ae2c3838121d607049d154e9a4d225b2505c16d1415536e0b58908a993030c4b054c3875a529629f943aa9370d9456054998e3a14fc97e5489837a0a52a40d1431e5b3cb47ce901aa8ff3c941b98a88a8eb40c4549546f8e8e2b02982c049061e4c12a28c37328f9513e33f8d7aa79f3b74ac990c09dfb0a5477e8f249f0b06bc5604c75817615d47c28c74a6531c7497e49ff85d20bbc4ff4a87940e0bac5434b118f3a42ba565cd2101aa56340aa93bc929303946b748ef85e20ba4477491b9622246a484c90902e6252231bd1e50c6e06cc3908084920f241c0b59329159547ee39193cea31b17848fd4f078e32463214fc2e9053d21ce2878872935326a47834b818a522e0239bc72f0e6d1516333854484bf1c2c12f4ea18a063a8286dd0f121b5503e755939ea76f19d49db42578cea095a7cdc5ed1f353e860ae8fa09e3f1a9c78f50fb8afe43ea8c3c5891eed28ce3408a32880715f42014c4981463122878c5e521e1301624b8c04a19715b4865441988321a72349c7290d252d3e391961485870ba416141cf8aee073a599c71f166522e633988b88b47126c2d1425f8ee2097a3cdc00f0f352cde35c95f485f72cdc5a7414d829a0bea20bc6b1082d1f1633f87c49513540414a45dfab4603521adc35b0bbe17ea483c90702e6251a525d52701a528065008a0905d62a22500c2ef05d22802478ca4b05da23c247fd18711fe0bcc503518785de0bc447048f991f22a1c17688fe9bdb0ba454a48f985e20ba447c4d018d7e32c267ccdf118520f046f64be38e7e1c84a07947c8393344c67c8d0119fa2f8c11681950392461aa20c2451bbd4a4e0bd813483934a4c0e453e9810a4fa2a1ac73f0752124c291943aa84f2b5c3578e20a83f298c2bb88f4a82f242c2bb8ab6a82705bc79254119ef24c2c149540f875a194aa06c49b28254dce0d793730c0550167139126a7f723f42b58a98958f2b1c2b2856b12994f9e02b9286927f15942b8893ea7bf1c8c60293cfa64a51f29decce31ade039461c53b986fa4c7670d95fea51b0bac4b64f1d9e3a0fd2467c8d1119a3a9c467495f91960bcc4af48c3a51a4c7446153af8f064e8e0dc8ecea7433edcaf9454986b215224b9c51712e52d6628e8b58a73306e4975537f84ae388c9db5377939a4dd62b989c0a0bf0dd484b4e9386f64e7a533c52d0b12417c7bb8ee50f22060ca6e8a670f0a58d4749535b9a1609d610a8274a6a702dc59c8e3e9c4b439412092669673005c1a78e2494d3160c360878494cb0354abd8155066d13ae29184ea84bb070412e49b7a8a21c92416cb2f0aee254a1b3c50b0a2e2ce2134c36704d229a21b3c50f0a062992005c00b105a0d9a497c92f136e2322588c565123926de2b488ce925f15dc2b589b6924324bc58889209247248c589857712614d1e29190f2841709ec1054e2d82ba38b29a1c64d252e192c9549434a6730df4260532fa182587c1895321a57a4304536c0fd03e2020a134c4fd14d9042e08582690aba1c8c6bb42698216157a105c2690416587a97ccd77224d47ce08380b8a3b30cd419b81791d5124b697c892c94df1cb45374a8b8a2e2d32496d1d9125924be588892e933708fc53d865914f925668f98a8b120d23164cc8659133511264ac844911894c7e46082f312ad4c761798a049e63005c0088f30a6373c94147930b86fa0daca3e4c85990a2772983ce5b066e059427a52fd8e46576a43dc87b14ed4ba60b2816109e52d5e5ab8e3e93eb1cfc1d4839725d11f2e03c807700f605fc18a87ca93e727d417782e913e527d652582eb13e94be62ba8573123d4bd6178844985de23b20a8c44902a14bae13e8292a5d350ec38f92e7a772389293ed18b113a218c19d4aaba4fa15d455542578e7e095a971c1bd24235294ae949bb91aa15dc4dd4a6f8e5e1cc4537421fa422087a96fc08103a94b561c3837300314b262c494f91eee4e8425d52c78d8a410a41fc83f15414ade04c8220a567374c1e38c1aa54f02649a44a8b85e62832501ca8b05d20bbc5014a8b941e0bac54547a58e623acc3d292a6a55b1b0442752a7a54a40e2533cf6f29b9248e2ba857312452976533856914b94a9638984aa92b30bcc1788958a54715d42b6894ca53f15e43cc529598de2362946c2ed05d622fa93dc42f0711495e685942ea43321fc1d6947ca42712f4767918f8b0214f2899c609242543c61b8950e83af) (ReplayFast.packedGroup 6 0x4f847b0833a96bf3a2445e47cd96be1f328c9c373292d423e28f95909fcf58344d48fe6a0db11fc1b794969fcf44947a08b5f2c093d063e68af10b4e382a717ce2f097d3c8e3c58f2296bf4e4c5af4f319c5e12f26e7c587087537366e68dce800b11fc73f87d11e0200126eccf310c42188c6ec4f319b1e187c6cc46f58fb6535c81341c982ee07243c791210dea3cc4ab095f9258614ec5748f4123161b4cb204f4183921bd479895f92586558413392eb1e82585a798c6f503921e3c8908f311fce0b34195853b15d2462c36a86d32b8a587421696429fcf3cc437a81c90f1e4484a1e906d23160cd436b963e9e6307243c78f312c960cec19c853b15d2588a798c6f50392099c131906d058e0b3437d8ae90a763b6c7f38ae90a7645d4aa78f30a0db072437d81c90d66464a37ac1c923564bac37a9267211e0b3429d8ae929a61b5c369868b0bc61f6c83690fd03ea2c1488c9646a11f1e3c35993988deb46ac97581c90f1e1bd4166853b15d24cc237ac78f0d66489419d828d1cfa1bd4a26908ea35707248d593cb059a547637994d38f1e448435980a30bae0ccca8690e70d154f2e8d581c90f1e1acc9cc943d235607243c786b30dea45dcb168f8f24614e66b178334a35707248d582cd0a762ba43c79331ac4e499e38281c8a463319caa7868aa3571e3c359833b0dea464ea1e828f22ee423e390869c9f070c9c958907f2a12534a565c6b32a1a1a6a199d50d16750766958832683930ccc29d81c903b22ba496185512ac22b2a0e4c33315d214ec0ec95610d1e1a3410e86b50fb61874752829521fa3e0c191832b05261c8c38e827f01a641b40d4901f223218cc34b81c8a0db3dd404a89d89f070ccc0ec8ae90a765584149827f1e6b034c65243339f2a07660ec8f83066650f4ab293cb0a762ba472886b51e693f9e3aa8ca484131cac104400980121a72317c07b10310cce0ec83330c1a18bc7c18f359e6a054c7b04f838c5e0b340ec87552c893a9673b8e5f8c62439a3aad049232518bea1e81d8866707649e5868e83b30764199862f037206f42f186b51cbe07d412495db0d36475488b462f83b258ec3178ae9058e3a92317c1d9066618bc7c181b90bc61ad47f387551cbd3f9e050951c9e9709240fa433383b258ec19982c71e9606e40de85e30d6a2dac72f81f500f20924107869a9cbf2dac35a85e31cbd3d2e5748ea58a7639462a88aca866707643178f830372178c35a8b6b1ca20ccc7528e5fa04e1074ad94e518d6a178ca7392668c5f18bc0ec963b15d241b257ac3271fce0022317c1d92c790c9e83f869c83b32bd4193868f0d1a08740dc81bd0c1a3944145832f0f0a18bc0fa807901020762317c1c10372409caa786dd0c5e46ac74a841f29053946193853b2b7e08c23aac1f51d4a3944aed432795ea0c9c166878b066a055c3aa82cb0ece1c6c38e87190e723c5c18a8e5f200e091c306869c8eab1e2c57a8327059a0cd43aa860d2b691d563c58327059a0cd434485370b9a0614335908e864f0cac050917706621d5434786890e7256fc19387668eab06f4918432786620c9c05085370eaa17347a587850cd63cec35a904d0d1217a49988e770d4548c6826954e95eb2bd4b25853b0d1e1a345749399037a1834ab295ed051659343c8923103ea3d7603c8f5ca463409caa791ab06a648c471f564d8f0a0ce4752954f0dba1b7c18a807703b1592e166878b06752bd657a82cd0f16592c16587670e361c7438c8805037a397ab25c2cd0f1614dcb2495651009592635c85d0839331f40e494c9a992255ab0bcae90a763cc64d886fb0e0e585ca51844d076e387479855f9859a57e48eb564798fa25b28aecf4122ba0ce2b22c53b15d23292b21d4a3136159064d48aca9e63406422683b726de3cc2b1fc1571d8a0c52b1ec53b2c770b34aa65639a87a0c52b1bc6fd1ec158c63c782cd1f1d58be0ab8f618bae3d82b16c53b0a6e17341c95629a39e26c2b13c3392c474124652421184220b92a86c41f2a19585e21683888c6b571431a8ed2ac2b183ca034acb98722b2c671560d859a39aaaf0d5e10665501ea03838eac0f3cec76e8334913b3cec76e889cac0b5714a514acb81b62b2ab01cd211872036c67155ff8f22176484495a3089e0ce476fcedf090549061c29240abeb3c5c18a807903b157ce06a8ca4abb701e4aed55ed86760ccc3c895e19e2e39fc76f8486abb701f40c455cf8482568c18a55cdaa1211faae3c27b1d2956fe7628a4aab77113471452e58142062403e827095f341e400c46358c6a41e257ac68f037a4b9484480811f0238a2578caf515e22be2847d565051e1c8413d8edd211e004478b8073160156de1938804ab6b14dc2e68328ab57007c00e8002ab4f00e414a559ba2060cd2925cdf72495564628489d29a0f1e4419595a7089e176260fcd07183d4b9e38f871b25cd563643f829292fb274c4be958d01863472ac6c9d3073227a2844c0a5211156262c095878c1a42daac1c4bf15e61c6c38f83b507624e040408edaab030d94a708f52aafb0dcc1c3860f28c154061b7950096bf146c2848b5eaaeb0e0423f556b8d82410aab4c36529c2558e14987230979557ea51847f239710bc8214b83810201ec74491ca847308e45c15557817625526e9c0c313a5373e6e98dceaaa338a4989833a8473)) (q (ReplayFast.packedGroup 6 0x329202bc19f15fe1f2c3c884fb0ff207243bf87812c8611fc73b844d0876015c2434d1f8f021dfc20292a10876015c52847cb833e3c8471d8d1f1b0a1fe40cf8f2115fe2ba42c58e630f9536160e48e7f1e42067c57f8ae91c7610d43fc858b1cc655844d880d52946113471485511b093c860cf81c913be21bc2278a8f89060264a6e49df839211fa3fcc68f0393067c3c787f913be0b340e486bb0cfa51fca2e93c4839307240cf87f913be2a3c9fa8388951f227416682952a024994a0449df833e14ec4bec5890f8d1fe6b1887f8913b16242c583888ff307243c7819f0ff235ec44e91871efe12ea44ec19f1af607243c7904507111fe60e4819f0b12162c1d5cd7b07110ac63c7927c83931f1c0cf85890b0a14dc0cf81c9056258346bd42b18392067c33e8d7a83930eac158839d0392067c2c48585102a1f2e8f6962885630eacb0681c9033e16242c288150b1615fc163828b056226c4a5190191b062ce431d43ab8f9607240cf858b0f1e3b14147889d0e3a1c843b3868b0f1e1bcc3828f210ca60cec1d5961c8f970b1c0cf858b0b0a4f8406a86f3059a162440a94d3194907260e487f92ac2067c2c48585102a162c2bf8a8f294643f46c1845b0f961202158c9a92c0a3d020e4c295033e16242c2881505261c8438e87230ff21a2c2c2878f0de61c144be82b103924e14a86497d8b0a162c2c486cb02fe08763ca94c683931c8438e8723169e0ac40988338833f072410e82cd033e55a48c79580833f07240cf878f12fa277c6e9c4b72241277e4be89df0072067c3c781c91ba612ec24b8a8323860e326e9c1c9043a0b1c16685810b0e1e0c3e693e101aa374a6fdd61d1949277e0cf878f0392277c6fd4fb390fe0d148c94dfb83920874166853d236637ec25d4e2fa2ba576c0ea4dfb839208740cf82cd0f1e2a0c16391e501a61e0c3e6853d27c2374e7b08ca492fb067c3c781c912fa277e2c0912092fb08744be89df033e0b3416381c90a7a481425e871f244e40649738fe692fb087416681c91ba607247a981c9043a067c4be89df059a16042bd853d151e528c90290189b07462c13193e11f652a3e2d3853d15e23d046fd8d83233a30da537c6d316762a3c63349df843a0b340e489df1c5e29ba7bfc49700723cc6541838c9c5f06e430781c11c5d29be10e89df033e1e3c16681c914de448401c868b0b0e567480594d7167529be10e82cd0d16067c381821d13be067c16682c70392160429e9205097a1c6c38f8f210f1e3d940cd8a6e9e431bcc769ced30ca5374e27b8f590f99277e97589df0392479496a819f0e060874166868b033e07243c78a8313be0b1c2c082930e3a1c846e94e138da6407a6e9d2a9183f1e3c37993e10ca629beb1b915c93bf08741668c1f039126ee6e9897e92fb1aeca59419f9362087416389df0026034c1668e1303721a3c2a8819f201625f42178fdf0f9a2cfca5d497d93be384c0dc819f2016087416691d50a79067e10e82cd13be384c0dc868f002e07240cf84c1239e16043e6419f8392384c10e82c7059a277c0dc868f0a7a1604ac185510ba612fc97390b709ee34fc0ce81a10026034c4be8a6f0e92067c2109056833f568c713819f1e6226ea709d2eb13bd361664b8dbd1b0a34840ff94c893db030c4ea49df9362072410e89ed1e420b3488189df0072386c70992bb09761f343c085871efe557a709c9df13da00e4881904d0d72070a4efc1c913da47948d989df1c26006495d838308fd384e4ef81c913da46cc1b7906c93bf072410e82c723ca034c4f68f21059a440c2a8835909ee413414990fd27be384c00891932862277a8c9c7210e3a21fc9c092df2155384e14993df21fa0b1c8f280d306b20b34a47887f13bf25f44dd8a6f0e9126ee453883b114221c435286b91186277c91e85fb1376279c388930e93bf277c70989d0a20727b40e48373070e51843088e1b07024134836d2bb08fd413610e82cd039214f425b90b69e430b34abe868e983f46cc60f906c93173c844c5407180e225b24f6c9ed23664134836c4bd0391413610e82cd13da072460fc53d0b023d4a4f6c21d059a0724717800d0022307c25e95c3098227b423f4c1f983e087416681c91c5e0704163800d01a614f42c095830aa226c42e98cd91e633374791cbd32a6e2f9266ec3c11a3a337406c8d6899b3346461780db19b138be70d9212983f087416681c90d1e0704ac48e1b0a7a12f25c1cc1f1bbd19aead38347292d0aeea7282ba86af1adc6e7421d852a072410e86b30f1e44841ab8039096a12dca1e828f0e3a1c8413f827d28fa1d9caae8373167606a4345839da40e48921abc21d03921acc65883572a9a3cc21abc21d03921acc65891aa843b072410e803906ae464c01c9409072e070c95886b7073a41fc9c943578392087401c86b9226a41b210ec1c9043a38bc798421d843a07243f99398843b55940e4821d0c1e1a3c3448f23170612dc335421d83924134347821d0d1a4e7435a81c11d4a525c1ab8405226a11fa826d56527960724ab78b830d121ad489c858108fd2e0e3c596070bd23c8c339943d0a5e47b45c18b01100a440c19a80a120994f2e0e486b9037a44d43479399aade11fa9c9ce490d4138be2c08e2ea6632d7c19d51ab8f1e46aa933d59b2c953cc629e8f30a3572a0c3c786fd0e0a) (q (ReplayFast.packedGroup 6 0x42cca638c6f0b7f232c1ae88c884074bec895801882471a2c347873f167617a4623883681172d7c0108215051613ec2df86b50246022c40382031361201e88f920121cd080e2df82150d6a048c5b5802109260a2c2f18725037a070403582c7059a080c26e9093033e4a52101c021040612dc86a847e8407442427993e11c9d048e0108493042a0a2c2df85e30e4a06f40e0806b058e13ec166868d0c1e1e3c8e18c4721e6158c27b957109ba4b1445e868d0f1e195419c86f3246242cc4d882030246173406d8cef19d9173665d83c11979048e5f48c03178e2fbc5fc8bb902461732101cbc9100e080c4b1816d117d201e07280df19420f046514203840603645db8be117ae2f9c2e6c62511a9080e5cb8003040608045df930d11ad16fe163821500420a2c27d82cd0d1616fc38c85cd27d2425c23f87810d72462ca388695256d17362f787190d160e5ca05884308fe1e043c1918b28e2114403b80cf0b5a32a22dfc2cd0042085414584fb0d160b1c2df847f0d721e3cb078c4728e201dc04c88bd1d0a46c22dfc4930e4a13eca0490f31a7e55c426e847f23da50244d4868b035e311c20688072046077c4e089b119b233741af8b991736234c0e6896489f717a49b64215842a13ec7c084fb258613ec10a82cd0042220c92c868d052643f4391827f0e7e1e4416386b50fb642dc2df85cd0af20ce478b8eeb0aa6397c27a488389f6085416682c70042220c346873f052609fc97e8631075a255c7ee892a92af0854010829304fe13ec3c883391dd624ae51e90f52ae6439a441d3b10d76349430c82930e3a394c97e44fb842a475416684fb0d1e154410a87910042220c290829304fe174c1c483391dd61e540e4488389f608541638021052643f413f8883030a3f7433648838f220ce47758a3d0b3e168476f466d9cc219b424144fb842a11c410a84fb0f971acc2e844fb842a0b1c010829321fa09fc27d87cb1fba172451e47cb8e421e4419c8eeb147a1684b07831489f70b1c01082930e3a4bf413f8215059a1a2c1d684fb02fa58da27dc71d0f220ce47758a3d21ea55cc59d4215859a085427d83710f1e1f2a1b8d50706e20e14a3047cb8d821e14692842d0c3113ee10a82cd05264f7c29f8ad109f61e3c197868f0d9715449de44fb859a085414993df0a7e2b4427d868f0aa2338c61c8b3f129113ee166821505264f7c29f82c704fe008435e90d5109e13ec19c95db1fba428c51e44fb8a7e3bac10e8a3d1a66462a274c015071d087634584750665085610e82151d12201a10ac2cd043a14fc272821509d113962728b6e89d313a423f82cd043a374c29f44e9859a087429f82930e4612fc3c18d3f058e43f419c827d1c5e1c8438e802109f613a401d847f238a307c04c86ca89d30a4c13f8eeb09d2518227dc47f0d16462c9f094cc89d31c745f183ad1a66401210ec29304fa09fc87e82cd058e008427d8ad11256087427495db1d123f7451e858f02b242bc4ec81f518fa255c4b187cb12d513a601082c7059a0a4c13f84fb15a2220c87e827d043a1c7497e872106721dfc30c948f006e089465280cf212601f40fa84e891070c8c437ceeb19491f2e3988e9e843b2b4410e821516be0ce210ec3890646087227dc2c700420a4c38e827f0e46442425d878109f60ce47ee8a3d02b24f9227dc71d0e463bac91c8a3c89d331bc90542158f1e11fa0e4cd61185e037c68c419f8a3e146c4ed4137aac239f418a40218042067c1b2804700920c3c87e800d02fe02740378e45067100860cf81c9004213a427d82cd0b6214dc7ca90e50fd2090409b8215272d04de0cf802109d213ec16685b10a6e1fa42c590e50482060c09b815d283116c6a808f2489f7067c27482cd13be1fa42c28183052a4d6ca6e44e98042067c274853d030616143f4853b1e4a04ecad394492a024512274c19f004213a49f7853c89d3067c010853b0a7a537427d939f09d23dba27dc19f004214ec2c4853d030604d4a6e8791058e0724a2484fb006e2b8cae4900b228a2a1483185b1202250222d8c53b0d1e0a4c87e8fb322b62e2481490b31cd913ee2c48f79212e348a010c02100af0b347c8402180ae13ec3e5802106e22a22010c19f00ae13ec3e5950111061f342d8803903920e3c00a834910de1904010486f8f96292c11847cb89f6015c0cf8d850b620a2c163819f09f6162c3e581c90f9a21bc9369509065e38aca5b95f290df1f3472845b18f9613ec43785b09b0b060c68fd28722863dba437c6c1218d16c60cf918715d21f2cab081c91ca113ee02b819f039233842d8861109f516c60cf805719c21f2c90895610392277c0c1858510de113c7b795a30b61338644e83892016461c84d84ba8f97015c0e4868f0f96183c92047cb833e072434780570c1613eea24847e80af559402b84fb033e07243e5888315121fe600a95cc8f97015c27d819f15fe2ba43fc82b5037a07040dc828b1e42162c7c0950f2a123f8438f94b7026a035408187ca8ff307240cf94a32b8a4064aea93b5002a43c469194dd2b991f2e2d38af119c113ee02b819f039213ec0c185850f22220c43782c7089e3e0491195a3090602642d8c13710de16140c185b1020a57fa27dd565033e2bfc27d81c908fe162c02b86c10f0a39fc06a87cb033e072423f8e7f1512347c34647cb865e) (ReplayFast.packedGroup 6 0x2a0c29f4215842a47b41cb8001058e01ac01e80a501160c8c067807d136209c446486bd0df6427c83843238002008419582cd136243cc46a421580d6000414990fd25d61c84a26808b20ad052621a84332049022e210841f204901ae01e806b25c6022c0a4806b00020b3410a8611204a12dc2e8853e842b01ac01e8001278e42220d9d07920e1052601e8b6b00d70004010808b02920e2429084b700d505260458001029206cc13382170ba211fa0d9c2cd011600040a482c71e7600f4195839721121c1c37d85cb1b064f8432680cf1352118a0a4c00101160524133964908fd052600080a5011600f484480690e0e1bec2e58d832a1a048e5a7829281170524091803d000200840458783218e07040de860921121bec0d9916f1d363e0a0d9c0010f06431c0de90890df602945654149804200f409182b5051606e40e08807037a000419681492112470c91384690b8217941d9931882470004010812303660e24a04916f04ce11fa0d9c9b1007a048c00080a5058e3cec464844d0906099c8f68e872ada41c20a4c001014a4054465412380020b1c010829321fa1c7413e92fd0e420294226848304ce1c0437d944d0d39022e683806b8e0e11fa01ec001059a0084035828b007a07040dc88070e0a1a32035c001059a0b1c010803d052613940458f810a7e01ac1b8408b859a000401e84e50526022c29f81230c161742091c7210c3206cc35d90888117000416382930e3a00848bc92fc80d71c7497e827f276201ac1a29061297a01fc0678a3c80d71bfca59403d80020b34af74001811601ac10a82cd004200f400081c1037206f48688f811fc2576c29f8b3f1d3a10b485181551cde543a000c03d065e0c8c045806b042a0b34163802102921544091819b2b264f3c71789b122de38cc1cb8fb92ab600d42e988bf0001048e0a4803d0246174c59f4123859a05242a8803d065e022c0358215058e008491d89b1167e3f7c7198397024508de01c940682473f74191817d098617242109091022222fc091422b868a3a1a0a4c03d065e0c8c045806b042a0b341638021098611c435e90d51506576c7448475083e14fc5688edb2146399c9768e6f024629bc4d44123987236f46fa8da11c12382c6908d37011e1104456403d811601ac10a828b059a008401e81c103721b04868950921e23e04403853f15a2127c09193bd0cc2052495a83c720e208766b280e519b505265e88145aaae272a091c78f043a0ce2053c543186900f6010812306721e4416681450a7e124c035821524c60dbc01c878f0aa21dfc045828b058e0c5caf3841d045607dc0da82210032029c2df909309ba135c39289b10292564c34a95ab007a1b2c69e8d431ab6330463d82372b723c12365c0e51a6a33946648cdf198e3ce20a4cc29187a2fb46098bd3186a2edc0a484410a8646241168ef48b7f0b34091833901161e3c2cac55108c73c8c2df8c568457070c95881a10d410516166812306721e3c2a88791011601ac010923b15a24ef2091c08b00d6085416682c700420c9476e812305fe3f7c719855113620e5c77584630b66130c23984610b86108481e9091022a3c8c01e85bf1ae634f46a18d6b1a5a051411585948b7f039406f8ca688c745bc46a4123864a01ac166812324c6472c29f4123842a0c94045806b05160b34010923b15a2048c24f83970d8a1b2c10ec70908ea118c1278fa70fee020a091c2cd00d6008491d8ad110dd022e01082150516022c0dc81c1059a201c091951d0d19048e045806b059a008410a828b038206e4403868d0f1e4ab48688f8115a2183c346878f0672498c938847508c640f4437801520e24ba4089929481170b34347878f00d60bfc35e821d0f0901ae10a85bf0246022c035817d030a19b449549df8bc61ad4572492b8ba63d842418611089a232e4d888c9a94637dc927924a8cdb1aec2eb45bf842a0084045916f0712048c0358185269205f419182cd058e174c7b085bf0aa219b42418fdd212611341cb82131362492c00045bf80d6022c0be86b31ec100066de8d371b5637d46718001192d048e10a808b00d60a2c2e79587059a048c010406b81161e4419c88c9004201ac8b786b516d643bc74d8eeb0ba2171c72a406b8042085414588c9038206e40de806b100e0b1c04582cd0c1e183485b85790d1a1e4419c916f08fa11a492c85c7207a232c8498eeb002a41c44d888bf023a16fca6348cb89e60ecc00a8115194a22fc631922b121e145c48a48c991920854010808b22de0b1c3c8833905160b3446581b503761ae485b892b0ba2276c35c95a30b8e277c84990e92be9277e2cf8e6f09e6447c40c49db8bd2080a495c79106721f2ca99847d1f4e24aa465c21523da008404587910672232416683971dd6232c8b783890aa21e5466c4957aae2193a495c9b111ab22fc65248d3879648aa465c7cb0d66132438485c10da6480427948c9842a008414582cd024522fe28f85151395201e2f082028b9b2b4429f8ca4824b2f545e18125176904765de922b0782046c00185cd023a32b2045cb5f059a022c568853f058e201c41b8b6b1d362b4429f93e1019e329241bc389106e220e4d487951bf920de2f48a6f08fd201e045821505160b341638021024607040dc81bd0bc6183c03582030d1a1e3c19c868d15a214fc4d886f32462)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a1e800100420614050817d02c9061614a81bb292d05f60028179004211fc8f195cb2541059600095e08143008400280a10f020cc48a0847e814357ec23f4021800a000401080a102ca35ec33e817c82cb028400281650f1605fe936847e82cb00040508a890ff2001400080a115120084721947f0d1a005439f94c281430014000816501421e3c19a833b02fe50f478b8073030a3694384418582ca0004050878f066a001419d943d02fe3c5c0c293f509010616000800502ca02843c7833b02f23e34010828f0e461c7477e853f295e4f92050c001051e09fc38e8723000a000401080a1030a05f4a52847f0b16113424393131f5d061613d8165000a0004347878b2c960cd40bc817f1df50596000828f000200140f1816523da51f401a818500fe1c8438e8723072e028401080cf042a544c0be853f2a32529210ac70503c506163c78ea9007e47620bec73b23ad05266368d04814300140008efc800b55940024023885e1e12002c0050f22000401180a1067619b40a486bf0bad052600287910002028419d802302ca0cd40be95d91f1a00848f6828f0e461c74390827b1f5a0c5478b83b3049e58dc57b40a1800a008c050817d08d23aa2050c0050f22008c05091c30292000414741498002099c010800502921e4419b827b227e16842e58a3c82930a3c72d813784fe033a050c02304ce001405091ed004200043c88337051e1c8c38e827b2b523c5c63381488143008400080050046099c3c8833705fe098c73e828d026e3c5c391871d0e424c1cad482152045008e0028791000200848e38165004638cc0de868f0aa245bc1c48de6804705940028791000200840118335067606140be8f8d287a0a3c391871d0e423eb478b80a11f02120a050c7911e2e581c8f683b3030a471c78b80732659008e000943d000a1e44adb8001051e1c8438e872302ca00140108f3b0f22471c19b80a102fa09c47c682431f5a008c996826a82cb000414a40239f024222002d56502ca008c00080051ec60c84b25847511210c86010873b0e0a475a002c0010042059439d91d70f163b5400294890642569cb0a8294864300040b2878b000a0084a448e4300461b0439d91d72222181c190872484cb101481340058002059401080050e764772002c001051e008c0b2800106461b1419581bb00be088c112823d04ca0012199c9cd131a27744eb87e111b10cae191827b28fa0a543c584052076499a191c78b051e0c8613d83212b3620120b2d56500460d343c781650656000419d832308ea0cd40ab8ffb254241c2191c023069a1e3c0008165066a0cec0ab8f63287a0c5403c833282cb05941a6826700460cac191870520e243c48f64323869a099c0b2832b223e008c35e80011cfa0a34391871d0e4206a20b2c34d04ce098c3c7832b06460004010873f075e3aa472d828f02ca1c8c19b853f22fe13ba1a6c32b004600041a6911f089a394caa884870efe1e0404c843a869b0d34195800100420ebca1e93132bc10d36add832a865b183c345432b864600040109499051d0c8e011800129d50c86972880484d74e3c8f683b28047008c23f4219875a21fa0a4c26304ce1e3c75483b30291008eab2802282cb059429f8a3c842b57441a682151d0e56a210acc67223d052672d930722fe13d2011c02304d64f840c4802327c21e3c0008337287a44fa045c41307f1008e3c793310003008c00093ef004600042c58f63059a0b1c010808b24da0cbc68f86c10b164e7ca83853f051607040dc8135100e424c0a441e3a71e38a2045c02301161adc00080231c760cbc68f408b859a008c000858b1ec61544347802100d614fc5688c39011626c44648435089a023698992868117338c71d832f1291008e00082cd00460cb40468d7b01161614911908881170b34000808b01190526346918d0c250236011832b0002023444e908b204902360118001011a51240a194dd043242220a1c5850e0d048e2278482811b008c23f826b011a4054010800100d60b3429f88ca811b008c382847e811735ec23f40238046000404586b52891022e000802308fe0b346bd402380020084011889d19c20e2429087c708fd008e0008023059a0084035853f150a17442e1808d0246568c2c28183058e008435c808b0286537c09a4143ab46126c2ac84091dbd048e166800100460084035853f0ba2000435c808b21f9023616680010046008403587cb0a7d022e69194dc80d7124c9174053a81a5362011c0210002008c0c185850f222a142ec844f0b362a3c0b29449030642e494e91eb0606536400694bf29b900f6381868e804700840008ebd059a2b441638837004611fc1668b3b0d15008e23f8001059a0b1c010844b004600f41a683b318ce1a64537403d80420b1c166800108fe232c011c44b2ba21c0c345857f0e7e103472b801528750006000806b004610bc47b402380d600f4000832d059a008401190f11f0255ac956950f0a7e17848c690712b2e4c62011c06b007a0004196832b059a022c1338e330d8a1544821853f15a237f46b78c39011a008c1958d6f064237d40a1826504ce07dc20781e302921f4421e8c9700a6383a045c21500d600f4000832d06560b3416380a501160524191855104e201f40918397019e118a091c2cd0aa2000419580210246136c231432388e2) (ReplayFast.packedGroup 6 0x147c28b8ae699431b3c6bd428d8fb64a0c1468c9780020dfc1b69460851b1d1c167828c98f71e34afe4c79a33e4efa4b4c6f31c92439a2a6c51324fd0e9e28b9030858723d4535854d0a2e1c34818403380660b0c1d38001118628ac4f288d9138225fc4c685770e621dbc741865523a2198c52089ee874f28ac3d7872712da267c4f288d9138225fc4c685770e620bdc3b78e831c8219548e8866713de29044d842c3806613941618001074e1dbc975937f1556230c4e68fe50a2e42ea1d3caab152a293c47e8a93140a1cc417986b10a2e02ec63c42c3a58619544c6899f11b20b0c4bf439f8d66384a019c03313e108c632a8a6f0aa100ce0198ac104620e7c1d3850b8ede26321d3c0010a161e3c33c8c7a873f31341cf876f23a2206c4f2947515290e7e5158aab189a47444618e8284630a4c0198ac100021c8c9858f53097a34fc2b184f71456230c1d34033852609fc13e8033000247843ed403384fe034c13e87210e3a1c8c16787db12d20e7c8f080330a7608c20fcce8303f242ea63dc5e918ce583c5dc4c799d664e94450884d0ede1c4c2568a948a1705f446188d9138225fc4ea850b0aee40b2630c6d318ce2cecac98e570c99317e46c89d5131a316c285834a98b723642b589d698af31347e38e83274a45aca9c4c358ede2a4a614d54f21ce07d4613c0810aa5308e23b8000983f01dc9eb4c1785262c8c4214c03872e19b65e18fa3006a19b25f8c6f3119118ae315924297df3c6c74b822097cf3bfc1c84be18c8651a24dfd11f24021a7a4b5c8d7137e01344b54bd785e2317a5e9c5e920952f462008082979309ec172961f20b52f0e36493aa818315fc08180c0970f425c1be836b2a3e006213ac03504e9265e4cb89989647503ca3f92c9273e0a2c89949979322265c4c9c873132516c616785b0962b2c8c2888b1487230e441494b2b96561ab45c342618d7e01e41308247043e10cc1104bbf8e42316a5dcc1f522ea4baa5dbc71f09a218625dac6751d492e6e3568b1293970d8c73d49bd810a525a406c171101925a63e887da92bb25744b486b1137908264e589bf133a25ac10488d697330294240412185ee0b5c0c0831b02423ba20ecc39703b12c3632a8b6a927f24fc586495d8d561aa44ae4a859f462a149e14b97a3ca50d25bdc2930d6e162c391871d0e4209fc18a81a900ba101c7d14b07a01e2c1a5b7c35508751f2e3e5807482371c7c2f7838d097d000e08d95bd00052d9e06c8d6e96bb57144644125994a318c5e38aeb02492d3e2c085d309812cfe5de83c724552c9e07280db1abe423468b4b1d86fa34fa587cbe313b52c165e48cb517e2036c673412395aa506c0914af798f22f0406f8c6486933bfc937428d8bc61ad4544828d068e0d2438e81a895ab210403f8c609597176c86742bb85760b82547c53928812a1e15b869c9457578c5154a278d5e2382507c173141d0cc638683309283117440c48cbaa8a15d44654931926215d42b3894091cb23942ba856b144d28f616b8a3d05a92a1601b866c95071cc481848e591c6159c472412782d6049a507c16b11cd283650686ab0d5e2b52506ca0f0d4e28323cfc7270a2e123c3cf4a4b951a0bb44854a418da617a49d94a3d83be03bc3ea4a2b96521ac45214a1f8cb6118a4ffc4f709e62ba237ac6ad0d5e281a0d6c5e3035a1bd2257ca8d04ee2952152c363095e0a924a4c10525f23f22495c74b114224ac7414161a126449c0b082e092574d7c3538a4692272ea4440490f8ae64d72486d30b097923de3c18f7691ab2d748b98b589197159c4a2436786ce51122d5d11f0b561a6a45fcf6f0bae36da459cccf184203946aa48ad897643b438d9414912330a46ad80e519a921be2c38fec906f039466847e195e21f823fcc7f919f106ae88f81ab09eb005c27a4807821202e2402c90f121a244a3fcc7f918420f1c6f447f9879a0efc61147f786c258cca5a8ad7284e48f49d3851f26e11fa6084855a8fc3334c6ac80e5184d1f2e1aa801886431f843e583208fc337a461083c51bd51f461c394508f970f2c1de8c228dff1c2c4594385870a54520c6c18d26251b2e35386af11d519b63368fa286772fcc19d8d468cdb019c03b81168cc304142bf84a10816157a305c081264d179624e934e8b7f0d8c60b450195362b4c17b8a7689eb17bc19544ed93fe2a1a0a1c14316fd13762ee85fe8843108435686af1431108651586b1161d107e2cd84ec8813005413143f98cc621ca1d6c6b720ae3d2c34d43a7989a3f1c9d2439f8fb61ad4a6b81a886e31e043b3434d83161ca44838baa86770f046a443358ae22c7218ac27b28fa0e7c18a43318e524cca0d5c3b32402447c04081aa86474f84191432b8d662c1434d43238222449a190cc25078237ba18ac721045251f2182ca2f05e635e2138cf4f16e909ae0fa800884c7102c94f424388b6114c3514229880a415a10bc5010ab508561d38eff23e1078e07e816482fb05f435586a90d4e287a0bec17d14821ac4593417d8d5a1abc5104165860a4af20a1cb770b222d9a050cb8516f616445b640218e3a0fb41ee92fc800305dc0004005a0f213c2000d565000a008400090e50fd21e44a248143014238cc10b8e7d2b9d02863f481431c4900860028001004202843c7924904ce48941148131237205e412396388143)) (q (ReplayFast.packedGroup 6 0x1dbc12f8fd1131934d674192a3126a42845a547718ee21ddc4954d33800211b40b24a37945e23b46258a369a3300d41494b73800211ac0b248ef8d5e3a0a467c27b0e190de602f837923d1223620380bf1ff21c7c5b9470d83da43145a3915320791b7e203849520662e24abf815f28cd153e0f690c31fd63f4a26ec71f19150b0e1ac84dc82cb17cc4e082c30cc6199c0b28d32869707b4aa586df265d0596161834b00020b0c32a91d102ca45ea161c74705861c343568ca3035e3ccc2a7888d0d72233c48688ef0bd21e4c9168dbd149734d452548ef8e8e1c341618ca3035e1ab4799888d119e2434477874b114221c4301835f136219e40c59585059e3542486cad905e22542478cad305e22532467cca3035e1ab49b48330911b0b0c38686ad194606bc9b4844906611c3616188cf0e1a1ab465181af26d20cc40dd81b511b20bb44c6827b21d2277444685db1b7a02fc2bd810d24ee3f2a446c6ad0a3a496a386c6ad194606bc446870d1ad5233e65181af0d5a0b0c000936906624c7c398874b1142227c454887110ae21b4301835906c6257c69f93472306233c1798d19147d2236356928924b61cc443d482d96fe21cc5a8454f858624322a6c3610a990b0e4e082c30a9e198c3338d328a9f0b0c41686b9194606ec2a781b50d5a06bc478931d13620d7c301887710ea21c442588a7111a1d2c39893a72872507c2f48cd891e31ab465181af15560cc46b983630c0621d4453874b133e1cc44784d73926a0bc4561482d99460b0c2a786ad035e11241988577105a507ca0b87311dd235e22a7c2c30f1a1acc2a79249253632c42b186ad194606bc19888ef251235cc3a548ef8e624e9c15c88ee9ae722842ed88711b7a180c1b188fa8a9f1acc65882c3155611246b942c38586308c8bd42c3994606bc35682c30e621d2c45088710c060d640008da10662374c2c0854f0a5a4ce489292b11792230a6e9cca3035e1ab416187311ad71d2c45088711ad6180a6dec27b03da43a404a961f002a04426d0c35900020eec6d08aaa9b571db44eb42c38d5a328c0d7941f06624c7c2a782c29b4b19e46304da19dca26c26c2c3f703be1a820ccc1991e05328e3a38033158116f6ac285bc959731ac56591f690431c9c40f8821194622026c1d0c51d9249326bcc6ad225135ce35686931ad70d8c4e64d438aee0cc269ec6ad06c61a4a69ac2f105d223f2699c99f12fe1cc446c89ef1a6646444ee4d3388ee26c2349c7270d261c3438591a2838b071478146ff8a321bfa430c6b300fa091c54346ff8d5a21841af86fe9a5b55042b9857511c1246e49e891a9a57003ca8f4d0784f24ca25b4c6b516d1290633c8a40923b159448e4637837a18da114c5ef045128ce5198b0299f350fc9a142c18e820b023f1c2f10fc533de2c2929298bf19d48f8423ba0b6044a0a8c23b02a1315e9648eb8988b1dbc7864b979f2e427a5b9ce711fe23f4a5b4c08116d129ee2878b72841b01ec72e4097812e0832486c9cd10e6277242cc6ad0d4e2cba04ac0bf168e1032019c033051a02541a5c65523a245ec3699532812b000404a94110696558414689e5139a145c67c89c0812b0d2c0009561051a1c9c9b480951a0e2e5c3a588a121fa21645978927152633dc3684859a1fa0a341a580951a0e55840008b970e9622a4436885926d21ab4393956100022e5c3a588a110d622a443682930e46243498584f70a4634fc62b8d2b28c63a847b5486b929a1b4454d4859a6d2253c8dd8b7c812b0d2c9b480012ac200cc53d8d07188a43f404a886b23661ab425e8a63164a249c5498b2109ee148c42c8b1a90d700cc6838c4521fa5584000809523662e5c25e852318bd050e0a1886a9a0f29ec1a593692ac243f44e086ad0586400c3988b4b126a429454a4a7baac20d2c9b4828d14f6253c5be87310e9622a443691ba99cf29ac8018a62869700cc000828d232e512c0008ce706952e5e9d38b971899262e5bc898b12a50d2e6838c232ac20a3487e834b1399347e3988a6a86972aac68f8a63165e249c549873119ee145c1a54d1f95561ab41b1944713412436486829295070054a30454f8d7244d2198c25f06623a0a1d3c57306c651948184033aac20a343a383a7006619542f4823102ca45ac68341658bd21e3c59d8c6718c2583c890919b1772153c0b240338e8e00cc5414d19a8e654f2541ca831a0e27344ee88731381341e14689e499f321cc818873114ed2a0e0008ce7051a27344f289c112fe145c5414cef86c64662676c3630c050e9e1d3874700670004a08803299cf14b47ac43a7851a47449d3828d13ca27341d389c0806743f40194cdd8a2e108264bc5730a260d7464b4a078d561aa45034cd991321054363953e99a70e6464a4cc78bc61ad4350923f2a9d325e3938c9711421d2438592fe992f213464b4cc181023b6265ec1d105890aee3a182ba997716240068fa2996b15bc88e4bcb86fe0db4a824b8b83e651ea52ccb7924fe2d52133c8a70f4622844238a58812b1e3c1338b3717162f2c0f390a9012a01dc8d84cad8cea4ed2654c40707d615f405f881908ba01fc820441983da106259bcb37006e0cf2653c9c11e7a275a651c70b25a1325e952888094b3296444c83f70d8e439a146c28d192e18da435c95110d62dfa64bcc9728dd0a3687e828c95cf) (q (ReplayFast.packedGroup 6 0x339c0ec919503c715fc81f8fca83b307641d38b2516363a9c59041d996962cf47538b4080cf018c01980270be6076403391ed0b0a060c68581e30002050c181847880cf16140c18d0b0f2253740338275051107662f9802700c600cc0d781d909ee1fb42c4940b15fe31341ac88d483b3018c2f9817d006606bc013874f114221c4301835904161624a058bc31a7e0762105c0630e9e228442689cd074e2702031c001004e1d1c03182d923aa082c12291d500020b6403086c503ee162c18b81190a720b5c1f891430f0a0cbc8398329191e306c6d782591b89082e00082f90b163fb4105818485f310141b485ef27a50b662c5905e85af1b142c58ddf0f0a082e197914280c7000423580270b1600047f68063263640cc36f832f026a076607789dd13ae42f44ea40638002009c0ec806303c6082c35782d913d5018e03182d71141076603188a70f46009c0008a47147e28c435381d903c60b64522820b8bd211bc10542d99fa23cca0ecc6a70d6e17cc865805d16f6575c0ec42d7939a27744b6898d0ada434a144cee12709018e3a7874b0e62018a12cc22d180d08ce950915f03e60062105ca510331077e203943683331adc8af81818d3607c45e841658b16101c1f592db020a042c7e2414384665412090d093019e0a241704097905a2cb2031ca7710f614642818a5b206629c2013c5f3004e45ec3a381432856009c3a3814302ca0484031879318860c1404b41218286292c01387291f8e13744bf87310e96228440781210d4e316c4404121954220fc16b40638286018c2f4802702ca02b488381df189a1d2c450880f12fe189c4078a4b15b6242c54684af1c2e0b64a9680ef29ed025e0a180270e96229c3d188a1101e059403185e907d61b1c04b8627133d025e5408a550dd227ea031c0270e8e05940a186b7274e04843c9809704f61e147d280630892257a04bc1210286009c9d38a4b012e3f1c5638e8302531a9c4f7409782861d1c01381210f26059462180968243050c3a3942b02ca050c01393a71496025c0908fc713de1a9c62d8e8282431adc654871f0b8e438204bc1431496009c9d3874b11562094450880f02ca1ca44cf877112fe025c7e3898b125604849fd40978e962284407862680c7430c0f6854f0c16401c34f824108563a12013c0270e8e05942f98b430bd211b4118402782ca050c031825905fe009c3698b3b0572319c95083f703be11b44d88a4b133e025c28c874f114225fc407884d10ba3ac454c854d1c2a2a5436891fb09f5025e525850114ee56140c0402784b2050c0b293a70e96228443880270ef2292c4869055012d009e3a393a70e96050c0b2825905fe07dc03186e304161374013942b274e27744558825113e202c450880f033222a443688a1101e050c0b28c5905ee05c454c88db0da240cca959612804f22ac41288a110ba21343ef81f714ee29cc47a8171063a0c7c46d82f5045a29c48619033149e584c43d80f105f24eb47a2927f0252164c013420b80c6050c0b2825905fe2b1c9d3874b1362267c4bf81650286082c4558825113e202c450880f05fe07dc37189dd0a32100c0ccc31b063a02440b8819911f9100e454886d24a23162105c6b704f6430c0f680970a9e182c10586d71d0a108c34f419985aa066414e425980c605942388259060a2b1c3a588a112da36ac0624259828611240a1890315922844182876d11dd018e0b2846d02ca101c59d8063111a0964621874d274e1d2c450880f02ca100c26e8627947a263226ec143133d100e0b28403076a17cc4d887470d164e9c3a588a910da295c5388a7d0bba050c1868165080e1adc31383990d8e37c434d8c590a0215c426e406382ca101c59d93a712da101c59d874b114221c435789eb080e15f4945913b06b206bc8f48063001e003487e832b0e3e1e6236fced70a5a1b7a04bc1ed249a0cf4114805f2722141c30580968f3f06bc6c1474d880e15f424d8fc321c2057c35b86f719ea3a72368d611152e1fbc49d454f83da4cba12cc78d1f4908ce0f98506828717cc0a18d3322f5050e0b2800102861c3c3988c4d11ea40cc52f8a6b08d621ec3a788a1109a58020a1c16502860004119858720bd08ce3a588a110e2050c0b282330ef2096413d88cf0526176c8ed425982ca050c5b982330ef21dec3a588a11af2153c3ba80010e52262c394874b114221ac12c86d115321d3454a4259913e215c45387a302ca23d447e8935128a09dc3cf8ea70bba24ec4a895d70e7e0ea49508e8d04b251f44ed454f8e9622a443688a10d8a0004394854f06f2100c427886b28fa06bc0da8e371d22176c645872519521cfc77642338e9622a443688a116e6050c0b28d33046634d412f81af109e43f47e3484f8002153c1bc840328c108ce426880f000205942f987770d4e08cc5aa89c91502254c4278c4b16f1213e362888d06f2101c26e8aa10d4209dc0ef81eb05b23a44077957e8287050c182c73112fd050e5b9800102ca0c144278a370ef2230c13d816520660dd42f986b70dbe2f24ac982932b8606bc6208f331b9e050c34b9296946f1b7c4afcac71b5624aa427c30526f20592182c1650e8e2dcc3a588a1109a35ac3bd895f0ef20c144d08359118609ec4278a3705e62362427c6b7109e101c8f48d1900e935e623680009ad72dcc69987711a6a) (ReplayFast.packedGroup 6 0x4940da8e1b0c5e407423f412580020b3c7aa8039072e070c06981a1024a12ce3af87590966134a092d4e12bce0492038c17f136224742ef94e10d120004167890307121e6c27480d300e2118a48dc7891c6501c687e818b0f12160c731807089d3003427440718f3a07d413795e700e1240e3448001059e3d54481462f8ebe12dc79f45df82fe000416785df0ebe246c29b892b0c5e24d406980d5072e38ccad149358a6e0d9434485d3123a118a317c53700020b3c3af89350eaa424c06980d520921b34006839700ee055471980650c5d24de16f8241265d24d61b2917d0d123ea4231492b8bbe420c0bf85df123624d44d843a1861a1fe449583a12c6524d6344891d0a6e0a4c13f80d31257174c231491d87420ff44f3491b80020b3c2ef875f0a5e21bc23f490385261b569ef847e8bbf05fc3448001059e1b541b2887b16ba177c3c4818b08fe1fbc3aa8c9b01a6412405986cd21c21f822efc001059e1a2436a836516ba21ec48185df0316205423f8c430b4e2bc46b645df9c66177a481c36500020e5c48188ef81a6213a2efc365000223bc2ef87ee92070d9447ec001072e034c3f788ef11eb160c7f648ef8002231e0c38ee690f712f4260871b0f021d8a36ac001059e1b540c5829302ee09fc069956300021fba36ac6890f121d8c1d6c71d052509ae18686cd1bea37ac6c0919d184905fe00082cf02fe538413586bb0cfa1e1c1d693f528420e4c2c4853727523a6c40a911501a6557487386d51bf5146e8ff961c875b0004167826b02fe0eb43ac851b0a6e444c0e0828b05fe41d2317cc69118d146e33e87d122664b0a1d6c001059e09ac33e87870d7605fc3b191150e3a1c640dc81bd0726583c28d862f299610941d6462f8002058431794e1109d18be35d94e10002215a28dc1bd0d7653840008381196244248ef8cc722ea0584092c18b0c5e56146528509024a146c49b462f831621ea135c17f00020b3c135862f0ec21d7c3ac926d1646233e9d48e9b023e4b0a317c26b00020b3c3178f291eea11fa317c26b02fe0004167862f0ff61844a2e8f6f08fe4a1c435d1ff26251fee69282930c2a1c749c4462f80020b3c3ae87fb24da517423f426b82fe0004167826b0ec21d7c3ac86b52586070414591330f0a41d42c1853684d705fca708001059e178c35a826b037a574c3ae922309ca440413f80d30c5e02f41118f9d0fdd18be21b91190c5d09ae35a85e302fe0004167886b0372183c14588cf11de23d47ae826a91eb00040c594e102c21fba477c6b50bc61e2453495b311ab439c5b487be919f0e0441f487b918e5614092486b800205fc16792c30eae1d7475590fd061a21ac0c588152b0a355c65f8c590176584a435d0fd0d6a178c149872304fa06a41358a692bfa309a430ce7f01aa1fba42bc5d70fdd20fe7aa847e82ff0004167886100020b3c42b883f00020b3c35a8b6b28ba1d740bf483f80020b3c41f88618ec22daa41fc001059e20fc42bc67d0f0e442c91347f7861a1fda41fc7db038206e4901828b06ca18dc00082cf0bc61ad45b587570eba1c9474a8785107e09ac03e879d2b421fba41fc161280a01fc41f8583109f062c3f7483fa9062062416c79d0fdd1fde1908c592c66584cb0883990176145466d47ad861a0c843d68e208fdf32945538c63122205ac7a347ed934e25c44c78981053e26923dfc4510dc111166c784451b291e4686b8f4d04411dc633987648e9b259412a89e08e6726bc4f489d312d6423c66946d1831656144f8823f1add1afe0b891c08c4f000c63783bd17790acea858019037e436a144ca0705650a1614282888013178c00445b18d2a1a5ca45459380c61efa2a6c73d070e12cc1b9949289bb19e416b44af8e5227f2215c74118ce38e4ab644038ede281210bd4e5042d0e9e394857313950e7e0658d7c86d32bbc1c184c0866b40741c684bc865f12343998716829f17bc0a7431f99de4fca0c0c6bd150e0adc0c0431d960e2e4a16cc93d05b10c1624a821686072c6458442d99236247419a42d7967639dc1cf4289893e32ba13ac05b197509ce809827284b331fc59d421986c20d7c55741df88fa218482e411b8d7e046c89086f11d1a1a6c7de8ece83b30c0496741858d4e2caa033c02703b2019c01087472bf61bdc950818483b300843a3942b0e8e009c010806708da26c433382cf03be16c40ec820b8bd229ba0efc067294e009a033c6b7004e019c0ef85d722850616167818483bf077c01080270e8e16c20efc02104de077c03387470be60b3c23589b10d1e284ca168ae70a264f546d841df8e8e0084167806703be11ac3a385f30d1e50b46ef41df80ce1adc923802683b317cc1868dc90fee584a0b2c9410d35019e01086b7004e1d1c79b406383be1c7c0b240218002009c2f9802100c61e3c890857f0b1636948e84063a2d60086000802108ee0084013897d0fda00843c78027213200843c78001004e35e401981af224215fc6d293a70e922284438809722761ab44e04021804e019ca2580630066019c0dd81b5035e000401380210b12386c767940106b231348b9874b114221c4105937280431fb40318033035e21643a7806711423ccc0ec884d037606d400089cd074e2cb44ed947d00420862105c6ad165d076603180330e9e228444f8857109a019c0dd81b5004e)))) (q (q (ReplayFast.packedGroup 6 0x1ce401d828b02461d8c3c08323115a21ec25d819b00724b9c24c8af88647000416780710e72048c3b187890efe00ec1458365069a0c8c8b68427a30223221a6c28b0e72460445c412380760a2c00082cf00e21d74091834d0ce61ce421380391dfe472c1c644279d5e570c23f434d8002048c0c582cf00e200ec1b28eaf10c10c8e40a8001031620143aa87ee82470004167875d00e219cc01d8123110a3b8c24b858100721e14131c42f0719048e00082cf0eba01c4339803b06ca3abc09188fc83530c3436684b282470004167807100760a2c1b28eaf0e72246c09193db20c9048e00088c70fdd02768c083208077000416780710e7200ec3b187810f120a4c0c5872304fe21fc25d80d3251e1fba01dd0fd00020b3c0388eaf0ce60a4c390827d04fe00ec0c581231e36012402394e100f201dc03d809d0022558c0ea80bd021e2c0440a8bb90d8e31bc63e88df11c623ac4748db911cd048e000803b03160a4c13f80d3059e1d740388eaf0fde23dc821847e80770fcc1498f5904fe034c3918001059e01c439c803b105a03d201dc001059e0a4c7ac90fd04fe09f439087230eba01c43398eaf0e720a84191826f1362034c0d487830d6e01a409183890076098c00c41a98f0a06a45e985831cee1a5c22b838920021eb2191cf5904fe034c391867321fa3abc000891b071226c442b878315aa048c6248799064639dc190432392823292185c72516724e02182cd5d078e2fda11dc26f26060294481412581023e1a038c001059e01c43c3823b213208ec0388001059e04941918536824b0c2c3aa8071060a0004167823b27ea05fc1c4828b06ca04945ae883f0e064f8440a9127025e3292092c30b0eaa01c400082cf04764fd40bf838902490c8e359945c861701c41828001059e08ec1858537253a177a185c071060a0004167823b27ea05fc1c4836506162d7441f870327c2205406a851b19490c2e11d830500e205fc00082cf0fda4fd41c48585253a2f0c849812484770c141458001059e01c43c3817f069a0c8c3ac85c5047618e4421423b80020c2c213852f27c2449c088823b002a391c7cf45c580020b3c19180710f0e1f8429b442798824d2403c932e86470d34182828b00020b3c038878702fe109c18591090b8a5024ace92490b020c8a2e2c305084e442400082cf00e20c2c1a6828b097a3b8c9f09404884f01c40bf8001059e109c1c4842d27d9109e1a68755060a0d94000884f069a1d541828365000201c421387f710ad16a66af8d6507822ff2213c07105fe0d343aa817f02490d5617f83551eae10321a6c305051601c40bf8001059e0d343b08759084e00e477f902b06160e32213c365000216a41858d3f0a5e062c3fc84268b5316a41b280010cb626c21dac5cb24910d36182836500020b3c038878702fe0d341da830b22125024ace924901a61604213818b0872257a1dac38909d20bfc477434d860a0d9400082cf00e20d341859109097a48147718499076a062c08a8427254e189c1868c590641109e366830d084d0d36182836500020d3440a85c5100b062c366830d1aae1b5641b8c24869b0c141b2800100e205fc17f85c50d9a0c34092909301aa01dc0aa9349069a31a4488434d9bd6324c402430580020b3c03887870daa42640bb86d51362000416780710f0e05fc4a8895b09ee1d8487e8965096e492418595e72b8a56749f080d3021e0c147e382d9061a1ebc0c58463167e31641a695851456458c4684965a1fa0004167895b0ec225440c586d5136201c40bf830b0ff357149f080d5061a1fe4b198a1f15ad256e000895103161b540bf956312b6257c80e84991e69257eace8f3492b71b54ab190fd136200040bf895f203a12644ad495fab3a256e069843892a710e465249518daa0004167852f1eb110e6186843912831424b0849358e06232236ac001059e01c436a93f5013624d440a853727c20354652893da3fe22f249ac07120a61b5232dc30d0ff258ccb09961115ae0e641b0865b1bf120fea2e87f78dfa2d7236ac1770daa14dc000818b052609fc06987ee8dab000416780710daa1e1c3f0c5cb22411b564d8807102fe000487e82ff07121716ae287f68967517c21cccff01d203745ee44278316169c3f04125934625c44d28795018613fc68b407182fe0004167868900e20494213803906d247b4a0381c3034212cc44e89350e360cd21b4c28b007206d41b4875f0eb257ec3144369913a33841b495fb0ea640aa213c07102fe04943448001059e109ca40883f0711109e344829304fe1c7439190fd113a000449a875f0f0a109c36a8536884f22747aa83890872109c09d8fa30b8a514a49ac7631ede1e24495c86b02750496038817f0d120004167812506ca26c45ae875f123a086ea2e85d30bbe086c6db491d8fba11fa2efd45d0ba636dc21a8d228743580c06e80e917c904963448001059e3de404d81250bbe1e2487e82930e3a09fc3b180d32b8a0e82481c081040d177e40a85372c09049604d8f790d120004167812521fa5664135c8150a6e09aa04dcf1b00924c1487e829300ee026c2bf9454824b0004137829304fe034c4ad8689135a25c44c789a507fa0954681407182fe000416785df00e200e414581250712501c81586c50ea618be2168784824b01c42ef803902fe1a2400082cf1eaa) (ReplayFast.packedGroup 6 0x1d8ca94873d0136036213ecd8101ce330a138c1690f7a561212ccdf501ce3352124c6d501c3039c0758bcc81b3092406c80e119a1092664f80e71a2505b6484816d29b62b3a0fac58922123aec57f84991509046e37886ec81ff319c07f85e902361d04140872503da00fc8d940ff823609640fa87410bd209248ab91b701fd092612485e90e821f22124c7410da61254249824905ad07d62f486d31676319c35983eb080a09c41248e3904fa19e40fa427da64a4522124c5e91d1a0922138cb3b080a17a436983eb08563e6c124c2752369046e2f4811b18ce1b4c2c48a6f2b2633e208dc0210be61d1c033811a83eb1c6c2498bd2823719e4167858928260a540dd811a82ff16c46144179983a150c5f54121847e0cc207fc679057e1d04630403f80e211b40ce817f256200d40bc803f0afe43ec3648d0b0f8e07d407f9166807f05e40bf807100de1a0c33c919f256200d40188011001a0eec0ce803f03ea45dc65d807900fa02041248117081a16b4099832b07ba0fb498c818f2aca091409080a100420662090ce0d1c0e367c6ff8dbb186e110c31292be807f05fc03892b1006a07c409092bd007e466a090c07103e204820ccc27116c505e623b807080df01c423b817f256200d4037807103e209f40cc8179233509f6037827d00e247fc23d91ef264109f603781f102fe4ac401a8071033304cc090c0fd233501be0bf92b1006a06740fa812100f201f43c6878f00dd05fe038867f033a2dac1b68d2308f6119c0bf81f11796466c8f78b5681c703840718c0082ff01c40ce867f16d64784a5880c11c9101c60388d7b02fe0664829819d256200d487d904703e901be0c7806e82ff01c40cc8d7b02fe1a2c8f685e91676311c206417fa0a605fa131c6c9256105fe0bf819980e211d42c586bd1af64ac41cb8c410072448409d843b23d204e437b86991f46054c0cc417f82fe1e040388d7b2562342c3c7893c82ff01c4090909907562dac8f68c4121f6391c29f8ad116d62cec44140718f0e01c435d867d024240dca10907d0bc62dac16990ef26c2445c1c58b3b04f617940bf93c4824306740fa91770dae1acc38440a5860a0efc1e68bf880e34ac43c380a500e2161489040718002064c9e49593001a1e1c0ce807103ea02043598e3b090101c69e48787206e50f43598c3f202a51b49f08071019e51c43b084f2814b4ac49e49593006a00c401c80110f0e01e403b847d08ea0294051917502661acca1e8c3f20fa43ec16e907100e2048474584f30ec2098c3ca8463160a22cc18c826b860a26c2131c001133d086e10d8062844743a439080be84371adc2e392da8427409c5b491748353178c41993170d82117c40c4123ab3a402c08f409d8e761da204dc0d301aa003403b804080d33294631806915d6039c5ea406998c656c45e3403b83ce088a011c001059e01c439c803b00462c8c2f0867301360a2c034830b0e4a1e043c48f6526a64e3204dc67302461fea011c001059e00ec0388023013606a487e809c8353026c39c828b035200e41b481c31f72068418541a9a45e21ec38f875f00d102761498f79230e479413e887f068a4b4c00c8e77171200dc65d409b8b121d743b08785230e3aec57f84970072098a011c001059e01c439c8023051645b404d809d279e17a4185409d80020b3c038873900460a2c8b6809b06ca00ec04e85370ec6109c3c090670351027600082cf00e21ce4011828b22da026c01d878904361d8a04dc001059e1d843ae80710cee008c145803b0136247439c800128ba027430594330fba120a04ecf2721824af4109810123da1294832409b8e720d94000830d0136205404e86cd0352326c0698df3207e2bc204ec001061a523404e409b8b0a026c06980d527b652da04dc001061a0d9404d91810699026e1b281a88047000416780710e720a4c3918721004621fc04d834527020ed41d8409b936200ec00082cf00e243f404d829304fe034c011826b0a6e517415084390a6e0a4c13f809b21fa000419185d309a50c8e29b80d30f2a174c191443980020a4c87e82a110fe1c8c39c93f5253a10e407a80810762174c00894bf1b6d10e670e86d90db61e540bd948d1842344406f8d5484d721fc16787391d5e1d8c3c4826b089a4c4c4a9402380760004167875d0ec210e444e802319c110e600082cf0eba01c433b803b0872115c226847f2626509471d4457800200ec87e829300e20b3c33b875d28ba10e4318827d0e42115cafd8b7a89a710d46db44579cee1ae4351908703e910e600082cf0ec200ec149827f01a6026c87e81a905420d361908ad72c2610e41b08c2d164e335a034c28b0e72134c18592e71db602043d0403b80d20a2c00082cf00e21ce48c0807100020b3c39c803b0ec201a414592e720c901a60348001059e00ec3b080710e720a4c391872110fe0d341a290ab27020ed604080f4869b1c8c7aa928108fe1c84537406980020b3c01d876100e201a4947958c80d30004167807100761d84149887f25520a4c13f803b00e20004167876101a6048c4d8875f22fa01a400090fd0a6e23d418687950647118c4598ad70cca27ba034d17d21fa09fc29b872310fe39dc94f8c4f076a14dc17f90fd00020c3403487951166000c62c41238e720ad463b879b03aa093404090ab261100ee00082cf00e2)) (q (ReplayFast.packedGroup 6 0x153406e84a919f6055473494b915fe007c3c0858b0afe04bc697802b1b225434780844b07e240bc75482b08057364c0058c8108262c2c62a8543162a365473a8766803f392c28d8d391b26037467d8e6915fe52e46c6800b190204e4057909329ca076416584c31f462b442a0849b07760f7c8f38d8f2466022c6c8400b8a3634e42d8812d0262331426b800b081e01742118435086236446c68341003e3024187804307760f7c6c981c71b1e037421f802b19f620a4ac7882f22724a441cd401f8016108c6c8843509ae146c69c85b1025a34bc66280ab0262046406d80e919f6364c606814b042e0ca48398d951b1636242208543045a023c77a400b89ae146c69c85b1198a04c42a6800b181203a400f8d9315da363c016848108fe112c22887030e0e36446cc8d971b12187c57e402d8a3634e4662800b1812036c67d80e91b262bb40aa83ed1b2e00b40368dd9252e27aa016c51b1a7216c4662800b181203a46c98aed1b1e0f946c6833f07da365c1dd813101b633ec26b8217088a04b4697814b02aa007c0558d89011e1e5c3e09229044e54946ec400b89ae146c69c85b1025a34bc66280ab02621534187802f1c96024c1dd83ef07e20f7c6c68aff1b26365c6c784a901ba0cfc67d800b02aa563c6c4839d090a00b422886e51b31135e28d8d39198a174c6c980e909ad16c628d8d390a9a3c6c60485b10312174c2a9c5531b2516c678d8c090a3634e40aa85559f2633ea26bcf1b1811085e0aa82168297146c69c81550296365410bcf5b09ae02cc10b85a6832f00040c5402d831e27247358c5280173a5c8c28d751b0e00b42fc81970015146e28d8c09198a039c6c983ef0093153402444d987c2136426790b08aa703a4662454d813e028c69c8c090a37039466245078bce388a273d3f51069135612a82f70f4e28f2269c7872399115e39087190be21a548ac901a87d701848f484a3080e1b141f58e8d0d3e1c7c390871903ce55fc22b91590179134616688b10001110e08281ed0885128e08184a32afd1316748949488eb1ce43b140b9830e1e749768fbb017108f611e914288af162c7df8558847b08f42c59265106908f611e81bd1e5908f6971823d0d02000211ec061106a1b0c0de89d92036349430c823d06ee000498142658df2099222ad4e7043d110e78792d8887719fc41a8cc716d50846128827b020232241088a8288731e043bf8055168a58d2215c68b1af627648548636884f153c862824f20a100fe01f8c66873f124c1cf94a088331f5c000440d883a392423f912307111016a5a806715ad0fa66e38dc1098a37121dac27b265d0eae13d893686d318cc126888e869b1c7c39080b8843b0874618434b9a3a1d8468d413faa4204fa19cc5410b4d0c0601f8ca085770b1ca1e41d986020a0415d81d88657006477f87ca86471ce49c34319a5862dac01c81b92432276a132c5e325de22340f690c9017e099428393912be243a4386961f0696389c8a4430b9fd20c169e4802328790b5e39c8770857f1b0c2f186f903da1f6c20c80ad166d0ad62f086730e724e0476d8081049a0ec498442ad837a0a32151c2c9004509f61408c7922a109c633e87870e7a2dc48a842598bd22cec73b930084931e1c011876483bb1d344cc41b18e461c6c65e41098b8e540a063ce3f0c2902d635d844b0bc62dac96181b10aa60d1c05a84770f1a11f4ad9960f255e3c040848e3e816b2dac96183470896154c0d880b503ba0924b05955d16d64b0c01c81e30e7a1c6c2f194f10f8a54ec1f280c72336583c3c782450da1031e063880684932dac9618039068e178c12441dd8896178c9618b6b0aa60d1c01c81dd0493134422341dd816a11ec35d85e32a762dac961844b0aa606c42f9871b03ba06e41e992790e3611ec1f283e9077600e422585532aba078caf382590ab655243c0960f233654447dd80c90e8a1d1c12486fb29a909263c086e306720924b09961118b213fc93a42498492356c5fa866f18e5096608480af233613ccb0787870e89077679d819b03ba55748df8c670f021fa4aa940b58d762dac9618039068e112c2a985e32b66411c24a857b016a12ec76d854d29e214f205ac2590d76178c5b592c30896154cad9849503624abc05a873d00720d1ca78857b0281096635d8b6b068e112c2f192c30aa656cc24a81b1255e02d474392790902027c45e82590e8a4abc8a691090eb2381212cd2c303721aec2f18b6b2586112c2a995b3092a06c495780b50e76120404f88bd2aba02bc70281ef80020b3a05ac7251cf202d4aae41b196d64b0c01c83470bc606c412c946708aa07bc26a844684b31e34b0790b883df112c5b585530d76178c0f791092b6507be0d8844b16d6154c2aa92c30bc6115435d83d307ca11dc23d919b28ce2a1c0f7955d04b2139ca2d4259aa22559a0d8c44b16d6154c2aa854b03621bdc8e141b180fa2dac9618039068e178c35d869d272a05a60de917481b3093415686430c660a8c43f409b87e6420c725809b02d2027c020803101b2096413e823f0bf20ad44f140d99bd6039c667409ba106036404d81b11a0e3cbc14941b1836205a416783df000105a60b481b19996039c8418dc4832b06540d895ea82d3420c16482711e3605a2150c4f109e6126c745416982d20364849813284e3420c138878907e6) (q (ReplayFast.packedGroup 6 0xb20d5c6d304b1065e339847482d30aec010415f8cfa513a023c917008d05160008ac0808f245428a8932808b538c30a40378f1a23d402281c1008e0114169815f08ee1e348df81450bc6311c1db86bb0c2a0a3430c8037070e513c29d8732822b0c745de404782be01140df85e30d76186401b8224808b11dc02384771362011433e8477028a04547c484c8822b04542e784c8822b1e34890804502be11dc3c691bf028a178c62383b70b0a15e42c08c23022a553c873847d29a205a4190819703e2523413c83550fde0abc6e64169848e178c35d86190cfa057c3c691bf028a311c0b491a905b61d141aa41978d76534430c847d0cfa11dc2159175257a4c543f741158de601160af86bb0f1a11f42f186132586583c23b91bf028a311c1db84c90b0a15e42c085cb0b9e170421b94d1071601143e1811500d2077c4ec92bd09e9045696187c3111e008c2f186bb0c263a6c08a80bf198e3e8498a93a90be61b8c1388ae929762bdca55823f032e06ac61b404588fa13242e585e3188e11dc6d185cf0b0205140228ae9199906aea8b866e832f29244aa8b31009a31945e08c950396320a0afc70508ee057c35d85e30c261e3489b95b282bf1bec873414588ee057c0a281bd29621aec3c681970bc61f940e081b7000206ac18680b50c1e011c167830d291a30546df8dc102ff0f044d8414582be1aeca1081b70bc60a34367800102fe0c34a5a81c70a420b3c0a28cca838f178c36786bb0c3218540af94210de625a42bc94a9083d05fe2f186cf00021aec30c815f036e09e48fa91f7198e4d2ca35817e82bf308c87e815f0cfe071a0afc1b904f6178c0e082030fca1aec309847702be16ac95e91270ba24ba20e3c5e30fca00040db942a82bf1aec3c687850af2508498a85e30b02184c74d85ab0222057c2e884f2836f19f4a944197a67e46fa0a5d5851add042e2be84070296042c0f88e9c832737646eb4189aa120e3a0bad03d05bd052e35e84070faa3ff434f413d95ba2e140b8895482630ea439f94350a46559a097c5571c4d04ae0ba91c081b7145c62540c78bc602fc0db81bf2bee102c00c40af86b22c32055c6a70d56290c35486a716521a9c5a680ab018e1ddc37180b31142213442e80af0d4e01845ba94ed23d20d641f58f5f08ae2d8c05691430b4a572a057c48f0a9102ae35386e3015602bc06380b3114221344a78c4b16e9031e3538a8a815f1a9c5a640ab8d4e2d3437187770a2e02bc05988a1109a12b438780aa816745ec3a740af8d4e02ba055c5171d66228442686a70eee02ac1ac84b1015f02ec4a740ab891a122c28b8eb3115221b43538777015602ec49c8c8b220e251a055ceb30d4e22a443688a10fbe1ddc352877921c255fc8f48c8b0b8e03bc025812b128d02763c391a68127064c1d5408f80b60882045c30d1dba39f2043cf3126ad01de92e9595117200e4806407187aa22e2037d09319364f6c2ad406d81a202cc25e4065aa621f3a028c28d13e10126a4a80f48083004c77b403196ca3722016c52b0e7600b4018800d093e559c05887250526182478e4031805a54a439d852b1fb61dfc024803124860a841ff8612806314ac04e8fdb0efe01240288031008201dc16480ce80a3186c30a837f21990126016852b1d5a54a439d8fdb0efe01241fa837f06ee113c24282a123c243342708e790c290126016852b07ea0db47ed877f2632031a016c52b1fb61e0439d802d00921a14897806521250126028804900ca3f6c3c5948c80a30144032c52b27a1014601683a51fb61dfc3c5873b0a5609ec0b084ef1cde127c06340498e762c0ca9483331fb61e2c295809d05920c343bf802d00a20f6486380490965014604e82c90f021dfc3c595290c26419c73740498e7614ac04e84e3246d00b6295809d0e76137c016923716d5010e0c58068805f057c1a68018805b3f6c3bf83d30c3500ae226802b202a120ca108064805710d4103911a805319dc269401f8a82392200ec44d07ba3a02005c01f1812154c0058c81003e302428d8d390a9a174c00e81891f9a05546ca8cfb00520eec1ed83e51b1e11146c684cb067e00ac1cd40298a3634e42e98197003b146c69c85d30016320400f8c09003a021c2a68119005200b4243847f087a1134225840f1b1e364402883430f66209c1fd402d805204640058c81003e302400e80870a3634e4371802d05ce1c146cc8d89045e00bc02787b30f76202412d83171e32312409e962b1b2900be0fb81fb03fe361c0388d74805b007c6048d97005a0f341e38d8d1b1e4aa426d8554805b00a408c851b1a72174c0058c81003e302400e8087005e010c0168aec8087365c3268dd9135500be0058c81003e302400e80870a3634e422888bd005b2ecc20787b68053002c640801f1812007428d8d390a9a0eec1f683db07ca00a4371846d08ce00b437d80731b12362c1168f6903ee07ec0ff8d8700de35d2016cd8d1b1e365c1dd800b1902007c6048d99157200ae41c87b1176500a61f28d8d07b6363c19f83ed1b2e0eec08c851b1a72174c0058c81003e30245d9800b1902007c604801d010e15343d487ab105e1ed48a780511b32103c2288484803f420c28d8d39003e17246ca8d931c96363402483f107be365c6c78b9d106220ac7db8cc5005235d200fccc51b26392c6c6851b1a72) (ReplayFast.packedGroup 6 0x27aa088c02100ce04449d38747190a1abc2f981af284609ec28581f8822317cc17781110cb2265a088c5f3159a2af455988c510e5043608c80270d5e0444179823f035e04344108ca313ba55844cf817124d227bc28e930d0a16042c6d541118232009c11f82f30d5e0cc4086c57113b9033e0ef81af13ca009c356823f021a033c1798d42819f27944a681df035e1ab4013856f019d04364f288ed004e1ab40ef81af0aee033e2248120813304340178493059e054c0ac80990af650f43cc4099805e0324086916f059e062c098809902a6352c0ac81111a8e0b3c0c593e11c96033c702411198e2104c9f081110fce2ca4013892482b30b3ca934153805e0324086916f02a6058c098818b059e05642498e49097e543404f833b1361058e167866b1a7d0566086916f0316032426d9015013e38120a9c0c9092643cc0a9816309e611340ac4163819243ccace802f22de4f84067415989e608ac2774153a2de0434017815302c605641678131196e353406e8ce882a745bc8848493097643cc2a587830b5a3cac22c815324861a6a0a9c02f019243ccace9058813300bc167916f021a0324017909d0316579c09889b10676026480a410d8b120324086813900c2054c8b781ce82a7124c086858902720184064916f1fd200bc16790671f6a054c21c8af324aa0a3a0e7c43d08fd043606480010219054e2c48ebf22de0324a7c8f48821b162475f8493245e45bc0648f3f0f26073c0a9810d00220d1c1cf81fc821b124c917858901920e3421c810d26ca0cf20a9c4931d76450c0a98f18826304f4013890681934d1c29183d31a0e0a4c291934707a6341c8a395e706fa0dac819802f092606d48848e4922de50043c1801902623e7c0f084f326320324194869b03ce466c3df41e1ab2e0782098c1312b2e13aa21fc0170d7217c40f58328887b1e3c4804439a20a48ba1ffc5ed20e10e7e37b847e86531a7469386a0821b1ae483e805b19764d9c21c803b0b4500be35c8743092609e404294ad09f617c42f185ef22de55949e48ac106523ec40658285005e48cc1cf82c5021a1a7caee90d6821b093c795810d26450e7e8cf8be10d3d0ca624994ad0bde178c13c84fb010a1ae43a1956527922b0419480cb21f20e7c29183b3137e01fcaee919f21ae0b12194c493295a09e4042907e81c752ec07183fe80830ea4194867500820d4c8f044378e6e2db221ad03d05c1107e340911487ff2f940758cf2816302c420f959d20160ffa058c493287602c42784335a126229427940b181620cd21ffc3ff29210cd624f8015001a0cd4879442b8936389a20fc49321e613c46d484ee8817127c4db44098c1e45b21ffc00d002251e406740038006234c63743358e4a181419a43fb88a2205a112cf1b1ffe08921fac42f08fd0fbe37987be85d7253449d859112890afe175876f057d0fae292853105450f9e3b782e918b90f7e9dd896283ff283c50588dc8013178c7b680092cc211520c3c50510cd04b60ff812d030d08b63e9822c87b31ce476843d58e523fca1ddc68125c50ede2c093b909810eae356887115590e9e3938cb50e1644a21d2c23f0e950e7629787890b023b0c4e08577073a26c40008c57125e23045c088cd00de0a8c2849428873b27042bb88d9073714bc57f83e71ea90e2e00082cd0d06475a0c8d41126362bfc1458190870f21c47e88602856b144c4d0407794660ad2038c6bb26de01c403b41fb83165614052c0a503f5018e2c4849521be04140318f0f278507fe0a981fe80830034020437f8f72141a11dc701047500ee35c803a829f17a40a743698b122e1a178c57705e10d56250840886a717b48a540078dba001a1a6ce1b20390d0e87e8b7a8683145c63a4005893a001219fc6a90dd50bc63589130824f0bc4093433385da2032152c57305490ca662f8cac863b14cc000430f8caa0e9a173c5290b3d0b763c38fe91202008ca0942b5a73e503ca3f860f0592008c10bcebf0f02259a03bc6730d760ad49b7821706e601da130c27b24ca109c86182610a9d0b6e35487a3109221d4ae0835f0bb63362169c67104150ad633b93b121e20ad2102c74b1142229c3fe87a3034f08140d386e8839f071c6bd41cd839a36140e742cb8702161c76742bf8d5622d2159c6b31af6178c180921b08750ac69b187831e25031e06382be8413118c154889080eb174c435404384f60a3c0f790fd0d1e1a34303860d0372455417e8ec10eaa010c17095e5016e0da471f83530d35010e34782fd21fa06e413d828f03de181c760868d22aa183c3068bb7037a0ac470d8ae90a761d543a0865506ca06bc0008ef906122f4c71382e50d2e36ac22488cb008601d4104895d261901d603a8a68856343f434781b905fa09ec14781ef0d1a45543038ec10c1a1d0415883530032541405b8ef905ca1a5c5e942b18d1e0bf487e81b904f60a3c0f786071d821a3430687410002409c5b4909f06d21b748a882dd19ee09c679b847e84b719845444259a1e20aca092c1252b4908be33995d4845b1e1c33b86b30da630fcb108708844f4794a1d4217856a49120ffc12d162107ee6b48d61078230020efc40f19450766ab2802083970b3c98d40f386ea161c29685230a6250447dc839701e64a04834926b29b241aa0e3c5e32a7506fe1bd8b0c836f3d2c614402d8d02))))) (q (q (q (ReplayFast.packedGroup 6 0x9ec4a440b38e724bca04ad07f017d013e18e8056809700544de8396804b17cc3a38021004e019c04b80250b12025435680ff013202240a383591362199c027856f0a32012c3a7404f8be6025c3a3802101fe00940138067013202240a3900b2b3a02cc4d88667012a1ab41ac928b0d724e2c54d874b114222ac438880f104a03dc0d7804f159a4d1453a404f8e8e008407f8025004e16240278f3e81ff0254356803f0042009c0128097021a27e450a87310cce0d7c3a5928b114e28e43d180ff14760f7c375410d812a00fc0108027004a025c2f987470ade04ac4fb86670dfe04344f98111189904ae398810d804e285c2b786ad0b12199c1af85190e96012e45088a9108e21b420d94630096369a04ac03f00ce025451140b381662b8caae833c816707b435c8ff9044638b434f4095804e019c0128021011216242f987470132025c0a040898e3e126424a8497087e025413a8018809f03fc3c9402580ce00945928067004a2d2c04b8adf190a1ab44d886670569009604b802502a6025c0338ae1004a143c0868c8500ce009c010803f0cce29ec1b0874f0e2a123c4d088a111561a943538871101e20942ff81af009e298458f8a2108864d14548404f804a0d8453d87150cce143c3a788a110e217fc0d7810d1156209464289a1101e1a94033803f1446298c9a2804f165a0ae4549404f86c229ec38a86670a1e1d3c45088710bfe06bc4558825115221b444f880b0e1e019c0958598804b019c4d9804f0cce0092027c09713610096356810d190a009c08c803f0a3215141af86ff0e9e4cec05988a1114e22a42618871108e20ec436835b01ee105420d83d128c611040448025009e429c1d1410d990a025c0338021007e1d1c286810d02b22abc5048a53154a1ab47d586b90e62199c9458eb3157a2284453884705b610548108abe82b3019c0108ab702a721cc33389b0821b025c01087470a1a32140338ab115762d2c55486ad0cce268204bc10d02a6025c0338021156e00840c08ac2812f008404b810d1329054e0a98026821b009c086815380421d1c0e5412185aa222c14e410d812e019c0868121060626d40138067007e288c01080f324a622844268067190a1c9c61a815305d222042fb92211365054e03389828243198c32c8c850e4e1ab4090815303022d2c3e788a11bda48d44404153938604843568c850e8e1c9c1b18153130e0ba43be9039102609a428784f905aa32745ad41538ede2a5a090c15306c604840ac41818e5e069427e90d882b3321401f8a292aee25820a9c03f14620486013802101e5043604b80b3190a019c01f8727189a1d2c450884d02420c0c511810d0ede4c345318b171636488424685f4821b019c01380210219048601380210d5a1a4c7418363039d02ce0338027004200fc1748c4d0e96228405981df02b102ce174810d1445025e059812102a6060404b8a410389077e35681de838b071453b8a6b07f22a020e2c6ad0042009c01f85f30e6245ec3a588a1038a0ba40ac81df86c621cc1c38a9a82b3056451841c58be600848bd80270e623214356803f038a3a0c0e7ca3101e648d20e2cc850d5a0d8c349866313921e920c0c6ad0042009c01f933d26763ccc45088ab06c606bc4078825146229ac35c934502b303cc54a409782a6019c2f991d1012d054e8a380268243009c8a380b300422b4c56188730cb2198c56c8a4115b502ce0108067156e009c8a380b30042019c013803f190a04849d38a2314c62c5c596850f267a228444f88a91156202c4368825021a04ae407876f05d20bdc14e82d507aa04ac0e2831a8243019c01f8121144504c613d880282432904033885902421d1c0108a410f26321435c802700ce0084079921b22d63f1c80b8a6282430084033802705d2043654980f384f6109a059c067164900fe05980672aca1d1c08680b300ce08fc01f85870d5e07dc0988279052622840d788710c0617f407983590bb61adc9cd8aff24c63cdc07e846f0301043608688d881671abc0fb80b3004e328c9b4823f035e0cc422482bb118502ce01f86af0be61c9c09089dd02a62cb42b780b302b2228445190d3153e25f456c82ef1e7a27144d88b77163a19840828b8b02c74e4417241599c7a14744cd874e82a700fc07f80b393ba00fc35781f70be645ec05983590262228443885fb0c061c444e081af095e00cc87e91a082631d3c27b8ebd230502ce2f9917b007e27742c486af03ee2bfc7bc806b1a7e13dc0d783971786241433680b3234a03bc45082ef02d221745648f511589048601f86af26fa443479940f38b1217cc13c81a31582305c0d783971f46180c02e835915fe03cc83d4111a28e504c03590fd059e50241b78383072e35f2031c0631a7d00fe0ec812103ee00fc17791a108922b145618ad3116e163c2c88fc9159100fe3a381d9024207dc0a9802700ce044409889ef0da6319c01f959328461c7413d84dd1c39048609095650242054c177899e82a709e411f8c850d5e3d0c1984121990a1abc0fb85f30e8e009c0a9812102b204442f4803f04620d0c3ca869282b300843a382ef0a1a009c64286af03ee17cc03381110bd200fc4d882312846086413d89a11401054e01089ef00ce04c41778ad300422adc33189928263198c3578f7313ba0e9c4e041219482044635781111e66) (ReplayFast.packedGroup 6 0x4035818b002e178c00a4017814a181c27d868a8023012413c8007002e0044149804b05921a3c01c874104f23bfc20481230056161c17f86f11c9a070c028932a809700e43a082791dfe1024160804b1c9a0062028c02f0a79004600b8007002209e414782ab003717a4a4e4017a79209e41498279002e01240088ec5055e3bfc000803922da0e342c3801b036a4b1c362932b0ba21e4a00dc03920124ac41cb871f085e006c1934049a7920124304805080933b1413c82930022226c15781b9023d005e0088279002e2f140248051051e0abc0dc860904f2226c8ac4049802209e476282af1dfe01249ab82928093004476282af002e2f140038279009200bc2498053a7fe0a4a024ceff0002539402482930b121b24043878d2b1d01264d494e1000201240c080530f9a4ef2029c5810f1a56bc6434049a9ca3bfc29e84b70f1a49240158471194656748ef92e1022a235a015c039010d005e9428234802b04f40ff803f120d00469418ec505925384008871b0e861d0400a8017005601a4000886b0bae4aec93d402b9d8a0b24008871b0e861d0400a801713520cb4a708463000201d200bc0170a7614f42388d012811005e4d4832d29c2005c23892bb0711006eb3087bf08a2083c5a94015837a184476282c900221d0ca708001002a00ac00d88bf04e100ae76282c900221d04196874329c214ec25b853d0f0a175400684628037000483b8068802b0b2400080371af614f43e691fc802309e400a86090e4a00540dc800129c23b1400882c9065a006c3088b3321de047c29d8ae9016e10b4218813920ee329200dc1b90c1200e41b98e1b088d005601c82791dfe0e3420e82791d8a0b2401c8eff071a00540e192b10342415a00bc7cd2c05005613c916d00723bfc1c68587005e06d4362932b0ba214f2008c03904f2004481580111d8a001c00a803905923ee40e1940906a617b42c3868f0236194a00acec5002200e4a708279036a18a413c81df002a0bd4164802f203a14f436292c705fe3f3c7478222802b0b24017901d0a7a301436282792bca074c02482ff1f9e18b42ca40118372273c30480070c1e19240dc827922b23a6c30480070c1e52740e98ec5054e06f4308827922aa02dc95e8535085a107471c86512069003611f80531725001e0088017003600541a29019000e0d1495c8279000200340408cc1075e24a2006c3451692003413c83b30bc213a4017823123c9006e0088345257209e401594870036138ca56402b802200ac2f494308057004400b80cb002b0d1495c82790002005200bc011068a0ffc00b401b803601fc06840178026003c0038345257209e40008fb1002e0ecc1d881d109f6073cab884e3071e028c0d894e104a619cc59981ad051a091c1889165133a2f645dd401780f601fc22989df15ca1adc8054007800e17c401581f30485001e1a292b90002005c006959f019a16ac5a491b50036001c80640cdab3e00341a285e90bc626fcaee91e48147004c0078189275100ae009800f068a09e41d983b10506074424984e3235a4ea41c782c904a6010ca84401784f200568ac8801158100460158351069e004400a801704f23b0431e95c480a7197c4d48035806e27ba015c279203241c40158053006a074c0fe95e480a709e426d95710c7e579201ac0a3089a014c24384810d7a00d2029c0352032058c83880a3089a00ac02992b904f21dfc3c18083019a1684af290f51cde176432292ed257a2ee48b44035814611340418163203241c40518001089a00ac13c80cd2bca074431f86470406137c0898035034a059c0879076834b05dc976806882270b240a24053889a0b2413c800101060334af281d10c7e080c0dd8ac08057028c22691a902c641c480c82790056014c089815d034a081c11880130bda47d4a6c42078002081c3c841a58002058c1648ac08227058c051802b089a00048d4901902260a1472281390b9e53d2089c05302c6028c00082a920e205dc80c82791fee2efcab8811280a700040b180a304f2113401592b9203241c415382a92352014c0878ff702ee0864089412d85ea0822089c2a900d1043e14986c90266162cb0e4053801a05747f794d9021e15fc0d2813b189253d42e994a0805709e468c9019045605742268001235204b4154907102ee0b2413c802b24c2108c5608053002608c4030811321221732118c2030bc2070a115c2c9000240641158285003200d4560422b889a00048d4800f005610cc1158fe329e908ae6958eee8447154410440a3a03241c413c81fd014608662f4957083fb138c2f494ac8147028c0bb806882c74ae4838901902c60004718416384f243dc0b182bc83f3182c84041eb8f164e84afc4093861a50cc04940ff81fe470a0f0c2d70efe56520efc0851c35073e0da81d103d6483a0e3c6b50f0907161f58028834b1c7c24d8ed30c9506060518e7282c7138c323415f8cae27aa0acc44d09b218d20a9c1c7171e0dec27281c103723b3c3c1952f29f63a4c70d8ee51a7e02842d381530516056416387450bc61c920acc13d031626741378d4082a73a4ca7d837b1dca34fc5c785a7014206e40e08e1b25024d344b58c90828f1aec082866102be178c022830102c505066ce8b92825706bc651410d8cc238fa07fc0370bc6071c419858c801307b4132800881ef)) (q (ReplayFast.packedGroup 6 0xa244c886b50bc60ab4432857306ba325c4eb8cd9110e096c50141638e8e07ba0adc9ef040a25b20a8d3a7046231320a2c9b10a3e4e9c3a588a910da273446c86bf13b904fe55b8ac31422242c1ae82f0807b1d1c4d8800113ca199c012803d0d1e019c09f8389028a0b3c6e84145863e26c209fc9e500ce009401e8859000226c433380270e8e45c462682cf0e9638d49d1413d8d4e2e6a09ac73114a904b628c86690d5609549604125a6ca4022091cb8325660f0c1e78c18818f223406340a38d6a0dfc051411f8136351208ed48d0ffd046e024847e822f1a0435a8612822b197c4d8405580aa0cf2089c78f0565008e001802280a3178c0288d7a821f0a048d482df14da0b82085c5631cc60b62084c669037e26c207fc78f01fd0346513891e819b033c47f4093a18607b4a198093043d02b62f8801303e60a1c04880ad266902de0ce8ca2816b054c00140a3ab26577a02dc1012866182c8f7813e80131be4004405580aa016ca9a8281235243a45a3810120fd012e00180010416012a048c2871e21021e7048e0b0a8634da03dc76d0ad6220203ac4890b7101c677f8b6e80d7062c5d04051860210ea025c049006e26c40cf89eb1362267c0018b6b06b2178c01b80491af63b3445088a9109a21b44ee88d912fe05c490a92f113822634232810b2909012602482cd1f160e2a024c0410cfa2dac025804904da1e1c01b805123f22e62028c0370cfa1e1c02580491de2392ca778fdb07ca0354034404b8cfa1aec3c387090096445488780570ec61dac38d871d0e321cf430981b90046478423d846d056e01443aa91f280a3012433e830d016a52c2025c787238619f43c38037009614ac292873b278a2dac21688ce809719f402583e516d5012e020804b210619f401b853705ba571400089b1096e07ea025c0711d5d01260de9112808f1db482740438eba1d7c61c4041978a1a0c001403d8d66000ca1080268057041441e857f0d91003600693af0005003600685e10e8208fc3a3828d000609e40dc825d0cea3b1429c824519c6085400c889b074234847db8b66801b00dc15680031d8a0b1c137828d0cea4c5c12e81b904f217843a08017114208fc3938007176200ac006844912ba2202006c27922aa000c98b825d037217843a08585178602dc74a8349001900ae74a93588037005c45087271b56220200bc01725ae0e9200bc02b22de00ac017823f0e9e13dc00d803d002e005201ec23f0a3a1d3a00dc23f0e9e0e94396801a805708fca23874e803714745bf40178082000a00acb7d002300fc51f400d8cea2daa003c9ef1ee625b2001c9b1000600542e88ec505921e0c35a803d000e004400a8017001a1ad476282c9000600ac2e185d300861bbc2a8801b0556118a006c015000601240038047001a170c87c9208801b005400880471d8a0b2400680030056012400b82790d16174c025819b034251dc09682c48097005400185cb09923b1402480150006005c008800705921a2c2e585d300a2070c68580a50002174411d86a5008e06bc02586b7000613dc76282c9002a0034000874f114221c4345801118d627ac89d895903ba24b45d8930c80a3000cb248014808f3b140248003002a0b24008853b0b0212fc24b84991c7e425c028800100063b141648015001a004429d8d3f0b02012400b80070d162d3c2e880a504760824231815b026a3c5408e8f71008d01460018ec50592005400680110a76160425f8499092e00ac024801704fa38fc17a868b169e0822015c71b0e8600aa025c001133a1544023ccc901ca304a021c64d0c920aac38f8f07005722ec29d40179d8a0b24000949a80073b14164800129363b141648011000e23240a280030dfa497a001c011002a010c0018c2d179e175c0738bf680073b141648001158200540088ee3002e010c00388c91d8a0b24025868f08d21c0c37e8c7b021258742c292a70056011c4ff9315000500ae008802a80973b1400b80430022001c4648015059200dc306804b0bae0f14015d4c10055005e0218011000e232400a8ec5059211c400b868f0c1a181ca7e85d70fca2ba4a62802a8087004400388c9002a3b1416480431dc6051402884710d1e183430385d70fca2ba410e40519d8a00441648015000e010c7718145009600dc3ca404b9192000434781250c6e18342eb804b133a147c10e404b9b6a303a00bc471002d010e1de83c10022001c46480151d8a0b2413c8145009611c42c1868f00861a3431b81c1037218343038a690e82175c74a8ca502b6226c09a832a80973b1400880071192005416482790096161449a868f00861a34ad18637038206e430686070e8245549d585d71d2a38ac08b404b9d8a004400388c9059209e4025868f0d1a568c0e081b90c1a181c3a08f61194a3b047cc404b9d8a004400388c9002a0b24371803708d22fc438287030dfa31ec34581092c3a30ec608861d186e00ac048815106420aa465240159d8a0b24008801500961f348798ad080970054000804b03165614015404b802a3b14164801115fe2b44000800700920d94025893d119211fc6bd868b0e822fc465282ab0bd2194a025c8c90002162c49a868f0c1a3cda024c1131d8900ae008800702ee16a200acec50592004400382790a7a14fc01791f7002a0a4a00bd5070d1d005629e853f06ca) (q (ReplayFast.packedGroup 6 0x2da066c09b0056161426487470be6044486e89d70eda003c00b80cd11420314523409b805616140b1802b0b0a132400780db002e228407b89d70eda026c1ea935f148d026e015809b0b0a132406d80f713ae012c2b3856908d6041650c81671625033650680cd158503de082920d0b3a0c1c67b40db8056026c2c284c9189a03dc05bc5f300ce05f400789d70eda4d64741409b80561d1c2f9809b039600f204dc1550056161426485f302fa00ac025852d002e0a044508871052605bc57f402b805645bc05b89d70eda009c00b88a1109a003c2f9872701b6026c44086ad01a2108466e8c4a81b702dc4eb876d004e005c450884d001e04942b582ff07aa4d7c06d8a2c824b02dc17f89d7004e003c365801b019a23940b38930816f00ac013828123ea38442ed80ef016e441c013801711421f7c438823f0be6328c0d785fd0eee1ab421086f501a202ec09340b7a20e0492015c02b016e04940aac05d0095049624a8581004e17cc65181af024a1d0400b88a110e208fc02589eb058646f205bc02b0be6012c0aa8bc900ba02da0c0c35906be3cf44d892cb13ad00ae0138017114208fc0ba8ca3035e097c0c086af00562b0c062804b08ee059c491402b994606bc0154181804e08fc65181af04be005c450800f0be62894696818110fa23844228a1a83031084986417588d6012a0b3c017114e1e8c11f8e191585011e0238f3d143903362a08567003500ae00784a7004e08fc00b88a1155632aa007d1a10892033400b88a110e209e411f800f0ef217cc3a38ec5158206bc1cb91ed1e6617f44f585db0e821c940b384a5043600aa0b3c0cd047e005c45088710ef206bc2fe85db04f2012c79989eb0752229c3d187471482059c95e82df01fa07c423c803f0f261f745238007067e288a0b3c0cd0e82005c45387a3054e194c00386c7262227ba066c747059e50f401280270b0a058c033800f09da400c500400f8ef61de42f9804b00ba003c012803f047e005c450887110ba0334a089147034616240d788430c02275c5e180ef28e6151a007c167009601743bc85810a5a05540b1800f0e96449445083591d96328a0b3c04b0e5e11248a3934105de28d20b1c4c922d5055602581478a5a0eda007c04b00ba1de42f9800f0e962284438819119464ac45e487ae828717cc2ed85e9030a17f20a0c6ad19d9038629680e080b70db42f186b5037238fc0608329036e016c5e54051828e0142096c29701ee050414b86e3025a050c9bb4153944615cc5184143990a1dec39884a3147a441c26a881111461d2c7598655144a096459a412d952a15cc5498067080e2a7411e81a9042604b20a0c29700ce4dda09cc3dd09e504be1ae89b081db02ec8d784ff01d9025600990ac811f04040f68095017e1a7c04785e91cb1038657f91871d7607d4670930b21090376247856d082102b6082857f03da110c17182b1041a40f2050c1b525d5026e2b585671231025e749804a81230c24097404b8006012a037c09100de11ac5c2406f80de01742358017114221345a58b61235e2532048d3c900df02444eb857d00de0c34235818b0a02025cac28ceb01ba355a04bc46b0a02062c18695851971024604b830d08d6062c2808090812f150402e830d08d62d2c0c582eb0a0202ec6688cb90136038202ecbdb00b90246ac28d5880bb0554235805d012e02b436f9033189a43ac5ac893f01223a7c5be405d88d602b402e86df13ae0554819894302a602842368b8516da14145b684910b6e061c4348a7f14f223cc70b8a4c815b05545338e930b0e0dd425f84990916130427b81552066017436f89d70b4e024405693fd1f46018409c8b850aca10dc5b68b95171a26ec5248aa3099a1ca442d82be8273025c64c88a1115221744368b7d0aca22249aa85b8815b0c34056409181220282056c2cf080a371a048c09703310176056814106ea11bc2c38155097e301438f849900ba3b3c22f8143012208cc81e8e2c80bb161c1ba84bf0e4611bc02e93f708be04e407e92ed031e07c40ba4141815a055453340ad88d61adc2c381630dbe40cc05680a106ea169c0aa84c1212e43f45e493cf18820d5c34b83db07da4a5c0a0416382a602b62c3878508da1e4c0aa809706ea1b7c81980ad02c60bf4165416393ae161c49f819916b23264450885d04f650f419282e101de12fc245854682ab4f24ab2846b08da1e4c437413382aa04ca0a8c71f1de504fe68f874a825b0a3401e41238afa275a025c13f007a0a340e080010e8e26c4091804b0c1e4e7c09682d3006e054473282cf0316561419d4151a23e533a096c001133e26c401e813f0246012c4f7828d0c1e06bc0a88205025a1cc46268c6b14ed054601e8145855a25b2025c13f024600f40008b6b00961f44156828d038206e44cf8151035e056a09fc03d13621954334804b13dd048e09f816702c600f414687470302048c0a2868c8247070435a89b116d605dc80685d10245051601e80a30302058c14681b903821ad44d8860f028a39942e88dcc830304fc0b3847e828b2ed43188b0e827f04fc01e82d3006e1d1c6bd814482cf00f40b18180827f058c01e828d055a059c09f4181855a0a340b3c1c1062a0a3a09fc001026a26c401e82ad1586144c3a488a70f462284426884702c61d1c0b38d7b027d059e15680011362) (ReplayFast.packedGroup 6 0x86007803b004a009c94e916b007e00ec013800f004a4a740158b2f007e00ac01d802113221a9c01f803b004e003c35c8021005607dc53187310e96228444f88ab10e2203c405882501e62a4c0909055268900fe01d8027001e0084079803b00421d1c02f80630ae600fc69e82e9026a1d2c450887100b1018e02f803b004e003c012929d22d600ec0108ac305d21dbc3568027001e009494e8727027e228445188811ef6275c535812d16a9017e4c29003007600fe013800f004a4a748b5403b805608fc00b88a110e200fc01d812b028100ee01d800f0d725594031803f002e22ac41288a110ba08fc01588591526017c14090e901de019c8968927015a023c9e689d680cf003c3ba879f04bd018eab2876f007e00ec00b88a100561c9c42c805f05d24dd4440405f807e08fc0159003156d01667c28140807f00ac58b802b007600fc02c8281001e04f400b88a110ba21c411f86b902d243a402a80ad01de023c0d7935913ae0fdc96e85fc80b30164ab28ded1585016600b88a1007609e4015813d10e208fc02c8f432275016600b803b0e4e228c7bd89d700562d4413c800f010a0164541913d039e190202cc279002e2284438823f001e06bc0da81431d2a1d044e3403f807600ac09e8017114221c4451823f001e1c9c65181af04be17f489d85db007e06ec0da80591ef612bc44089d7169624841aa84c480b300fcab288fa807f08fc01d802b027a005c4508871194606bc2fe85db2276003c0dd81b513d61d04ae38dbc8077005c451823f0e4e559401d81af04be00fc02c805f0d5a01ec6428d73112d017e02c802b162d016601f803b047e005c4508871035e559401581410096005c55b892700b211dc5924059915221b428786be807f00ec007823f002e228443881af2aca22a4436802b007e050455b8517253a321440e8b24807f08fc00b88a110e200ec0d79565001e2b0c01f877905d244ec54a82b916a100fe11f8017114200ec0d7825f0056003c58b84af253a2d2a01dc02b194500660548211003100ae025846d009601740078067002e2284438823f0be61d1c0158687007600fc02c806303ce07b402f835900de100420384250852398c3c9809100ea05ec09d409185f63c7c1b340759f8e275c025805d00ce005c450884d24fe23ec465930f14b101be00786c500ce09e400b88a110e208fc34d85db1e8617fa02fc5f30d0e017ca2b846b00ba062c12285390295018e362869f00bf11ac3c98e9880b31b142f9868700b2017472c964f2cc2089402f91e31f8257a4235853880bf079c3df4059a5420fec114403f80ba3f641638a8e8077003c03380a12aca003c362806700960be42f9874700561a1c13c823f007e0064065803b21fa430c0f690e9020e0c1c5f7810108f2062c231403b801e019c02582f90e8e08fc00b88a110e200ac01d8f1b00b2018401f8019019609e40a885f30d0e02e4231403b8d8a0be401f8019019609e476085db0e8600ec0d781290bf900ee13c81d7017a00ec13982c4807f06ec01f402b801e019c01581bb2aca00fe02f80bd00764c0a015c00f00ce09e43a085e90e4a073c4ed956502ea019c13c87410bd21c9400786c50e8e3cdc01590c3017e0244874402b801e1b143a38f370096019c13c87410bd21c940e7802b0b4e017464289d70eda08fc122853900de292cac2930f047201d2015c3791d2900562ac89d6801f07640074011a55e275a007c00f007e05d4007803f0b660044015400f8022005400787470e4e012c20180630b66009400b88a1115212bc4368a1114460174642888101361a9479b86ca80c7012c008916b148e001c51f86a700560174a2192c08023018c00885b3007e23b403180110b6617cc067804b004e005c454886d007e284404dc5b30e8e270402e8a31145e1afa03dc4770095018e829803f002a100c05b85f300c608fc03d8871001e09e404d80cd2bc6068a04dc03f0be61c9c04d40cd8b12305c6018292816f11b4025409b9456054c440407b9142005c031d053004900ae008802b00c6005c45387a3114245ac13c807b15860eac55b407ba2d601ec59783ab16a901ee9e083ab1399018e00a80478be60384025402b802a0c34a46826f0e8e0b3c0038dac80230044013800f009600ac02e852d194606bc02395e3002e2284438823f0e4e180c1ac912500f6275a023c04b005601742f980470d5a0342023c727001e009c11f801711462284438802b0096017465181af0c060604493402b91b2009c00b88a1002a00ac02380630a160312031c5751399011e01380470aea28c2023c0150806012c00b88a1001e17cc393888108d628aa015cac30aea284400b88a1002a434c5464015805600fc00a8c850136011c473857702aa2872023c02b004a00fc00a8c850eee005c451800f0e4e018c4eb8155008d026e642856f0aca15c44eb806302aa238200ac02b0be600540158025002e22a4436803f1422147440e402b80561614264916b019a00ac2c284c90136437405b80db08e6118408740db8056026c86e85850992033405b82810eee005c45088711596275c2b38569020902de2f9803d228e019c52e8731016d0336015809b21ba275c3b6800f019a198c35383d5261e1a4c74188a106b21cc400b8c6b12e5033601585850992026c86e87470be6058c08880cd2872)))) (q (q (ReplayFast.packedGroup 6 0x2d4821875f1a9202645f940b797fe02646b340418caa008401287391d4602b473f8f0b081a519c02040b5920e01ac0b640ad804219540128739038a4fe2054c42f26f63a7201bc6550042009439c8ea306fa0e0c23f8217006d01060268014804b008401289dd016a0f9402b899f017202a405a90bf0e3a19541f28e1f00ae11ec23387872706259c0208297004a394c05e829f015a02dc4c640bd853e05cc28280c3153e42643aa818b19e102e632a80a90f0e259c4ea40b7a5ee4bb4a7f40b5815202bcb0c89ea815f01244f240aba866182c24340a9815227ba051c37b2ae9010605489ef0082012405580570a62028a055c6550f0e4e0c4b38049015600947298977014625d44b783e51c3e02b484c818a815b14140b98d650c3e188c6b880d91a7502ae53e80a90caa02ac298800281571cf49fc8b9081531b8c01280a908fe0e041fe40a986f602a2052c01b009a12ea012c02506f60294054c15f13c9029623b89ee804b1954012952905461fca051c97b2c3225e201ac11513dd009601289a9022a00d2050c12300b2018a04fc3d11361026e1e289b081330f1c4d84097879626c2048c3c31361023e1df89b081130f344d840858a2a26c203dc3bd136101d61e489b080df0e644d8406b8cca26c2033c5410b5901962ad89d680c715744eb405f8abe275a02dc56113ad016620389d680ab166c4eb40518afe275a026c57b13ad012e2bc89d6808f126c4eb40098d6a002201fc3db02b100f62f1811680771134837403780060922019c3f3013e420c7ff83ad27f100ae05289b0801b003405a4025801a2e4a010c00d13e1006e24a89d6802f098c149400f983e0352006c04b004a178c010800f0e8e006c00689ef022619fc3c7847b01fe119cb07903d2c4a020a006c01b002e25fc3988021004a0a34007800d0e4e00cc586874b1142229c45188470f4600ac02e89cd04f600da015c96d0d56270419f88990d8e439c1fb841712962364100802b194d00de42e85b30352164c1fb840113ae3d14077846f086900ce00b897f0e620094146800d0b660d641bb860f06f6270464289cd0a1e019475989d504ce0c6490e401b802e25fc398802112da009414681af001a16cc4cf803313de056c32e801b161a27ac64289cd06b2028c287825700ca2752019c99f004225b4012828d035e178c35a800f001a16cc3a3872700a243fc419934d11b20d644e08171039a01340354017804225b4012828d035e178c35a800f0e8e1c9c11f801705762284453899f0ffa1e8c0d389ef00a243fc33f8833269a23641ac89c117460732015c0c10219003e012800f001a16cc02582ad012e142c02e81bf11864da44b689c10d621474986400f801e27944c6802b11b20ab494682ad0a1600342d98c85139a25b428780370d561ac44f784e7138100ae00781190056230c17682ad131100ae00789e5001a142c01589ef139a143c2d98c85006e012c156846d1fc900ae4e6800f13ca0034287802b0dc616cc64280370d5200cc98b804a806f4c340579038805727ac006872d0cba00ac8504033801e26e4156895c805702ac3558144804f36ac063850a8037042414681af0409003600d89dd00961d1c012828d055a07040dc8037035e27bc00682cf263a267c013872d0cba056a013c6b5009627bc156826f051a25b4003897f13d6273417786ab175e1cc498b91d32af2016c46c400d804a267c00b88a70f4608fc025803713de0a340d782ad004e27ac98b800d276e2574aeb40278e5a08fc0ad401b801e006c4ee803713c9006e4ee801b0043003c15689e48037012c4f7801b0a4e008432a823f0cba47540198027063227aa013c23f0caa27d490f4021801e279402589ef051a0704966896d139a1aac28b874f1142008446c82f3068100860c1858508d650ba00dc04b003601742968033004a06e41db401b801e206c00d823f189a3acc450884d13ca2c3435a83590fb2521200dc0210035009600789e48043003c4f281c10519006e3a788a1109a003c4f289d5139a46bc46c858503063e04a17400f801e00ac010801b0e464214651401b804217cc3a3801b007a009453380268037008400d86ad047e005c4508871009600ecab2802b194606bc2fe85db227609e49b985630e4a0cc43a0890c807716249b99410803707640158021001e006c3918495087e077a00dc00f0d7200fc35386630056011c65181af004e005c45088710c060d6400d88f90662158c371802109721e143a3803b0f25011e0108589001e00fc3718747008e1e4c79f40478042006c0158046803700ac01085f30e8e003c04c803f1636003c010802b0be61cbc00d8055007a009c29680891d750156371800f0d7200842c081ed00560a049b5933721d20164056808900aa040421f93650c822bd202cc0210056328c78581af22e60d648de804a8037003c35c86a70dc600843a3802505021e4c874922d20fa042c07789d7003642f4478403f807e0084015800f00b2017c21e8ab680bf00fc01581d915690166013802b0b2e00fe010802b007e16042648b2e807f0c5c01580210be61d1c0078099004a005c454886d007e163c18b804b16362c942d385032a4615ec493836902063ed201fc03f036a328a01fc017115221b418b827916362c94042850302e6236c4eb81e326d216f201dc52d0095) (q (ReplayFast.packedGroup 6 0x2d84aa183ed0042002c02b8f7d0b6a0c4c0ab8d490c4a354a012c00b1efa37542638d08802b0084012802b049e57641208041002600bc20c84d12c96017caed89eb0042014426884190086475c0c9871b2b160052021c02107da015a017c01f004900ae000800506190096010801d005e01f406a8d0500561e2c19b802518d900ae00992f7005501060208013005e0042020c02112fe01f4040801300ce010497b878b083229944f68d0c8083008403e801d1b8e090403c964b061a39f40208fff1c0500be010841900264bdc03e807900560c3473e80051ffe14ac02081e48057007408f802e804b008402b921703d50076010801d0002015c147871d07da475a00ec071287a5232009c021003a004c0128003000a5232009c013004b013c01040138006004c00fd43d0619004e0018012803b1e242998f8e800700843c48ec30a66000a009c0210026471c00dc28f0c2e05247db8c50802700843c480130a661fd2009c003000239f4a468021000205dc0018e7d061a471c148827f01a60522008c5eb13a9001601083050042007c00e801b000a09ec00080030e7654a40b0801103165614009943d0ebe00ac217862e803f00841828021003a006c002827b0002000c006952908fe010c763804900660584ac2879504d6072200ec0210036001413d800100060c2c0b08011003e54a4a1e8025008e0074026893d0392026468a401d804250f4002801f2a521cec008827b000600040b0801b02624fd43ee89ef0ebe053c150840b0c9e0074a8483fd01c50136010801f0e760c2c13d804c808f0084000800500360c2c13d800302c2004400f9529287a00940298047185d014e0108001000a006c185827b00060584008801f2a5250f4012813105a2014c0488047181630b45ef86230ebe1f7482393e1127a0c4c5fb8c21053605340b9897680a70084000800500360c2c13d800302c2004400f9529287a00940238c2a809b0e2417e9074808f008400f80052a520c2c00080430b164fd4218892a8087008408d8388804b0094010804300ea023c618875f008d010e0108c3300f6010c023c7dd02361e52012c02106b2022404b817f1c020d2c3af80df0fba24f4029401f860a008200ec27b0002000ca7994fe802713cc2788d770025006e010827b287a008c39d80052a52000c000801b075e007431d84cf27f221ac73f848708fe4f9c009401d800a008c0008003026217a4a1f401b804209eca1e80230e7606ca002c021000a1d84a1e400584f600040018161000a43f2009c42b224d001600d80210f06004c13d943d00461d5c002875d0002000c00f80250b0602ac73f92bd066a10ac00e402588fe568c2e39127085613ba00fc02128ba38ec23f401b804250f4009827b00461d5c002875d0f0a1834344862b25f61c9484a801b05ce007c3ee8ee724ad007e010804704f64bec3c28001000604c401288f50d224fac420401b8d6e11fa009c6fd004250f43ab802304f6001433b951b008e004c27985c71aee113c0334013804219dc838401186ca43f2007c02100ae16242c0818b001a013400783390f021d8c38d84bd1c96004400f80e329ca006c00980e9010d003e03783f10042015c2c4858103160034007858700de1a0c60f806d00d1003e010858900de1a0c25a800e80df008400682a300421e047c7400f8b0212f42c3800d00de003c038d3c9004101be010858100ae062c725806880bb017400693df00460a3a02fc07d1d6d016602c86b70142017c38f816480c301bc08a809e80a730046b0817f1ad1010609b8160804b09ec012403784f62f5c87187e2805f351460a80e5199500360068020804b587cad682e4801b14948b7821724760034017867708fd003629290f3042e009439d800d092603241eb93ff044d00be292923b21e6085c012873b001a02c2012c525042e55f4879400d804a00345198002801b0034012c743005e124c13c800300a64d1a00bd40304f6005c1724019804a09ec362858b00c257ec1288c89003201c401b845f08de4c84020808322c209048f1404181fa587c8f790b4806f000c00087930e761d443a980d302ee21ac0f24025abf61e1c010401b99be33942a18cb2802730f40538bec8023195401280210e723a8c00880490145004601093c9004200dc0098655004a1ce4008801b0102114407a864c802300840088fe92551006e0108011006e004c2c48655004a1ce4751801b25562bec04a8431008202a40464041a55603ec0998bbe8037008401b80130caa009439c864927c6193a009c02500421ce432a871f2706124c00d8e1b0efe1e1c954801f06a61924327959308a2093481a4011806e195401080250e723a8c008805d07ca0f4c1ec90bf205e1dfc009871f0036386c324864f003e0d4cac984512069004e0088021004a00dc39c836b0bd2111a008c021004a004c29281ab0042004c2928011089e195401287391d4639fc2d740138022113c32a8021004a1ce47518eaf1cfe085c2d740118caa008400882172551004632a8021004a1ce4751801116be161c21791390315004600880010caa008401287391d4602b405a40118042217c0088001002500467258011003e02dc02080991ac6150c694404197d2150c5fd4013a552195401080250e723a8c056847f031a0fd473f8037008256b4009834d1c96) (ReplayFast.packedGroup 6 0x5cc4b682ef00121e1c4f7800704de49a440f84af27b22ea2004c00b0042267c4b682ef000627742b7807112fe1ca40b986ad07ce263413d8161000a44844f7800704de49a444a881f10461954257886d1fb62e9440e85bb098e2752001c00b0042267c3c4801f138200244f280030eda1c443898773009600344e683630026507423b89eb13de195c78f82a510ee21e442988250956039c79f94e88027000c002850a801b004c001876d0149000e010800b003e270400489e50d5a1ca44cf80010006009c00a89cd001a006c0118147073623640b58f0905ea3fd4a4640158042009c00f80030012279400989c1094e0d8c00a802509fe50744ea89eb061e54a2013c02100161e244cf927305de161479f896c802b002c010800913ca007c0098003139a27041b18025283a27ac2ee857312fe267c00a898d04ee311419789ef1d5a275200ac00b0042005400489e5003e004c00189cd13820d8c012941d13d617744bf827b049605845f383910e760d144ea80c301f2346c3118cfc802b0084005800312fe007c0098009139a27944e08363004a50744f587350bba15cc00a827b049605846cd8d1701860a644ea87172a52123c02a8138802b002c1868014804b002c002802b010a0e2400ad48d1bd5002600480210f121db402581c68013002c01080091466273401689d5091a007c4e08573009227bc354899f007a1ad41ac801528ba13fc97a88548013008400489cd0b023f5a00dc021003e0e72004c0210016007c4e0812f0ae61cac3c48013032e27ac024803513de1aa44cf801b07ee105442588931c3225b479480270012292c45a401b80421e240cb804911a9004e010801f13821e2427b85290a6614bc4ea89cd0ae604bc7af885110ea20ec42487a30026279402486b50bc627bc354841500c20fdc4f5869b0e7219cc92e8c7705ae43bc022900d01b1004e0058021025e15cc4cf86ad002627ac11685e913de01ac00d84151c32027c36383f712da0e548648b96803f11ac010800b00ba273400180010f1202141518005005614a4a468e33003e1af4aac80071b65007e010800b00060014a468001054614a40158021010a3344a2e961a803b008435786a712da49944f7401b8d4e01ac373401580421b0c3c48001004606f4299841e802758643f5400b80420b34000c021279200840058001003e0054009801b01164a64a198313061a3ad40ae81571cfa0ed47ff81e51c0614ac00889eb0e7219ec3b2878100ca018c38f86970165006e01084d113d5002e01280210002007433d93f100360a52000c00b004a00ac00e80011b7e0084014801d02ee305400992a908fe0fd46e0842d013602646e287f11b910006010800b004a00a4015801d02ee305400280010026025c0bf80891b8a37046e4803f089a39fc13f931301ae0472005c021002a0094006801d005600bc6df8031001600a439c8001003e004c981847f086200cc01c8673064617841c289568073008401c801d002600a423f843107ea10b473f800d0e7205dc60a9357046e45b47b38b9f0f0a08845f18dc10eb6572c04d8ccc806700746468dad032a35fa018c0211db607540f09608805f00840128029005600740bb8c15000a0004009809702fe37146e084db075e4c4c08e402593d6007e00a801d0c3a076c005801f005600bcae280252a8500be00f802b002a18740ed800b003a00bc6e595430c42447c6e4803121ce1a22018c021003a005430e81db0016007c015802f2a86027426d87870092372c3108dc9001a05dc00280011ca61bf46df8795023a38ec7ea402f8042003430e8013004a116c37087870de64f12012c01d0c3a0fbc018401f8042007c20c8e310042187400f802527e200540ed800b003a0f74aa1402580423ab400a87be803f008430e8015003a00bc00f805726a20094370860b08ba116c1f440258042007c02b802f002a18740ed800b003a004c012803303f21164a2c8dcb1b8a351431080eb1b920f8c60a403380421874017801f004a562c02b8015003a00cc8a692991a62370c6e3854300b6018c38d8370806700bc00f8025002a18740ed800b003a00cc310803b1b8a34142638dc68077008400a958b00ae004c3058313077205740ab834f00b600446ee8de31bb6353c1f180eb02f100ce6878de5098e3782012c02100ae005430e81db001600740099543253207e4012401f802a18740ed801f0082013200fc02f002a18740ed801d003e00cc370807f08ba116c06a95471b8d00ce010861d0075007e010803308ce11ec37d80732c96007a019c0150c3a013a017c0150c3a076c0178043008e00cc027c6e1287a3c5a019c021008655ec298804907ca00cc2368863138627442df89b4808f008430e801d008e00ee341803b0061011e30e87be8087008400a93510f7d00be00a861d03b60074009802f115e010c02395551b95011e0058621008e01361f68192808f007400981e907c23722021c021002a18740ed800b003a004c02b81f91b96550c31083dd1b9100be00a861d03b6002c009802f00822d8402180470c4201341ee8de2809b16d41ee8dde808f37842da8de48087008402b8015003a011c6e580431aa5011e0108057002a18740ed800b0c420f7400a801d1b923544021c1570625010630e803a805f005430e81db0016007400981931baa))) (q (ReplayFast.packedGroup 4 0x2bc4f740098016001c2c489cd000627743958563133e05cc038897f07ce263400482ef01e625b2004c00b0042267c00189dd000e158c038897f0b122734395817307ce26340028051091e14443b6858b13821e0406e890f00224f744f24007801600844cf800313ba05cc00489e5009227bc006896d24d2208c436800700ee273464285111039001e010800b133e000c4ee81730012279402489ef001a25b4934881f0d560bbc137800711b2062c2b88ba712250036010800b0012279402489ef00e225fc00189dd133e08bc00688d9293e263400983330d5203bc07880591381004e005800313ba23642b8818b133e05cc038897f131a0c34a468bab07cd00360108049000608f41dd847e8013002c4cf800313ba05cc038897f0e5200244e0805d190a0034009801d07ce00644c6401380160084006800913821b1400189dd00ba27342888c85133e05cc46c9273031602ec0098015072627ba00ac00b0e5205cc03886a71e1200dca464013804200045d6875f1cc50036010800b000600244e0805d190a1ca42f9899f13ba05cc038897f12da1abc1f3898d27da27bc003826f24d2207c062876d1752005c0c540098016267c00189dd0ade01c44bf872902e61ab41f3898d081e002435c80f3012643f2004c0210016103c4cf800313ba) (q (ReplayFast.packedGroup 2 0x14001818b11b2267c4ee817300e225fc28880ed0176275401b852b1759003600580210012236400380710006277400889e50d5a1a9c35789c113de25b402e812304c20032008c02100122364003800313ba01244f786a90d5627044b6805d02460994006d1c91399002601080070b16270400486a90d5a) (ReplayFast.packedGroup 0 0x1c00089cd0e56000a000c02100020fac007400380160084004800d0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35226 : (runProg 6 (evenMask 217) (s35226,get4 s35226 0) p35226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h74 h76 h84 h90 h94 h104 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have u12 := (R (R (R (R (R Z4767 u20 20) u63 63) u76 76) u84 84) u127 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35226 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1090,Z5225,Z1090,Z1090⟩,⟨(R u117 Z1900 117),Z6791,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2585,Z7828,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z332 71),Z3818,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1274 121),(R (R Z5507 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u104 Z2078 104),(R Z6961 u28 28),(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z2706⟩,⟨⟨Z631,Z4981,Z631,Z631⟩,⟨Z1580,Z5699,Z1580,Z1580⟩,⟨Z2247,Z7244,Z2247,Z2247⟩,(R u104 Z2920 104)⟩,⟨⟨Z799,(R (R Z5103 u20 20) u84 84),Z799,Z799⟩,⟨Z1755,Z5850,Z1755,Z1755⟩,⟨(R u126 Z2386 126),Z7535,(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R u126 Z3202 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1126 u94 94),Z5265,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z1953 104),Z6848,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z2620⟩,⟨⟨(R u71 Z368 71),Z3859,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1368,(R (R Z5585 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u121 Z2126 121),(R Z7045 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨Z656,Z5007,Z656,Z656⟩,⟨Z1637,(R (R Z5731 u63 63) u127 127),Z1637,Z1637⟩,⟨Z2269,Z7288,Z2269,Z2269⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z847 65),(R (R Z5127 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1790 u3 3),Z6043,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2434,Z7628,Z2434,Z2434⟩,Z3328⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3665,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1163 71),Z5300,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1992 7),(R Z6885 u74 74),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2656⟩,⟨⟨(R u12 Z500 12),(R (R Z4906 u20 20) u84 84),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1391,Z5615,Z1391,Z1391⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z7080 u74 74),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z710 7),Z5033,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R (R Z5767 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2295,Z7441,Z2295,Z2295⟩,(R u121 Z3059 121)⟩,⟨⟨(R u90 Z910 90),(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1822,Z6727,Z1822,Z1822⟩,⟨(R u104 Z2482 104),(R Z7734 u28 28),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3385⟩⟩,⟨⟨⟨Z293,Z3739,Z293,Z293⟩,⟨Z1212,Z5461,Z1212,Z1212⟩,⟨(R u104 Z2058 104),Z6905,(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z2674⟩,⟨⟨(R u12 Z553 12),Z4926,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5662 u63 63) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2228,(R Z7167 u74 74),Z2228,Z2228⟩,(R Z2876 u127 127)⟩,⟨⟨(R u71 Z748 71),(R (R Z5064 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1726,(R (R Z5801 u63 63) u127 127),Z1726,Z1726⟩,⟨(R Z2347 u125 125),Z7466,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3117⟩,⟨⟨(R Z1044 u5 5),(R (R Z5180 u20 20) u84 84),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1852,Z6757,Z1852,Z1852⟩,⟨(R u121 Z2535 121),(R Z7765 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1102,Z5237,Z1102,Z1102⟩,⟨(R u117 Z1911 117),(R Z6808 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2596,Z7838,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z336 7),Z3824,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),Z5511,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u104 Z2082 104),Z6988,(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R Z2715 u84 84)⟩,⟨⟨Z638,Z4988,Z638,Z638⟩,⟨Z1591,Z5708,Z1591,Z1591⟩,⟨(R u12 Z2251 12),(R Z7250 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z2926⟩,⟨⟨(R Z806 u76 76),(R (R Z5109 u20 20) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1759,Z5855,Z1759,Z1759⟩,⟨(R u126 Z2393 126),(R Z7578 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1132 7),Z5270,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1957,Z6854,Z1957,Z1957⟩,Z2640⟩,⟨⟨(R u1 Z389 1),Z3863,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,Z5591,Z1373,Z1373⟩,⟨Z2151,(R (R Z7058 u28 28) u74 74),Z2151,Z2151⟩,(R u62 Z2786 62)⟩,⟨⟨Z676,Z5012,Z676,Z676⟩,⟨Z1642,(R (R Z5742 u63 63) u127 127),Z1642,Z1642⟩,⟨Z2274,Z7300,Z2274,Z2274⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z854 65),(R (R Z5132 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1799,Z6307,Z1799,Z1799⟩,⟨Z2449,Z7641,Z2449,Z2449⟩,Z3351⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3675,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1171 71),(R (R Z5312 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1997 7),(R Z6889 u74 74),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2660⟩,⟨⟨Z532,(R (R Z4910 u20 20) u84 84),Z532,Z532⟩,⟨(R u90 Z1424 90),(R (R Z5631 u63 63) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2198,(R Z7126 u74 74),Z2198,Z2198⟩,(R (R Z2847 u53 53) u63 63)⟩,⟨⟨(R u7 Z719 7),Z5039,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z5772,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2320,(R Z7446 u28 28),Z2320,Z2320⟩,(R Z3092 u64 64)⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R (R Z5154 u20 20) u84 84),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1832,(R Z6737 u74 74),Z1832,Z1832⟩,⟨(R u104 Z2489 104),(R Z7739 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3424⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3759,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1224,Z5466,Z1224,Z1224⟩,⟨(R u104 Z2064 104),Z6923,(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z2683⟩,⟨⟨(R u12 Z561 12),Z4931,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u62 Z1504 62),Z5670,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2235,(R Z7192 u28 28),Z2235,Z2235⟩,(R Z2900 u64 64)⟩,⟨⟨Z758,(R (R Z5070 u20 20) u84 84),Z758,Z758⟩,⟨Z1739,Z5814,Z1739,Z1739⟩,⟨(R u62 Z2356 62),Z7472,(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R Z3121 u122 122)⟩,⟨⟨Z1054,(R (R Z5185 u20 20) u84 84),Z1054,Z1054⟩,⟨(R u104 Z1857 104),Z6764,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7769,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,(R (R Z5246 u63 63) u127 127),Z1108,Z1108⟩,⟨Z1930,Z6835,Z1930,Z1930⟩,⟨Z2605,Z7852,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z342 7),Z3830,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),Z5539,(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩,⟨(R u57 Z2095 57),(R Z6998 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u117 Z2749 117)⟩,⟨⟨(R Z647 u69 69),Z4993,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1603 u127 127),Z5712,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u12 Z2255 12),Z7257,(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R u57 Z2942 57)⟩,⟨⟨(R Z810 u76 76),(R (R Z5116 u20 20) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1763,(R (R Z5867 u63 63) u127 127),Z1763,Z1763⟩,⟨Z2402,(R Z7591 u28 28),Z2402,Z2402⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1141 7),(R (R Z5276 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z1963 104),Z6865,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z2645⟩,⟨⟨(R u65 Z427 65),Z3874,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1378,Z5601,Z1378,Z1378⟩,⟨Z2162,(R Z7064 u74 74),Z2162,Z2162⟩,(R u62 Z2792 62)⟩,⟨⟨Z693,Z5018,Z693,Z693⟩,⟨Z1652,(R (R Z5752 u63 63) u127 127),Z1652,Z1652⟩,⟨Z2282,(R Z7353 u28 28),Z2282,Z2282⟩,(R u57 Z3022 57)⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R (R (R Z5137 u20 20) u63 63) u84 84) u127 127),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z1813 u67 67),Z6527,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R Z2453 u127 127),(R Z7695 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3359⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3712,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1177,Z5431,Z1177,Z1177⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6893 u74 74),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z2664⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z4914 u20 20) u84 84),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1447,Z5636,Z1447,Z1447⟩,⟨Z2219,(R Z7141 u74 74),Z2219,Z2219⟩,(R (R Z2851 u53 53) u63 63)⟩,⟨⟨(R u7 Z725 7),(R (R Z5050 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),(R (R Z5782 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2332,(R Z7451 u28 28),Z2332,Z2332⟩,Z3103⟩,⟨⟨Z958,(R (R Z5159 u20 20) u84 84),Z958,Z958⟩,⟨(R Z1839 u40 40),(R Z6744 u74 74),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u104 Z2497 104),(R Z7746 u28 28),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3430⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3776,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1231 u84 84),(R (R Z5480 u63 63) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u104 Z2070 104),(R Z6936 u28 28),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z2693⟩,⟨⟨Z609,Z4953,Z609,Z609⟩,⟨(R u62 Z1516 62),(R (R Z5679 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2239,Z7198,Z2239,Z2239⟩,Z2909⟩,⟨⟨Z774,(R (R Z5090 u20 20) u84 84),Z774,Z774⟩,⟨Z1744,Z5821,Z1744,Z1744⟩,⟨(R u62 Z2364 62),Z7485,(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u117 Z1064 117),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 Z1863 104),Z6782,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7780,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3611,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1118,Z5258,Z1118,Z1118⟩,⟨Z1949,(R Z6841 u28 28),Z1949,Z1949⟩,(R Z2611 u122 122)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z3835,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1355,(R (R Z5565 u63 63) u127 127),Z1355,Z1355⟩,⟨(R u121 Z2119 121),(R Z7038 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u117 Z2764 117)⟩,⟨⟨Z652,Z5002,Z652,Z652⟩,⟨Z1614,Z5718,Z1614,Z1614⟩,⟨Z2259,Z7270,Z2259,Z2259⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z823 1),(R (R Z5121 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,Z6021,Z1773,Z1773⟩,⟨(R Z2427 u63 63),(R Z7596 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),Z5293,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1969,Z6879,Z1969,Z1969⟩,Z2649⟩,⟨⟨(R Z436 u74 74),Z3878,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1387,Z5608,Z1387,Z1387⟩,⟨(R Z2183 u122 122),(R Z7073 u74 74),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z5023,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R Z1656 u94 94),Z5758,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2291 u76 76),(R Z7413 u28 28),(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u90 Z899 90),(R (R Z5142 u20 20) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1817 u67 67),Z6716,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R Z2477 u64 64),Z7714,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3376⟩⟩,⟨⟨⟨Z289,Z3719,Z289,Z289⟩,⟨(R Z1205 u20 20),Z5447,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2021 71),(R Z6898 u74 74),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2668⟩,⟨⟨(R u12 Z547 12),(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1472,(R (R Z5646 u63 63) u127 127),Z1472,Z1472⟩,⟨Z2223,(R Z7150 u74 74),Z2223,Z2223⟩,Z2857⟩,⟨⟨(R u71 Z740 71),(R (R Z5060 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,Z5796,Z1712,Z1712⟩,⟨(R Z2342 u125 125),Z7458,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3107⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5175 u20 20) u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1848,Z6753,Z1848,Z1848⟩,⟨Z2503,(R Z7753 u28 28),Z2503,Z2503⟩,Z3445⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3783,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5497,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u104 Z2074 104),Z6942,(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z2698⟩,⟨⟨(R Z625 u5 5),Z4968,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1556,(R (R Z5692 u63 63) u127 127),Z1556,Z1556⟩,⟨Z2243,Z7211,Z2243,Z2243⟩,Z2913⟩,⟨⟨Z787,(R (R Z5096 u20 20) u84 84),Z787,Z787⟩,⟨Z1751,(R (R Z5836 u63 63) u127 127),Z1751,Z1751⟩,⟨(R u126 Z2377 126),Z7510,(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R u62 Z3192 62)⟩,⟨⟨Z1077,Z5215,Z1077,Z1077⟩,⟨(R Z1893 u5 5),Z6786,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2576,Z7801,Z2576,Z2576⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1092,Z5232,Z1092,Z1092⟩,⟨Z1902,Z6792,Z1902,Z1902⟩,⟨Z2586,Z7830,Z2586,Z2586⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3821,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5508 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u104 Z2079 104),Z6967,(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z2709⟩,⟨⟨Z632,Z4983,Z632,Z632⟩,⟨Z1581,Z5700,Z1581,Z1581⟩,⟨Z2248,Z7246,Z2248,Z2248⟩,(R u104 Z2921 104)⟩,⟨⟨Z800,(R (R Z5104 u20 20) u84 84),Z800,Z800⟩,⟨Z1756,(R (R Z5851 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u126 Z2388 126),Z7561,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1127 u94 94),(R (R Z5267 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 Z1954 104),Z6849,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z2623⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z3860,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1369,(R (R Z5586 u63 63) u127 127),Z1369,Z1369⟩,⟨(R u121 Z2128 121),(R Z7046 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨Z657,Z5009,Z657,Z657⟩,⟨Z1638,Z5736,Z1638,Z1638⟩,⟨Z2270,(R Z7297 u28 28),Z2270,Z2270⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z849 65),(R (R Z5128 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1791 u3 3),Z6095,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2438,Z7630,Z2438,Z2438⟩,Z3335⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3668,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u71 Z1165 71),(R (R Z5302 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1993 7),(R Z6886 u74 74),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2657⟩,⟨⟨(R u12 Z503 12),(R (R Z4907 u20 20) u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1392,(R (R Z5616 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2189,(R Z7086 u74 74),Z2189,Z2189⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z713 7),Z5034,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),Z5768,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2310,Z7442,Z2310,Z2310⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z913 u84 84),(R (R Z5148 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1826,(R Z6731 u74 74),Z1826,Z1826⟩,⟨(R u104 Z2485 104),(R Z7735 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3386⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3754,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1217,(R (R Z5463 u63 63) u127 127),Z1217,Z1217⟩,⟨(R u104 Z2059 104),Z6906,(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z2677⟩,⟨⟨(R u12 Z555 12),Z4927,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5663,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2230,(R Z7168 u74 74),Z2230,Z2230⟩,Z2878⟩,⟨⟨(R u71 Z749 71),(R (R Z5066 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1729,(R (R Z5806 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2348,Z7468,Z2348,Z2348⟩,(R Z3118 u122 122)⟩,⟨⟨(R (R Z1046 u5 5) u53 53),(R (R Z5181 u20 20) u84 84),(R (R Z1046 u5 5) u53 53),(R (R Z1046 u5 5) u53 53)⟩,⟨Z1854,Z6760,Z1854,Z1854⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7766 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3572,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1103,Z5240,Z1103,Z1103⟩,⟨(R u117 Z1914 117),Z6810,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2598,Z7849,Z2598,Z2598⟩⟩,⟨⟨(R u7 Z337 7),Z3825,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1316 90),Z5518,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2083,Z6990,Z2083,Z2083⟩,(R Z2716 u84 84)⟩,⟨⟨Z641,(R (R Z4990 u63 63) u127 127),Z641,Z641⟩,⟨Z1600,Z5709,Z1600,Z1600⟩,⟨(R u12 Z2252 12),(R Z7253 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R u57 Z2938 57)⟩,⟨⟨(R Z807 u76 76),(R (R Z5112 u20 20) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1760,Z5860,Z1760,Z1760⟩,⟨(R u126 Z2394 126),(R Z7588 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R u126 Z3303 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1135 7),Z5271,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1959,Z6856,Z1959,Z1959⟩,Z2642⟩,⟨⟨(R u1 Z392 1),Z3864,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,Z5596,Z1375,Z1375⟩,⟨Z2157,(R Z7059 u74 74),Z2157,Z2157⟩,(R u62 Z2787 62)⟩,⟨⟨Z677,Z5014,Z677,Z677⟩,⟨Z1649,Z5744,Z1649,Z1649⟩,⟨Z2276,Z7303,Z2276,Z2276⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z856 65),(R (R Z5133 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1803,Z6313,Z1803,Z1803⟩,⟨(R Z2450 u127 127),Z7683,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3352⟩⟩,⟨⟨⟨Z247,Z3677,Z247,Z247⟩,⟨(R u71 Z1172 71),Z5418,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6890 u74 74),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z2661⟩,⟨⟨Z535,(R (R Z4911 u20 20) u84 84),Z535,Z535⟩,⟨Z1427,Z5632,Z1427,Z1427⟩,⟨Z2207,(R (R Z7128 u28 28) u74 74),Z2207,Z2207⟩,(R Z2848 u53 53)⟩,⟨⟨(R u7 Z720 7),Z5040,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),(R (R Z5773 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2323,(R Z7447 u28 28),Z2323,Z2323⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R (R Z5155 u20 20) u84 84),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1833,(R (R Z6738 u28 28) u74 74),Z1833,Z1833⟩,⟨(R u104 Z2491 104),(R Z7740 u28 28),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3425⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3760,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1228,(R (R Z5472 u63 63) u127 127),Z1228,Z1228⟩,⟨(R u104 Z2067 104),Z6924,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R Z2689 u20 20)⟩,⟨⟨(R u12 Z564 12),Z4934,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u62 Z1509 62),(R (R Z5671 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2236,Z7193,Z2236,Z2236⟩,(R (R Z2904 u40 40) u64 64)⟩,⟨⟨(R u12 Z770 12),(R (R Z5071 u20 20) u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1740,(R (R Z5815 u63 63) u127 127),Z1740,Z1740⟩,⟨(R u62 Z2358 62),Z7477,(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R Z3123 u122 122)⟩,⟨⟨(R u117 Z1056 117),(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1859,(R Z6769 u28 28),Z1859,Z1859⟩,⟨(R u121 Z2547 121),Z7772,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1109,Z5248,Z1109,Z1109⟩,⟨Z1931,Z6837,Z1931,Z1931⟩,(R Z2607 u122 122)⟩,⟨⟨(R u71 Z361 71),Z3831,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z5541 u63 63) u127 127),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u121 Z2112 121),Z7005,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u117 Z2757 117)⟩,⟨⟨(R Z649 u69 69),Z4996,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1604 u127 127),Z5714,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2256,Z7261,Z2256,Z2256⟩,(R u57 Z2943 57)⟩,⟨⟨Z811,(R (R Z5117 u20 20) u84 84),Z811,Z811⟩,⟨Z1764,(R (R Z5868 u63 63) u127 127),Z1764,Z1764⟩,⟨Z2403,(R Z7593 u28 28),Z2403,Z2403⟩,(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1143 7),Z5278,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z1965 104),Z6867,(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z2646⟩,⟨⟨(R u65 Z428 65),Z3875,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,Z5603,Z1381,Z1381⟩,⟨Z2164,(R Z7066 u74 74),Z2164,Z2164⟩,(R u126 (R u117 Z2800 117) 126)⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z5019,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R Z1653 u94 94),Z5754,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2285,Z7366,Z2285,Z2285⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z887 u20 20),(R (R Z5138 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1814 u67 67),(R Z6713 u74 74),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2454,Z7701,Z2454,Z2454⟩,Z3372⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3713,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1182,Z5433,Z1182,Z1182⟩,⟨(R u71 Z2016 71),(R Z6894 u74 74),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2665⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4915 u20 20) u84 84),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1461,(R (R Z5637 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2220,(R Z7142 u74 74),Z2220,Z2220⟩,(R u117 Z2852 117)⟩,⟨⟨(R u71 Z733 71),(R (R Z5055 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),Z5786,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2334,(R Z7452 u28 28),Z2334,Z2334⟩,Z3104⟩,⟨⟨Z961,(R (R Z5163 u20 20) u84 84),Z961,Z961⟩,⟨(R u104 Z1845 104),(R Z6746 u74 74),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u104 Z2498 104),(R Z7750 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3439⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3778,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1233 u84 84),(R (R Z5487 u63 63) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u104 Z2071 104),Z6937,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z2694⟩,⟨⟨Z615,Z4964,Z615,Z615⟩,⟨(R u62 Z1520 62),Z5682,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2240,Z7200,Z2240,Z2240⟩,(R u104 Z2910 104)⟩,⟨⟨(R u12 Z777 12),(R (R Z5092 u20 20) u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1746,(R (R Z5822 u63 63) u127 127),Z1746,Z1746⟩,⟨(R u62 Z2365 62),Z7486,(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u117 Z1067 117),Z5208,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1864,(R Z6783 u28 28),Z1864,Z1864⟩,⟨Z2560,Z7791,Z2560,Z2560⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨Z1121,Z5259,Z1121,Z1121⟩,⟨(R Z1950 u40 40),(R Z6844 u28 28),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R Z2612 u122 122)⟩,⟨⟨(R u71 Z365 71),Z3840,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1358,(R (R Z5571 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u121 Z2121 121),(R Z7042 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨Z653,Z5004,Z653,Z653⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5724 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u12 Z2260 12),Z7274,(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z840 65),(R (R Z5122 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1787 u3 3),Z6023,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2428,Z7608,Z2428,Z2428⟩,Z3322⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3656,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u7 Z1149 7),Z5295,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1975,Z6880,Z1975,Z1975⟩,Z2651⟩,⟨⟨(R u12 Z453 12),Z3879,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1388,Z5610,Z1388,Z1388⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z7074 u74 74),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,(R u126 Z2809 126)⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R Z5028 u63 63) u127 127),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R Z1658 u94 94),Z5759,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2292 u76 76),Z7419,(R Z2292 u76 76),(R Z2292 u76 76)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u90 Z907 90),(R (R Z5143 u20 20) u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1818,Z6717,Z1818,Z1818⟩,⟨(R (R Z2478 u40 40) u64 64),Z7727,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3378⟩⟩,⟨⟨⟨Z290,Z3722,Z290,Z290⟩,⟨Z1206,(R (R Z5453 u63 63) u127 127),Z1206,Z1206⟩,⟨(R u71 Z2022 71),(R Z6899 u74 74),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2669⟩,⟨⟨(R u12 Z548 12),Z4923,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1484,(R (R Z5651 u63 63) u127 127),Z1484,Z1484⟩,⟨Z2224,(R Z7154 u74 74),Z2224,Z2224⟩,Z2858⟩,⟨⟨(R u71 Z742 71),(R (R Z5061 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1715,Z5797,Z1715,Z1715⟩,⟨(R Z2344 u125 125),Z7459,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3114⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5176 u20 20) u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u104 Z1849 104),(R Z6754 u28 28),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2507,(R Z7756 u28 28),Z2507,Z2507⟩,Z3446⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3789,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5498 u63 63) u127 127),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u104 Z2075 104),Z6944,(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z2700⟩,⟨⟨Z626,Z4969,Z626,Z626⟩,⟨Z1574,Z5693,Z1574,Z1574⟩,⟨Z2244,(R Z7217 u28 28),Z2244,Z2244⟩,(R u104 Z2914 104)⟩,⟨⟨Z788,(R (R Z5097 u20 20) u84 84),Z788,Z788⟩,⟨Z1752,(R (R Z5837 u63 63) u127 127),Z1752,Z1752⟩,⟨(R u126 Z2380 126),Z7518,(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R u62 Z3193 62)⟩,⟨⟨Z1079,(R (R Z5221 u63 63) u127 127),Z1079,Z1079⟩,⟨(R (R Z1894 u5 5) u53 53),Z6787,(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,⟨Z2581,Z7812,Z2581,Z2581⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3547,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1098,(R (R Z5234 u63 63) u127 127),Z1098,Z1098⟩,⟨(R u117 Z1903 117),Z6794,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2589,Z7831,Z2589,Z2589⟩⟩,⟨⟨Z334,Z3822,Z334,Z334⟩,⟨(R u121 Z1277 121),Z5509,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u104 Z2080 104),Z6978,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z2713⟩,⟨⟨Z635,Z4984,Z635,Z635⟩,⟨Z1582,Z5705,Z1582,Z1582⟩,⟨(R u12 Z2249 12),(R Z7248 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u104 Z2923 104)⟩,⟨⟨Z804,(R (R Z5105 u20 20) u84 84),Z804,Z804⟩,⟨Z1757,(R (R Z5852 u63 63) u127 127),Z1757,Z1757⟩,⟨(R u126 Z2390 126),Z7562,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1128 u94 94),Z5268,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1955,Z6852,Z1955,Z1955⟩,Z2632⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z3861,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1370,Z5588,Z1370,Z1370⟩,⟨Z2131,(R Z7049 u74 74),Z2131,Z2131⟩,Z2772⟩,⟨⟨Z663,Z5010,Z663,Z663⟩,⟨Z1639,(R (R Z5737 u63 63) u127 127),Z1639,Z1639⟩,⟨Z2271,Z7298,Z2271,Z2271⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z851 65),(R (R Z5129 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1793,Z6191,Z1793,Z1793⟩,⟨Z2440,Z7631,Z2440,Z2440⟩,Z3337⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3670,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1167 71),(R (R Z5306 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1995 7),(R Z6887 u74 74),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2658⟩,⟨⟨(R Z519 u3 3),(R (R Z4908 u20 20) u84 84),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1393,(R (R Z5624 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2194,(R (R Z7097 u28 28) u74 74),Z2194,Z2194⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z714 7),(R (R Z5035 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),Z5769,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2316,(R Z7444 u28 28),Z2316,Z2316⟩,(R Z3069 u127 127)⟩,⟨⟨Z932,(R (R Z5151 u20 20) u84 84),Z932,Z932⟩,⟨Z1827,(R Z6732 u74 74),Z1827,Z1827⟩,⟨Z2487,(R Z7737 u28 28),Z2487,Z2487⟩,Z3388⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3756,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1222,Z5464,Z1222,Z1222⟩,⟨(R u104 Z2061 104),Z6913,(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z2678⟩,⟨⟨(R u12 Z557 12),Z4929,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5665,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2233,(R Z7170 u74 74),Z2233,Z2233⟩,Z2885⟩,⟨⟨(R u71 Z751 71),(R (R Z5067 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1734,Z5809,Z1734,Z1734⟩,⟨(R u62 Z2351 62),Z7470,(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R Z3119 u122 122)⟩,⟨⟨(R (R Z1049 u5 5) u53 53),(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127),(R (R Z1049 u5 5) u53 53),(R (R Z1049 u5 5) u53 53)⟩,⟨(R u104 Z1855 104),Z6762,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z2541 121),(R Z7767 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,Z5241,Z1105,Z1105⟩,⟨(R Z1919 u69 69),Z6818,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2599,Z7850,Z2599,Z2599⟩⟩,⟨⟨(R u7 Z339 7),Z3827,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5520 u63 63) u127 127),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u57 Z2086 57),(R Z6992 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z2717 u84 84)⟩,⟨⟨Z644,Z4991,Z644,Z644⟩,⟨(R Z1601 u127 127),Z5710,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2253,(R Z7254 u28 28),Z2253,Z2253⟩,(R u57 Z2939 57)⟩,⟨⟨Z808,(R (R (R (R Z5114 u20 20) u63 63) u84 84) u127 127),Z808,Z808⟩,⟨Z1761,(R (R Z5862 u63 63) u127 127),Z1761,Z1761⟩,⟨Z2396,(R Z7589 u28 28),Z2396,Z2396⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1137 7),Z5274,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1961 104),Z6859,(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z2643⟩,⟨⟨(R u1 Z398 1),Z3866,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1376,(R (R Z5597 u63 63) u127 127),Z1376,Z1376⟩,⟨Z2159,(R Z7060 u74 74),Z2159,Z2159⟩,(R u62 Z2789 62)⟩,⟨⟨Z680,Z5015,Z680,Z680⟩,⟨Z1650,(R (R Z5746 u63 63) u127 127),Z1650,Z1650⟩,⟨Z2279,Z7305,Z2279,Z2279⟩,(R u57 Z3020 57)⟩,⟨⟨Z859,(R (R Z5135 u20 20) u84 84),Z859,Z859⟩,⟨Z1805,Z6335,Z1805,Z1805⟩,⟨(R Z2451 u127 127),(R Z7688 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3353⟩⟩,⟨⟨⟨Z267,Z3708,Z267,Z267⟩,⟨(R u71 Z1174 71),Z5429,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z6891 u28 28) u74 74),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z2662⟩,⟨⟨Z538,(R (R Z4912 u20 20) u84 84),Z538,Z538⟩,⟨(R u90 Z1433 90),Z5633,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2212,(R (R Z7133 u28 28) u74 74),Z2212,Z2212⟩,(R (R Z2849 u53 53) u63 63)⟩,⟨⟨(R u7 Z722 7),(R (R Z5041 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),(R (R Z5778 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2325,(R Z7449 u28 28),Z2325,Z2325⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1834,(R Z6739 u74 74),Z1834,Z1834⟩,⟨Z2493,(R Z7741 u28 28),Z2493,Z2493⟩,Z3427⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3762,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1229 u84 84),Z5474,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u104 Z2068 104),Z6925,(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R Z2690 u20 20)⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z4936 u63 63) u127 127),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u62 Z1510 62),Z5673,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2237,Z7194,Z2237,Z2237⟩,Z2905⟩,⟨⟨(R u12 Z771 12),(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1741,(R (R Z5816 u63 63) u127 127),Z1741,Z1741⟩,⟨(R u62 Z2360 62),Z7483,(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u117 Z1058 117),(R (R Z5190 u20 20) u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 Z1861 104),Z6777,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u121 Z2548 121),Z7774,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3609,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,Z5251,Z1114,Z1114⟩,⟨(R Z1945 u40 40),(R Z6839 u28 28),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R Z2608 u122 122)⟩,⟨⟨(R u71 Z362 71),Z3832,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R Z5550 u63 63) u127 127),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u121 Z2115 121),Z7018,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u117 Z2758 117)⟩,⟨⟨(R Z650 u69 69),Z5000,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1605 u127 127),Z5715,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u12 Z2257 12),Z7265,(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u1 Z814 1),(R (R Z5118 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R (R Z5872 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2423,(R Z7594 u28 28),Z2423,Z2423⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1145 7),(R (R Z5284 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z1966 104),Z6872,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z2647⟩,⟨⟨(R u65 Z430 65),Z3876,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,Z5605,Z1384,Z1384⟩,⟨Z2167,(R Z7071 u74 74),Z2167,Z2167⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R Z5020 u63 63) u127 127),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R Z1654 u94 94),Z5755,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2289,Z7367,Z2289,Z2289⟩,(R u57 Z3033 57)⟩,⟨⟨(R u90 Z895 90),(R (R Z5139 u20 20) u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1815 u67 67),Z6714,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2461,Z7705,Z2461,Z2461⟩,Z3373⟩⟩,⟨⟨⟨Z287,Z3715,Z287,Z287⟩,⟨Z1197,(R (R Z5442 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u71 Z2018 71),(R Z6895 u74 74),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2666⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4916 u20 20) u84 84),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1469,Z5640,Z1469,Z1469⟩,⟨Z2221,(R Z7143 u74 74),Z2221,Z2221⟩,(R u117 Z2854 117)⟩,⟨⟨(R u71 Z736 71),(R (R Z5056 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),(R (R Z5787 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2336,Z7453,Z2336,Z2336⟩,Z3105⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R (R (R Z5164 u20 20) u63 63) u84 84) u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1846,Z6749,Z1846,Z1846⟩,⟨Z2499,(R Z7751 u28 28),Z2499,Z2499⟩,Z3441⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3780,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z1234 u84 84),Z5489,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u104 Z2072 104),Z6938,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z2695⟩,⟨⟨(R Z620 u5 5),(R (R Z4965 u63 63) u127 127),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1553,(R (R Z5686 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2241,Z7203,Z2241,Z2241⟩,Z2911⟩,⟨⟨Z778,(R (R Z5093 u20 20) u84 84),Z778,Z778⟩,⟨Z1749,(R (R Z5827 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u62 Z2367 62),(R Z7491 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R u62 Z3183 62)⟩,⟨⟨(R Z1070 u69 69),Z5209,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1868,Z6784,Z1868,Z1868⟩,⟨Z2566,Z7792,Z2566,Z2566⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3614,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1123 u94 94),Z5261,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z1951 104),(R Z6845 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2613⟩,⟨⟨(R u71 Z366 71),Z3854,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1363 u28 28),(R (R Z5576 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2123 121),(R (R Z7043 u28 28) u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨Z654,Z5005,Z654,Z654⟩,⟨(R (R Z1629 u28 28) u64 64),Z5725,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u12 Z2261 12),Z7276,(R u12 Z2261 12),(R u12 Z2261 12)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z843 65),(R (R Z5125 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1788 u3 3),(R Z6029 u74 74),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2429,Z7615,Z2429,Z2429⟩,Z3326⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3661,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u71 Z1158 71),Z5296,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,Z6881,Z1977,Z1977⟩,Z2652⟩,⟨⟨Z493,Z3881,Z493,Z493⟩,⟨Z1389,Z5612,Z1389,Z1389⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z7075 u74 74),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,(R u126 Z2812 126)⟩,⟨⟨Z705,Z5029,Z705,Z705⟩,⟨Z1659,(R (R Z5760 u63 63) u127 127),Z1659,Z1659⟩,⟨(R Z2293 u76 76),Z7421,(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u90 Z908 90),(R (R Z5145 u20 20) u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1820,Z6719,Z1820,Z1820⟩,⟨(R (R Z2480 u40 40) u64 64),Z7728,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3382⟩⟩,⟨⟨⟨Z291,Z3735,Z291,Z291⟩,⟨(R Z1207 u20 20),Z5454,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2023 71),(R Z6900 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2671⟩,⟨⟨(R u12 Z550 12),Z4924,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1487,(R (R Z5652 u63 63) u127 127),Z1487,Z1487⟩,⟨Z2225,(R Z7156 u74 74),Z2225,Z2225⟩,(R u117 Z2863 117)⟩,⟨⟨(R u71 Z745 71),(R (R Z5062 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1723,Z5799,Z1723,Z1723⟩,⟨(R Z2345 u125 125),Z7461,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3115⟩,⟨⟨(R Z969 u67 67),(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u104 Z1850 104),Z6755,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u57 Z2509 57),(R Z7763 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3447⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3799,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5502 u63 63) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u104 Z2076 104),Z6955,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z2703⟩,⟨⟨Z628,(R (R Z4978 u63 63) u127 127),Z628,Z628⟩,⟨(R Z1578 u63 63),Z5695,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2245,Z7223,Z2245,Z2245⟩,(R u104 Z2916 104)⟩,⟨⟨Z794,(R (R Z5100 u20 20) u84 84),Z794,Z794⟩,⟨Z1753,(R (R Z5842 u63 63) u127 127),Z1753,Z1753⟩,⟨(R u126 Z2382 126),Z7520,(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z1082,Z5222,Z1082,Z1082⟩,⟨(R (R Z1895 u5 5) u53 53),Z6789,(R (R Z1895 u5 5) u53 53),(R (R Z1895 u5 5) u53 53)⟩,⟨Z2582,Z7813,Z2582,Z2582⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3548,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1101,Z5236,Z1101,Z1101⟩,⟨(R u117 Z1905 117),Z6795,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2590,Z7837,Z2590,Z2590⟩⟩,⟨⟨(R u7 Z335 7),Z3823,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),Z5510,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u104 Z2081 104),Z6980,(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R Z2714 u84 84)⟩,⟨⟨Z637,Z4985,Z637,Z637⟩,⟨Z1590,(R (R Z5707 u63 63) u127 127),Z1590,Z1590⟩,⟨Z2250,(R Z7249 u28 28),Z2250,Z2250⟩,(R u104 Z2924 104)⟩,⟨⟨(R Z805 u76 76),(R (R Z5106 u20 20) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1758,Z5854,Z1758,Z1758⟩,⟨(R u126 Z2391 126),(R Z7568 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1129,Z5269,Z1129,Z1129⟩,⟨Z1956,Z6853,Z1956,Z1956⟩,Z2634⟩,⟨⟨Z387,Z3862,Z387,Z387⟩,⟨Z1372,Z5589,Z1372,Z1372⟩,⟨Z2136,(R Z7051 u74 74),Z2136,Z2136⟩,(R u62 Z2783 62)⟩,⟨⟨Z675,(R (R Z5011 u63 63) u127 127),Z675,Z675⟩,⟨Z1640,Z5740,Z1640,Z1640⟩,⟨Z2273,Z7299,Z2273,Z2273⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u65 Z853 65),(R (R Z5131 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1794,Z6305,Z1794,Z1794⟩,⟨(R Z2448 u127 127),Z7639,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3341⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3672,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1169 71),(R (R Z5311 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1996 7),(R Z6888 u74 74),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2659⟩,⟨⟨Z531,(R (R Z4909 u20 20) u84 84),Z531,Z531⟩,⟨(R u90 Z1421 90),Z5625,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2196,(R Z7106 u74 74),Z2196,Z2196⟩,Z2825⟩,⟨⟨(R u7 Z716 7),Z5036,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z5771,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2318,(R Z7445 u28 28),Z2318,Z2318⟩,Z3071⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R (R Z5152 u20 20) u84 84),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1828,(R Z6733 u74 74),Z1828,Z1828⟩,⟨(R u104 Z2488 104),(R Z7738 u28 28),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3390⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3758,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1223,Z5465,Z1223,Z1223⟩,⟨(R u104 Z2062 104),(R Z6922 u28 28),(R u104 Z2062 104),(R u104 Z2062 104)⟩,Z2680⟩,⟨⟨(R u12 Z559 12),Z4930,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1499 u125 125),Z5669,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2234,Z7191,Z2234,Z2234⟩,(R (R Z2899 u40 40) u64 64)⟩,⟨⟨Z754,(R (R Z5068 u20 20) u84 84),Z754,Z754⟩,⟨Z1736,(R (R Z5810 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u62 Z2354 62),Z7471,(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R Z3120 u122 122)⟩,⟨⟨(R u117 Z1053 117),(R (R Z5184 u20 20) u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 Z1856 104),Z6763,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u121 Z2542 121),(R Z7768 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1106,Z5244,Z1106,Z1106⟩,⟨Z1924,Z6832,Z1924,Z1924⟩,⟨Z2602,Z7851,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z340 7),Z3829,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R Z5531 u63 63) u127 127),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u57 Z2089 57),(R Z6997 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z2718 u84 84)⟩,⟨⟨(R Z646 u69 69),Z4992,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1602 u127 127),Z5711,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2254,(R Z7256 u28 28),Z2254,Z2254⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z809 u76 76),(R (R Z5115 u20 20) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1762,Z5866,Z1762,Z1762⟩,⟨Z2401,(R Z7590 u28 28),Z2401,Z2401⟩,(R u126 Z3305 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1139 7),Z5275,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z1962 104),Z6861,(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z2644⟩,⟨⟨(R u65 Z424 65),Z3868,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1377,Z5598,Z1377,Z1377⟩,⟨Z2161,(R Z7061 u74 74),Z2161,Z2161⟩,(R u62 Z2790 62)⟩,⟨⟨Z682,Z5016,Z682,Z682⟩,⟨Z1651,(R (R Z5751 u63 63) u127 127),Z1651,Z1651⟩,⟨Z2280,(R Z7322 u28 28),Z2280,Z2280⟩,(R u57 Z3021 57)⟩,⟨⟨Z864,(R (R Z5136 u20 20) u84 84),Z864,Z864⟩,⟨Z1808,(R Z6495 u28 28),Z1808,Z1808⟩,⟨(R Z2452 u127 127),(R Z7693 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3357⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3710,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u71 Z1175 71),(R (R Z5430 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6892 u74 74),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z2663⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4913 u20 20) u84 84),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5635,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2217,(R Z7137 u74 74),Z2217,Z2217⟩,(R Z2850 u63 63)⟩,⟨⟨(R u7 Z723 7),(R (R Z5046 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),Z5781,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2330,(R Z7450 u28 28),Z2330,Z2330⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R Z943 u3 3),(R (R Z5157 u20 20) u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1838,(R Z6740 u74 74),Z1838,Z1838⟩,⟨(R u104 Z2495 104),(R Z7744 u28 28),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3428⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3763,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1230 u84 84),Z5476,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u104 Z2069 104),Z6928,(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R Z2692 u20 20)⟩,⟨⟨Z599,Z4952,Z599,Z599⟩,⟨(R u62 Z1515 62),Z5678,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2238,Z7195,Z2238,Z2238⟩,(R u104 Z2907 104)⟩,⟨⟨Z773,(R (R Z5089 u20 20) u84 84),Z773,Z773⟩,⟨Z1743,Z5817,Z1743,Z1743⟩,⟨(R u62 Z2362 62),Z7484,(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u117 Z1062 117),(R (R (R (R Z5191 u20 20) u63 63) u84 84) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 Z1862 104),Z6780,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7778,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3610,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1115,(R (R Z5257 u63 63) u127 127),Z1115,Z1115⟩,⟨(R Z1948 u40 40),(R Z6840 u28 28),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R Z2610 u122 122)⟩,⟨⟨(R u71 Z363 71),Z3833,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,(R (R Z5558 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u121 Z2117 121),Z7032,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u117 Z2761 117)⟩,⟨⟨(R Z651 u69 69),(R (R Z5001 u63 63) u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1606,(R (R Z5716 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u12 Z2258 12),Z7268,(R u12 Z2258 12),(R u12 Z2258 12)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u1 Z817 1),(R (R Z5120 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1771,(R Z5959 u74 74),Z1771,Z1771⟩,⟨(R Z2425 u63 63),(R Z7595 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R (R Z5291 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1968,Z6878,Z1968,Z1968⟩,Z2648⟩,⟨⟨(R u65 Z431 65),Z3877,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,(R (R Z5607 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2173,(R (R Z7072 u28 28) u74 74),Z2173,Z2173⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R Z702 u94 94),Z5022,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1655 u94 94),Z5756,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2290 u76 76),Z7393,(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R u57 Z3034 57)⟩,⟨⟨Z897,(R (R Z5140 u20 20) u84 84),Z897,Z897⟩,⟨(R Z1816 u67 67),Z6715,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨(R (R Z2475 u40 40) u64 64),Z7708,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3375⟩⟩,⟨⟨⟨Z288,Z3716,Z288,Z288⟩,⟨(R Z1203 u20 20),Z5445,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2019 71),(R Z6897 u74 74),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2667⟩,⟨⟨(R Z545 u67 67),(R (R Z4919 u20 20) u84 84),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1470,(R (R Z5642 u63 63) u127 127),Z1470,Z1470⟩,⟨Z2222,(R Z7148 u74 74),Z2222,Z2222⟩,(R u117 Z2855 117)⟩,⟨⟨(R u71 Z739 71),(R (R Z5058 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1706,(R (R Z5788 u63 63) u127 127),Z1706,Z1706⟩,⟨Z2339,Z7457,Z2339,Z2339⟩,Z3106⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1847,Z6751,Z1847,Z1847⟩,⟨(R u104 Z2500 104),(R Z7752 u28 28),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3443⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3782,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),(R (R Z5493 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 Z2073 104),Z6939,(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z2697⟩,⟨⟨(R Z621 u5 5),Z4966,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1554,Z5691,Z1554,Z1554⟩,⟨Z2242,Z7204,Z2242,Z2242⟩,(R u104 Z2912 104)⟩,⟨⟨Z782,(R (R Z5095 u20 20) u84 84),Z782,Z782⟩,⟨Z1750,(R (R Z5831 u63 63) u127 127),Z1750,Z1750⟩,⟨(R u62 Z2368 62),Z7508,(R u62 Z2368 62),(R u62 Z2368 62)⟩,(R u62 Z3191 62)⟩,⟨⟨Z1076,Z5210,Z1076,Z1076⟩,⟨Z1871,Z6785,Z1871,Z1871⟩,⟨Z2572,Z7799,Z2572,Z2572⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3615,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1124 u94 94),Z5262,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z1952 104),(R Z6846 u28 28),(R u104 Z1952 104),(R u104 Z1952 104)⟩,Z2619⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z3858,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1364 u28 28),(R (R Z5580 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2125 121),(R Z7044 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨Z655,Z5006,Z655,Z655⟩,⟨(R (R Z1632 u28 28) u64 64),Z5729,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u12 Z2262 12),Z7287,(R u12 Z2262 12),(R u12 Z2262 12)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1789 u3 3),(R Z6031 u74 74),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2432,Z7627,Z2432,Z2432⟩,Z3327⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3663,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u71 Z1161 71),(R (R Z5297 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1990 7),(R Z6884 u74 74),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2655⟩,⟨⟨(R u12 Z499 12),(R (R Z4904 u20 20) u84 84),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1390,Z5614,Z1390,Z1390⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z7078 u74 74),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 Z707 7),Z5030,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z5765,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2294 u76 76),Z7440,(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R u121 Z3058 121)⟩,⟨⟨Z909,(R (R Z5146 u20 20) u84 84),Z909,Z909⟩,⟨Z1821,Z6720,Z1821,Z1821⟩,⟨Z2481,(R Z7733 u28 28),Z2481,Z2481⟩,Z3384⟩⟩,⟨⟨⟨Z292,Z3737,Z292,Z292⟩,⟨Z1210,Z5456,Z1210,Z1210⟩,⟨(R u104 Z2057 104),Z6903,(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z2672⟩,⟨⟨(R u12 Z551 12),Z4925,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5656,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2226,(R Z7161 u74 74),Z2226,Z2226⟩,(R u117 Z2864 117)⟩,⟨⟨(R u71 Z746 71),(R (R Z5063 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1724,Z5800,Z1724,Z1724⟩,⟨(R Z2346 u125 125),Z7464,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3116⟩,⟨⟨Z1023,(R (R Z5178 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u104 Z1851 104),Z6756,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2515 57),(R Z7764 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3452⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3800,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5506,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u104 Z2077 104),Z6957,(R u104 Z2077 104),(R u104 Z2077 104)⟩,Z2704⟩,⟨⟨Z629,Z4980,Z629,Z629⟩,⟨(R Z1579 u63 63),Z5696,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u12 Z2246 12),Z7227,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z2917⟩,⟨⟨Z798,(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127),Z798,Z798⟩,⟨Z1754,(R (R Z5846 u63 63) u127 127),Z1754,Z1754⟩,⟨(R u126 Z2384 126),(R Z7522 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R u126 Z3201 126)⟩,⟨⟨Z1088,Z5224,Z1088,Z1088⟩,⟨(R (R Z1897 u5 5) u53 53),Z6790,(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,⟨Z2584,Z7827,Z2584,Z2584⟩,Z3531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35226 ok35226)
