import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s29132 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359079) (lf 90117) (lf 90117)) (node (lf 1351813) (lf 117659958689846) (lf 1351813) (lf 1351813)) (node (lf 12249124497688531386436) (lf 7010456379322219577356) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2040041)) (node (node (lf 112161729912964) (lf 8264952076524132401176) (lf 112161729912964) (lf 112161729912964)) (node (lf 130304007577741) (lf 14227767368) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307530437) (lf 8560199059796312801302) (lf 119311307530437) (lf 119311307530437)) (lf 958547)) (node (node (lf 10256777044238889312262) (lf 136349911810076) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1107989974220161190) (lf 1117021358502264904) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9150593986187843240088) (lf 7453367415764194721854) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3227907)) (node (node (lf 10478020865789331144716) (lf 8634112148975479734316) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14295802051) (lf 972881981371777086) (lf 14295802051) (lf 14295802051)) (lf 1013431976714764496) (lf 3260721))) (node (node (node (lf 1597603) (lf 3375473) (lf 1597603) (lf 1597603)) (node (lf 126456052375714) (lf 9150503894947532996662) (lf 126456052375714) (lf 126456052375714)) (node (lf 8707800064226900869260) (lf 7969876222341210996748) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584194667)) (node (node (lf 5436088337) (lf 119856968712216) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 119860995244116) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 8191264180520473935898) (lf 52232641372183) (lf 52232641372183)) (lf 991349)) (node (node (lf 48930482233367) (lf 8633886968994110799916) (lf 48930482233367) (lf 48930482233367)) (node (lf 94905178124558541550665770) (lf 9150666036628746534988) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 999920078253801626) (lf 8560262135479863541828) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244303)) (node (node (lf 1826971) (lf 112162266251316) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768159698950) (lf 5682263782215928414216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15772442787) (lf 3244351))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 9150666024534118629430) (lf 1400875) (lf 1400875)) (node (lf 62127843434569) (lf 7305631310497920057364) (lf 62127843434569) (lf 62127843434569)) (lf 1957999)) (node (node (lf 1220629) (lf 8265096191712208519192) (lf 1220629) (lf 1220629)) (node (lf 12550856883) (lf 136354072559706) (lf 12550856883) (lf 12550856883)) (node (lf 9076798001593970114710) (lf 7453340379872779288612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023607)) (node (node (lf 88520954912905) (lf 8633913990591875072044) (lf 88520954912905) (lf 88520954912905)) (node (lf 4094009373) (lf 9150593986731289870426) (lf 4094009373) (lf 4094009373)) (lf 53332690001999) (lf 3277083)) (node (node (lf 2617548835) (lf 1080962874132201524) (lf 2617548835) (lf 2617548835)) (node (lf 57729259986953) (lf 7453367386077380771848) (lf 57729259986953) (lf 57729259986953)) (lf 61029808136231) (lf 3195211))) (node (node (node (lf 9740205143287027277830) (lf 12214255623) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055131685) (lf 9150503897146556252218) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 7453178242589612261398) (lf 6107619411) (lf 6107619411)) (lf 62129454063665)) (node (node (lf 99516071190661) (lf 98966515908636) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517749035156) (lf 981901273039798344) (lf 99517749035156) (lf 99517749035156)) (node (lf 48933972287513) (lf 8560199068592405823526) (lf 48933972287513) (lf 48933972287513)) (lf 892989)) (node (node (lf 14698127515) (lf 1116987273641525292) (lf 14698127515) (lf 14698127515)) (node (lf 13356277955) (lf 972854493581082636) (lf 13356277955) (lf 13356277955)) (lf 53332690018385) (lf 3162407)) (node (node (lf 1351717) (lf 8855419039062914973748) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 6124985642184786214924) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 9076870068535266164902) (lf 3490135)))) (node (node (node (node (lf 155659) (lf 3228009) (lf 155659) (lf 155659)) (node (lf 12148056197) (lf 128655075131446) (lf 12148056197) (lf 12148056197)) (node (lf 114912724082885) (lf 6125039685380314759180) (lf 114912724082885) (lf 114912724082885)) (lf 109412288176133265261412394)) (node (node (lf 385041) (lf 6863008534118911098904) (lf 385041) (lf 385041)) (node (lf 1062944631225090188) (lf 15435874376) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307415701) (lf 7010483408616565243930) (lf 119311307415701) (lf 119311307415701)) (lf 974899)) (node (node (lf 118207768879251) (lf 9150503880653881835548) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 8855392030659290234956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 8191264200311683235902) (lf 1794139) (lf 1794139)) (lf 3514795)) (node (node (lf 121506572181645) (lf 9150638997438796218412) (lf 121506572181645) (lf 121506572181645)) (node (lf 14295801989) (lf 972891876976427088) (lf 14295801989) (lf 14295801989)) (lf 1013430876934635680) (lf 3522869))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 11879637129) (lf 8855392018564662329398) (lf 11879637129) (lf 11879637129)) (node (lf 5436465223) (lf 8560199054298754662412) (lf 5436465223) (lf 5436465223)) (lf 7584194605)) (node (node (lf 1812111379) (lf 131951596797976) (lf 1812111379) (lf 1812111379)) (node (lf 1369155862660497424) (lf 131955623329876) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 103367511432038939215052822) (lf 7453232291282698944544) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8121147495)) (node (node (lf 18143619751945) (lf 819749695013699628) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911211163) (lf 9150548947436481200212) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853205) (lf 7969930297422576746566) (lf 14832853205) (lf 14832853205)) (lf 3195157)) (node (node (lf 1318945) (lf 123157382692916) (lf 1318945) (lf 1318945)) (node (lf 126458200121538) (lf 7453160220494521352200) (lf 126458200121538) (lf 126458200121538)) (lf 129757943185604) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532267570048622602) (lf 117660227125306) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 62128917192781) (lf 7453232284685629177876) (lf 62128917192781) (lf 62128917192781)) (lf 61030076833839)) (node (node (lf 46732801187861) (lf 9150566928849641881624) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 136354475212896) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882133) (lf 7969930278730879074340) (lf 66526426882133) (lf 66526426882133)) (lf 2039929)) (node (node (lf 972865490711134356) (lf 112161729380396) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 174826577150006) (lf 9150639026026098540640) (lf 174826577150006) (lf 174826577150006)) (lf 1576312652513853518) (lf 3473693)) (node (node (lf 6644097059) (lf 8265060178308352278580) (lf 6644097059) (lf 6644097059)) (node (lf 57730333745221) (lf 7674737322161552801800) (lf 57730333745221) (lf 57730333745221)) (lf 131407277777095) (lf 3457357))) (node (node (node (lf 352267) (lf 16643981319) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 9150539925943575281722) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 7969741119849947774998) (lf 14295916739) (lf 14295916739)) (lf 13577312605488242360368)) (node (node (lf 117108525670533) (lf 102265050841116) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309031) (lf 1117009263874179144) (lf 4228309031) (lf 4228309031)) (node (lf 66526963769369) (lf 7453340383171314171946) (lf 66526963769369) (lf 66526963769369)) (lf 16577847519)) (node (node (lf 12550627475) (lf 8633995055385167888428) (lf 12550627475) (lf 12550627475)) (node (lf 13624729795) (lf 972859991139221526) (lf 13624729795) (lf 13624729795)) (lf 1585320401457315920) (lf 3309863)) (node (node (lf 1315079681447600162) (lf 9150593965840568942644) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 129207314768067) (lf 7231790286609372577804) (lf 129207314768067) (lf 129207314768067)) (lf 62129454243913) (lf 3440987)))) (node (node (node (node (lf 548883) (lf 3391851) (lf 548883) (lf 548883)) (node (lf 10847144907794593103878) (lf 963870381587365942) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306155323589) (lf 7453205258689818394636) (lf 130306155323589) (lf 130306155323589)) (lf 131407411765419)) (node (node (lf 9961593105863934033926) (lf 7896026202248525037592) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 4228259887) (lf 116561923440716) (lf 4228259887) (lf 4228259887)) (node (lf 972894631594852500) (lf 7453223280784909303834) (lf 972894631594852500) (lf 972894631594852500)) (lf 111830139851395718072385586)) (node (node (lf 118209782145171) (lf 9150593952646429409308) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120606745) (lf 8855419052257054507084) (lf 8120606745) (lf 8120606745)) (node (lf 12765696388194831515674) (lf 7674737355146901635140) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260681)) (node (node (lf 990878240020267148) (lf 8264961099116549947444) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56630151028807) (lf 5460866824533992112136) (lf 56630151028807) (lf 56630151028807)) (lf 1892579) (lf 3309881))) (node (node (node (lf 2483134469) (lf 3424627) (lf 2483134469) (lf 2483134469)) (node (lf 15637815461) (lf 9150548930943806783542) (lf 15637815461) (lf 15637815461)) (node (lf 6375989323) (lf 6125012668180596998164) (lf 6375989323) (lf 6375989323)) (lf 15906726093)) (node (node (lf 10403094675) (lf 963853888912949272) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 126458199326806) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 7453340377673756033056) (lf 119311441649815) (lf 119311441649815)) (lf 7986798647)) (node (node (lf 2214797321) (lf 8043600165833586163756) (lf 2214797321) (lf 2214797321)) (node (lf 104466155389082) (lf 9150621005030519259220) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101305037) (lf 7969930299621600002122) (lf 15101305037) (lf 15101305037)) (lf 3211543)) (node (node (lf 1297089471455658000) (lf 136351522422836) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 48933166964805) (lf 7453205256490795139080) (lf 48933166964805) (lf 48933166964805)) (lf 129757942939812) (lf 3211591))) (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (node (lf 129205167038635) (lf 128655343566906) (lf 129205167038635) (lf 129205167038635)) (node (lf 131956429430988) (lf 7453367392674450538516) (lf 131956429430988) (lf 131956429430988)) (lf 132507192090855)) (node (node (lf 86321931657363) (lf 9150620972045170425880) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557187605) (lf 131957099724906) (lf 3557187605) (lf 3557187605)) (node (lf 53332287348761) (lf 7453340380972290916390) (lf 53332287348761) (lf 53332287348761)) (lf 16712122600)) (node (node (lf 1269787) (lf 123156845821996) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 9150666050922397696102) (lf 12819325111) (lf 12819325111)) (lf 15101321435) (lf 3211553)) (node (node (lf 11476967587) (lf 8265096207105371308084) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 8191264170624869285896) (lf 48933703852041) (lf 48933703852041)) (lf 131407143526567) (lf 3391829))) (node (node (node (lf 80999653353768227677749252) (lf 85772107743256) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538393350157) (lf 8265123232001670463546) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134419) (lf 7969849206241004863510) (lf 14430134419) (lf 14430134419)) (lf 132507192074449)) (node (node (lf 7822122132367603810436) (lf 10469572636) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7986405399) (lf 1117010363385823304) (lf 7986405399) (lf 7986405399)) (node (lf 136903762043093) (lf 7674755355251759988778) (lf 136903762043093) (lf 136903762043093)) (lf 16510730462)) (node (node (lf 1286173) (lf 8634031084182186917932) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 972867687720615972) (lf 15235375299) (lf 15235375299)) (lf 123710025212065) (lf 3244331)) (node (node (lf 11611185315) (lf 9150639001836842729524) (lf 11611185315) (lf 11611185315)) (node (lf 1053962173263995074) (lf 7969660049559096819724) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1621361843598311496) (lf 3277151)))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 1335429) (lf 1335429)) (node (lf 12282290339) (lf 1116992771199664182) (lf 12282290339) (lf 12282290339)) (node (lf 121509793800333) (lf 7453250294686092181516) (lf 121509793800333) (lf 121509793800333)) (lf 1071986469458493610)) (node (node (lf 2214731785) (lf 10201137176) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 128656551526476) (lf 7449468971) (lf 7449468971)) (node (lf 48934106587159) (lf 7453340374375221149722) (lf 48934106587159) (lf 48934106587159)) (lf 1859795)) (node (node (lf 13745439023113) (lf 9150666010240467468316) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 8855473095452583051340) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 7969903274725300846660) (lf 122610245066955) (lf 122610245066955)) (lf 3260685)) (node (node (lf 1564833) (lf 102266661453876) (lf 1564833) (lf 1564833)) (node (lf 56630687948871) (lf 7453115184498247565320) (lf 56630687948871) (lf 56630687948871)) (lf 15772475619) (lf 3506491))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 127555161342116) (lf 8634085132875273601078) (lf 127555161342116) (lf 127555161342116)) (node (lf 7449862223) (lf 7453178241490100633620) (lf 7449862223) (lf 7449862223)) (lf 16175177901)) (node (node (lf 12013723795) (lf 1116976278525247512) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 123159932829786) (lf 12282405043) (lf 12282405043)) (node (lf 8191327264458147414166) (lf 7969930276531855818784) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16712130775)) (node (node (lf 84122774184073) (lf 9150404810258172526636) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094124077) (lf 9150593984532266614870) (lf 4094124077) (lf 4094124077)) (node (lf 14832738461) (lf 8560262142076933308496) (lf 14832738461) (lf 14832738461)) (lf 3326231)) (node (node (lf 15100813465) (lf 981883680853655604) (lf 15100813465) (lf 15100813465)) (node (lf 57729796874311) (lf 7453250292487068925960) (lf 57729796874311) (lf 57729796874311)) (lf 61029942616103) (lf 3342663))) (node (node (node (lf 9739988966106397196292) (lf 3383707) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128655344107691) (lf 7822338323837052616762) (lf 128655344107691) (lf 128655344107691)) (node (lf 16107962577) (lf 7969903248337021779988) (lf 16107962577) (lf 16107962577)) (lf 131957436268774)) (node (node (lf 117108525670547) (lf 94568469331996) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568025196665124454420) (lf 981896874993221704) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287332425) (lf 7969885243834116915238) (lf 53332287332425) (lf 53332287332425)) (lf 1007723)) (node (node (lf 10404368996933625331722) (lf 136350985551916) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1597507) (lf 972852294557827080) (lf 1597507) (lf 1597507)) (lf 14967070935) (lf 3195173)) (node (node (lf 15235080355) (lf 8855401024664405458996) (lf 15235080355) (lf 15235080355)) (node (lf 99135754527527676485861384) (lf 5534689831825006821388) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 9076870068535266394310) (lf 3539285))) (node (node (node (lf 112711552835717) (lf 774702703623634968) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 8855491099955487916090) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308436063486623812) (lf 7969885235038023893014) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1085498367919587536)) (node (node (lf 1237015) (lf 123155772080156) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 1080987063388209224) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762026649) (lf 8781559999676346351658) (lf 136903762026649) (lf 136903762026649)) (lf 135255903944894)) (node (node (lf 15944730714125) (lf 9150548925446248644652) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734143692805) (lf 909820591069544490) (lf 46734143692805) (lf 46734143692805)) (lf 123709890961617) (lf 3522861)) (node (node (lf 11611185285) (lf 9150422830154240180278) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921869) (lf 7231799293808627335180) (lf 44535388921869) (lf 44535388921869)) (lf 136905372803303) (lf 3408225))))) (node (node (node (node (node (lf 155653) (lf 3408231) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 119858981978166) (lf 99517413499013) (lf 99517413499013)) (node (lf 12249124497688531386380) (lf 7231817308207136849932) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1925227)) (node (node (lf 112161730035853) (lf 8633886957998994522136) (lf 112161730035853) (lf 112161730035853)) (node (lf 130303739076749) (lf 14362001480) (lf 130303739076749) (lf 130303739076749)) (node (lf 117112149942421) (lf 8781559988681230073878) (lf 117112149942421) (lf 117112149942421)) (lf 958515)) (node (node (lf 10256777044238822162438) (lf 1035913683047874588) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1107989974220161174) (lf 1117024657037197384) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1117012018962530456) (lf 7453376422963449479230) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3293443)) (node (node (lf 10478020867438799912972) (lf 8855473077860397006892) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14295867589) (lf 972885279906660420) (lf 14295867589) (lf 14295867589)) (lf 1013431976714764448) (lf 3309873))) (node (node (node (lf 106663500726404) (lf 3408241) (lf 106663500726404) (lf 106663500726404)) (node (lf 11879637157) (lf 7896161326730020814902) (lf 11879637157) (lf 11879637157)) (node (lf 8707854109071898132620) (lf 7453376395475658784780) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7315742797)) (node (node (lf 5436219409) (lf 123155503644696) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672337) (lf 123159530176596) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038939215151174) (lf 8560199061995336056858) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 958549)) (node (node (lf 1677910025) (lf 8855247897879028072492) (lf 1677910025) (lf 1677910025)) (node (lf 94905178124558541550665754) (lf 8043744303011894837332) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 990912328639266970) (lf 7674755370644922777670) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260687)) (node (node (lf 1564823) (lf 116560312827956) (lf 1564823) (lf 1564823)) (node (lf 127008023044291) (lf 5903624711100845686792) (lf 127008023044291) (lf 127008023044291)) (lf 15638225093) (lf 3277119))) (node (node (node (lf 10000375941) (lf 3473785) (lf 10000375941) (lf 10000375941)) (node (lf 32438747504683) (lf 12482838586) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192783) (lf 7453205263087864905748) (lf 62128917192783) (lf 62128917192783)) (lf 62129856929895)) (node (node (lf 29139004497941) (lf 9150539907251877609496) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388643) (lf 126458870415456) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 7453367401470543560740) (lf 1777753) (lf 1777753)) (lf 16577781975)) (node (node (lf 119307280490633) (lf 8855274919476792344620) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564735) (lf 9150639022727563657306) (lf 1564735) (lf 1564735)) (lf 52232909938767) (lf 3293467)) (node (node (lf 2885984291) (lf 1116991671688036404) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852101) (lf 7674728314962298044424) (lf 48933703852101) (lf 48933703852101)) (lf 108203214782563847118798918) (lf 3244363))) (node (node (node (lf 10201669764) (lf 12214255627) (lf 10201669764) (lf 10201669764)) (node (lf 33538393350187) (lf 7896161328929044070458) (lf 33538393350187) (lf 33538393350187)) (node (lf 6107586627) (lf 7453205264187376533526) (lf 6107586627) (lf 6107586627)) (lf 13577312605488510992464)) (node (node (lf 117108257235077) (lf 9150395794262824747036) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148048020) (lf 1008922871206674504) (lf 12148048020) (lf 12148048020)) (node (lf 66526426865689) (lf 8781559997477323096102) (lf 66526426865689) (lf 66526426865689)) (lf 1711434936395595836)) (node (node (lf 102814874558611) (lf 7822338316140471222316) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624713411) (lf 1044912087619141644) (lf 13624713411) (lf 13624713411)) (lf 53332690018337) (lf 3211559)) (node (node (lf 29140078338083) (lf 9150566944242804670516) (lf 29140078338083) (lf 29140078338083)) (node (lf 99740291233317385788735498) (lf 6272559594774731063308) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 9076870067985174806694) (lf 3342681)))) (node (node (node (node (lf 286731) (lf 3309929) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 131953610063926) (lf 1368103) (lf 1368103)) (node (lf 130306155323595) (lf 7010483400919983849484) (lf 130306155323595) (lf 130306155323595)) (lf 109412288167125515646877738)) (node (node (lf 647185) (lf 100065759117336) (lf 647185) (lf 647185)) (node (lf 1062946280693858444) (lf 15704342600) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510330671253) (lf 7231844337501482516506) (lf 121510330671253) (lf 121510330671253)) (lf 1007715)) (node (node (lf 12282175639) (lf 9150539909450900865052) (lf 12282175639) (lf 12282175639)) (node (lf 3691421721) (lf 9150539935839179931724) (lf 3691421721) (lf 3691421721)) (node (lf 52232909840411) (lf 8560199081786545356862) (lf 52232909840411) (lf 52232909840411)) (lf 3178761)) (node (node (lf 720662262378037388) (lf 9150666019036560490540) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 954875284410613892) (lf 1044949471014486096) (lf 954875284410613892) (lf 954875284410613892)) (lf 1859683) (lf 3178809))) (node (node (node (lf 2483101701) (lf 3506545) (lf 2483101701) (lf 2483101701)) (node (lf 15637815463) (lf 9150539923744552026166) (lf 15637815463) (lf 15637815463)) (node (lf 6376005711) (lf 7969930265536739541004) (lf 6376005711) (lf 6376005711)) (lf 7315497005)) (node (node (lf 1812127763) (lf 136349643374616) (lf 1812127763) (lf 1812127763)) (node (lf 1369155862660481040) (lf 136353669906516) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 119311441748167) (lf 7453250305681208459296) (lf 119311441748167) (lf 119311441748167)) (lf 8121147479)) (node (node (lf 2214797333) (lf 7527091331768779194412) (lf 2214797333) (lf 2214797333)) (node (lf 102816351084699) (lf 9150566961834990714964) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853197) (lf 8560226107782356140102) (lf 14832853197) (lf 14832853197)) (lf 3227925)) (node (node (lf 53328528777241) (lf 126455917625396) (lf 53328528777241) (lf 53328528777241)) (node (lf 15436792007) (lf 7969669054559328321544) (lf 15436792007) (lf 15436792007)) (lf 129757943185572) (lf 3195205))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532266470469812234) (lf 119859250413626) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62128917192777) (lf 7453250299084138692628) (lf 62128917192777) (lf 62128917192777)) (lf 13503521126143666798638)) (node (node (lf 46732801122309) (lf 8855446045267516456984) (lf 46732801122309) (lf 46732801122309)) (node (lf 6863008549520194945170) (lf 128658296356966) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106603545) (lf 8560262117887677497380) (lf 48934106603545) (lf 48934106603545)) (lf 8121032793)) (node (node (lf 972861642219094152) (lf 116559775957036) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 174826577149998) (lf 9150666047623862812768) (lf 174826577149998) (lf 174826577149998)) (lf 1576312102422495310) (lf 3490077)) (node (node (lf 3422904355) (lf 8633995059783214399540) (lf 3422904355) (lf 3422904355)) (node (lf 48933166948361) (lf 7969885227341442498568) (lf 48933166948361) (lf 48933166948361)) (lf 131407277777063) (lf 3490125))) (node (node (node (lf 614411) (lf 16643981323) (lf 614411) (lf 614411)) (node (lf 33538124898317) (lf 8265105217603160948794) (lf 33538124898317) (lf 33538124898317)) (node (lf 14295916691) (lf 7453250300183650320406) (lf 14295916691) (lf 14295916691)) (lf 13577312604388730732592)) (node (node (lf 117110136348821) (lf 837755297430192156) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228309015) (lf 981902372551442504) (lf 4228309015) (lf 4228309015)) (node (lf 66526426767385) (lf 7453367404769078444074) (lf 66526426767385) (lf 66526426767385)) (lf 16577847487)) (node (node (lf 14698111123) (lf 8855355984270085161004) (lf 14698111123) (lf 14698111123)) (node (lf 14161600707) (lf 909811794976522266) (lf 14161600707) (lf 14161600707)) (lf 1585320401457315872) (lf 3326247)) (node (node (lf 1315075282931302404) (lf 8855473082258443518004) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 119860459299010) (lf 7305577262904345001996) (lf 119860459299010) (lf 119860459299010)) (lf 66527500755017) (lf 3473755)))) (node (node (node (node (lf 548899) (lf 3441003) (lf 548899) (lf 548899)) (node (lf 10847144912192639614982) (lf 1008906378532159542) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912724033677) (lf 7453223273088327909388) (lf 114912724033677) (lf 114912724033677)) (lf 129207851638955)) (node (node (lf 1140957193) (lf 8264961083723387158552) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 117661435084876) (lf 7449485359) (lf 7449485359)) (node (lf 990909030104334484) (lf 7453232287984164061210) (lf 990909030104334484) (lf 990909030104334484)) (lf 2023651)) (node (node (lf 14429905047) (lf 8855473069064303984668) (lf 14429905047) (lf 14429905047)) (node (lf 171527438237720) (lf 9150566957436944203852) (lf 171527438237720) (lf 171527438237720)) (node (lf 122610379350219) (lf 7969885260326791331908) (lf 122610379350219) (lf 122610379350219)) (lf 3293449)) (node (node (lf 990879889489035404) (lf 8486322028001467220020) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 56630687899719) (lf 5682227753418909384712) (lf 56630687899719) (lf 56630687899719)) (lf 1925347) (lf 3359035))) (node (node (node (lf 4630618117) (lf 3473779) (lf 4630618117) (lf 4630618117)) (node (lf 15637717129) (lf 8265123229802647207990) (lf 15637717129) (lf 15637717129)) (node (lf 7449731147) (lf 7010456383720266088468) (lf 7449731147) (lf 7449731147)) (lf 15906726061)) (node (node (lf 12013707411) (lf 1008889885857742872) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 128657222615126) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631447) (lf 7453376406470775062560) (lf 122609976631447) (lf 122609976631447)) (lf 7986667575)) (node (node (lf 48930482233353) (lf 8264961094718503436332) (lf 48930482233353) (lf 48930482233353)) (node (lf 102816283967642) (lf 9150639019429028773972) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101304989) (lf 8191291228506517274698) (lf 15101304989) (lf 15101304989)) (lf 3227927)) (node (node (lf 1297089471455625232) (lf 918833285130944564) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 57729259987013) (lf 7969732104954111623176) (lf 57729259987013) (lf 57729259987013)) (lf 1892455) (lf 3227975))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (node (lf 129205167022243) (lf 131953878499386) (lf 129205167022243) (lf 129205167022243)) (node (lf 15034097868) (lf 7969885233938512265236) (lf 15034097868) (lf 15034097868)) (lf 16175194347)) (node (node (lf 99516071190675) (lf 9150638986443679940632) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094074917) (lf 136355146301546) (lf 4094074917) (lf 4094074917)) (node (lf 66526426882121) (lf 7969849215037097885734) (lf 66526426882121) (lf 66526426882121)) (lf 16712122584)) (node (node (lf 32437539397651) (lf 126455380754476) (lf 32437539397651) (lf 32437539397651)) (node (lf 12819325111) (lf 9150666053121420951658) (lf 12819325111) (lf 12819325111)) (lf 15101321431) (lf 3244321)) (node (node (lf 12013838499) (lf 8855392017465150701620) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874249) (lf 7969930263337716285448) (lf 57729796874249) (lf 57729796874249)) (lf 127008828350631) (lf 3424597))) (node (node (node (lf 81000833945388945089052676) (lf 9150287705672744402968) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926672416781) (lf 8634058113476532584506) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698569923) (lf 7453367393773962166294) (lf 14698569923) (lf 14698569923)) (lf 132507192074417)) (node (node (lf 7822230220957885309074) (lf 112160655638556) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 34638307581975) (lf 1008926169741606984) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441764505) (lf 7969903260431649685546) (lf 119311441764505) (lf 119311441764505)) (lf 16510730430)) (node (node (lf 18143888236565) (lf 8855392013067104190508) (lf 18143888236565) (lf 18143888236565)) (node (lf 8338874188302428700867) (lf 909818392046288934) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 123710025179345) (lf 3260715)) (node (node (lf 1351843) (lf 9150666023434607001652) (lf 1351843) (lf 1351843)) (node (lf 128657491845314) (lf 8191020978444014092300) (lf 128657491845314) (lf 128657491845314)) (lf 16175145191) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3260783) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 8265060179407863906358) (lf 15503515811) (lf 15503515811)) (node (lf 130305886822541) (lf 7453277316283856453644) (lf 130305886822541) (lf 130305886822541)) (lf 1062978719843958954)) (node (node (lf 3288473609) (lf 112160387203096) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 131955086458956) (lf 4228243495) (lf 4228243495)) (node (lf 52232775721031) (lf 7453367395972985421850) (lf 52232775721031) (lf 52232775721031)) (lf 1859763)) (node (node (lf 1677910037) (lf 98967589650476) (lf 1677910037) (lf 1677910037)) (node (lf 34638710399003) (lf 9150621000632472748108) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610245001371) (lf 8560199085085080240196) (lf 122610245001371) (lf 122610245001371)) (lf 3293453)) (node (node (lf 1826977) (lf 8264979113515059462196) (lf 1826977) (lf 1826977)) (node (lf 98530627489893313900199942) (lf 7674476113383164837896) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15504007363) (lf 3522875))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9463472261) (lf 9463472261)) (node (lf 127554490237064) (lf 9150593966940080570422) (lf 127554490237064) (lf 127554490237064)) (node (lf 1712209) (lf 6125039689778361270292) (lf 1712209) (lf 1712209)) (lf 1941709)) (node (node (lf 14161207443) (lf 8265060162915189489688) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 126458467762266) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061571222) (lf 7453232293481722200100) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16712130743)) (node (node (lf 119307280507029) (lf 102266124582956) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094124061) (lf 9150639020528540401750) (lf 4094124061) (lf 4094124061)) (lf 1826911) (lf 3162395)) (node (node (lf 123705863938201) (lf 1008905279020531764) (lf 123705863938201) (lf 123705863938201)) (node (lf 44535120453641) (lf 7453277314084833198088) (lf 44535120453641) (lf 44535120453641)) (lf 65427989127207) (lf 3408201))) (node (node (node (lf 79791760533807327459983364) (lf 10200743943) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1053944578930204834) (lf 7896125300132025040954) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1728595) (lf 8191264177221939052564) (lf 1728595) (lf 1728595)) (lf 1974385)) (node (node (lf 117110136283283) (lf 774704902646890524) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 1080976068271767624) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769429) (lf 7674755353052736733222) (lf 66526963769429) (lf 66526963769429)) (lf 1007707)) (node (node (lf 10404369013426366930954) (lf 954857684640268332) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4765294659) (lf 720652914045222924) (lf 4765294659) (lf 4765294659)) (lf 1827035) (lf 3227941)) (node (node (lf 12013887651) (lf 9150548929844295155764) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 5682263784414951669772) (lf 1663051) (lf 1663051)) (lf 9076870068535266394278) (lf 3359063))) (node (node (node (lf 112711552966797) (lf 7822194189957278826520) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 9150639005135377612858) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308436063486623764) (lf 7674755344256643710998) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1085498367919587504)) (node (node (lf 47832447000599) (lf 126454307012636) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322647) (lf 1117015860944044104) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930329) (lf 8560262121186212380714) (lf 136904298930329) (lf 136904298930329)) (lf 3162371)) (node (node (lf 18143888187405) (lf 9150566939844758159404) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953832472922519257092) (lf 909820591472197674) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 123709890961569) (lf 3178801)) (node (node (lf 1417381) (lf 12214403126) (lf 1417381) (lf 1417381)) (node (lf 59928551710789) (lf 7453160222693544607756) (lf 59928551710789) (lf 59928551710789)) (lf 16175145191) (lf 3440993))))) (node (node (node (node (node (lf 286725) (lf 3424615) (lf 286725) (lf 286725)) (node (lf 12148121765) (lf 123157516910646) (lf 12148121765) (lf 12148121765)) (node (lf 12249124496039062568972) (lf 7305604284502109274124) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 109412288176133265261609034)) (node (node (lf 918828892453707908) (lf 8855247886883911794712) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 792728653582860428) (lf 14630469704) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510599237829) (lf 7969930271034297679894) (lf 121510599237829) (lf 121510599237829)) (lf 1007735)) (node (node (lf 10268893331) (lf 1080949679992668188) (lf 10268893331) (lf 10268893331)) (node (lf 1107986125593821334) (lf 8265096220299510841420) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1117015867454570648) (lf 7674755366246876266558) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3318163)) (node (node (lf 88521223348365) (lf 9150620983040286703660) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289221) (lf 972886379418288198) (lf 117111747289221) (lf 117111747289221)) (lf 1013431976714698912) (lf 3375413))) (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (node (lf 11208532105) (lf 8265096208204882935862) (lf 11208532105) (lf 11208532105)) (node (lf 8707854107422429315212) (lf 7969885229540465754124) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7315742765)) (node (node (lf 1204243) (lf 126454038577176) (lf 1204243) (lf 1204243)) (node (lf 1369121227842879504) (lf 126458065109076) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 103367511432038939215151126) (lf 8781559990880253329434) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 958517)) (node (node (lf 48929945346057) (lf 9150395803058917769260) (lf 48929945346057) (lf 48929945346057)) (node (lf 94905178115550791936065562) (lf 8265105231896812109908) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 999919527894007962) (lf 8560199086184591867974) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293455)) (node (node (lf 1826967) (lf 117659824472116) (lf 1826967) (lf 1826967)) (node (lf 14362927298) (lf 7453151213295266594824) (lf 14362927298) (lf 14362927298)) (lf 15906709701) (lf 3309887))) (node (node (node (lf 11074117765) (lf 3506553) (lf 11074117765) (lf 11074117765)) (node (lf 58827831877675) (lf 112162668904506) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750395977) (lf 7969714097152671875092) (lf 53331750395977) (lf 53331750395977)) (lf 62129856897103)) (node (node (lf 46731190542357) (lf 8265105198911463276568) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388627) (lf 128657893703776) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348821) (lf 7453376408669798318116) (lf 53332287348821) (lf 53332287348821)) (lf 16577781943)) (node (node (lf 119307817394313) (lf 9150422824656682041388) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638576148527) (lf 9150666044325327929434) (lf 34638576148527) (lf 34638576148527)) (lf 12913153249393756520526) (lf 3375389)) (node (node (lf 2886000675) (lf 7822338320538517733428) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874309) (lf 7969876220142187741192) (lf 57729796874309) (lf 57729796874309)) (lf 108203214782563847118798886) (lf 3391821))) (node (node (node (lf 106507) (lf 15033171975) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 8265096210403906191418) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430150867) (lf 7453223278585886048278) (lf 14430150867) (lf 14430150867)) (lf 13577312605488510992432)) (node (node (lf 117110136316053) (lf 100066027552796) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499191) (lf 1035944469373550664) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 7969930279830390702118) (lf 66526963769417) (lf 66526963769417)) (lf 1941725)) (node (node (lf 120407060603027) (lf 7896125292435443646508) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161584323) (lf 972858891627593748) (lf 14161584323) (lf 14161584323)) (lf 53332689952801) (lf 3227943)) (node (node (lf 29140078338053) (lf 8634085131775761973300) (lf 29140078338053) (lf 29140078338053)) (node (lf 129206375243971) (lf 6493920523659648335884) (lf 129206375243971) (lf 129206375243971)) (lf 1908841) (lf 3359067)))) (node (node (node (node (lf 548875) (lf 3342697) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 136351656640566) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849541) (lf 7231844329804901122060) (lf 121509793849541) (lf 121509793849541)) (lf 131407546245323)) (node (node (lf 385035) (lf 819738699897421848) (lf 385035) (lf 385035)) (node (lf 3288719403) (lf 16107044936) (lf 3288719403) (lf 3288719403)) (node (lf 990910679573217476) (lf 7305631313796454940698) (lf 990910679573217476) (lf 990910679573217476)) (lf 1007699)) (node (node (lf 14429659287) (lf 9150548916650155622428) (lf 14429659287) (lf 14429659287)) (node (lf 8120623157) (lf 8855401037858544992332) (lf 8120623157) (lf 8120623157)) (node (lf 12765696389844703002698) (lf 8781560010671462629438) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3211529)) (node (node (lf 990879889489084564) (lf 100067638165556) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630279) (lf 999917872787210328) (lf 1630279) (lf 1630279)) (lf 7181492323) (lf 3227961))) (node (node (node (lf 4630585349) (lf 3359091) (lf 4630585349) (lf 4630585349)) (node (lf 15637733513) (lf 8265105215404137693238) (lf 15637733513) (lf 15637733513)) (node (lf 7449747535) (lf 7453160227091591118868) (lf 7449747535) (lf 7449747535)) (lf 16175177963)) (node (node (lf 5570256915) (lf 918817891968155672) (lf 5570256915) (lf 5570256915)) (node (lf 16174686381) (lf 119861129461846) (lf 16174686381) (lf 16174686381)) (node (lf 122610110881991) (lf 7969759139746015428640) (lf 122610110881991) (lf 122610110881991)) (lf 8121147447)) (node (node (lf 1677893641) (lf 7822239236948668891180) (lf 1677893641) (lf 1677893641)) (node (lf 104466155454634) (lf 9150593983432754987092) (lf 104466155454634) (lf 104466155454634)) (node (lf 14832853149) (lf 8191327255104513048646) (lf 14832853149) (lf 14832853149)) (lf 3293461)) (node (node (lf 1297054836503805968) (lf 128654940913716) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 126458200121538) (lf 5903651732698609958920) (lf 126458200121538) (lf 126458200121538)) (lf 127558517031076) (lf 3227973))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 123157785346106) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553310987325458780586000) (lf 7453277320681902964756) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 13503521126143398363182)) (node (node (lf 83417800140907063963435012) (lf 9150593950447406153752) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 131956831289446) (lf 1482805) (lf 1482805)) (node (lf 53332287348809) (lf 7453250308979743342630) (lf 53332287348809) (lf 53332287348809)) (lf 13872496543863466164312)) (node (node (lf 972865490711134344) (lf 117659287601196) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 174826577117230) (lf 8855491124144743727206) (lf 174826577117230) (lf 174826577117230)) (lf 123710025195735) (lf 3522845)) (node (node (lf 6644129827) (lf 8855355988668131672116) (lf 6644129827) (lf 6644129827)) (node (lf 57729259970569) (lf 8560181037701221892104) (lf 57729259970569) (lf 57729259970569)) (lf 128108608413863) (lf 3178833))) (node (node (node (lf 1155085) (lf 6346382606463792283672) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 8855401027962940342330) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698602707) (lf 7453277321781414592534) (lf 14698602707) (lf 14698602707)) (lf 132507192107217)) (node (node (lf 117110136283269) (lf 8633913981795782049820) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691307031) (lf 1008923970718318664) (lf 3691307031) (lf 3691307031)) (node (lf 103972048137830297584074776) (lf 7453376411968333201450) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 16577716415)) (node (node (lf 14698373275) (lf 9150503889449974857772) (lf 14698373275) (lf 14698373275)) (node (lf 15235342531) (lf 909811795379175450) (lf 15235342531) (lf 15235342531)) (lf 1585320401457250336) (lf 3162411)) (node (node (lf 1315079680977813508) (lf 9150620987438333214772) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 128656552321218) (lf 7453151215494289850380) (lf 128656552321218) (lf 128656552321218)) (lf 66528037642313) (lf 3490139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 1035927976699035702) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 121510062301325) (lf 7453232280287582666764) (lf 121510062301325) (lf 121510062301325)) (lf 1071986469458690250)) (node (node (lf 2214731789) (lf 8855256894083166552088) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 123158993305676) (lf 3154468903) (lf 3154468903)) (node (lf 990910679573102740) (lf 7453250302382673575962) (lf 990910679573102740) (lf 990910679573102740)) (lf 2023635)) (node (node (lf 963870386017198226) (lf 9150620974244193681436) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 171531867439128) (lf 8634085144969901506636) (lf 171531867439128) (lf 171531867439128)) (node (lf 121510733439179) (lf 8560181070686570725444) (lf 121510733439179) (lf 121510733439179)) (lf 3326217)) (node (node (lf 1319067) (lf 8855256909476329340980) (lf 1319067) (lf 1319067)) (node (lf 47834057990211) (lf 5903588682303826657288) (lf 47834057990211) (lf 47834057990211)) (lf 1859779) (lf 3391803))) (node (node (node (lf 2483200005) (lf 3506547) (lf 2483200005) (lf 2483200005)) (node (lf 15637815433) (lf 9150566945342316298294) (lf 15637815433) (lf 15637815433)) (node (lf 6375989319) (lf 7231817312605183361044) (lf 6375989319) (lf 6375989319)) (lf 1974509)) (node (node (lf 14161191059) (lf 1035911484024619032) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 131955757547606) (lf 3959857203) (lf 3959857203)) (node (lf 122609976533143) (lf 7969885240535582031904) (lf 122609976533143) (lf 122609976533143)) (lf 2040055)) (node (node (lf 5972959257) (lf 8633895976193365557292) (lf 5972959257) (lf 5972959257)) (node (lf 855786745484361882) (lf 9150666041026793046100) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832804045) (lf 8560226109981379395658) (lf 14832804045) (lf 14832804045)) (lf 3277079)) (node (node (lf 10805813401) (lf 954862082686779444) (lf 10805813401) (lf 10805813401)) (node (lf 40136939708425) (lf 7453232278088559411208) (lf 40136939708425) (lf 40136939708425)) (lf 57731273482279) (lf 3260743))) (node (node (node (lf 581639) (lf 3506557) (lf 581639) (lf 581639)) (node (lf 102266125508770) (lf 136351925076026) (lf 102266125508770) (lf 102266125508770)) (node (lf 16107839692) (lf 8560181044298291658772) (lf 16107839692) (lf 16107839692)) (lf 16175194343)) (node (node (lf 117108257235091) (lf 9150666008041444212760) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094074901) (lf 136355548954736) (lf 4094074901) (lf 4094074901)) (node (lf 48934106505241) (lf 7453367402570055188518) (lf 48934106505241) (lf 48934106505241)) (lf 136905708339416)) (node (node (lf 50031738724379) (lf 128654404042796) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564859) (lf 909801899371872264) (lf 1564859) (lf 1564859)) (lf 15101321431) (lf 3277089)) (node (node (lf 15235063971) (lf 9150539922645040398388) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745161) (lf 8560226073697495678984) (lf 57730333745161) (lf 57730333745161)) (lf 135805726941351) (lf 3473749))) (node (node (node (lf 95118293049477) (lf 6641602569237720039448) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238059478307651620) (lf 9150566947541339553850) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698569875) (lf 7674728322658879438870) (lf 14698569875) (lf 14698569875)) (lf 132507191877809)) (node (node (lf 7822230220957683957892) (lf 116558702215196) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642841239) (lf 1080983764853276744) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622509721) (lf 8191264189316566958122) (lf 123709622509721) (lf 123709622509721)) (lf 16510599358)) (node (node (lf 18143888236557) (lf 9150539918246993887276) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 909818392448942118) (lf 1613893) (lf 1613893)) (lf 123710025179297) (lf 3309867)) (node (node (lf 12148056227) (lf 102266795671606) (lf 12148056227) (lf 12148056227)) (node (lf 1679437) (lf 8559955859918876213260) (lf 1679437) (lf 1679437)) (lf 16712016103) (lf 3342687)))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 15503646887) (lf 8633995060882726027318) (lf 15503646887) (lf 15503646887)) (node (lf 8707854109071898132676) (lf 7453340366678639755276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1071985919098699946)) (node (node (lf 5435957257) (lf 116558433779736) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 136353133035596) (lf 7449468967) (lf 7449468967)) (node (lf 52232775720983) (lf 7674755346455666966554) (lf 52232775720983) (lf 52232775720983)) (lf 1728691)) (node (node (lf 18143619768329) (lf 7527082324569524437036) (lf 18143619768329) (lf 18143619768329)) (node (lf 33539064422427) (lf 8855491109851092566092) (lf 33539064422427) (lf 33539064422427)) (node (lf 999920078253867210) (lf 7969930296323065118788) (lf 999920078253867210) (lf 999920078253867210)) (lf 3162383)) (node (node (lf 1269911) (lf 9150422829054728552500) (lf 1269911) (lf 1269911)) (node (lf 98531217785703672605851654) (lf 7969624018563054534664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15504007331) (lf 3162431))) (node (node (node (lf 10000343173) (lf 3408249) (lf 10000343173) (lf 10000343173)) (node (lf 127555161342088) (lf 8855473083357955145782) (lf 127555161342088) (lf 127555161342088)) (node (lf 53331750412365) (lf 7010483405318030360596) (lf 53331750412365) (lf 53331750412365)) (lf 1941677)) (node (node (lf 12013756563) (lf 8855355973274968883224) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 128657491050586) (lf 12148170915) (lf 12148170915)) (node (lf 9076770979996205891734) (lf 7453250307880231714852) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2023655)) (node (node (lf 88520954929289) (lf 837764093523214380) (lf 88520954929289) (lf 88520954929289)) (node (lf 4094074925) (lf 9150666042126304673878) (lf 4094074925) (lf 4094074925)) (lf 53332690034775) (lf 3195163)) (node (node (lf 123156108116120) (lf 1035926877187407924) (lf 123156108116120) (lf 123156108116120)) (node (lf 57730333745223) (lf 7453340364479616499720) (lf 57730333745223) (lf 57730333745223)) (lf 57731273252903) (lf 3457353))) (node (node (node (lf 9740205138888510980100) (lf 10200743947) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 128655344099490) (lf 8633995063081749282874) (lf 128655344099490) (lf 128655344099490)) (node (lf 5839167571) (lf 7969930269934786052116) (lf 5839167571) (lf 5839167571)) (lf 62129856913457)) (node (node (lf 99516339658901) (lf 7822194192156302082076) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148162724) (lf 1117004865827602504) (lf 12148162724) (lf 12148162724)) (node (lf 53332287332377) (lf 7969903258232626429990) (lf 53332287332377) (lf 53332287332377)) (lf 1007675)) (node (node (lf 10404369013426299748362) (lf 1053936877918814252) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 5033730115) (lf 720652914447876108) (lf 5033730115) (lf 5033730115)) (lf 1827031) (lf 3260709)) (node (node (lf 15235113123) (lf 8265123228703135580212) (lf 15235113123) (lf 15235113123)) (node (lf 58829174317131) (lf 5903624713299868942348) (lf 58829174317131) (lf 58829174317131)) (lf 8781695141208057757862) (lf 3408215))) (node (node (node (lf 94568470126724) (lf 98966247473176) (lf 94568470126724) (lf 94568470126724)) (node (lf 95119232770189) (lf 9150666026733141884986) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308434414017740820) (lf 7969903249436533407766) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1085497268139327664)) (node (node (lf 10256632912558071889926) (lf 128653330300956) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135801968320663) (lf 1117019159478976584) (lf 135801968320663) (lf 135801968320663)) (node (lf 1117015867454570708) (lf 7453340386469849055280) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3187075)) (node (node (lf 33537319477269) (lf 8634085127377715462188) (lf 33537319477269) (lf 33537319477269)) (node (lf 117111747289283) (lf 936842188833816618) (lf 117111747289283) (lf 117111747289283)) (lf 123709890896033) (lf 3211569)) (node (node (lf 12148056197) (lf 112162400469046) (lf 12148056197) (lf 12148056197)) (node (lf 42336231399437) (lf 7674521151578461880332) (lf 42336231399437) (lf 42336231399437)) (lf 16712081641) (lf 3490145))))) (node (node (node (node (node (lf 548869) (lf 3457383) (lf 548869) (lf 548869)) (node (lf 11611185285) (lf 126456051843126) (lf 11611185285) (lf 11611185285)) (node (lf 12249124497688531337228) (lf 7453178237092054122508) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 109412288176133265261609002)) (node (node (lf 139275) (lf 9150395792063801491480) (lf 139275) (lf 139275)) (node (lf 1062946280693907620) (lf 15033172040) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510599237781) (lf 6125039693076896153626) (lf 121510599237781) (lf 121510599237781)) (lf 974931)) (node (node (lf 100615582834835) (lf 1116978477548503068) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107989974220062870) (lf 8634031101774372962380) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1117015867454554264) (lf 7969903271426765963326) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3482023)) (node (node (lf 121506840682637) (lf 8855491092258906521644) (lf 121506840682637) (lf 121506840682637)) (node (lf 13758931077) (lf 972891876573773904) (lf 13758931077) (lf 13758931077)) (lf 1013431976446263456) (lf 3424565))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 15637733541) (lf 8486457137089800208438) (lf 15637733541) (lf 15637733541)) (node (lf 5436465227) (lf 7969903243938975268876) (lf 5436465227) (lf 5436465227)) (lf 7584194637)) (node (node (lf 1543675923) (lf 128653061865496) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 128657088397396) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511405016791359471638) (lf 7453223284083444187168) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2023543)) (node (node (lf 5972893719) (lf 100067101294636) (lf 5972893719) (lf 5972893719)) (node (lf 105015911276715) (lf 8486466160781729382484) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305051) (lf 8781560015069509140550) (lf 15101305051) (lf 15101305051)) (lf 3178773)) (node (node (lf 1827007) (lf 119858847760436) (lf 1827007) (lf 1827007)) (node (lf 15436669122) (lf 7969660047360073564168) (lf 15436669122) (lf 15436669122)) (lf 15637979301) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 116560715481146) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843418185) (lf 7453223277486374420500) (lf 62127843418185) (lf 62127843418185)) (lf 62129856897071)) (node (node (lf 46732801155093) (lf 9150548914451132366872) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824099) (lf 131956428636256) (lf 12550824099) (lf 12550824099)) (node (lf 48934106603593) (lf 7969885242734605287460) (lf 48934106603593) (lf 48934106603593)) (lf 16577650871)) (node (node (lf 720660063086346376) (lf 11543314476) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1432179320012849198) (lf 9150621011627589025888) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 1576312652513886286) (lf 3440925)) (node (node (lf 3422871587) (lf 8043699249423435006004) (lf 3422871587) (lf 3422871587)) (node (lf 44535120437257) (lf 8560172030501967134728) (lf 44535120437257) (lf 44535120437257)) (lf 108203214755541699262988326) (lf 3440973))) (node (node (node (lf 221195) (lf 16107044871) (lf 221195) (lf 221195)) (node (lf 33538124898341) (lf 8855392020763685584954) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698586323) (lf 7453232285785140805654) (lf 14698586323) (lf 14698586323)) (lf 13577312605488510795824)) (node (node (lf 99516339626117) (lf 9150404801462079504412) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691405351) (lf 1080980466318344264) (lf 3691405351) (lf 3691405351)) (node (lf 53332287234073) (lf 7453277332776530870314) (lf 53332287234073) (lf 53332287234073)) (lf 1933532)) (node (node (lf 120409073885339) (lf 8265060173910305767468) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235326147) (lf 909809595953266710) (lf 15235326147) (lf 15235326147)) (lf 53332287299617) (lf 3260711)) (node (node (lf 10773132750418740527108) (lf 8855446060660679245876) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 129207314784459) (lf 7010429357724455305228) (lf 129207314784459) (lf 129207314784459)) (lf 66528037642343) (lf 3391835)))) (node (node (node (node (lf 286739) (lf 3359083) (lf 286739) (lf 286739)) (node (lf 10846928735012479320070) (lf 954863182198407222) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 112713566560397) (lf 7305631306099873546252) (lf 112713566560397) (lf 112713566560397)) (lf 131407411962027)) (node (node (lf 647215) (lf 7822239225953552613400) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 16643981384) (lf 3288719399) (lf 3288719399)) (node (lf 990910679573217428) (lf 7453205266386399789082) (lf 990910679573217428) (lf 990910679573217428)) (lf 811059)) (node (node (lf 118209782161559) (lf 9150566931048665137180) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120623129) (lf 9150548943038434689100) (lf 8120623129) (lf 8120623129)) (node (lf 12765696389844703002650) (lf 7453376426261984362564) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3227913)) (node (node (lf 990879889489084556) (lf 7896026217641687826484) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 56629748359235) (lf 1044953869060997208) (lf 56629748359235) (lf 56629748359235)) (lf 6913024067) (lf 3277113))) (node (node (node (lf 1409392645) (lf 3391859) (lf 1409392645) (lf 1409392645)) (node (lf 11879620745) (lf 8486466144289054965814) (lf 11879620745) (lf 11879620745)) (node (lf 5302214727) (lf 7969669061156398088212) (lf 5302214727) (lf 5302214727)) (lf 1941739)) (node (node (lf 10134659219) (lf 954846689523990552) (lf 10134659219) (lf 10134659219)) (node (lf 16107577516) (lf 123159664394326) (lf 16107577516) (lf 16107577516)) (node (lf 122610110881943) (lf 7453277327278972731424) (lf 122610110881943) (lf 122610110881943)) (lf 7986798679)) (node (node (lf 5972893717) (lf 7896026213243641315372) (lf 5972893717) (lf 5972893717)) (node (lf 104466155454618) (lf 8855473099850629562452) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101305045) (lf 8560262136579375169606) (lf 15101305045) (lf 15101305045)) (lf 3162391)) (node (node (lf 10625756950164750401552) (lf 131953475846196) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 44535120453701) (lf 7453178234893030866952) (lf 44535120453701) (lf 44535120453701)) (lf 129757540286628) (lf 3162439))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 129204227498147) (lf 126456320278586) (lf 129204227498147) (lf 129204227498147)) (node (lf 132506252353741) (lf 7453340371076686266388) (lf 132506252353741) (lf 132506252353741)) (lf 13503516619794991923246)) (node (node (lf 83418980732527781374738436) (lf 8855473066865280729112) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3557187621) (lf 136354877866086) (lf 3557187621) (lf 3557187621)) (node (lf 66526963769431) (lf 7453277330577507614758) (lf 66526963769431) (lf 66526963769431)) (lf 136905708339416)) (node (node (lf 972865490711117960) (lf 119858310889516) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1432179320012849198) (lf 9150639029324633423974) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 15101321435) (lf 3178785)) (node (node (lf 11208532131) (lf 9150503893848021368884) (lf 11208532131) (lf 11208532131)) (node (lf 57730333810761) (lf 7674755336560062316552) (lf 57730333810761) (lf 57730333810761)) (lf 131407143526599) (lf 3375445))) (node (node (node (lf 42334217805837) (lf 6641530511643681980440) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 9150548933142830039098) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134467) (lf 7453340372176197894166) (lf 14430134467) (lf 14430134467)) (lf 132507192107185)) (node (node (lf 6641530511650192507012) (lf 9150422815860589019164) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7986405415) (lf 1080981565829988424) (lf 7986405415) (lf 7986405415)) (node (lf 123709622509781) (lf 7969885246033140170794) (lf 123709622509781) (lf 123709622509781)) (lf 16040845503)) (node (node (lf 981886983818403986) (lf 7896161321232462676012) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14161633475) (lf 972865488697360416) (lf 14161633475) (lf 14161633475)) (lf 1585320401054597152) (lf 3195179)) (node (node (lf 1315079681447600132) (lf 8855491096656953032756) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 128657491853515) (lf 7674512144379207122956) (lf 128657491853515) (lf 128657491853515)) (lf 1621357445551800392) (lf 3211615)))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 1080963973643829302) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323533) (lf 7305676342096147333132) (lf 130306155323533) (lf 130306155323533)) (lf 1071986469458690218)) (node (node (lf 3288473613) (lf 102264782405656) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 126457528238156) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 7453277323980437848090) (lf 1761367) (lf 1761367)) (lf 2023603)) (node (node (lf 1253401) (lf 9150638988642703196188) (lf 1253401) (lf 1253401)) (node (lf 171531867422744) (lf 9150593979034708475980) (lf 171531867422744) (lf 171531867422744)) (node (lf 121510733373595) (lf 7674755369545411149892) (lf 121510733373595) (lf 121510733373595)) (lf 3195149)) (node (node (lf 1319063) (lf 9150404814656219037748) (lf 1319063) (lf 1319063)) (node (lf 56630687883331) (lf 7231754255613330292744) (lf 56630687883331) (lf 56630687883331)) (lf 1859747) (lf 3473723))) (node (node (node (lf 4630683653) (lf 3539315) (lf 4630683653) (lf 4630683653)) (node (lf 96768164659336) (lf 8486511180285328752694) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449731143) (lf 7305604288900155785236) (lf 7449731143) (lf 7449731143)) (lf 16175177933)) (node (node (lf 10403111059) (lf 1080947480969412632) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 136353804124246) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571270) (lf 7674755349754201849888) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16712130791)) (node (node (lf 5972893705) (lf 8855256905078282829868) (lf 5972893705) (lf 5972893705)) (node (lf 4094124085) (lf 9150566962934502342742) (lf 4094124085) (lf 4094124085)) (node (lf 14832803997) (lf 8781695125257353756746) (lf 14832803997) (lf 14832803997)) (lf 3293463)) (node (node (lf 15100813469) (lf 963869282075738164) (lf 15100813469) (lf 15100813469)) (node (lf 48933703852103) (lf 7969741112153366380552) (lf 48933703852103) (lf 48933703852103)) (lf 61029942616135) (lf 3293511))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 128654404575394) (lf 1116994970222919738) (lf 128654404575394) (lf 128654404575394)) (node (lf 131956429430988) (lf 7674755343157132083220) (lf 131956429430988) (lf 131956429430988)) (lf 16040943847)) (node (node (lf 99516339626131) (lf 6641602571436743295004) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557072917) (lf 954875276826345544) (lf 3557072917) (lf 3557072917)) (node (lf 66526426882073) (lf 7453376409769309945894) (lf 66526426882073) (lf 66526426882073)) (lf 16712007896)) (node (node (lf 10404224881745549475850) (lf 131952938975276) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1564855) (lf 909801899774525448) (lf 1564855) (lf 1564855)) (lf 1843423) (lf 3293473)) (node (node (lf 11476983971) (lf 8265105214304626065460) (lf 11476983971) (lf 11476983971)) (node (lf 99135754527527676485877828) (lf 8560262102494514708488) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 131407143297191) (lf 3490133))) (node (node (node (lf 112710479093893) (lf 94568200896536) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421238057828838834188) (lf 9150593969139103825978) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8043744303020015894674) (lf 7453376400973216923670) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 132506789224625)) (node (node (lf 7822230220957885309060) (lf 117658213859356) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 100617327796375) (lf 1117012562409111624) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622493337) (lf 8560199070791429079082) (lf 123709622493337) (lf 123709622493337)) (lf 15973728446)) (node (node (lf 33537319477275) (lf 8855401020266358947884) (lf 33537319477275) (lf 33537319477275)) (node (lf 46734412161093) (lf 972868787232243750) (lf 46734412161093) (lf 46734412161093)) (lf 123710025113761) (lf 3457325)) (node (node (lf 12148121765) (lf 8264979114614571089974) (lf 12148121765) (lf 12148121765)) (node (lf 44535388921925) (lf 8781316788803793485836) (lf 44535388921925) (lf 44535388921925)) (lf 1908967) (lf 3375457)))) (node (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 8855355989767643299894) (lf 127005875298467) (lf 127005875298467)) (node (lf 8117504253868195217548) (lf 7453367388276404027404) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1941613)) (node (node (lf 3288604689) (lf 117657945423896) (lf 3288604689) (lf 3288604689)) (node (lf 7449600047) (lf 117661971955796) (lf 7449600047) (lf 7449600047)) (node (lf 48934106488855) (lf 7969903251635556663322) (lf 48934106488855) (lf 48934106488855)) (lf 135255098540210)) (node (node (lf 2214797335) (lf 7822230229749414133804) (lf 2214797335) (lf 2214797335)) (node (lf 34638576050203) (lf 9150639015030982262860) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253867162) (lf 8560226106682844512324) (lf 999920078253867162) (lf 999920078253867162)) (lf 3211535)) (node (node (lf 1564827) (lf 12080185396) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768226848774) (lf 5534689829625983565832) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15772442819) (lf 3211583))) (node (node (node (lf 11074084997) (lf 3424633) (lf 11074084997) (lf 11074084997)) (node (lf 127555161325704) (lf 9150639002936354357302) (lf 127555161325704) (lf 127555161325704)) (node (lf 53331750412361) (lf 7231844334202947633172) (lf 53331750412361) (lf 53331750412361)) (lf 15906480301)) (node (node (lf 7748434236364146507923) (lf 9150503878454858579992) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 131956025983066) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061472918) (lf 7453277329477995986980) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2023639)) (node (node (lf 119307280507017) (lf 7527109346167288709164) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074909) (lf 8634085152666482901082) (lf 4094074909) (lf 4094074909)) (lf 53332690034767) (lf 3244315)) (node (node (lf 1335331) (lf 1053941275965325364) (lf 1335331) (lf 1335331)) (node (lf 48933166964745) (lf 7305793433487435923464) (lf 48933166964745) (lf 48933166964745)) (lf 56631493189671) (lf 3490121))) (node (node (node (lf 9740205143286557491204) (lf 12080021515) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1417261) (lf 8855355991966666555450) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 8560226080294565445652) (lf 6107603027) (lf 6107603027)) (lf 62129856716849)) (node (node (lf 117108525703317) (lf 9150359765465805717532) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148162708) (lf 963886874261880904) (lf 12148162708) (lf 12148162708)) (node (lf 66526426865737) (lf 8191264187117543702566) (lf 66526426865737) (lf 66526426865737)) (lf 1007725)) (node (node (lf 12550643867) (lf 1080958476085690412) (lf 12550643867) (lf 12550643867)) (node (lf 5033746499) (lf 936825696562053132) (lf 5033746499) (lf 5033746499)) (lf 1843297) (lf 3309861)) (node (node (lf 8338730055520019054755) (lf 8634058110177997701172) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 6051198665889813790732) (lf 58829979623499) (lf 58829979623499)) (lf 9076843046387410583718) (lf 3424599))) (node (node (node (lf 112160656171140) (lf 7896017195049270280216) (lf 112160656171140) (lf 112160656171140)) (node (lf 97318390243469) (lf 13690830920) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308436063486509076) (lf 8191264178321450680342) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 958563)) (node (node (lf 10256777027746147745798) (lf 131951865233436) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 855784546461073558) (lf 1080992560946430024) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1008925627905638552) (lf 7453367408067613327408) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3195139)) (node (node (lf 10478020867438799962132) (lf 9150593961442522431532) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 13758931139) (lf 972870985852846122) (lf 13758931139) (lf 13758931139)) (lf 123709622460577) (lf 3244337)) (node (node (lf 1482917) (lf 116560447045686) (lf 1482917) (lf 1482917)) (node (lf 44535388872717) (lf 6125012663782550487052) (lf 44535388872717) (lf 44535388872717)) (lf 1974505) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p29132 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x57471f8cdf1ca204740cd8ca89ca3026c027831f052238c439788470e16013c0348dfd0fe61dd4735824c9c7f38fc08187370f4a0d3a71fc5430e8338fc1a74119809e01a439f87411072207439987731c62092408e811904be32a46f58c489bab39fc7408dd49c8b15fc22c4dd58536014c7288baf192e3254630809b00d207147228dc91baa323c3b28119107230e43b88deb04be091a728c29b00a6019c728831f038a3a461268e8f8ee23a3641c87651b913946673829b1ca13a2e0ae8e2b849a38ac3a04e7f9cfe3a247408e8b199e33345da8c670522026c0918e4d1bfa1e963f987a49d170a6c7458bbb18da306c09180931ba93a2e14d8e831ca331ac7288bb89d070a6c0298e829d13334467e8bbd18de0a3c04d8e8782463a161768dd49d070c7c6e4834f0eca20e43d04e8185d20bac6334e7f992632645d78c9718c20a6c1798e518136394239dc8470e7539f615a83371abd02fe08380be9cf701040314e79814610ac0484e778e46024273ac4f500c539ce0b881569c73014c71c4e71809e37123d7c7af0e1539be12f82a49cdb38b40d94e6b800a01626f8cdf1012139a614a8dc88f831ec442487c09be7013c048871d108e1c2c02e80051b951ece0488df301fd1c86048871d0e42211c41c870b0f66016c003839a9ccf13bc1c54e6180ce3982732c2e91b91398e1798dd49cc302ac1798e109cbf093400781569cbb384c3b84e5b81221c84709805c9cb3013c08e80fe9caf0d8c2d44e5584c20a92729c71d0121372e6e582109ca3048c6ea4e3f9c7e0242417c84f105e1a42727c04f00560162726c31f068d392e709877e9c93104c03f4e4786c20e92722c11d01320a3c6ea4e43809e00b41e6805a9bab013c6fe87f30ed2083c00780051ba937f602787130e6e37f26f8cdf104293906048834d1c7f1c8c3d1c81d0f4538f62b28e3b812237666ec81b29c7302ac034831f05e6055c7188df70e7d378600a80911bc21bfa71bc7f30ee938d60338e348f5b20e43d647b98f4e1ee271ac34702ae1e943f987429c671c7c0484e159c2a06b2718c0ab01f938be230853d0a1d1e5642787949c5b37dc3a94e2b903a1dca714c0711c4f1dd43f9871a9c4b03245534e2384fe3832710c6e3107a213c42647098e121f5a3f3c84f0fcd20fe420883e9c3f1c9404847d1909e1f426c3c76d1b0e0a9270ec03b1bfd212e42586e29c37211c3b64e19812237c46e44e1790721d9270ac7531c2720e43874e0f80a6383a708c051012237cc081479390b21e4a707c02900b11c5e42487169abf1a443718d5f1059214642886e29c1b011403e4e0180d2014c0e28e01048e1d8c705c8490edd37c66f887649c13014c7004ded83f60a1a382c03b00f91bf63b087690dfa1c1438587b71bd9381e39080909bdb37b402e4e0590721eca701c7690fe61eda700c1c5042137fe08b80629aff00f46bf4dfd80b2000c07e4dfb80e20a9438b88490ef937e66f980909bdf37bc0484df790721cca6fac09f1b8d37ce3998df190721c826f7c7231afa03f23c1c7050f0537b6003839c9bd706146e14de9908e1cba6e2c059012237143854de7903a1d026e8cdd10ec1379642387609bc7212439e47af908e1eba6f0c8490e3d377e034828d1bb7027c6ed4ddd80a6083c0d68761108e1d3a6edc1ad012237666e2874e9baf1cd440e87669bab03f402c8dd38e5e3746423870a8e5321243944dcf827a018a6e6c7050ed1204642788109b971da404887050e4937260e2820e9b8f0a94048877b1b8b211c38e4dc3808601f26e0c6010da1209e33287078e0e209a6dfc1ff05b936f632a86f29b77139422585ed1b2d36e629a848c9b6f13c436947098e1221126dac10f060936ce35485eb0d9905fe0aa817e9b631abc1c984a29b530ae416f456d8dc615b46d4884c9b5f03ac2474dad85760b7a6d5c5690fa236a642787f89b4f11942798d798a6e037c24747878dc635e43c34da58576039416f48318a561b9a3f2c8310d211d1e3a387d390821f4a3ccc7ed0ffe1e62367c8590fc917e62fc86ce9b47128c3e787db90b21f6a6d0c32f06620b1c12b4d9f90821e1a6cec1dd04ad366e35984d101f612926ccc6310a560f9c20e4d978d9a15a46cac83f10821fea6c9c5a90dca12326c8c6a3098e117423c4d8f802e007c1c541d383a607441994d8d86d20faa6c5c36907e536266c48bd307722f2a6c4cd8317aa0ef45e44d87908e1dea6c2c8470f39360e1e783b7179936061d386c3074935fe0a080629afb207439a4d7b85760b726bcc84110a107560e981d50d3d35de05a84769aeb1a6425d4d738d7e2ce225fc14500c512e625f8695097115f62be86e69ae307fc2d84d6d86c635b26b7c361074d35b620483ea9ad711bc238869d1ad30b740fac20903ea008a6b3c63f1acb14e43734d638db60f7c3118d618a1a1b8c3f28d5f90b2212a6aec1d704a9182636d862307be18226adc6db0c5609d46acc6e30eee20a44294d578c7e355629886e69aa71b6c1ef85109aa3175c6a54d4f88d211ac0114d4d9a9a18940ff89ee9a9b07ec0ff89229a97075c1104d498db614f4230850c9a8f189c2004d459a8a133c2698a869a8b2a0c2728aae9a87350c50884e51459350e26784d31425350655b8ac91a7f133454746cd8d421b3269ec44708962c5a69dc39307ad) (ReplayFast.packedGroup 6 0x1c2c387884710721c743a98091035e10d42b187248e3f07141478053048e38043b8876f0b6620e4424870f0e3e024421a8d031ade12c46808e731a0d39e667e81971962027c64c8ce9038a019c147803b1c2a045c09c8c4f02e606b43aa881d0ee6091c732c25f1c931c14714c0810a72063270ac03b00c51c9668384b11a050e5631d86e686970464392834b1d220a440cb83951926301c64a8c8f00ca09940e28e82872b0e540298e2917723064655809b004e05d40988e0f9c2a01621cac067052233345da8ca9182a0c7c04d8175004e09941ca4dc784ca361e6c3824686970d2c748472380ce02a40b9815686971c9408c8291069632546668bb900ce014c04d819719561e2c6258043015e1c8c08b82e9141208dc6e3807d010205c43188ddd0c3606fc3b04dc7850607c430d87618b3e008a391c0af0086045409881a519ea026c1488723036606b42b2856302e233c46798e490ec200b4675472381360a443a987551072207438787230f02016473c82a9005a33c432d8ceb0f3b104c22a478b813604a40b98e151c1d1dde385876d908e1e741a647698c621b9a3b0c09b096212bc6768cf5086a02446e3871d04be211c040870b00ba0eec1da8cf1082633aa39ec8290eed0d2e148872502323a7439e81170696014c7148baf191e026c3b68c390276327c1748e650ed21d843f988470e261d5c3c580610366139418a434b822e2ed4649829101360c7c02780691d4e093400280590e16211c3ce834a9d4f0a44706c76f10923a9a39ec73d1c522ebc64782e90262222a3b6c09b038a01a414881291c1e1c2c387884710721db43a98247035a097c13081711c1a3242739c02d0796017239ec0690522324c18f8ea710921cf43b7824d1ca2003c7394ea78f3e0d2a752c72f035939960298e649d47026c7074ea18c623a7e2c9861a9d3b065c08c4e9782e23942392c7251d23325c6678e4d99ce372614d876580ce071418f824d0ede21243cf82e91c991c9608c82910e4a372464a8067032e32ac04f8765183205d474782e911ca018c09c818a9d1f009401f8cbd04de37ea3b2ccab013e3254029829100760ba403181170272312c4fd81731bba06b40e087530eaa32f441c881d04661d943c08cf7042a17a41544e898c7e0a1a6e4c29100d207140cb8dc91c52301c64782651d07091c3b788490efa397a052c0a5015e1ccc3bac77502ea05cc5f64775982205e4621471b80d20c7c12687750fe61c6c399800300e1397e14887429b9307140298291007638a4647809f05d23724715c765107237fc74d4e29838a01a40298291063e09343b888390eca39923a1c09f05491cd61748e828e6701a418f8e2b02ad1c961488ccd192601a418f81971952027c3928c1504ca05d412487750fe61c6c3a18e908e4b027c18f829100761c9412f870502e21cbc6ff81ac8e5f01a43aa8751103a21243b9873d1cbd1c96148831f013e01a46c38248872b38a4124411982320e546688cfd193233a4637828f038a1c0c658809f0e4a30740ba82ed023e3772392cc990e0632c404f81c50156019c14782ed023e377474c81c5051e014c1238e010ee21dbc2d9883910921ccc38f80ff0122125c1cc83ab1a051c0e0e280ab00ce0a3c0298703183a0994123877110721d941768dc88e070714147805305da37243b3881d0eca1cd441c80fd0ee2046c1238c4f04be37aa1cac395192e333c6738c6d00ce0c7c14d81c505e609343b788490f3e0d3a1cac2911cde3a747448c9518d6306403380ab05e6025c1ca8cbd0e0632ac0ba811f1c6238b40d64703807e37fc1798e310e5e1cd4423881d0f161d9c74b4395812e014c0e08031041e1da43f987250e061cdc048801502060d641ca8497074a33b2744c29100d207147478e8918c13a46038800302ad3a3e0e2806900a60a441798e8f05e60714034805305220c7c7484e8f980e099474782469d3b0a446668c9318ce3054034831f0156099412487750fe61d0c0ab817502f232a473fcd7f189139be73f8e8d192a31ac7378e9d023e32aa74ec03b024e12fc6794e6f85e600ec1488e310e5e1cd4423881d0e9e1dec3c587671d2e32ac04f81ad02e239bc3824e9780a60a4418a820f038232f425f823319e61b2c67b4e938552179c1198cf69d1b0a447498c6105e63a7474b8e8d013e323a74ec1c500d2014c6e4876510721dc4123825f023e046c74a8c8e9d1b0bcc0e2805305223a5c6478e8d1d3701a43a98771035a091c74cc17104be1c1274bc1c500d2014c6e487690eca1fcc41c87370ee203f412380a704be3a566f58c389d27071403482911d130c7c126877110721d9402982911d023722718c05305e638c273fc03b199a324c6338e7f013e32a425f8cdd1d1237fc7494e8998ce02ac18f82911d123942749c0ab00a21dc441c873301fe1274745c19b19bd39fe63380ab199a0c7c1488e7f1d1305c47408e349cff0a443828e5104be361a08cc1191d1139ae04d80611bb2091c3b788490e3e1d443be8091035e0a9c2af843f0cb611646824dd9813601640168d0100c2097c04084131a0a37641dd83d11a12340c68384ad00b200b47238d009bb339e42b28dd89bab019c74541199cfe37546678ccd176a324c6338e8102313946034824d0492070c12f8e0d19750466055809b009e0c7c03482910232)) (q (ReplayFast.packedGroup 6 0x126418e484f9a121e760b8807c8f0b0a3403482a510a61dfc002877d9c2601623a8c173005234222a1c413010112661e98d86863b1e7466d4317838600ac1238e5d00b1072e3cf8ca9013e02440e582f1982a05d4132828d00d2213c0028852839b00c40e180711c4e091a0e5cca9013e2dd45b98e15022e383c06081430272337463380ab0396097c3828171035a1d446f1854302b1072e055809f1c020a3403482a510a61dfc3be8781039607346fb878d1c161d5407e80ff049206cc1788499063a133c38083170f0a0b62707cca90076027c1468c4902e606b43ab87831cca0a922a1c09f035a1d4c6fb805101fe377c2a18e03834e337a700c06904c2070c4294df185061b9a20dc36706ca1a7a141c0450506106c0404dd980b2374c3924d878b4e338242bc6bf0aa61bc23cfc199012109ce1468261006a0462137c4150dcd04660e182d7048e079c3ad877081230244172879f0232361a0d8c1791b6d046608c879f01220b9474e8857192a33a460c8cab02ea0bfc0d88bb9004e04c468441b1983232ac64a817504de32f404b806716f22dec1478e8f1bb237c40ba8097051e00144278273001e38d418d8067042a211c3b187671bca1c5c6f187550ef601cc0ac81b1035a20e429f8449026a37ee42687fd0ad137c62d98df1026a33cc1198cf70b7a1e2c6764df1835a1d4c3ab82330f1a1e0c67b8ddd862a179c41c4dd9851e37fc42a426f851e025c018826f109d373e3e5884c9b97117c1bb84789b8f00fc03148578f3e0a3c08c809105ca071442b8c0704ca360e6c1824690af07141478d8310ad33f670b876e90af0934123831f04ca307208cc79f023233f47268c968e070474392411982321e7c0488703192a2ee442b8cab0252312c09882e519d2026c1478dc7041e0014684805902e21c4c6e1878304be397a6e3cce901361d9c6f287550ef606b472f817104be370a42bc19705fd1e2e25883aa8e071e7c147811901220b9403481c50e06371c5de8c9919621e2c3b78c4f0ec637347058713048e010c09888569b8f0a3c172876f1b131d9c3d1834c8e07071414782e51b122ef43b787631b9a382c389824704be37ac3818c4e9b130b940e2828f0ede1d8c6e68e0b0e260934123831f04be2ebc6f58c390e0704b475141198f3e02441728d870e061e7c04882e502323624655809f192a0a3c70a81170272312c0b98855035a07043a98757197a385c3c68783042a3a4c18a4d89851e00ec0e28d89191e027c715876e9b6f02a43994d89838a0a3c3b787631c160934123831f04be32c438281711c2a045c42a47038f3e024417287031b0f33f464b8ce7052e0c7c0e2824d1b071dc4183ce17041d0bfe17f8697060d1c0e01d870319d2373c7374d47842a380c1ce47038076373c3814d418d960c52381c79f1d1a31bc3818c988f3f02441728c9319a23334667831f052e1e7c60a826504921dcc3d18d068f3f324c6688ccd052e0c7c04882e5068e1e7c705824d001e3a5c71a4859832e319a42bc04f1bb1215604f8ddc90a70a346c3471b852e1c6a427c0651bf521260298dca908f014c6f84841807a018a37ec0550df91cce14b873290730a44154483785363982414c5e51b11207e6a28d40903b0f446c1405d809e017202cc04f00b1017e027805e80b7013c02d4061809e0182305c6d90c15181e36c86068c0b1b64302450d8db614320abc06702ad083e029820e849701a4125424780d2091a0acc06702b10576033815c873b01541ce407180ca01c21f0c06b07c10e6e02a839a874301541d0439f80aa0e7a0adc06702b5084e0298212842f014c10b421180a6084210ac0530429040e028810281ff014407f410180a20402039c06500e5205e2248d4685b31a9416c447f8d4611fa23ec6a308f911ee351847a849b01a412643e380d60f8a190c6dd0641144636d85108a1f1b6c28743258dba0c92191c6dd064511e63518478849301a412447e590821f92402c84110091f7e42087de902b213c41b47c5909e1f1200ac8390029202641c88088f1b20e43c6475b90721d6a395c8390e551ffe4238e528df7211c37d47a9908e205a3cdc7a90f351e263d487888ef31ea43bc474d8f521d323fec7ff0ff91fb63ff87ec8fc31ffc3f047d78ffe1f5a3e5c7ff0f951efe3ff87be8e971ffc3a5480f90522052403c829100d1f2641487c88f7b20a43de470190b21c02406c859101d200642c88008f4f1e9c40647f58f4e1fd23f1c7a70fc51fce3f9881e90171fcc40547918fe61e423afc7f30ebd1fc640e87f08f1f20743c74755903a1d5237fc8490dfd1eae42487aa8eb321243ac46e390ae1b8a426c8550dc520de42686e2906b214c3714691906e1a42419c8350d2120b641986908e0320b434840158e02005237fc6ff00291bee37d80149a1302640278e0e9a0f0c7c14b83468253013c04d8129005205cc707476f80a639a2392c0ab01fb014407e471f8db638ba35bc6b91b6d17e635b85f88e3b0da41d2470f808212fa1a5c4170dcd024608c834b19a233f464c8ce9051e019c0e281971962027c0488dc71839024667e81971962027c64c8ce9038a019c14780531cf22ef43c58c4f0086024408b8d8704be376403e870f02e220e43a981ac812302bc021809f038a0a3c0298115034a342438f825f1b8605c4098809f1cd6) (ReplayFast.packedGroup 6 0x334418f82970126013c033870b1c361ffc124825f055e110466d867519c610e4745444188563a2a141c03301222ed46498ccd088232a404c873f10a63344633802b005a00a465d8cd51892388c1418caf83121b9a633c09900b21c2c3888de90e761d540d781a318ce02ac72c81590a7a380a64bc5350dcd214e429870b00b2000c002873290a70c7c14b873b1c36325c007824c8e7f02640b881731c46312465d8043038600ac03e805904be1c343ac81ea888300cc0488ccd1926214c38c8bb50882061462480a900521ccc64b81c30e7e32ec709804504fe016402f8081013a336c209823119aa0f346704c97863e055a429c03301223334649817108821c660cc8cd088832ed47118cbb00560a5c18f8e510ee2384c02c809d19b611046248deb00863a9c14086e6888339443b8875b0056070c2204097852e0c7c75240919926333404b8ca9012230540198853012a05d40188269049701c438c8755035902460198c93199a025c654809119a200ec70a822f1976070c12580890142336c0d38cdf192e04e40a18ea718ce3374055849d01fe1cc4705824704be0d2c0404c97845e32ec01d8c49006a399408c424b845e092c65d4c6d8c6e3592125c24b18da312409c814318ce33740558e2d1c0531b60e180a9006a0b5c628c0cd189b1cb43af81ec849705c40b987051c46312412f8cbb0272050c0e18c6719ba02ac626808f1c0602ac24e856301fe1cc439c8e0b0fea092c0aa8544989b091c3b88df701fe12747014bbb81e203dc05982dc81230a5c18f8091182a05d404a8ea481230c7c14b8e1517760244624813918ce3a040558e34812302444294bbb863e0a5c0b881731ca231243b981390f463a04683488986b60e6a04bc199012d072e01781ca828318dc3734097999a324c0198cd1012e30540a08853845e32ea0a0c1c3036239fa04bcc9319a2333418f8033012e04f40a08c671d02312405580fd01221cc465d8de31c4605c40ab4097999a324c668831f032e0cc417f8e81111102460e18297015200d43998e99023100ce048809710a600cc5dd8131033232ba019c117199e00cc657812b10823132019c11719ce0a5470e803298371c1c4164853812e333c6738c970122361c0d18c6c8067306c73d8cff006635fc0318c4d007e32fc0e5c2690231033601a82d70199025e04880970396214c5dc8131033232aa429c2fb1956047c42942fb85f61e7e0cb8c6a8efb005c03142fb823635fc62541cb8396025c64a80910f3e32ac17d8bb90efa306401381751a111df6029828f00ce027c7428c6b18a233c4094877c98a3069467a842b1c791df604f877d02e206b46848757005a1e0c67582a508263a323bec07d00fe097c20982a519d61dfc016877c85f732ac64a828f05f621567558853834631aa24ccea306410bee04f87371bd21e0c3a782a5035a097c0b881750e0a306217ac2fb05ea1a7a220c2d703d904a60128043008a01646258cbd0e1a070416b875903d9025e0e581c50252099404b8498825302440948c070882045c0cc8e91026238545d74441839604a4603809108823142427c13900c5110604f8e01192201140e2806910a6097c42a8baf109e110461c484f8052213a42ac1c5013e01a4429825f051e1c140b8885519fb0bb462bc1a318c1314609480910332323a614c77105da33f2139c4b5075504a60e5809104e604a4614811f03462fea614c1a31cb91e162d38c28825309cc0e580910f0a3a6c098809f038a01a4094885304be1106021809f051e014c03e808102e206246ef81ad1a121d4c3ab802d1c26385c3c180611c120aa41c885b308820d2c68b8d6f1a4504a6741809f038a01a4029812910a6311c12f804500fa02040b88ddf1a12315c016841318a13a6e7308dff823e37fa730cd871bff068c5d44c5b9cc21dba3c2c03b1bfe09cc0e58ead18b63abc01d809f038a0a3c0298e150f0a04e412f80811bbe3a6c0d68e170eae38243c185b30552196c3228c831d421962757cd8703953ab613981cb02e21c1412f87849d570bb439241cd84d20732754c2b5064138be08e81c500a601643858de91bca1ffc37d8e591c120d6424b83991c5d072e64981cb19993a9e0c4841500fd3a8e3c9884a9d3b0d8474bc4ad07493a4e1b0838a9d2309cc6474e2d8ac612740d78e2d01fd3a3e25081029c531e6c3484c5b84e6072c0e281a90076316c12f8e288f0b027c3c24c5b813e126262bcc570856069c62d4e8d84be0202717c5b3075a308a139c27301221e7c7178e69824639a2714ce2900f93a0e04d828d04c20c5a729c5330dcd09ce0e581c500d238bc74182731822099404b885284e7045c72980971732371c60982731afe2fb2729c1c500d2394c7468b989ca7045c6e38e529d1b09944294e839c5e045c3cf8e15176139360cb8e4c9cf3105c0404e73882a361c7074e6f9b0e31ea735c6bf0de139a60d18c629cc31d9c3c783129cbb361c5fd4e53838a01a4700885304ca304a726cd87175138be0e580910f3e38ae0d18e279b0e318a63bc3a718ed383e1a58c7a9b0f0bb43cec76f1bae1c923c2c1c5093301a4429431d8fc220ca178c6cf0a7e14320e5c79f1952027c0e58bb505e2027c0988e01197601143c2825f109e00b466a879d0262027c14681ad0ea61d5c3c182a90cb60c747098060863b))) (q (q (ReplayFast.packedGroup 6 0x33d46558243019a38b46258cf30286018a121cbb9033232ac0d381730486312c15682811c2a19640a186eb0c3635d41d541af8a720e52052c09719d200cc5dc8c9501220294174829b0382083c3b38d7d1c6231ac3c7831305ae04e609c8c4a828302a406640a5845e32f204bc0910066025c0528141035e301c0138b6d16d60d0c14a81c500b21c2c6f28e1b0ede09341238339056e0c8c1368ea2835f05040d7870b1c9e01640308c91004a00b413f80811936104c64e83d30462328a0d7cde519fa1dba0a0c1410332071414a8391048e068c14a825f0a7e1c2c6f28e090e221d54386871700a601a43ff8e5d0ee61d4401381750e3606bc03982af087a08c473786751b0e32042dc8c828a7f0164030853f005a009c60f8e5d0f0a0f041ea8c23184e0d8425883a48ea30a54034802b04d22fec60880ab1c5d14fe7278059004e304a0a0c199052a1d6c38581a3038a386c123825f1bd21dcc0a087510a7d05060a082ae8ee73a1463141418086370c0c4814101011d6e727805900c20094016875b1c4609fc11880810a721dcc6f88d1a8ee70f4c0d182951d0a383a3adc1a30e35029604b80a501221d6c64c8c07004e01643858de518cd1d6e64c875b191e0a540e282e90ede1d8c3b38dcd1c161d543898247035a016412f8171004a01f23adcc99052a0714174876f0ec637347058713048e016412f80291d29115e35f85530de90c5e0c386e6814b00cc0488097062e0a540e2806900a602941c8824d063e307401380590e161c343888de50ffe1c5c3aa8e09032e32c40ba8073035e0fd42af843d1a0a115c33a86771a1a16e46854391852a01a402987711c16384c70b8e3300b20184704802d004e0e442d98c1f1ade308a052c0330122025c3ad8317052a02940cb8cb10ea2313c021807d02e20a540348053035a34243a9874f005a384c70b87ff1a02018470483910b6635bc681475d8c62186a3adc295038a01a4029831f10a609340b887711c16388c7098e171c66393c02c80611c1200b41c885b3198635bc66246198c62359218bc295038a1864637831f10a609340b887711c26393c02c8c65004e0c5a30cc2951d090c5e7118bfa814b097c13f83171981025e0488033012e02945d7861918ad1cbe21c842b194a19d464e472b85da03f230cc29500d2014c30c8199191e0bb43b787671b9a35f43aa8e1f020206bc2a081a7194118660b88619180e0bb43954619852a0714382825f1852091a052ce61014a068c0cc82950c32073439747578b2616a2397c22f0e37361c632461982ea389a29fceab185902960cc81a3014909be31686530c3104e601e884e814b397414a81c500d2014c0528d8718c6069c63f81391c3e39dc71b87f30eaa091c0d7825f0aca0abc737865b0cea192c6414139834e31fc21c842b190639bc33a845908aa14c470740a580760a540e2806900a605c4121807f04be0a040d382471c1638cc6c38c7f085609bc737409781220a54019809719322ebc0528c8f0e36301c3978c610a7e07140b8817b187200f40578139045e03bc64882cd05d200c413481e706261e3c3ae472f85e61c6c603872b84d60a540e282691b051c6e0528c8f052a33440b8853f85d206b43ab82f18f4a0d32052c295014a05c40ad8c07039a09ae1178c9082b7056c124c19718c1056e1748185187202b605380fd0e6e37343b740a5852a07146688c07045e32441348ccc812f024414a81c500d2014c01982490882029404b8b5516ae2ef45d8831f0e661c6c397824d015a09ac13681af0ee6382c6f38e3310960bc40ad4097852a07345b98295039a08bc04b8ca6814b01b414a81c502e205d43ba8bb1196200f418f824d0ee237dc3ad8e3118c6029409c822f01de329c166803104d2079a220ccd5052a071418f824d0ee2385c0cb84408493024414a81c500d2014c1248cdd0e562ef45d8831f1c721cbc1268ba9035e1dcc7058de71c66056c29f81a517a11cae3958c1d012e3042395c091006600ec66f884f1b9200ec14a81c5189e02a43958e65048d1cae395877099bf37246c38c6e99bb02446e48cd59b0e065c6374cbf81521cae39580cd16e708bc6604283863e32fc126424981220a540e28b7304922ef418f8e0d0499092614a81c5049205c414a81c50e0a00ec12f82470ee237dc66a8cb102e6313c427828299ab05c4668c70504be333e0e28295199b091c65fc7711c2e319e174876e96e705c40488295038a2dcc5de831f049a1dc46fb8e31032e2ea25b9c091052a07145b98c1d063e09343b88df71c622dd60cb8bfa96e70a540e287050e7f097c12387711bee385c0cb828308833a043b742839d5631ba124cc1d0eea0c7c01e824d0ee237dc718884f17f5090e0b8870500fa2ec40218173174902460198c93199a02445da8283182a09242208c6719521cfc14c8ce30126009c5ba8b7300b21c2c38687110e761c5c3aa8071035e097c135826d04860abc0ab815b109619d405686cf19b61594286473f992602445da8283182a0924220809318ce32a4013804f00ce1cfc385870d0e221ffc38b875500e606bc1fa855f087a114c66d4c678332092239fc093004e0162220c175033232a2124c091176a0a0c60a8093199a324c6688853192633340488bb50506305404980270066092402c415d8a120572124c1751952) (ReplayFast.packedGroup 6 0x5040ac8131191d05660a08031002a056400a8027006205040988dc91961056e2d0876082b304c473441418062009c00a80330282056c64e8199032e066c64c8c61194204940ac8c9f0e5e39120adc15b033232620adc19b194210ac1248159852a014c03482f31c3105060cc8015004e00c40cb8dc9024631ba08ccdeb030a010c140827f00fe325c5dd40a5824604b46164031804e005401880a5175e033e5d88dff012102b629b86e681532ec40958ba4814b00cc0138015022e21040528c8f025630e2052c22f052a38743ba8097039a311c0958ca6812f2fb40958c108063009c00a8033006235fc5d78295038a014c0348199032e066c5de8ba917a20c7c05582f31c7e3752018c031175e06640484031806230e408d824881230a540524031845e38740cc82950271009e00a8027176a00c40988ca880e70db41b5869e8063009c5da801502462162013c015022e210400a8c49004e04ac6544027806600541178cbb1892324c0e18e1d182a06c438c4015806602440138089002a00c45dc8099013a024c6558cf1183232540398097197901ce0cc81c119d21e7c01ac2f31c62375c1074031802a009c0438089012200cc0188cab006a02846788095183200ec1234035995632545bc8b7b00a6312c11780a902e632f40e0803502820b5c393872d0e76379437d875f0e46056423181c1041e08442c781e7056e0ce417482ef1c520c82018cd7f0332005464a80311832312c0138089012200cc674817905d201ca018cd7f006602440138015192a02240cc8ce905d2312c018817100e708bc65e81c10282083c6f287268063065c711870518d632f412f8e31038200d416b81e70ebe1cda00ac027012200cc0188099013a024c00a8c8f193a301c0398c390086091a039c199193201cc12440979c4601140c3824280e70bcc0564015804e00c404980990112024400a80731821020e3f8854880e71d940cc8c1c802b009c018809d013202440198015008601cc0418247196d020e0218185034601fc7398e6e80e700540138031013202440e2808900e60a0c6584073838a1cfc6f54015804e00c4048801501320664715405788360e2a00ac0270062026404881c5010e022402980571962310c18f80a9005209343b88e131c2e00541ac805f1c120e3c2d983a71965015e0138031013a0224048803300e6025c05487650052071402b804519820b5c08c825f019e020c20a834a80af00a40e280570462330416b811904be01f4067c17118a1015e0e4805704760c5c7114097838a0a0c6274073838a0a0c6824031804e0224048803300622ebc0398c07012a323c0ad8d7f187101ce0398c990076025c0cc8c8f0142091c64e409780e632640cc822f192230e401a80890232097c04b407380e6301c1178c9104d2333a039c0cf00e6323c0508c9d19a2062401e824282b7072c13540cf987208bc64882e905ae316a039c15b19a100c60138091006600c40398275019e2e6404a8e4d1761033e01e8199109e033a13ac0731cc2010c42781990086389c0508e6f048f3a9c121c6e703930a0473c41299822072c65340cf9cba0254713407380e63982066c7e50fd21432039c199034601ca04bc03b1c9101ce0e280870112014c117871b00e608d46c38c2d1902050405480350e4e379437d8e0906b216cc2de8c7680e7361c0394031804e024466e8031019a0722018c031012207140138089012e010c0668d87109e31ba066c1c501120a0a018c091038a009c0438089006600c4067812904861d946278cb101520284682822f198200ec0e28053006a0464066825f0e4e02046f286fb082638241ac8d010b660e9c1ad8d028487071c05487330393307404a8cb0838f310c04a8bec825302440e28033004e022401880cf025208bc09cc765189e30740e58cc08253071401d8dc9189e32fc3b8824704be1c1404081871b0e31bc09e822f19820b8c16b87691105033e5de8db7174900c622081c5050600c2052c1c5012f0a0c5de407398c605cc6164031989e05cc6584027812e00cc048803100e632540528c19004e033a052c139189632540948189014a393c02c8cbd005a37c467541298272312c64a81291c4601f403f8cbd04be0a040e0802b1c9e1c2c3868de90eb23aac0f38c6b059a02bc64b80f482af117c2864139992a00a4067c059014b1c2c6f4885480e700c404b8c95012200cc674829b05d2029465e8073046233da039cce905360ba40528e8518d62de415080cf189604e460c802700b21c2c386873b1bca1c5c107800f038e01c40ab815900e60c6c6ad41c782ea065c655413985360ba40528cbd04fe388c6f58171195634240d68005060e1d4a067c29b05d2029465e8e8518d62de45bd82a1015200a402c870b0e1a1cec6f287170e52083c10a81c9038e16ec09c8c1902f201cc0ab815900e2033c315831b08be09d43bc86908273388c0b881971a1232aa052c1c11c9e37441074031812e024401980a5177232541218c19045e32f41c88c6b027200c40e082d702f231340a04391845e32f401881c1046a33dc033805301560bb475587310e6e1bfc6e68359042616cc2de83a719d9090e64a81a3048509b615c82dc84872ee411a8cf7045e32f40e0803b18d602ac1768eab0e621cdc3948dcd041e084c14e85b30b7a33e467681a70332)) (q (ReplayFast.packedGroup 6 0x1a642494c8d87723232384c7090d991efe3df83d69a0b1c2423c47b381360a3c3ff87b30e16000c02c4d03877a0f245df4d019a02344c1ea8d149a030f2c1e68d2e99ff0ed41e083bf1a4133f61df83bb078234e267cc2951c111f0636387c0979f2f341d88bc6973718e437343fd979e0ff45cd4ccd82ce333267bccf707a20f4c6974cf79a520f546954c8d87662f0a607c5910b55301634c869309791efe3df88448bc30a6c73145dd8bc21a4c2ee4bad8a6a1bea5d1cba3191a05e46074ba382f605cc602451b8a36103c0c54ba187ce18525cac2f305362dca5c9cb9317462e440ba8ba097272e4c5ca817917592e4e0bd8173172533d631b862d07d906260098005031133ce31a85a8992f18dc64b4ced8d6a1b42675c45d08f1040e10b8dd7020533a635d86d099cf14b43734cdf8c7a081466ec74905b9335635a8dc0863b1abc18e8db08fef11746d885690fb61fda668c1c10f621edc3ac8dcd101607b4109830d0be1001e38887b507760e6c003805a8c27184430985d8999f0a3c42446fd8dfa0842666c2c1065d33161ad83b107351f0e0e0829d04211eb63d687c29987103c660c36307d532fe36086f2869f0a7c1a74cbd8156040a65dc0511c3d32de1c480490b5d32ce566865715a132c61b883ec98c713bc614819718c532ae0db8c9a8fd7203c3f54c7d80de0d0463e4ca98caa329e35e86f0994b1aa43664ca38c561002650c465193f1b1c34f4c9d821e1b1c64c4c9b8a66161264cc46d0a3a1dc42604c918682324264ac6e5031e0634021808099270f9c212475b8b5616a4026875a992318ac0378c8f906a1f242034c898d8e12da641c2bf01b60b82640cdcf102d31fe321858d0c0931f60c1874708f931de023808498eb03041714c6f854219921cac535072931ae358858d1abd31a635e8dbc84d31ad41344bfd888e198a5fccc6917fa0fdc5fc4c6987f20ff463a4c67889237ea632c74110a51b4e27f86d298c711942a986bf0975318641987d708f1316e23d87d710653166072871898af194433d4c518c820d0c3794c4f8d360b72626c0c10e31312e29784ef0df531261ef8604988f0f7c2864c4388be11ea61ec7890fb130e629d86f4986720d438386628f2f203c3cb4c1f8636181a24cc6dd06721262605c46d0ab21492600cc01183e30f40bc8c0a980330046444c2d8c4e2132614c5530b05309e384847a871f0e3c4284c238e8211e2600cc3302f6300260fc17302ea2f9a60ec04701011f060878465091a35bc25e44998c4a091424c41db83b6077434f43e38fce1fe42b543a1885e0d7c1d087c107c5306605587b2982b0fb41f9852b01ed304e03584310ffd304614d8e06980f0384171427984f22f460e88254977b14cc27784651b5d2ee61fc83f717d12ed63838842823304641cd412597e204945ec4bb18bae08825d7c7fd10992ea63188616814f029c0558bda8f6701443d94ba5809a008a5bdc59b0d8a1a7a5bcc4370b6e0e725bac4ad07552dce6fc810096db0ca412a41c9839206025b5c28101012d5e29c807b03252d5622a8584910713ec36b48598a661dba42ac2eb18d1214e22e84c508f5213e29786e68f3f14bc24647858d7609a207bc46d0a3d03ce07b801701e51de610282dc8eeb119c24647738a5a0a0a3b8c369074d1dbe31e86e68ecb18d433e4761906a1c1c335475b86c60e2a3a8c6d50d2616aa2fec5fd0dad1d2634d85ae8e831f5c42646b98d721b4a39fc52908ce123a399c7d108f11cc623384928e5f0814170472d85760b82394c20505c51c9e08787238d8e130238dc6c70605124623284908e3307fc171470d9ab209da37fc6990b5616a4026836507151bee232848e8ddb0ae41704691870616ba306c6c7021e0c0a2ddc5930c29163e29583e70a3914fe296841488c71d2c42644418ff215a221ec6c7021e13cc25d441582ce147a1c8c59700450e3e3e9847a86db08146bd434b83ee09b218fc4490c4e100a048c59701210c6e406884a862f119c28e43078a4e1b9a17dc5310ed10bbe29882838c6a1b9a13ac0c9030109ae32c860d0dcd09a62fe86d0849b0c943c987448493212c15a87930649091e71086cc839b0ad4192406580d601940e6424381d60b8a0f3c83f10250736224840283971bb419741c98f921d220e3c0530f6e38146e68e07001608420e2c52b0a45070e403882c8363011c03f4189873a1ebc02e418785220d1a0a0c02d01360f3402e41398b321852094c2910e8104663d7805a819f00ec03f40a98cea1962052c63f0849025e17580fc81231654011403385e603f2018c46d0a4e153428e40278c5e3a7a00ac015004e00c45dc8033026232aa019c0311772048c3cf4031822e0bec655812b1082312a013c0150066009c01880910132024c04b8c8f0246372463181a31961025e08b80970232048c5ba4097832e0292048c031002a045c0488097175e323c04a8e15180d025e0488031004e00540198097019e005408b8840812f0a54054822f022e018c01d81c7012e02540944091812204e46bf8bae8273061c048c027052a00540198091175e30e4117812f1922327c0e58c07007612fa048c027002a00cc0488197028102460cc8295012208bc25f803b0271061e01381991afe02420acc49d020505060a08c59023631f20a0c12f024e30b2018c0150062) (ReplayFast.packedGroup 6 0x22aa278c15f1ea10cb629b832d08ce059c2498f5101be3674502432d865a14dc2fa8efb091a124c06f81a51e6e06bc7a0853b0d4a13c41858cd5119913c651c8a331476286c2788d6308c228b277dc5f5034e3bf22fac32d0a6e0a0c5648efb19da17d432c4d9d8616228a196c537065a367424980df034a3d5479bc2c106a61b0479b83089b3b36747ac4efd8d3a06841974d9d8d3a1a541a98efc865b14dc7b8849301be3d541608eb306a61b041968d9d0d3d3dc67ac83531e193dbe42586cf1aa53db61c18f6b86c60fb27aac30d1ea93da616385970d3d3d163528b4b162e25fc57d83df067a111c6e78ca29a6714f4699496b8a6e3d12220c53d088235224b4c9690c461894310896a9ecf11242228af4930f261c312862113153d967b286230c4a25b27b2c9890c562c7a7b1c6250c4224da7b0c6c5043a16442fb85da9ebf1a5424086d49ebb1194278848c9eb72b247acc30d1409087e10f8f57874a177a7aac31111253d1627c8f449ea701b40c84f5185820d4c1974f4f85820d4c1964f138db63c4a7a6c2c106a61b0477e4b1d889201bc201498796a618a44c4496992d22c7431589869e970d8c1f849698c4e18a44b447e989461f7c3f44f498d52091a7a3c311114d3d1606f84949e870cf44a94f41867a254279fc33d11bd3cf606f85049dfb3bf41964f3b867a256279cc53705053cde6e1832c9e6b095c1994f33861a0c444454f3185823282123c6a1048d3cbe1e783c9077a3442796c5ff0b613cae2cb81f30b553ca629482829e4f1b0c34f4f25861e2632791c4c3091d07460e882569e4318944ba4f1f855a0a2a78ec45f1e37117459b4eed9dda238278cc33f067a236278bc0c708f507462cb81d09e2b162c2d44f1388be308a499c30d126524c618689309dd308747744af389b62bca0c1c06f03053bfe2988efe9c6712845f944158dca10547194f119ada2f82787c16d06aa147c786c6950de93c2e18689269e13210c40385c29e0f0acc358870093271aa44c943918b6216ac1c38390936b13944da4f058bfe19f2632c6a3141228043128c6498471a8c6114f0388da1b1c08784ba9e03113c2c24eff889e160277ecdc31c453bee35a86f09df301140424ef78d2e1b4277ac45d08f53bce186892a9de317fc33c4eef8c4a188c48e440580de1012776c34112353bae19e894a9dd31b14711470d80de1c32773c06f109a1f2c2024ee58bfe16a2771c38b0b5d3b86022807e9dbf2aac76ecebf134537b61568dec9db701b41444ed9861a27f2644c7231912043c28345f38b2217cc2d54ed786a63b5636086f48e831d0423f4ed386d20fb2714ce290de93b46199819f06593b3e35f869e9d9b0c444514ecb98fe079c7534d959b2a1b32763cec7133d3b260ca85829d8f0cdc52147998f320c92762c33714a511063f384409d870cdc52a4ec18622227275fc30d13fd3af618888a89d770c444504eb9861a280a75bc46f00453ad60fd85ae9d670d4c36086f89d631af42f14e5786e2395a757c40d0dcd3ab627a84b69d4f179c6524af989b6137c57c4ea58d321a4c25b4ea38bda1b3274dc5911d353a860ce83029d3f0c345054e9b8bee176274cc33f1201118e23181829d2b18040fd85b09cd31ac47344e9186a20c0a746c33f11fd3a2e14d8e8695bf133c2728ade9d0b008c164882988e21a7a40ec82910393a0e34b832e9d0308cc33e481389b611fa0e6c33703991f961c985c28c171f94409860a83a307442d744a581f2129273fc8450d9939e63eb88451b6539ce1c38207840e16ba737c91901922cd2734c7e51025399635086a313a9398619f88f896e701445b94e5d93320cec4704e5193460cfc47a4e4d83ae0972724c6b50de938fe26c84db098a2bc2124c3370dba092271ec337067e23a2126c2b5049a060271cc30d141137ae26c84db1385001e04e80069823014c60847c189e61f0201ac29b006934063558dea99ef10ec67b417f867605fa646c3c1191933fe67f8d00992714ac64940658c4e019271bc09f1071389e2948e2698ff188463f45bb8c5e16ea6cec60f1b3938d671a8080882b0fbc1f6802106de105412d4e358032095a0c4c5c1031138ce37281671c5f147c34e83329c5b11242b44e2b8d4a1b7419b88349c531a5c19647c78d9a20fc3e34e2782ce3742711c2c1060138862fa8cec8e431c84000800d0231387634d85de9c37164c31785aa9c3304742f0405b9ba6016a707c69d0609383615d832e9c17098472f46fd8c2219620c4c1890df938260e0820e9c071afc2368559096d38062ac80f69bff012407a4df9948e0cec47a4df1867623da6f5c4c908ba129a6f3c33f068224925cfc52f091d04be0978b9e99ef0eec68d48b59172179c45a482999ee20a267ec99f0622226240eccf717aa20745eb4cf799fa33da6f1cdd7020137560e0829b041d3746233851e8b3b16740114dc98b920e9a6e1c1d704ad3706098809900b136f601c83c506f536de0e7822083db070410781ed0eb21d8a617c04700f92e9e5d38123185d36be26584d109ae2cb26c3c5350925360e22f84789aeb20f422f87329adb07046674baf975e15ba2bcc5790dcd092e04a824a88ef11dc34f4d5b894203fa6acc4091ada1cfc1c54d1b9a360f1c1e68d2a9a3734441e98d149a2f14ac2114d0d8a6e1bea685c5a91a13)))) (q (q (q (ReplayFast.packedGroup 6 0x100e1ef8c7e831b33540c642718b8a07464008820831b06344d882711252059c0d78773031a26ec29689711c023d444c789a309b6074429d89af1342112420185690bca26943fc845d0fa211ec23c80c106ea2cfc0c880450b5907460b3852d0a3e148434e841503a125c64d4818d8d4a09c40d789290ee6059c296818d1eca3cec4b88e0115562b545698a9d156e1b6422484c5102a1fe40b3852d175e15a40d4853b031e38d47174971831a2b220e8c1d10665063649481670a5a06bc1388e0105063d444b88ebf031a0cf4785418d89b625a43528e9f1db211241868e390db22ebc0d4818d124e030463249719252059c4b84a1d8d561c246c849df86ee36424dfc5910b5925c67a88f588be718d42f949318c6a16c2494c929035e09c44d489b512e2269c19689a1133e117c49883df135925c64948271134524a67a681af125124ce29d850c925309c450e893312e21b8419e892912f626244b689611373117c1ef893589b224c61bb8445137124a619e893109b60cf43708ef3061a117c494893506ee11141ef89b988f210044bec7c90fa925c61388a1d126625c45608f65153a25f426c8a8e92fb3c4c1bb8a8e92e33ae476c89bf09b63c4c186837713f524ce4998b1512fa1a944b88b1715f626e45a08b4913be0ddc6b18f370a7632a24b8cb1512fa25c250ec2711d7e2aaa4dfc30d137e18ac3118934937f2874312892a92670cf4499897e92e326fc352884d0fae0c3450d8a131b9628ca490c9210c56188c4b84921960e18944b1432d9dde0cb44904b3f810206420e8c1d104ae2c9600c802107152c5636d86d9167d12ce259869e95bf1a1c6114a9589be3c4a4bec97d0c4618944b3497d962a18ac4be4a2d8bfe08042d84a2786fe16ba501cf3b1361275e4eb85a493df136c26f84e3116527a6314824693cf1ab43548a2693cb165c0f985ae93bf3bec3528a3b12fe2d1c4dc8b4905660cf463549d789ba138457d49c99476136450c49bf861a136c4c849bb8d36165c79a49b393662a8a4dccb4108be2cb24dac9b5138627a426c89d4936b26e46f589b4937326ec26f89d0936713945404991944a137c50947c799fa2a3a2d2c8cd1172136446144419b3a21f2185c4411c7e2b7c18544f1888238fc45888c31b5e2ca2220c5a509e211022fac18d033a05222d2cb25165a134c57144f18992137c576444195f6131c59c430b9652133457442718a6e0c2c7ae8270861734cc138838907022a5413883830a6e1694141830b06ea25a43e384f1134211044d9899113e2278c2fa89da932311047a6898f137226423e3c9dd13ae27244f289e913ce26ec50183df0d56134c22387c70801169629b85a4937326fc2f689b89367112422589b293b314dc06f8881983a064243fc6a1102913c627884e5099a276a278c9c3099e26da138ccd504e111064ec89cd13c227bc4e083df088a1102138cd330a6e09c42338e270ab23cf2201c6cd108a1ff42b48449135d09c629b8283061613c40d7887f08ca369c24684c3110226c41388efd0bda33f2138c9df12d226bc4c686ad134e1b34123883d108626b43e28707134211241ef866b080609c448d487f861621fc51649918d9a20f44d687e7134a269c6a483df134122064f48991061e220243fc5370986125406f887f13d2276c2688886945b14dc141830b035e13c451689a89ebf16343218606945b3d7c4f889e3138627cc4e78a2d13b53d7e4c789af135a26e47af8dba93bf1b6c36c89de931f1ab4355898e9ebf269429e89a69e7b123479e84929e8b17b42f489ec9a670aec07582de937326cc4db8d3313713bf6442830f132921fe43f888109ae275a43fc4e9099e21fa4dec5ed137926fe4f785ed137d280e4dd85ed13cd272e282848c865b18ac4e5430b8a6e0cb418585a588ce059c7b6852286170cb41c483810a6e0c2c35a86e70b4a3d7c501430b865a0e241c0830b152b119435f8a039ed23d12185ca9514060cb41c18537050613c41854ca39c920cba185c81f06152a56196838306ea14dc1418a94940714dc141832d070625a41ba86a51b4e28e440f8a9514063cec5608ad315aa3bf454e4a0385063d345014a9592d21a947a08a39158a2ae454a8ac712a22a1c42683df088e1f2c6514f5d8dce169467648b189d2133c27288b09eab11947674f459c92008c0b18f34918b231426b84eb15d9231645984d311893cde7a28b409dfb0f7c6404e49858e0b24011432d8a6e0cb423381670926037c66a8f511b3925ae35686ab14010cb629b84f1065a369c7ae8d9c865b33544b581af09e20cb429b82830926037c77e496b835e25ac29d84f1065a14dc141845b1c923514501c30d140539263528f3b15a62b046b18a9c92d725ac1aa8e4892d714dc4b5849301be13c46ce4efd891a130c185cf330616280a6cecf33061628324b5ccd512d606bc232845b09e20cb43528efd1e760c2c6ce4efd89e225ac7994a03940627f45008a0b141234ce22485f492d711a40d783f10a6e0a0c4b484650d3a116c278832d0d4a25ac2288f3702a234cc79d8efb10961b3c77e4d33861a38e44fd8a0313fa2804505844b07be34ca79bc0df0a6e064479a801901013bf65698ac11aa61c7c5874efb8db61b645a14d9d946a28c45108a3f0a7a358a51cc6db0db22af2516c44b0beb0f7c220430b8616) (ReplayFast.packedGroup 6 0xa34154412b85ae04ac0bd886e822b1df408a4cd186d20eb20e3c5bd19a20e72009c1c7073a00340098848a00f227c0d588f6885b10e421685689fdf18bc7f750058bce171a7fac5911fe9193e21c864e9c2b385411b50038a4e153c28f5001815e04527ffc9fd061a26827fec10f02993fee07282e28ad714f42b545df8bbe22bc6d74ef783fe3bdc16e4ff983fe18d46274d719f26008c06982de8bbf166c1d185de86cf18d40ff8f2b1ae216ac17083670096034c0114cb18d3232c42914ff78d3a1a5c25d45c38d2e0b720e1c1c30b85357e22e8d5e8f7f1efc3664ff58bee16aa7f9cd4b04713dce2ac8f729cb7013c72d4ff1886a33121afc42f06be0e6a0eec25904aa077430a4fef8b26185a7f6c6530cf537463298616990314a46e847bb8fa21eea29fc6271901072e34b869502ce072c29f4feb87b61852191c2b5066e0c8a7f4c62f0dcd3f9e1da8d1e9fcb14a43734fe3819211fa7dbc2b91b7d33a63008ce8984f309c3664f198ca616ea776ce991361029603d80a489f314dc27c4a2d8c6a28b274acf191dd939ce31f8e729bdf18f474a46918c761a42649c6311925327e2938fb698d714b464f47758a521dd2631c52f18c52e5636c8c6a9073014c5ca442180a237ba20fc4210dca107a08cc2e91ba900461488e1f0f0620e2003c7670e22016400282108007047400383bb1afa3964008800302313f860338c189fbf113c32883ec9e2b149c78a4fdd8096363c0784fdb840a0a2a634cca9034e31a27ecc04b07153f5e31a85ff0b553f5627b8b9e9e9f1b7419d88148e8f179c7a7417f88be031423d874702fd3c562a785849abf21443e9847b18460b441ba8f151abd3f4e7e98b530c4e2c7a7e9c6210c462c827e8c0470096062a7e7c1ff189d3e8e67f8bc51f462f5a7e6c111074e12f27e5c5eb1f930c444d54829915e20a27e3c10706093f1631a838714593ee62ca83810b513d6e7dc8aaa9b6b3d6c4d44d9d8b6216ac2ca838a888336d46ce84409f8718d41c48a2c9f831a6c34983029f7f08640ef4fbd88be11f24e4c6c50bbd26464c889c8968f0e245a34fa19f42008a6e7c5971b9d328e0118163194527761608dae92e31b1c4b849d193a2360c4ee4fbb84ba0a22104c4991675035e10480d69f732a3c2638ab6849309141244b239646132426f8a829f6f153407b4fb58c6a394a7d9c38108d2124a771c62b0c4a2a626e7c6351dc524d6222893508021a346e74f6f834e0cba79ac5dd1e6a1c7264fc1651edd2eae2368c9e974f01342d4412d93f60c3c44c411b974e04b408d8baa9f630d8c0114faf87e216541b185ae9dc700640108ee29f5b0ddc57d4ea9866e3aa27d5c9f112490dbe1b783ea9f531a7416f4a13860a068c1804991932213945094e658d4a39927d3c4a118313e961f485ba9f470ecc5e54fa18a5a11d40b283ed0a453c6e71a8f1b16553e7e32885ba9427283c50984db1431035e0fa8f9301ad3e763628f9b915e1a7a7ccc3611f25231615a8498916322c44624f97860a02ec34f49f1933a09144f840d781ae0b7a414c6c71051313e62785aa9f2b16ac34d85950b2e0b8406b80229f270af415f8022968f0e045a348af858622ba2a1c0470a853e4608481469ee711b47b94f8f90f21692457c2c5004513a67c788af09d22b8a7c7c4e309b622ca3d9c0530f653e363438478968f03ac7c549d7888a15ba2d2c9d70b4a2d1c5964f8b99060b8415e80229373188c4dc44cb92b6132a7c4c6c708e20b1434f4f878a6e353c01180d9091d224644684d311210bfe08782fe9f0b03741714f838a0e1c9c27e4f818d4a09224e4c9c914553dfe4d98a8f1556136456449b39366137c26d8a869efb111c69d4f7b8c4e3c4a390c0550e410e8628583a09ef31bbc7b841618a5a05842914f7782261c8a7bac62714b102ce05980b50d3d029629c80a49ee714b428e4f71834a0bfa05cc0b909793d662228f589edf11d428f4f6d8aaa044c2604f4f8c4e091a717c5930c66094430b8f4f02ce14b471786ef06613d3e0d78f4e9ebb112c7b38ad89eb30ddc26c8d1c9e9f164c31982510c360fac1b18eb49e8309447a74f3b8c66394a4adc95b0992256c271889e9e6f11cc1f64f3389a6267a4adca9f09ae2272265cf33156e132c455487992b6137c271887892b7256c275887a96472a042698a9e95d72c8c26f84c915d52c8e59184d315c13cd636185da9e672ca446184d515d13c9625e81a5096d3c2e19e89469dfb3ccc220c6c91e4a1102779ce5303193bbe0dd85889db30d841d44e399c7226b2556c45f08ba2ab275fc55319513ae627a8e9f837630a271fc6430fc938d622f84611651354e29b848e8fd71fac6a94e278db23dba2cec6c30d3e166c2ce4deb86fa124a442c30f110936d66ce89b09b5f1b1c6da4dab88de166c7934b7b88de2dea287cc390a1d20ce75c89a68d671acc15988329b373d044d443e389a20f8c6a44d6388922eba27cc0df09f2123a369c6b50da534ce3f586049a330f7c2004c6580e60eb2610c3771a3a34641fc8c20983b111c2004b4789ce2ba258ac3931a5d0636583818c904320842b44b07857636fa519c46f1d9d26ee1ba898f83fe16b24b8c46f0d3d24a6073820905c120ae1bb844509b236ac6c148218ffa20aa400c449088a2b9a2e2c4610a7a366a20ac3771845)) (q (ReplayFast.packedGroup 6 0x2f6421a82f319ad071e0e38bea877b040c5fa8e7b0d962f8409e8bd905da130c36b854917d616f41de849f15fa28645788e1d1b5d15260e38be08a2f0f2436585f08207145c5f5819902062f9a28bc1c70a2d040e116810317c113b67048bde807300e427685488f431dc45f644bf80e60e9a0a2c291028a2e4404d812305e30bc46fe4145828a018c00d84bf0f420e7a25fcdf7097e1c5624b83a4897f32f40808bdb023e06545ee434d85360d321cfc2910699085e24f81270201071e0cc8be7032e0a6c0cd819517b22fcc5ed82f3014e0564178873682b332f40ac849717e212fc00d83a4820708cc5ef81190ece35f41748195032e071c1cf8bda80170144179800b1c0e384470b800f042d002e004800b020517be22c8bee8b6f12843778bf2873f32f45ec439b85221ffa14bc3c1073a1ebc030406980d20a5c703435f8e3a2fb20c4c41b1749020e02a842700d602840c483b701062fc45f9823517ca0e6c7038e17073d06260508055084e01ac11a8be50736381c2138e0506be028402a806b073606245f98565094239dc5ec87f1033a2f6c2858546831306241198bde8313385c0c4439f884e01ac1198bdf0b6e0e7c5f545b796ea16cc2e68f10873f08cc5ef8189845a06245f08bf702321bbc5f3439b851e145a041c5b717ba159403583b917ea08d45f280a108520154119822d17be2f840e0828f199e39dc1c9808286b3069c71940a38e2a2f84093839b01460224047828d05220a4c0808be317ce2fdc6be81d70e22393c5c8835917de0edc1af839f17da16cc308822106a639321cdc5ef0f69028e38a8be1024e028c5c8809b1c9e1c2c6f481008147049c3d58429076e028c1cd800d16e51eae0938bef06b210d40808bf30e6e069c3d2834d17cd0d662618cc517d201041168bf5077a0d7c1cd8bed06b2356238ac127051e0bb46f18e088bdf35f40804561801e083a28bc22d17c100e61ad85b7085200e41cd81c7832e2f640cd8e32807300e41ad87b10f5636f41fa87b90e2a1edc40585b70ac22e440e38be50cc2145c2f74561813a017228bce050852015405185170332381c1488be6838f13b45f8870f17d20d6c2db8429045e2f7c01c81c704522f82276c5b713de202440d8397032e2f640cd8bf30ac21f0c39c86cb024e1f8c276481b8b6e10a440d839e93df16dc21488090736206e24f8819832e2f62404c7b51afa1f0e0cd8199032e2fcc5f3819517b2029c1758e8e8bf3066c5f945b787760edc1d78b910a932fc43878be8831315240c445178b66019c5ed806b17da01a45f185f90b7a2fdc5f086110dfa0fbc6e1851717350a9e2db8be907660a9c5bc471382160c0a32fc22f17bd192e5ec81251cc506260c48b90854f0a9c3db45f98cbe0a4c2db84290bf2206432645f98cbe16dc1dc88090bdd0a9e40585ee83130a4c05183bb03122f8432f8429044e2f7c015805d0e161c4c3d48783054e097c1308be31b86180c32545498526197c051822d04662f845ef85c10f86385c3bf82a8896b2fdc1d283a7092e12d425885b317e62fc421c81a317ce0a7c326881b0fe215242af856308b2114c5ee85f9175a04f42d2499993322f141dd8d1c93330ebc1da8bd291831b6453945a58b4a13a627489ef09d61394460491f913626841888a9c91bb119481248d78c720ab481b487ba0ae0ce44cc48759b6e08fa436caab120203244d840c790da21d446e80c711ad21d606180c5123d21b643d886d019221d282cc5d70755415e19e8337127529ce36d86dd14e5415629c841ca0a70474080505188721ffa07ac04b01e9413e0dc8586a09b06e42c1504b8d3e0c9c30d504987760ebc5e34513878a34a2206c40d0a263302713c6231c4d3c9e2328f26a08f11242b74de188ba132423d4d3387be188c699850c9a3714bc1414c3780de101a604c5e50782346a0a9c1531bc105e60bc8c0897472e8c61b4e1d8d2e3872822c5270a45407635e859920390e4631d8390a087008400f82caa08318ec2d4503f83ee3e12684c53507063424348503d8db2188c40a42078c7a0e24103503b84a240e603f8288a06f07dc14350358ab239aa819c341102940c62f1871d0c2940be176886ea05b15940d9502b8e160162209c413036140a61108236a04f242c06388e2a04b0e9c26050238b32195c30b5021895a1c72774c3531dd1407e3208c32a03b195c2ec501b8086021280cc1fb0c7a16aa80bc53507061232414c8290045405635f855d0de93bc631a8ef09edf06847b750138d7a195c2ed501188da0dba807c3d70f76360a71fc5e91c7d392e4a98acb048a293a6cbc6e5031d1eb67258e4e87c31194363810f09790dee355853d1b2d0d761ae83e10f5a0dea01dc03b010110f6232843ca01b312c29784ef009612326d1cceb08ba368a623c461188d402e087814a8ce719cc37e4d478c7616c269bc5370925349e1748ce297ff05ec0b98bfe9a4b0ba45064ce385360852670c25f0632095266bc5bd0536351a0c4c4370311322e2ff8e1a98bf087411c4c3b8d462052606cc0d19c234942e08d36981b303466b85b719c530362de85b91a4d300e601817902e63032601cc0302f6322a61bcc3717d530c66188be0986f31040ba8c36986330c40ba8c3a98ab317c1dd8c54a013076c12a4e4b9c960a92736c755036521be73680fc8efb) (ReplayFast.packedGroup 6 0x61c6f4810105562f9c14882a50252089c6db8bf50b660bc45f984351c0e003414b412984be0a445c882a1030e1ea46c2810117be08fc094826105d62f8c5ec81d71a96095c0d285b30b96180c5f9864f17ed07960c38de9020200e4116822517ba2fd45ef805f17ee07945f181d71aa22fac02a82ab17ce397c12f82570c222fb4035842f07350aae0d1819f034e2f640538d5b17e5061e080870b0e9e1dec0158b91007208a41128bdd17ca2f7c04f81b30abe061c6a58be303cb0a341308742830f08b45fa822917ca00e45ee809f00be2fdc2d9821b0bae17545f581531c6e0aac3be8be704be2f8c0d1819f034e095c3098bd917b62fcc3018bed09420e820a9c65b0cc217ba0a0c51717d1017e1498348805700ac5fa822b044e2f945ef809b1c9d00ae0a08be504462f7c01582fd1b82017c5ee83c1032e2fac5ec85d700a22fda0a0c101013605040308e4f17d20f541e08bdf17e22fac6db85d71c8e2fdc258805117b1040610e81011722054c111822717ca2fd404d81870e1605040f28060830f04040a98b9104462f941728d851bd205141cf8be682a704045c8821d05ca2f7c015818717ca08ac5fa82fd0e1637a40a2815285fb017c1e681e587822fa46b78bea82a704045ef818717ca08ac5fa8b9100560b946f481e317ba026414c8dc117b21c44089810b0eaa1e3c0d98d41062a157c0a941e3832e06545ec872517b5061e0808b9100560b9404d80590e1636146f4814502522f9a0a2c1990346067c5ee835b17b104a604d82910f5a0d1c12f826103c5040610e82e5007208a4112812917ba2f7c5ec81450e6e1c940808bdb092e067c1d58be700d22faa0a2cbe517be0b943d2878306ae2f9c0a281871c16078e5f183191ab9054e364850517e104a611286ed043a0b9401c8bdd04522f9404f8bdf0346067417b82fd0226042c5f38bdb0316216c43e889f10e2319442e88a505222fac1cc83971bea04a40f181e502a50bc60d281a703362f6414c8bdc8267065c09a8bdc824b2fc40928133032e2f7214fc13117ba065c126c12317b102ae5ec819702622f72043c437087210cc5f58bf320422fb2028c0510332067c0d38bdd17b62fcc1268067023a0bc45c8405197ce0a7c0288039045a08a45ee8bf517ca197404f82eb05521db43bd405197ce2e440288067000200240438bdb032a2f7408e80590e1637a404b40519722048c5c88be7053e0c4c5ee819503362f6c5f9843900a200ac5ef82230156026c5f2405183362fcc21c8195014e2f6c14f80511b8a026c04e8be517de08ac5fa82eb012e1cdc6be87a50e22341c1a7805f17c60c641ea81d704aa2fc41568e4486272e445f3829f01320a645fa822717be393c1758776849b067c0d38bdb17e6019c12682f1887208b41148bf517ca0a4c32e809f19761e0c154424d834e2fcc21c819f17b6019c5c8809901123e9c1898bea81130a4c044824c85332f9c17582f117ee2e4404c829917be00ac6ec805917b61c2c0d08de917e6414c24b84a120b22faa14cc2f117ee2e4404c8be705322fac1e0835900c22fcc38581a11bd20d6e3818bda85e32e440448be705d62f9c04c82f085330a641728b91013206a407c8be70bae088c5f281471bfa22943c187911bb90d6604c83c1094210d4390829104462f921a4c65d05510a660d480f917ce051c175888a815702ac03382eb084102262f28b9101120a6414f829317c62f9c5f281d70332068c0cf81a717ba2f645ed80a717e604741118bdf005601646ec870b05ca37a41108e591ab6125c5f585d31c8e16b2189c0671fc239c424b802d1c8e2fa2169c04f053a16e442487ff000a40aa153c2a70bae0d645f542a7892e00841d685b717d50a1604e8131205909365fa822b17c907665f4835b054d020e01c8bdd0142047c0ec85b30b8216f45fb8bf501062fb40d38bf3033e12845ed80670f3a30645f1828f0ce62f920ecc1c1042609343b3415983823824109828f0b7a028e5f2823517e901a60518bef00aa00e45ee811f0852028409e8be105d609340ec87371bee1e943c8875300d20c4c0d682d3050a019c73b829102b10a160c087450f2607341a4424d80722f7408f8d7d03b3040407e84a1014e06845f9413d85d6070414d820f0ece385c6be8e07001203f2051c2eb01462f840e0829b1b12083a051c2eb00722f741a181e101f2028c5f48229045a2f940a2813d03b23f04493826117c6386c12b4145813e0a4417581e1023e097c1428e5f04821dfc3bd87811bee1e346c287550e4a0c4c1a381ad05a6093209ec1e10b5618d4208845481470bac1a180f901463f04116810386ea07842d640a393f608b41d98bf48073040c5fa81c7028a2fac1128bdf00722fbc051813d17e215fc6a38452842f0bac5ec413d81462fa40a28beb03322f9c40c82eb042d028e0e3822917ca08945ef814517d606645f3870f1cf62fc409e8bd905d6127c0514217893e085c39c87b91fe217e20acc22917c905160cb85f917b2056439b8791038e06645f3810317ea08a45f282eb028a2fc40938d4082b306645f3819517b6029c1758158838f2f840e3881917c2040c5fa85bd077a2fc43878be907660d6c0cd8bf3086a0e743db8dcd0f6a35f41768213001e3a3a1decbe102062fd41de8be9079215245f5835b03322f9c0cd819717e6))) (q (q (ReplayFast.packedGroup 6 0x16f40158beb00360eac0868062804b00345f081a317ce0a6c0ce8bdb000e2e440098be5045e2f7c0e087670f461d8c3ac813f00c60ba439a8019004a0d1c5f18ce103d500d63b3878f0ed6003c5fa8007172200345f080351cf6045c1748d40806b1e9c007814117e9004e0038b9100722f7404f800f17ea00345f0803508b2157c02c8117002601740448be703661d4c3c682e91a4e179c18a4089822e157c01c8bdd013e00345f081a3033e2f64053902e80bb045c01c8bdd013e39b43b34059806a11540078007172239ec6e38d46805716cc2de802a806b196c009402b874e2faa009c00d000e2e440078013054208e2009c03917ba027c0068be1051e371c08b82a90efe1e046fb8e170eaa06cc0098bf30ac62fc409f8bd905da158407e4013834e025c5f3400f800e2e4401c8bdd001a2f8411a8be5051e027c0038b9104662f7c01c8bdd001a2f84007811f17b2068c0ce81a500562f9c5ed8bf31c2e019c0088c10801f00345f0805917e60044009806700122f6c0ce819f17b22f9c00782f30069016602c81a517b101660d08bdb034e2f9c0068be105e638c401acdd70069004621a801117d500d60068be1000e2e4411984ec8027001c5c8823317be00345f080531cee387c6be8dcd0056004c5ec402b801a2f840d18be705d23822009c007172208cc5ef800d17c2014c00780a7033e04f45f3400f801a1cac5f04007801a2f840038be70346067c0288bd917b6003c6be8eaa801f003c5fa800717ce069c5f98051033e06645ee809900562fac0088bdb00ce00345f080530e22393c5ef80131ced004621c843117ee00445f64013801a2f8414780128057001c5f3819f17b6019c0cc8bdd0132069c5f981a317b2029c028800f17ea00345f084350942356c3d98d7d17ca1c44727823117bd001e0078bf5001a2f8414d802b17b206740d2819717b62fcc5ee8067013200d40038be50cee01643a781b30abe116202cc00d17c2014c60987ff17da10e421a8bf717d600461b48dc8800f00d40158bd9032e2f7404c819d17b6019c0d28bf3001e2fd400381b30abe11640068be10536014c32d86711c6e2fdc828877a800f00d40158bd9032e2f7404c819d17b6019c0d28bf3001a2f8414d80530e9e1d543ff8007086a16cc0088bea806b02ac015c29f001a2f84179829b0056078c5ee80991d0d00ae39b8dcd001a2f84179800f17ea17846ea809b17be004e1188be4801f00345f0800f01322f740cb819503322f645ed8be705e60a7c0f180350e6e35f40028dcd0e220bf42d98ce2801f003c0068be100562fac2de83c100260a6c5f38051055601566e9806080570a7c01540518332068c5ee811d17b100ae0158bed00d600345f0800f05a62fdc0288bf100aa390c727805917d22f7c01280051c8e0d846b786c3095616cc2e7869f1092333c724829517ca09e45f1405580d600345f0870b1c2637a46088be70346067c5ec8eab17b501460068be100a22fcc1ea80610e16384c6f48c1117ce068c0cf8bd9093a029c07f402b86d200345f080510bca1dc438e8d810b6600ac5f4802d079a01743858de519f22f8c02a8d8b182a11b40b6808783b6097202ac5990c22176a015c71d0ee20da4204845308aa3b4c6258cf50b321d6a007c08b00562fdc0288bf3086a10c45f58bed06d2003c1e6877117d210242298fdf08a9003e0158bf7011601445f9843517d6003c385843117da0da4030805d024a00940168be90e3a1024733845280a300345f081a5034e066c5ec805117cd00ae045808f001a2f8421c808717e606940d3864b17cd003e6f2873b1bd2023c0068be1005616cc67c8211042a2f8c0df800f00aa2f641798be70332069c5ee8bf31cb210c424b835e80ab06740d28bdb17e610c45f683690c2209741f9831902b900ae6f4808b001a2f840158be700222fcc0d2819b17b2014670c8bdc805706640d1819f034e2f745ec80a717e63964218849719a22fb2008c4310f410036006801117ba00e40cb824d1721004600681a900a22e441168229023e2fd45f28bd9013e068c0ce81a517ce2f6c5f9806700562fbc21585650cc2004443388650b0a1b9433e402b801a01445c8811f17b208a45f2822d17ea045c73d8063003600ac5fb865d03b212d45f5402b80a22e44112822d001a045c73d8be9026a2fc408f8bd9033a2f6c03381a517e608a40d18be717ca027c5ef802b17d6015421a81030022174432d8e1b0cb10146098800c8057175c3c5400d830e37a40068be5045608a45fa8b9100a20bc4027802b17ce2fcc3888e130eaa04045ee809903660a64142855f17b22fbc0ce8bdb00ce116433a8bf7011210e47034101832e085c0f1400d801a027c04d805f97ba00e45c84051830e37a408081a3033e0aac5ec80a717d6014407f8bf7054e2ec2006c1871bd200343bf87811c261d540158b91007208945ee8bdf036604a402f8bea8253157c01c8bdd05562f9c04b8bf30aca04a45f7865b08b1025e0d281a117b2029c04b412980aa00e45ee84350ac600445f8885d00d204fc5ec405f8abe08b45fa81870f52040402f85b30bae054c5fb805117b206945f984390526193202fc22100420e9a006c2a1020207940068beb00be2f7c11f85cd1a962f8c1468e5480bf073c1138bb117ea017c5fb400d83ca2e440158e13009e) (ReplayFast.packedGroup 6 0x26bc107ca0b061a2b52106c657027218743198d5c83f317fc80c41eb84a6077a0f2c2b5066e0b620f1c6350b5507661ef87eb0c09073e2ac8f02802318bc00841c78dba0adc41741c18ab206fe236858e836724bc4bc878512ed066e12281cc830f19bc373416f899a14f46fd407d8b2600d431d80111926011413e807c82bb236419c88e882b30d044a841538d461d020a2c16f034214720a0cbc307f22f0209fcbf918e501ce03983a4827b006400e80f0826f1af437a413587ee0fec6fd4133848a015205ac0b51d6d04c626983931e1236ca097c52f01ca123c34e846908d607d4170412984a23b42093c6070f2e0c82092c091040a0142021c04300fd0486102805d8dca017408fc74905c104767ae8f671621046e30d8cc3051104663188ba0822b008412a410b89b6091a081c63304a20a22080c4490cc503fe1b883f081fb18e40fc8f1e816f194c37940ab82160b0474840a79f260b82051c5ad01431a6c170409d870a361a04cc63f0515025e3138414811f15747bb408d803e006c077408b8a7a0f8a044c6950d3a0c0a041c6a5049101ae4cc83c7179501a65ad8b5d08c5019e2ff836680c3119480b405f89e61bea02ec3810712122c7c5405b868218ac7734059868218ac38640558c423d7a029c6430bd2198a028c63d0b5d00e629b8f3c806b0f9c3ae4033840603b4170402d8d361a4c180402b8c7a07ec7fa40258236049c09b812e8027133c26d8a9e8023164c2d7400f88aa14c422c400d8c7e3aba005c6e90d3d002632085ba800f0b1405b82f9065d000e375860f0d3d00060068be1000e2fbc009800100162e4401c8bdd00122fcc0d281a703422f645f38bdb014e0a6c17980670006108421f886e800700245f981a517b2002c5c8803917ba000c5f581170242018c5f8801b1d2d00260058b910002001c5f7801300062fac0068be10856003c08b8dc700c62f7c00d8041074e2fa42d983c5001235b4051400f800e2fbc0058b9100722f742b2842b002600345f08053001e2f640d1819d17ce2f6c14d80671c75003e0038bef0856004c0018beb001a2f84007819f17ce0a6c179802b0b660eac3b8849717da01ac5b9400f801a2f840058b91001e0a3c5f2822f17be07045ed800717de00e45ee85650856000c5f582ed1d561cdc39c8dcd0fea084c2d983ab0ee2125c5f6850b0a89003e5ed8067014e001c5f7842b002600345f082ed0841002e000800717de004c0018beb001a2f841e883c707a62fc45f48bf51ade391c74e85b30b92125c2588bf317ee2f64008829f053a002c7f08be7033e2f6a000c00717de00042138bed08562fcc0018beb001e40845f8400f801a2f840038bef000210ac5f981a717ce06945ec82f303362f740d080a70026159c090886e8003001c5f78013004a2f740008be703462f6408f81a717e615940cf80a7001a40bc5f04001800e2fbc009800f00022e44004802517ba000c5f5800d17c2014c14d8e770eaa00ac5ec81a517e615940d98117005a12c402c83a4805b04cc5f8402b801a2f840038bef0026002414d82f3108d00260038bef0026000c5f5800d17c201ac033808d17da2f6c1b4819d033e2f645f38715001500060128bdd000e2fbc009800d17c200ac033800100122f6c0ce819f17b22f9c08e805b006500ae0038bef0026003c0068be11be60a6c5f381a3033e01445ec8bdb00c21c2c6f48eaa804b001c5f78013001a2f840e3819703322e445ec8e8b17cd004e04e80a100bd003e2d9800f1722000c5f5800717de00345f083a707561dc400d836106d6125c5f6841f00c601ac5dc8117021a2f6441c8be7033e069c5ed852517e6142c56c400f8b66000c5f5800f074e1dc41b08bed17d201ac0168e5a801f00345f0829b041a2f9c02880550289000e0038bef00062f640cb8bdd014210a40ce8bdb00ce00345f0805303462f9c14d87ff0f9a06945f98565001e2e441dd844d07ea39dc3f885470a12142c5f68e5b198200b45f4400f801a2f84029800717de000c5ec819717ba0284214819d17b6019c0d18be70536381c70b8e05001e04fc009806305ca010408a8be9092e0ebc444400f800e2fbc0018bd9032e2f740d28bf30aca2fc42c3800f076e126c459810d15d9003e5f8800302662f62001c00717de10a40068be100a6003c5ee80a1000612845f981a703422f9c5ed80a705360bcc0338e070842385c08b811d1722004e0068be11b8e37545ef4003800e2fbc0078bdd014210a40098be7033e2f6c001811f1fc1000e0068be1051e2f940098be7000e2fbc0078bdd085202840018b91001a2f841178bdf05da020a009c00717de003c5ee84290142000c5c8800d17c20a6c00585bd17ea08cc0348bde801f001c5f78429001a2f840e38195033606645c88bdb17e62f9c04e84a1106d001e012801317ca001c5c8800d17c2003c5ec81a317ce046432f400f806a001c5c88039004a004c5f2800f17ea00345f080f905da05241178bdf0382084c01580598036018a01ac02500262f940078bf5000e2e440068be1045e2f7c08c81c117ce068c5ec82ed041e084c0ac829d0b6600ac5f58bf700360eac33a8e7508b100960038b9100722f740068be10ece35f43d1802517b2047c75582ed17b6067c1a68be6804b003c5fa8007172200345f081a317ce00945f880350b66)) (q (ReplayFast.packedGroup 6 0xd460ca852086130d4415c8309033a38323a4c0ed0e91177629a84691a9e0dac1c28494874b176c2ee859b07491d2606d80228917149c2454747858a3f1a3a2c6270acd1d0e1a98ccc8e83189c6b1439b88ba03241cd847a8e7723c419f899e8e733c2c4cf465f8cbe2b5a0c8c53903211cde6d2812c8e6b2bcc570473181821ca2097c4f7025d031627780c48e5718dc418472581d61b2c5cf45cb8b960b8a390c2b7048a1c82034c06f00d10776329862d03b9182e122860a8e430f7c23081550f3214421ffc5572099022e1ef808a84df194c33c41dd83ba09ba1fec6590de50fde29784672006153c764412d825a2a3a1ccc55907310ef61de8a4282831c44547413f827e048c0a083fd07ee0ffc5cc471f833e1bd238ac19f0b13155c37a456d833e40522a1c53d0ad9064e06f8537037613dc0c985890a86142a388c9fb061a267a1b7c3e706dd1c3e32b82588c23184452146cb81d63ea2039c6990d3a01ca20bc19f03321b2c65584171b2d1c361a984568e17167c519470385820d4c30646fb91e20d044a346ed8a9e163a36bc54f20063cdc29043bd867623c21ccc6bf07320ef2365c4551955064603d8b57032a064235cc5270a9e084a347c69b057a095418b467786860c8a303c311061a22321b7c63102710d2610e834883bb07741b7900884df09bc30383168ce71b0465f866f834e1bc232fc80115c51936320853b194d192e3208856841b40741a48d8d041918760d184b88c230ce44a346058b32195c30e444d871232dc2494085810a31dc0228010854f335415342f38a560f9c0cf8520854f192c22682a70d7a195c2dd86730ab21c7474d42a7889a156c3378593089a1814153846d1c063b3c3b8864d0a490a9e153865f0c0a184476b86f51c52352c74183ab033a0bca337c2a70cbe113427e86bf0ab219ba153c44d0c0a149c15346738d7a195c30886f88cdf184437a46618a4e18b4373465f8c9611342948fe88cbb0d4c7e0464d8656009a325c6d91515122e2a7848a8c2713cc39f461186aa1812303c59f07d5113636d8a848847113421144a18c5a3fb2179c30b09fa2e345c08b77170a2da425082f31421181636e8a428bf308cc0a345f18a9e160a2f7c52d1fd1178e29587688bc3156425d45d78d7a04dc37883430c820c8434786068ba7195c65345d18db635822e7c37d1b71173675185ed176a13b22e5ca8f13f60c3c186889901ba267a0a0c141172d17062c68e3e8b73117413045b7840a18f462745b38c7635522b5c6231891092e2b582e0805f00bc12545a18a521cc22bfc50907d515ae34e8492831702040c545698c8626b22b3c6db10a1026603d80988acb18945ca45638a5e16022b0c45d05d5152631086430cc5151e2cc86571d611516129833286bf0d7c5ea8fe71a55146607287288a2f0ce419d88da8a27402430d435f99ee0d7c5e6450d8c760e0c29a8d0a895f0cfc257450b8a6e1252276c62717f913761ab901489a313d482744bd80de000225ac63b181d0ece1d98512875f348469783af1a7112be7f180c9073512ae28c836e893f1b1c25e8c050d3a127a252cd4f0925127e4b88828893b1184550449b8d3e11d623a8473004504fe5fc813f17f60ffc63d44978b1a190c699448b8dea06642c140f59bfe03d42d7446393420cfc479444f8c66164c75a443786760cdc47141e795aa026e4548311135d013e04d804f052610dc6e240559d4e079c02a416b82d63802226c49711622bec26888b8887f1b94777441d8a62113c20e44239162231c57884e7167110762118c2f083910e6230815503b110d62638d910f760f5a219c58d05d510c6313884a885f093c2d08fbe88571b042a786f48853093c0ef407380e6178a213d0170d321a4218ec4cd08c214f418e40bf858a02fa210c5a103bd05fe0d584dd02fd107e2fd8c56882b188c0a944138d9226d209cc657027110462c8805086cf0d9c209828a87f71afc1fcc5530dea066461443e3874e30121f0cd8f01e90316232879e81870f8481380c5018627521f0c8c310e6032444343c198761fe43518377088a13640a9856f02f6323a1dfc8e110e20c4448043bd88da156470086bf033a12ea1d6c6b907433ffc54e439f819e08da1cec1fb1e590e6e61e82d8873332641cbc4af033a03da043c6970d3a021a0a2c1450a450e3e23087e9188d0dc62f687be86d703540718022841b166410643678c6a3c121afc3b920910d6e31f883086b3050c420434f84be21ea1a6c5351bd50d262cc9012868f13cc1f043178c5a37420c2c529062d010e0c28042862b18bc3ab431388ca403217ec6011ded0be6354874685e31a8c49a42eb8d463182169c2c51f2d0aae31c8fba84eb0cfc13a42a98d8e3db2153c55b1e1d0a9631e8dec853f1a8435289e2853b20cc560429b8d2a383a035c06b13320efc1db83b1178501ae035829b07960f0c5e4429b9a220f445df406b80d6344a14cc6930d36319202fc0e500bd04d622f884d1e261fb409a850c852f2b7c08542958ad21434147c43b07b64152146c52d0edd0a1631e80ac84fb03ec642427986ea32420bbc71f02ee15aa044c45b094a0222080c62702010986351838e849b13dc6bc42498d823d4416083531d4108c626f8dca84530d043148850842f14c4780421589a6091a035c06b1a51084e22a85808423) (ReplayFast.packedGroup 6 0x2747c94831861e229a414c96b048d127624e8a9e9037066437a401d9f26007240cc3f711811e8e36e86d90f462d8c476806f14b9202e7a189aa90133bac4d14801831a028a13fcec5135d00766b8801d1ad1020613f80808fff3e4c6b441fd83fa301a3fac37502a51fc636c85b88fd714f41c747e3819237823e6c65910ad1efe4d5833f11f502be0a780af02991eee72682388f6706943d7c1a30de91e762ae8e6a8edb11c426040fd80ea03f23a9ce3d1cb9080e10180e10e590b2643a823c82d30b241aa8169066905e66188bff02f2321a305c58d07be182a39bc6ad132516de35487be869f281c18689aa81ef11b407b851d033a3b4c25c40d781ae0d3a25ac3f905c2039c05a8f2487f31a74792434f85ba0b8c0738f92843f069c30e421b93ea0ce449340a3a0ae0d3c48d405b8bca086c2db80a30f9a12d410f821b0d92016c3db875280b71f3425a878701461cdc3ce85e70f5e1f3425a821b0eda2b6c25a821b01461f340ff85e51b7e1ecc34d83f91376016a3cec0a3096a2a223a9c30f0f3912d610d85e50b6e1f3405185ed0bd6086c25a8189147a1edc18788ce896b17b43e685eb0146086c25a87b3165d12d62f687cd0bd6028c4c1891304361d4c3b68b19068207fc26f837709691db60ff87bb0ed91f3610d85e51ff1182e15b860a8f87235c0fb82ad1fe51efe35586ad145d1eee15f8dbe8f730c3c452479f82120f8a1b3c639055a0e740fd83668e6f240c2f38904843f062450a85e7142d086e10d821f133d0fe657285e715cd087e10d830d031227ea10dc5eb014626ac05185eb03120c3450340a38056087c10d81890d920fe439b80a2864b0adc1228155064906060a881808f1f1d6439f421f843e086e015821a8baf255c19e89ae84f31e3c505421b98d209e42eb821a8e3f153c38f478f861e22a22ebcb070bad086e1fc878f014716440ff80a307120e047c58f930e92086c12c81de8f1f31a42eb827987f206242f68c6904f204bc364821084f300ac63485ed158e1b2463485ed031209e4583821084f317941fc85910f4e31a42f6878f0f3e09e40ff8b4701451ede0ff8f8484f317b43508957153623fc051844504f11ece05187190ef736fc39ac381057a1d222ebc5ed0312175c18688848baf265418888948b97091429d85d68a2f30246468bbf078a2f221fcc02b07f22a041fc8c690bda2aa21fcc7b303fe0fe43bd87b303121b242e543f98f6607fc3bd86fb18d21e1c15387b30bca26fc60786e50c762c946c785170d4221443e985e5137e303c372837505c603040a9847d08be0fe228bc3751af60b74171869d0182012c7d880b10e6a145c3db893c8e6b0a9c350885102a61f4c7de87348f6f145c1a088ea80b72bfc15386a10682016c25a83db07be132457c8af500622bba3bdc7b303fe179463487b3059a17b43bd84df137e0dd425a8d7b0f6b255c19c8a528ef7187c6a68c0e896b35ec171878f0ef5122e0ff84b487f3130c35e83f909162baa3d9c21f0f3f31a40c486c90bda08423c7c6dd0db229e23c3c78715fe18944af47878c4218a44ae47819b062782339c68d08f1020e312808287370cfc1cd43578a4e051210fc1890e21078e1d18f928313179436086730312164c31783151f720e24457869f1e56353a0c4c18903c60d5a0c4c5910312137433986c90bca087c0f982011a9e1e3c6c9877d8b12141210fc1e30ce6137410f835783123edc3c341e39f6e0624634877c83133edc33986c10bca06240f181e103f608040f98d4f06ae3ee42ca861f0dca1a7c7d982b1058203043c0899f0bda26ba1abc2010d821e64457835683c719cc26e821f0f3e062636085e50c6a3f0c0f18fb91e5622bc0c48357820e0d5c18147b18332051a339cfb70ce51ebe2f585e712bd1e8e36e86d912811e7645a88b68ce71ebc339877d8efa3f2c67e47878f3a1e8a339c5890ce51e06350905705b21eac3c3477786fe4102339c7af0d92137427e86730f3d1d963548b268ce71b040f182010ce6024408387471f8208940cc814c8ce7078c10086350ce6179479586c10f021ddc3b283571ef21bd23c0c2c50f011d9611184530ec9078e36085e503c61a6c389c3570e251ebe10e83570d823dc437a47ad87d6009a3d0c0b301e11d4e3d087528f571b7436c8a508f5315642948c988f3b0c443ce85e711491db631d876c8f1f0e043c747a7870641023d1c7a30bce26f2051c1ff01451e965d585971f41093623587988073093401c47a393d617ac4e047a18c4218a44c0449f86c2127a3cfc79d0bce17b4544479d951a17ac5664799840207cc01147978402008a3c5cd4f0f1516b631e8fda814717942d680a30f2316542cb87488ea72d343128982843f164436285e5137e0e241c0821f0ea50bde17b814a8f1f16441c487528f1b3b044d1478b86d63f523c2c5931f111e0e53184cf14c9004e0098aaf09922a8a3c0c107060a0894059814a8eff1b1c7e64485890a1b9a3bec8990bd622923bbc5e50eed06262f28091031233ca3bdc0c102a51dde011809106fe33ca3b6c5e50b620dfc1c8406189e601821f1c59507c5162636083570b111dae7e488a48ed3254c19c8a4e8ecf0cfc06482608ec7194c339415d82ba0cec1a0893a8eb3119c29480b1828a02c4291475788ce1a7a3a9cd4f1f391d3e34e82f70981))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b3442188070a6e1b241868283069a0504400802b10dd04b609682df061e138c44784df1119138e16f830f025a138c44684e518c6224a271c2df061e2244096430f825a13ac4fd82df85be138c09642df861e04b444c84e51052318c451409d813a0b7a3e1cf9305b91cc62838f24860b29642248a64838f0e047c940d981d20364048412d838e04b45044197805607ec31e8142825b071c02d812d060a065a0b5c6350bfe3cac2988fc5083a1ddc011816b07e50c1602d81c7060a3bf407581f70c7a09e21fccf930ef109e65038a0b1d4e18843218055108609043838c6f050d065e77e80eb0db2249c42d8a070c4a3d22096c12d1dfa03ac0cb87cd1f6a065e77e80eb0db2071c02d8279032e0fe40c68f63043628144ff8a070d52042a1fccefd025a1b241fc41979dfa17fc31a81ff1fae1a6c0cb43059dfa03ac3e141c790621cc43568877038e1b644328305112b189431089568e63226c77e812d00b61ab443b80eb0e6203ac3e647318d9a210c383883d0fa2225466f83750e6211fa44dcefd112f07fc01987ff87120e0464187fe902318943dac6231291105e2238406838f016c35688770d9a210c383883d025a3bf4075834d112e071a131c621048d071e0e384570aa6105c72941c790221b64356805b031a071c13187b50c42042c4a88ac3026629323dac6d900b6255c56387698c4a042a131c94b15522a940998a46838f1ab435086e10f6a21043b4858d0c863b2c02a866507b6098c7b9893b129e117c0e348978d92225a1fcc63d069a07fc2838cdd01ae0b741b0869707f1225e31e81ff069a1afc729850719ba035c16e836107f122565518aa9154a2a04444c44b0a91221631d8ff490f7188443cc623153521de31a85ff1f9e3bf243ac8770622246a439ca47048a252a192cab9064a2932438c643020104b60968a09025a20c23e1c5ff0f8521760fb87b98c720ab40a147018c46287a25ac6250c4624aa184c1ff095104b64b5812d00b61b3441e896b0db21a8477e8309096a27fc5008a0708ba163441782b11b7d12d635087b9061e163444e889f08ba071c5838896832f24a47ca418b833a40040cb818a895317fc49842e78b1a184215dc625206504b60968279869a3bf20c2c64309d9050e143828b1a963852096c1430b6e016c3668843100e20f43508185025a249c504885b0db2189440a412d9dfa1b2409686a10ef21ca415d80ed140e2824500884904da40f413c89fd055a12d20c2c6c9025a16dc02d86cd10761f6c4218807107a1a8418787b9114e227c2c686d904da0e4c09882790b8e190417382ed0e0212a4230853b11421bdc0c2852903461c745cd8c7910ba141481e82ef113521be4d289ab04da26ba3c8c6910f223422019cc83024a014434d80329003200474a43e38b220f8a3a7c6970e9d0dee267837a87231ddc1c841f58d2e07d2268c55509a10e7631e839c8eef16543bb4867864e021a3d1c6d9183d0a5e26d829682df1b6c0b745df8d8e177a098c5eb02610bc61bb82f083b3188c0ec40538c42014a37dc63320751b2e35490048c231a9478345c1869e2b3a274c62b163909b635785c084cf0cf4493414381d63bf2088c71900962eea075c0eb028600ac58387b702b903ae0a186c9061200ac13681110986099c0ae80eb1f1e210419c84db149903ae0758d0c84cf0aec27485911e4d04460a1802b04da04440c6805b069a1b2428386110bee16440ff848b0be6263c6658b250f6a114412d8d3919f6112c223826712cd0d3607586cb1a6e07fc5a3411180560c240a1811110cd09b6184826d069a2ef4271c6fb09c6137c44c46fb913a13ac540434d84da00ac184814302ba0aec1a686fb10f2137c3d1426d83fe050c0158b07061205745de884100b609b410d86ad0d9a20f43e885f70b22263c1ba8c7508fd21064a58339148d0446088826c89af17dc4df43098286016c015830902ba0ae442084c312b603ac3658d528613135c015818d02860c24433c85b10cb0c3c42ec871068221da42dc8e50682249a0acc15911f121264fa833b11c91b165628aa710a62aca26bc14300b600ac58382b909ae210215cc6c505720874509484182ba25ac366883d0fa217dc2c881ff131e0dd45a388410672291c6758a489083252c675894c905313ac420448b8bee122a413c94b0f470d0447a43098d8a0874184472592aa0d0447e44d78d92130c26b87250995135e3d1833b1be2135c43847a3912e135c524471f94a20cec47e40738d2a01ca2e1c4f508ae154c0d18ff6828700ac0a144b583ee3a2472681f700c608da11fc3ed0eb107d634e871f2005050e02d85f70b2207fc4c78c0f06ea18ec7db84b50f6e3fec6bd85c305c631dc3d18fd906c217dc74d80c1181e1b9430f85f300b620a432080c100b60ffc2618143047e0a843508835104e07d2414c9b302a6091c35689fe896b1af42fb81ff181e3edc31d861f0be616444c7805b0d9236fc6bd82e3057a0afc3d5804b109203c47ec8361096a132c41444b5896a141c22b8553082d120e34f841b09063f62424cc8307020e2401148479a8a091a420c4d3113d0d362328c4b0626036c2ce430580b6091a0fac6a110a2091c3e986870d5a11ec514411185721b1410e830502222dec0fa409d8d3a0d3404e48398e9207d4171483787460fe204ec2bd0e92) (ReplayFast.packedGroup 6 0x494009812d153206c402f8519154e03f455984f501ee2af4101862706ce2b42101c519154e081466f8d7b15160dd438f8a9481fb1ab402d84c90e1203f20d8c12500262a64356812d00b62b1402f82050a322a9c26d86cd107a1f4418782030e5e1eac38f869b057a21fc028862715a206c415543bd89b615ba0b5c377054d0496096903f00bf004c71c402f8892189c08090470cd610b41498dda8027004c0b5812d005e017c092805b0db2124428d854d112a0ef431fc5310aa313d41fd43bd82ba1ab41de454d825a019c0b5451b960e05aa248c16b08c71edc09643bd8d923dfc1234125825a00bc0b580a7840a029c07080d3024a0dfc3e140a7840a18fc17080a70d36289a187c0c101c2034c187847e814f081417080a70d3639ca02fc53500bd05ae01780130db21ab4096805b0d9205ac231889509223a5403083bc897f137c1234491805e004c09685391d7204b40098da702d6118c44a86d90d5a016c36488011b6a042c76f446382d600bc009812d00b601842d986ad0d9236d4108812100560504366834f0896210c383854882d700bc009812d00b60c94030846302d63a5436c86ad0d920c346da8edf0ed2246a231cc6d005d0c9601581fb00870ab415285ff1fe500be0968013005e010c10fc4f50aa635ac35f810d0975010e021872d043e25a402d832508c5087e396804300b6087c40884639d2a1b6435686c9077b1244123421f825a154401741778d7e3afc22b84f50b8612fc10f4043802604b40178043040a170c16e404380860c9436c86ad00b61b2476f8fff0282137c0bb415983f60142021c325002604b401784f50d5a016c370872d02b2118c07b836d1bf20ef426f86cd00b620f442187d10e0e17d4102863d10ae154c22b86410cca198c150843b0b5a0a1c2c3886700861cba07bc5270a9a03da231c1590e5a00bc28d812c82b31cb41928013005e1ab472884630e76137c1b381590c961732396c02f002604b4309c4f50a663a7a2facaa9151a2a6c1188abe89233b7c20ec4df02810c960178c630025056674689ae805f00bc3648f7f083a2044396812d002600bc0ac849111f2254436c86c90d421b8c6da879b01ca369430983248923204426186d90d42139418688350f92267c072861309220dd42fa88f082b3057474a815909b63694413472d805e04b40098da71365107620e802f0d923dfc28c812c883b00bc3648db502fb13940a041218d9236d426d8ede805f1b64356805b005e20440be8121048e2c1c0ae42bb9002091a0bec12d0f6e048601788110d5a016c40086d9048d00be096802f0a320aec356805b0d421b34090883c805f1b64356805b0d921074356805b0d9a21143fe88430e0e20f43e887c50576097c009812d022e118c39d817d0e5a39441bb802f08fd1cb6231873b02fa111431e812d09e61cb401581fb06ce1efc7d7845100a634c41ef8abe82fb39844d4402f8dc211144eb840702fa00ba396c63d1fc90aee096903f05751076123862307410aee096801305761b241468db51ffe20cc4dc81408577369c76e41778c46091a07ec205057633aa02ac6350bfe03f46ce403388c21842009c6ad002600cc20e872d02ee07fc6bd812d164603ac36c805b0d421b3441e8121112a01540ae8c3a8e5b1cb418689a48e5b016c009841d0e5a225474a86d90d5a1b2410ac2150281177631d8383202e27942ee472d883a00ac35686c9061a0504108834f134a190c2c68130883b04b4033841c857737841ba80c1057601422fac947150a29fc1ef84048aa318d42ff8f2b1f863ee43c5441d8066004c36c86ad025a016c18689a506ce06e474a88111e66091a0dcc6350bfe1ddc20e83f30372154410b451b8c721ca40fb82ad05de038403f828a893b2ab424e4177825e04b2019c0130d5a04b402d81770066351436c86a10d9a20f409081ff1af605744238067112904863e8820519be35ec16e82e306ea0afc15e80c101c2008c23f837f1bf240f4548403382ee004c36c86ad025a016c0728da5006604840ae884680cf019c0ff869b1fad080e10282030e5a03040698813061f0dd409242bb8d361cba090c033013a2042019c121040a00cc3978fb307123e4a0bbc0130d5a016c36486a11a8a0c346da814111c22694366883d10861f4440382bb123620c40158edf02ee21ba15dc6d9057505de36486350bfe3cac41e812d0d4205dc7dc903d06d614341d0417791c221143fe883d0fce05dc79489a6802704b43db801280ab21cc55480551549004e186812d002606ec356805b0d9226944cf84d30bea0374187863b10820844751883d10861f44403886f0b2217dc7fa90410eee3cac100879906ea03446c1883302ca11d4635851b208921062ab82168beb0c344d286ad133e134c3648fff01ba0c3c271c70913bd0b7e3cc8ff481bb14cc0dd80df09ee17d2009c6d90d5a04b402d86c905be004c18684e30d9a20f442187d1100e0374187810b0c4a1edc418c83112350c3e3db8ede81bb1ab416f801300b61b344218807107a1f44186812d0d920374187903f106305044d28d9103f600ac1ba84a910dd138e09686c90f6e36d2187c7b71001037676f80dd1b5a1ca442042df9a8a016c09686ad05be14dc06f86c90d9a20f47d9830f070634241268038861f1b6435088151e7221ea16fc6ad00b6)) (q (ReplayFast.packedGroup 6 0x140f743b383ee40fc3dc41158b3e04541e943b1995e0a221d7c06b04660ebc79783b11a3e0edc68a43af875e0ecc68e83b91a250ec61e183b11a5507f61f48372814f07f40fb80a70c7a40e43bc82bd04b908ee110823a841329bc10489788a2f34f428b44e3802218bc7d88512828b051441c434186822402260c1ab159110e61d5843889631a5c41b4397872e12c421c4145803e14a41f48144896f0abc81442619e3a098221cc3ef06e5107636d86dd14e90f564858b2b14d22c2c21c8b2887a70f943ae417f88921d82031c919166a2d1453e88d502fe2d2a01ecdc700c600f417143d187ca009a09dc4c1027612da1e7c21b1f310f2e31282468793138c61543c7903a3a4c1dac3cb078e0f541e483cf178508567d18cff1a0608520bacba317260ed4601800107a205d461a43d1987e0ed462043cb878e0f441e583c317a90f465e383d11a3d0f366e3841c84fb114445c8af11432145c13e43c787a60f341e283c717ad0f365e983cd1a71145e5818add08922bea273c8b7115a112445944e387a20eec61244bf897e232c22388ba89ab07fc0084423891a1b942d74205840a108a267c52f0edd12fe222844b117908164588204892300447d8802688c734f45908b351eb22d2a20ecd7f05c50f4e6908d1d07a62f1220ac04b0f410fce5d98cc90776331a1d2c57b05050ba61d282ed05d231c21d2c85519a50d7e5db8cd9077633921abc3ab06e50c965998377163d0aae2db824681e3007c00d80f0852f2eec171427999d625da133c63b06fe33720e1c58d0c86070a10fc51706bd086e025804d05c5085667f8bce840b081427384cd118d081646684d5167106e6228806a81f72ca407d8a2a83630e4c2238377201d05f629386d682ef231c59c81ab121905061bb8d18825b09144ba4121888a2c8208fc8210cd504462238377186d03de66f82050221035622380d481d717a422380dd86ee10d206ac377072610d2052c091115e328204ec6a90d562ac203fc6c1043a19542fd83a480a71aac26782468027004c0298a0880cf014c09687b71c71014e03f806700a6087c096407f802601fc033809d00b6035405286a10db2038c7b188510fa61b2476f83a10282137c1bb8f8d048d0356009809d00b61b2406a80f71dbe107410d40d58c7a394c029407f825a014c0bb806781d6027436c8013025a016c08f827900fe216c03380d5048d01fe0758279023e027402986d9002604b402d86a1040a029c66f82e305ba35ec1ba8b251b1e0304070869d10923ec41ab807f01ba213412387d715d63ef451184d3141d01fe03f82aa823f118c075c09d00a61b64009812d00b61b240758a011dbe1aac264811f01ee086c0dc8120823f02743648edf0026280422e84c90d56014c09680eb0db2016c0dd811f01c62104090cf63048d047e5ab80c1184d03ae04e801300b61b245008edf07421aac26484e30281038e133898c813b014c096812f00a6318c04e40dd8c421c0204ec0130d9204b402984f70bba027425a80dd03621b6402d8a010d56085204ec6c9025a014c00980dd0362016c500809d043503564ff84c914010296029863f02590276269814080bf342434880d501c60242029c17d002604b43648053013a2644052812d02fa014c053801300be1b6402d8067048e047c35480eb146d019e0338f62823f18ec36c8297048e0dd43438261018207fc08f40a5825a05f402980a70026017c04e86d900b624b41018625097e091a029c17d00261b6402d86c9014a36d40908edf00a6086c1928625124d0c9612382970d520dd41a785910bee410210dc6c90db20c940158211069e18847a440538d9236d40098801064a00ac10889fb069e3a9c2258bb500a502960be80130db204b402d86c900c202946da8a010d56133c12386250c4208441928926814b0e0c29a81b11002037c0528fb30b420fca0bec0130d9205f44c8821b02fa004c36c805b0d42124420a84b5109a091c3eb86870a32289450d851b08f1146602d801302fa086c24886d9082a12d412386a90a32146c0758a968a371b6402d8247097e1aa41bb801301d6285220ac05b002605f410d84910db2081466f82e306ea030428d8a25082a286a28dccdf06ea1b64009812d0a3218843118067143d146602d8247052e12fe07589e689231b643648db51ffe3b7c311829706ee050210dc013025a086c02fc05f10b60db4424405fa07e017a10dc17d0026016c4008a0504063ffc015821b069e209441f8ca48407281426d89fe82fb04b402d820318b205f213cc0eb0b6d05f636c86c91b6a3ffc311817d0d42214441f88350e0e1b24652834f18d20844080864d18cd086e364832500560844438834e8407004c096805b0362369c29b805f1a860a0c31e802b03f609e20d8c85b0a3203de4c6833f11c9017e0c6821a8027017c0d880f700261ab4096805b12aa080c3928491013a2a9c0dc8b0715162b443d584df13d1124607b801304061c944aa805f03621ab4096805b1dc604bc5838aa715161eac25f41b1836203dc00982030e4a017c356812d00b625545628b070f560274553810b0c52019c568409d81ca02720d8c0f70026080c39286ad00b625545628ee303622c1c02f4203825a1edc02f41b18f56091c2728a8a81ef04b407b80a700bd049629385f081fb11b435f85e081ef) (ReplayFast.packedGroup 6 0x63a031c1ff0c9a1352002c00f000a18b4673804b0d1e077416e404b86961de40f48086800b0284031800f02860b3417e81ff1f6e13543db83ab09e2141456a82e308a2012c5928d8f0c9a4004110849104be065c13e803d04f60f241af83f31a7a00146428bd30ebe0bb409180931bf902861db800e811700ec5b5823680c70d34007cb07001d01765948b3107262ba2007c00f00ba225c05380f6801f0174007808b0ef21a7439486bf09aa03dc6b785ac80bb003c02e86bf03fe028418486350bfe3f5c0258f2b0d361bb402b405d85fa050c0ae8063016a25a4273805d01b7240454e8ac915560f04547405d80c611440078399016a050c23281ff00ba036c07680910d0e3b3c2118f93090e039480d83ef11562a741cb8359027d017602e82e1038e124a05ac00f02c21afc0ff84d5016a0b8a0b0c00f0117164c34384d480c7003c3e6800f08ae067c64f85530d7e206c6318b5508aa1b94268859303fe006414b400f85fa003c03180a701161c6403180e501c207fc31a83c281173edc0458143001e3d940ae80630e320394060830b03fe0d040a282dd19ba1a7437280b107b62a745648aab05e22a3a0a2cf6509ce0dd40a98aaa81173edc0a1800f01160d02007c1450ef21a5c0b082fd001d0586329866f016d003e00780630e3203940a181450ef20af406980e1004607dc34b869d0616386c2f281610329003e0a286330dce1de40fa80630e3203940a181f71c361794007839f032b06c456a41459f6e018c38c80d301ca03840ff859309aa0c3c59283650442138c34b81de8117153c29386b90a9a147c34a808a81e307f4011406997a2186a031cfb705fa1c640a2814301e2018c0ca885d1eca01a20cac1431fa603dc034c0c1203601a2031c71900c603c40a28467047e036c07685290eb200847d889ca81e3018c0a28195024a140c2a7852708ce32042a68477109d022e293854f0be9018e17e83170182092c0a2834b04b203c40a1808b03fe0afc28084f11eca0574460806304c216140968b7e862f36a4125c0f1028a022c369814301ee0d02045c71901e2051417e814301da036c0ff80911fae022c24b40f183fe092c07b80f101420afe7ee84a881e3051412587191f6e03c41f880c102ba050c17e8fd30ab6400407d84cb0b09092e0a2824b01b603b40488dbf0d3a1cd421c8f92849714bc0ff82e1038e092a0a2c719028a0c5a158c7ad06c6009a0a2cdbf057e0af434e81451b7e0af41fc8dbf057a1ca412a82b10f5917d62ba8b54862f03c418741dd83ba2f4418b40fb8d4603ec46145859df609844258b2b16662c2c598880d0805127620e8959141a2b3c54e8aab14aa12745608ad30d621a8c30540fb8d462cac59980fb16160f7c5b34087855a235c2508086892f235445f88d1118e232446688d308c214f424b44778a9e065480185850cda11da0cac527032a1b5a18bc693062d0d061a089591202283454e8ab714aa2b043908ad28aeb15d440d4069837a0d04034455b96a62c845208b3d131624645a2872114f9022e5698a9d156e1304564808b1581139e36e86d914f506c65678a9d156e2a3c56081b115550fe626a86ed1fb901a60348958861f3f6426a42b1870213520efc4d503be2c9412a406992022a7426080688033006c00c825507d6186a10dc62b0c522c820a1c21b069607dc00986331fea050a0b0c3e90ab5050e10d834b002613540a1837f070e0fe20a1c21b03ee0d2c0098e1b0bca13546b783751916139c0258d7b05ba1dec34e82b10d2e0af415f822109223ec412085bb0c82050c3db845502c20a842ad830f0b5b157409d430f8d9216dc1cf830e8ab7156c37a819f0a490e7e261830b0aae413a187c0c10d9a20f442187d10e0e197c2ab86f506861b3441e88430f2a1f44383830f0bea37e433283211ee905860fb839f0b59050e10d834b002613540fb84e705ba0af402582bf1f6216ec32086970d3a18cc3bd80c11c3617946b7837519161b240a182970542394c2d287310b6e1b3441e88430fa21c1c0b0865f8bea11fc33486650cbe189c2258b0489cf1ca410d44bf897e139a10dcfb70026135410d837f01ae004c26a821b06fe0e1c00e801309aa086c1c381ff0f220a5a10dc1ff1af6086a376c3810e911a1e0e38f5488ef067c37b441b883611da33dc69d0d2e144c1b181f507d502d60258593164a363c05a84e28c9b164c31780d705ba0d8c1b286970a25086e0ff801309aa1ffc10d421384261ba41f58614843707fc00984d5164a363c10d82e10096192e12a84908437004c0ff84d5164a363c2c9869d0d2e086c27141fd88ea07f22fdc223044e19ea2f8c2af046d178604e824682b71b040ad869f142608646a7435d88960d722eec6570aae329a0d3c6570d7a174c0d386f28af71e0c26484db14d503f62ac86bf0f5e03f22b9c6db0dba292a1ccc529073115360ca84551e290bce2a786ed05e63c32205c6bd0815146e315856686830d044ac44c191561304480451984ae3b42239cb0115ba0f7c57b41df8b26077c248440b8b322ea46ae85da87a715e42b9840b0a3907be0f7895887930f245ce43c38bfe3672050c1ff01423f5a0e3c389038d0ee60ff85f71c350ede2998fe8876700f411d41ef867229520b3c1670a5a11cc1f4852283d317ec1d9412d966604b4534400583d2))) (q (q (ReplayFast.packedGroup 6 0x2e405a84c30d92069c6b781b10aba3dfc30e8456836300440ef84cb08aa0e7a05ac0130022018c05a818f8df6011c08140b58026069c0098593036202e40088b25000a363c16580b50026164c03181f9002602e4002875303621b240f784fd08a2063a0d8c0630026004415882510026069c00281b083eb2a94554857305f22a420efc65303d20d8c2dd419794b233ac52d40b980c6004c0088197098602e407e83f71a8902e626183810026164c103862f0f5a069c1278d6f03d2353c01181df1a8a1afc05c8ece83bf14bc5cf82130165065e00981a702c20014009801106ea322c0ef81ef0732065a0f7c62f060d077e00981a703bd07a632983eb0b75077e00280630026164c10386fb03631d4c3648c8b069e08447ff857305f1018e0098e1b0bee004c70d85ff00c5062e0d88b0c80c7018c0c586970d3a0014009801106ea18bc2c986c903be0dfc1c38e490a2635541f38f7f03c5077e031818b0d2e1a740098011000a1b246b781df1dfa3dfc59185531d59077e03180051d2a004c00883750d920d3c1088edf1ffe3a9c17c883d0d1a1cca031c01303161a7434b85930c5e00441c483811c92144c1ed86c90d220dd4002816100c6077c1cc85b71a8a1b3441e82111ffe36d43e2881683bf1a7434b85930c5e0fac289418b8316001436481df03d23bf47bf863f164507a60ef818b0986004c00880050d923bf41f08f7f16461afc22b8057033201040a741df8316004c2c98f551a8a0776317884e8317062c009801106ea18bc00281dd03d2078c0ef83e708b2345a0f4c1dd03160014009801106ea164c0b081e9032f16dc0cb41e99d9e11b40f141dd8316004c0088375000a077417981e38d920d3c1088edf053a35d475341df80221c14157840f046e352c01341dd83ba0014009818b00223ffc35c8e9506ea1b241088edf1ef60a720eec0130022062c1ba800502c23ffc364821103ba13d477e41dd8c4e3a5436486a10b6e1b3441e87d11dbe07663398814838f03b43148ceb12c906c6076862b04f1006631780110b262c946c780190c95065e366883d10861f1438380130d9236d41088fff032b205c080800987b600220c5c005002600442c986911d2a18bc364884f08a2062c0c7c34f1b6a08447ff844917120be20c5c0130c5e12120bbcbab0b2a1e920b0c5e51c36016a0aecb0b00de25d2072c0e5127e189c4a14145849e046a0a1c6dd17120c1453340878c5e164c043406b842a19c4035413f86ee368a09ec6ab0ec904ee54b8aa515122aec4dc8ac2826f3c84599412f8b3240c2091c98912f21fc44ba40fb953a2b4c1ef8ac081ef0914040c49918a21e8a022c045010103b60768b090c5625ca076c6290c4e258a072c62b0c52297a070c6592069036e12080d787b6009a069c9370c56287a058c58d02aa0762053c15508c20762031c69b0c5e19ec008404b92f201bc587403d8bca0c5402d4021843625b4313898a803b18ac31488bc800b07fc6bd80051c42001401086c3007a007423685590e320384069813b03c6167200ec03d0f6e00140158143003a1c6420e8005004200f4025814300c6261c07280ed0916036a00ec03d0e32038401080050b8636ac00e403d800a00ac0108005007a03dc09180d7014e36aa01ec7190042115c6318199033e07fc01e40a78a0e12c2031c55d195100f60028ff50916135c64a8fdc8043001471080050056018c3db8143000a018c01e80a701ae166c63481a7130e139c0f7801b0d7a008424d80f709e22aac38c80c105b600143fa84d680c700140158063000a029c38c80d301c236fc34e82bd05b63fd426b86e51f6202c2031c00518d2050c01e80f715561a8c4ac81bd09e214040768ad5009618a42738ad310a21f4c38c80c1027a018c2dc825b048a05dc65640a7814e1edc002802b01ee012c002848b026d029e00282b9000a050c053802b03dd029e0a1803d000a31a456a80f700962b4c3108aab0d46107462680a680970ee4002403d9f6e00f4002802b009503b6480833b14a9012e00286bd028607bc2ee8f6501da0fbc09781ff0f6e135c1a682e30f660dd406080fb009504be00285dd024604bc09bc1431eca07bc00286bd03fe36fc26b8375079e0b8c74d80c10c82012c351867f07aa2cca091c0050d7a07fc2c884d701ee105438c40f7800a07fc6df81c709ad03b62a780e78a4e1b5c0cf8136816b11b476740a789e2213413087e11456230c5948b2d0b8a2caa050c6210c861e8a049c6c10e250016002803d83fe36fc133803c811713640a94087883616ba031ca6914de214c53b404b883a21443e98aab1e3a11f201ec63b0d363e4c007c3870b5d00165838005001e018c1a581f70ef21ca481f804b0d2e0af401e825d044208dc1d8828107fa06640cf8d9680c70bf47db81ff00c6003c16e869b1fae022c0a18243057a0b8c07380c11f0a07bc00285a5028a16bc3728221096e15b41e6808681170b7434d8fd70286003c7c28ad50486140417180e7031613c400282dd057a030427381ef1eca11441d9827d028a118c2f28b871a3a30cc1928643159d018e7db81ff028600147b2800f04860b740fa85330d2e0b8c0738715057a0884043857507f61272002c0050d7e003c03181f70ef240fc17e800f04860284002869d09aa0f3c398406380c6003a043c6e70116) (ReplayFast.packedGroup 6 0xe041c488af0b2638bc0188162832f09fc07e80e51d8d03f60cb8337134103962768c1d0c823faa046c0ed038e03f200ec063000a058436486a1003a02341df891f018e038406780e503ea1dac3548ca5107a056c7a7823f14a61d4c3d582f882b728e412382490ea50396031801d011a001436480cf018e03840b085ff06ce08b426e81eb0a0a2e3c2f040e1800a33f427584e51145033e36080110b260e241c088af02b611ac34f40bd8d92247c08d86271d79023600e8063000a05840d8808d017a07d409d809d04921d4c3d58846817b06c40468005003a018c0b086a10022164c1018389070202746a288af0d9a20f43ca86c10eae1a7c15884811a9e09040eb825301c20c043a980bd068620540728ea9023502360d8801d00c600140b0808d09ee07740f481ff10321d4c0fa809d0d42033c41a880f0e0e090c2698a8d151629fc54484031509090e5598ab515622a4c0c28a82819f206406741e983ba06c411b806283bb077400e41b1803a018c0028161027602741218d4504961d4c0d88f2914720d9c0f5824683630074031801107120e0445781e90b2606c2125c24900c5090e68d801c847f0d4c16086c10a521d5c658819d1f8108de360835307f908b61b38e94840700443c2820283fb1dd42d0836b0a0907ae77187b512a904ee27981fc811b14bc3e0808c81c308642144067935e26847be89aa806308640f5401d80c600140b0803100ce007459181f5013a09243a985890169033e3a98246803b0d9c00e406780620074031800501c2130c03380cf0f19019e07084df00ce26ca070c0050062018c00e836703ea09243a981610f9a038409d406780620074031800500ce33f20fac1f510f22b420fac6270c422a620ecc6a1031620f4366868515bd00c60188b23000a00c404e801d046e322c3a9816103b2081c12386dd148d07660028031013a007411b8c8b0ea600441ba8161011f1a84366883d0fa2062c675822c80631b240028063003a08dc64587530022058401881d9011e07d20ecc0630b1226ca0c5c7d103b1023e3a986a1011e1f5c3e98845194a2aec5668745152d00c6018818a811f0dd423c845b1ade023a11bc18f002108b655a86271525081e55486271521033e087863d07c6014459283e12016092406740678c7a07dc02885ab164a0f841038067019f033c7dd4031806211b43b882a8842b043c2ac846d1ade1c8a09ec4df19f902d612386cd0db220f44d687d111fa3894362401d803a001474a806302c21b2405a89690b1226cc09d80e109fa027412386cd0db22dc441e89ad05ae1f44362413b9472091c354812b82762b2a089c559193902d600e80051d2a058436480c702260c2c27e809d016a091c2ff8b8e816b00140b086cd107a1f4425483750169044e26e8062818f162403140b592420cb46758fe311ed019e08784f5029500763648067000a04f464580111d2a018c0b08d6f164a363c22885a50a0e0074063835304aa00642488e03008202d42f040c7800a3a54033813d0d92322c00e85070b4a00446b780f3037a02140318161022617845b78b6116e204ac5b2401d8d92141c2d2845101e6046c18884bf003a031a089ce0300320b04089871a827b019c03180050d92085409e421b8b26095424d82b0842b00441a985930c5e35bc1f08b251b1e006412a861b1fde124437780410dce145417a8f83029504f6364806700c61b0405b801106ea164c70d80051d2a35bc1f08b251b1e1144109830b09fa085409e869d09c6010417b85f0827b0dd403186c102c2015c34f80410279085603181610582388c34f822d027b116c05a8215048e308c09e421581da11e43eb809d1cfd084e17f860d05821d3c2ac801880cf018c03383530c5e0c1c00c420793ba13d4116900a80cf018c03380630022363c16086c10e1a10ac04340d98d32036469b4203871202961c080a483ff1e3c39f877506c608fa0fec465068e043c1d383e30702108a07ac0b301e900b62d785b1045600b2077c5f718bd0236625831308ca13bc046877f01dd07de08784f507c507be116814a83631b043ab40c7818e31720c5cd6f08da156464441458d8e12cc38d406788560062031c14500ce018a0a2c0630362051400883750c5e062c00281610d92322c1018fff1b6a08447fa8195194a17020a2c063028a06c631780ac828b0584002818b00c6322c18681b100220dd435686cd0bde05120c5c06300ce0edc03140d38316034a0f1c9b50289071641e87d1148a06545328ceb14d5051641e87d113a205140ca81c482c714dc1c483811f0e008c24481631101071e31381c683bf299c6758a6c838b1e044e9419590861c1c41e87c50329046e08d89230c5627320d8c0050825062e31486271255050e36e857b028505164e28d83138d04763298fee8237189c314891c821325f420240fd99d6062a05ac0b5054d02f622886db0dba2e2408e8a70816b2d645c283bb1711018e05a8063002602f407e81c10986004c317859300223fd46b7837f1ce60e0c00286c9028a008c77e8f7f0212155425c40fd8026004405a8383164602f6009862f0b26004405a8ff519160dfc0318e7307060dd4002800b03c502e6128811a80170f9c08c8035049e008c23a81c50b1e02f400540b5816a130c05c80130d9206c407e830b0cc21ae20d8c0130022)) (q (ReplayFast.packedGroup 6 0x207c56985cb1bf5051667481450c5225620d2c70301be05be08a80230f320e1c008414599d226c467481450bd22b3a0a2cce9159e1a94674844b140605bc0d282c106a6044c10582030c82190c7598ad30b2605120d2c6a51406112c0fa84e7034a30ca0fac6a51406112c4ac81ff03ea30ca0ffc2e50c82191c3228fef048207dc352841d0dc61d843cd82a314aa21a44358e411d5105be6748a0302de3d340ff81a58c862b4a0b7cce908961b04501816f05820d4c08983030416080c32081a4840730cc331868b0d0a09c20d2c1a51d6505be0ff864103ee05ba0ffc44b1866198c34586dd0d0a209453788050fc907de2c986c11fde04647d28d5d05a61e64008900904aa119c59241f58dba29520b7c44b156e05bc56040a5814a109c126901683e30a6476c85a883d722544aa862915a107a61bf8387115d078e1c4848107023e6a0efc2b5041107760a8867683b7379c79f41d992ea032446f41d5866e26c209ec2c3027901ce161821903aa076c2104063843a1b0406685470cae18cc38e807300c503a655b8acf0f8e0e4c28282050a6a03a405281bd0752130465a40e9814a3e1c1c280e90929065e263819683a310dc4ce833f11dd071e0e38925067226720e3c33d066e25120a1c1431111071622c8d98832f117435782ea83270f9c28941858dba1b6453e8f4116a505de2a4814383a209b2089c6c10225048628b8b4b02422c0a09ec1f1085d04c658783931635037e16180de825f008c162809282570df41f2835682270d4c711410391fe2ad43f18aa881fb0b0c10c8a1280cb1b7419b8814805f21143fe88430e0e20f43e28065005d03be36d82aa80f30944081807907a2392476840e18cae102a062c0c51f3e19442cc82231e69037e10c8dae81b33b344d440cd8d82195c10e812e818f26941868a00818b18b420f40bd8d421d0482386851b2900e66d38038814b11a42e740918c4e319a047c6db0199023636d831c810f1afc3d4406d8b221e7a01cc4f90071019e355813080c740243024019803200ac018405589be2872018c019003a018a016c4df06ee076200ec5f3055e03ba00cc01d00320a1400c801d00c60014364802d123e1dac354805500ce004467e809b006220a42e6864300d900c600e80190d920014016806701b200440318055017a1dac3548161018a0384018406d9e8e26b2018c0c51e62200401840678d92018c00e8019005a001402a816119fa021c03380e1014a20a2033ccfd06ea1dac35486c9123e1b3442187bd0e0e0234121806d00cd02363b586a907120e0445780bd014a05dc4008a39048d021e00c80cf00c501b67be8ebc80ab18d47e184a90bfe3cac26e83810efa3e1a016c019003a00140b08da701be027401680110b42142c0f581931472130c15d402d803200746d3802d03263512016c005003200746d3809d02c200b40f5819310020634018c7ab048d00b600c801d00c600c429b80df1f660e2445786c103d2086410d4019805a00140638055005a006400e8063164601b44d9402d8032004400281610d921a84016878d123e1dac25486a903ea1b3441e87d119fa0ddc0c5847f05aa26b44d786430b9901d63498747012100b600c8011003a018c03a863d00a216c43498597005a09740e3828704561d1a03ac01900220074031800502c207ac03a8801031a1eac12386a9013a04ac296811280eb015400280190022018c0b08237010d01b60fb84f50b5e115421f4055895200660028019018e006400e8063164604f44d9401980320dd400e800502c21b24036878d123e1dac67e80550d521b3441e88430fa21c1c23f807503ea076416a89ad030a26ba03ac00500da1e341ba801d003201540b0876b0d521b3441e87d11b0601d414686c91d76078a03ac0191e760072036cb25003a006431e837500c600140b0808d00aa07d411b87ab1f7601b403a838b06ca0d840a1809d011e1b3413f8ec7107a1f143e880fc8287157439340fd882e03f2046c0190c7a0dd400e8063000a058436485931c5e07740468451038a027427e86cd107a210c3e287d10e0e050c04786e1032d023e04e808f048d050e34684790285023e04e808f040d07166b78b251b1e07fc0cf820307163ec41b285bb0dde1c9a046c01d10b20066002801903d60dd400e806302c202340e28801031a26cc3d582470d52076455241c5838a2c8c063813d837604f2043c7cd010d07167a680a30f5607ac1ba82130376178409ecb2509ea043c7fe81490082127c7ec40c7827a1e32046c019003a018c00281610c6a3bcc06384dd1366021e05187ab03d6178200cc0c7000a322c04380a306ea018c0b089b3011a084c10a8018811b26cc051809d0d9a20f43e8808d048e1b740e281de84271e3405e81d8810f1b2411680051916164c317837502c2363c6b789b3010e1e3448f876b017a33f465281d9107a210c2eb87c50e0e0392043c01d00c60b04360874306a6084c043422d876e0072016c0510b2a18f44f28353194601d4016828a840706d47e841ff821e1b0418182ff0aba1d3a0f4c6c10602067c4ec41dd8b2618bc360811d0ca602dc30a86f106a61034255876f2011075e32c86f0814b0e041c4846509de1dfc05241c78c7a01442cb809100ea3eea0d8c6290c4e25220b1ca9b12ae146c55f4067934a019c4cf40318022) (ReplayFast.packedGroup 6 0x97414382a1023e1d8429e829e81571b042d181e2814b14f43fb40998db6150a03dc01d03f601ec00c8ce900561f1c04c81e7123e2adc22385e9072602ac22780a506ea10d455540ab83ce247c2f4844702ee2b4a052c01d013707ec067407b8b6601ea04cc76b159d022629e8d3280f700740fd807b003233a4015812108a2141410287c7156e2b3c1c983ab1a5101ee00e863d03f6022403d80990d82092407e8fbb1c36113c11581e914250226044801d03f600640de845119d214141028121098232e2044c01d005602242828205077e1f1c05280f301b2027404d8ea30f1a112c41e88450fa21ff41de900703561f8c43e40898d7618046f786d5070613fa043c393027d01fe29784f70f16353c1c0848c80e718ac4ef83770211018e11985ae80a72a3c54e839301d500762c4801c80631b6c29e8090803b00740188a86803b137400e87631002014c634809d031200c41538d45128e0f2c545401d80a600c4031801d19d22a243548a8d128e18a43e38739054e062412389b30aba10f2031c6c100a60624350803100e63ba410e85f70b22018c3d58f570f0e2a343bb8a7f089207da039c03100a602740c482a7151a351439c89e9128d00760188ce9003a1f1a029c03119d22a3a018c4dd0062044c56386350bfe3cac05b8f4d00fe00c455780d902262b1c63486350bfe07c46a28f2b016e095c0c48ce900e613f46978cfb0726392a018c4dd006218d42ff8f2b016e3d340188c690c6a17fc0f8807f013a3cac05b8257100213940c48ce90f56014c03984fd1a5e33ec725839301562acc0858a63048a25ba039c6350bfe3cac7e18fb9025d014e0188c690c6a17fc0f8807f1e5602dc40084e5031233a43b585051a5e0e4c05585e0806301fc27281890226026c2eb8053003a1c0c01887ab03d6021c55480730215021e0f5809b021e06246d3808702b601ce3548acc8063037c38182550b261e1431780271fde1dc41a3816f006240443ad8727044e1bbc17f405380a63d34360805306a60b0418180f9022601fc774818909ca2ad435586cd10761f6c41f86030b2601cc34f8aa90112340429d839319663aca029c07f02262ad42eb8189023a1eac0f58052823b01fc0c484e502262ad435586cd107e33a403183ab00e613f4554805506ea004422c83ae80e718bc2eb809b0d4201cc095816281d318d42ff8f2b1f8a1ddc01140ab956618944a6407f8362044c67480e900fe24944f985ff0c6a3cac63480b713da280c4d6858d0c4a02ac2ac90351daa3b5c3208343133a27c43d18683024d02ae31a85ff1e5602dc12b8c6913da24944ed81f1099a0e4c79489d509fa07fc677853b1dae27c203fc0e909ba073c3b981cf1e5218d42ff8f2b016e095c360807f075633a407980ab140618d427e830b09ce0a0c2958f65023a048c594890d026e2c3a091cf65159e139c35283930d5e33bc6af812c823b076409140b78d8202dc08e835304a903c62288d28819b39bc07a8c5280e714a423386c10c5e164c06680730eae11341d582c5058222bc07883630a2504ee2c98192826f18ac1e040f38b4a141c07940e9822633a409b89f301d2133426e89da81d331a431a85ff13c603a426e89d513da276c27e81f10a7a07fa074cc6913da1b0431a85ff1e56278c7e18fb91a9e22bc34f84dd0b26276c4d6853d0d5e0e4c1c789cf027603a209bcce9039e04dc0d981f5158106ce26e830a826f33a45608ce90226073c50181f5040e137431a85ff18d21b0435282e51e3613f40f88137040606cc0e2853b1daa3b5c378834314de194c0ef41c590562c3c3b181c50c4a2cea101c53d105607fc4c28b1b0ec6080c0e241378db62cc459486af072614f425187dd0ec604dc40a42078bfe137436d863518d20b9478d84fd03e22aac103890d03661d9c31287631675081e36d853d03fe261448a87670ec6080e3128b4e83ff1abc1c987f71b460f1469740f3837a030c07984c1188907d631a85ff1e5631a43608fc31f72353c457869f0b1613743528acf156e092404682b514a9073e674811315a9071622f86db1e2637ec2e88375051d051629e845f0d5e36c41c987dd0fbe368c3f387fb06ea0a5209dc77706d61432030c59300c217dc3d3406180c204aa089c145038a26a406c8113021e366c0c48951003a18a456186a90e06293436e8e2b048e203c26189b3026602941f181cf0f820d1c09d8ac50dca363403441139b3635140c48951155e18a435582471d461a2c36e8843149a201c77481131586082c1c986ca8257164c1c1853500be27941008d4f094a04ac1b541c5828a06c66748ac8803b17dc00e821d0402177a0d2cb2916662cc40a1c5e9028505160a281f5038a196c31481eb0f0a06c40d28874838b196c0f586290c3e033404e89530312139436688430f7a18a4272844b0cb606c44a6837b1a76253c1ba81c483eb1b0427281890d42112c0fa86850d121aa40fb876b101602743718c331bf61c0c06f879b0c8214ec52782550df23fbc1a18e4b064107de7748f610146407a0fac4e50312112c6dd86cd0a76210c38386630c823acc05182470f5607dc2b941458896196c6748a030d82051477485f70b223d8400e821d0692272438781f304020b4c01183a30eee11440fa86a51f562df20fac4e70cb6261c22586e310961e6c406895914aa)))) (q (q (q (ReplayFast.packedGroup 6 0x15dc2b8867d030e19e2035c63500d618d42be406b80d619e209bc5950b5d04c600383a0825f0bbc2ff8f190c6a164c427875a808707ec01580070085020615b8080825b178c51a410385660e6c2578377020504ae36480cc824f33b406641238d920412085c00d021500d60fd8034821707ec00c407d8c3201f2082c007042102ee36480ba81bf24341c9890681b3027c0d640c3800e001476f407780ee0e1c21240a18eee1e641c8409b800e08ea006c63d03f600346a386e708320a241208e1b20321a4c2c5809b1ace0d9c015800501861b4473280a71dda2b540508ad281af04242f482108187386c05b400d801a359c1b380c30b2600ac32c40c3801a1a4c049c66f0de5014630080cc801b07ec31e8051001a024a055ce6f13e5024e37384190515003601581fb0186003405585bb0d2218046b38367000a16cc80a863d000e08442e0811d0026024a061c0ab03f608d43488601034606642d980c30f3a13f2061c00501b102ae00382350c0202ac37586ef018607ec028837f1b9200343488e730c02359c1b3802b0cb2009c0d1824f0b66008c3b684fc818700140cc81a301b102ae0fd805106fe003411583750d2239cc30085e51ace0d9c0158005202a19640558027049e16cc01184fd0616030c1748a0d0b6e1b3441e87d1053a360c76f40c3820a02ea006c1fb001a0142053c007000a170204ec24101ae1442032c6a500c901ae002806b014e413c67e406b8b021b9477f80a70032030c2b1806b009a169c1e3406b9dfe16043728533014e00640618563076a01ac04e85271b1a037c364811e81bf006477084df1842001c1d640a78bfa029a061c22f1d01029e05385810a4e14cc2b18eff0b0e06a406f88e313c6273c4ea89c308be0ddc0618c7d03f62492061c5630b0214cc06140df8ac6160429980df0187413c06140df8ac6047c06f904f0215037e77f85630b02149c0918127014e14cc2c3837712120cfc06f87d91886138482788be824f2cac589837715ed048e2c085270a663bb45608563014e16042998eff0b0e21b429980df0fb23ef408fc0071dbd037e0f081a90e9a1e2416c8007056607ec06f40a78b02149c29986e50ac63bfc32085ff0ea2386c49883c30b563fd46e783671ade01042c5869b1d4a207428c8af115ba241c57b8b01014e295a08ec007018e2ada044c4610111044e0ed8de711c5043e2fb80e08217001c3038a8e821300144cf8cd50173001c4fd830d151d00d631e85931c5e094400880b9006a063a083c103000a26da081c00714220c3466a8af081fb0fa41b585a081e718d472b83eb01e618d472b859307d903ce31a8fe50eb5037e47389390306288206cc14d0175033e31a8ee4819b001405dc007088102de0038012816b001c2e040ab889e0dfc06c409d8b920eaa04dc3831a8d01ee35288c4800f0014003407392160174096815d182d019e5478aab153a240455b895901f601ca02fcae902ea242a023c53b0121007622587f6801718843b3400789ba002c00e81f90b2e0e7431c82ad03f60a2c02385950046322c2ff8239054a3934003865c80171624005405583aa3b0c4ce400b80aa2ad4033818900aa33a402f84fd06160074015807b00162acc04e8aaf0d9a210c3838ab111122a0a005c1fb00160062033c05519d22ada005c6c103f604f42c9844f1c3639cc0f4837f00161a7c0118d77017607bc14d405599d2017c27e830b003a00ac0fd805500321144090806716422cd45a58b5116063d641c98ed91a51019e0fd80190c7a00ac06784fd03f60064090830b08a218f401585930756113c70d8d2906ea179402e8ceb0faa1f243838a8f0262189c072405581561aac0c4809b19d2017c27e830b003a18f401581fb05ca01541ba844f0b5e162c14c8aa9158e2a343668379107a210c3e8880710a603040c8810313d626b403383930c92331c0f685c680ab06245548055151902ae04d8ce900be13f41858e65003a18f401581fb166a27cc5a58b511606061422e86af07261b040558b530b1a02d42d78299016e331a05ac39306ea3b640cb82cf198d02ae0158b5116060e4c59a89f30c7a164c1d5844f1ce603341bf800b028a2d1204dcce900be0c2c05581890d561b3441e87d109fa399400e863d005607ec03d809b01be2a9422e84791bc20dd406085af0b1606443df80b50dbe188441782d11359037e0c486ab0d9a210c403883d0fa218f401581fb01be117423c8de106ea03042d78299032203cc1538a8b0e76098a079c39304da331c16b89ac81bf2a041368aa681b3164c739800a815733a402f801d0c7a00ac0fd807b0156033e567809389fa0c2c04985af0b160a645478ac90d5e39941c981a502862e14663845d135a02de16b82cf18b5024e1ba8a8f0bd22b241c98093034902ae27e809b83f604f42c9844f1c3639cc1bf8023020e1b0405981ef0e8d024e225843480bf33a400e81fb00f6017c00c8ab7003a01ec67481fb00be006456a801d03f601ec02f801919d200ac5678ce900f600740fd805f0032024c04d8ac88127406434d8092813700740fd807b00be00646748d3f0bca33a400e81fb00f6017c00c809b0d823f4c0908451005602dc2d1838907023b6405588af199234a4241839318ba0b5c4e140b78c7a07ec4f285af0b2a07f402f80190c7a0a14776824909ce) (ReplayFast.packedGroup 6 0x7435a86bd014e02340848b13088a0e4c06e85e9168a03cc019408d8d6a0694052853d0566007435f8f1b0d7a029c0cc80051cca1a9c093808d0b1a2c7c580803f027d023629e808d08e6023a093c0a50c5e1ad435e80a703321afc27e83ab02fa0422052c1a5003a1ad435f8f1b0d7a029c0cc86a715462d0458b80a50b1a2d2407984fd07562bec22881210291029636d82b31f5a0baa00ec01d021200ce35a86bf09fa3bec78d81a50d7a029c0cc80051cca1b043538693014a06b42ff8fd7019e0eac06183751b6e11e43e787d70fb600cc0938a3105ce2cea093c3931b6234bc66c853d0b6a1acc51a4033967228ec5a080331691029677d8f1b0bd2029459c8a3b16920e4c15981c2814b3bec78d80a514622cec1598126814b112c0a18b33014a2d0a0d6cb531696290459e8b450b1a0acc046401d8d6a1af405381990d7e18c400e84fd075603cc59e8b45151a2d2c0bec3930d2614f40ae83db02fa34b200ec6b50d7e1af40cc801d1546196c27e8ae900ba0eac0d5c44b08b234a200ec6b50d7e001408e800d0d6a066435e80a7034a1afc78d84fd0756067c0d7801d021225ec48783930c522e143b3401d8a7a007408441198d261a5408c86e90b1d069635a8005136104b60968a3e801728c451f88e708ba002a0cfc6b5033b001404d41998d7e1ad418540638c5e018c18a40338b1a00ca070c0e10419064e013818c831f17fc15282ad03f61eea0b7c1f90d361a4c7b7812586aa1bd206cc00519aa047a024c29101b21d540c740438086012463486350bfe3ee480a855d03462372021c5ff0c6a3f9431a8c970036114c33c865504d203cc05b80a7000a19040b78007008501262ff86bd0d6a03cc36080a70d2618d43d38fb90b5216ac1d38f291e9636dc02486bd0d6a1b0400980a70d7e006c002864102de010e04d811d00860574092416f820e2c042c6816e81e7194c78c85930bfe033c778840901e5003e0078018832313f40dc416389ca2a8a027c163009d063e0b18e768317058c70f415582c637d204ec7930d9e055404e81cc831300144d48b3915460e6c48841878b66288207bc625056a03da0c2c6c903070014092417d8dd218520bcc6b5000a071c0e5811282ef006c7e9417589ae029a004c4490c4e004470d83750bca14fc0048c3282df2b7457b8b0101122bea0b1c16f02c6001c186886282df001442f416399aa21aa0aec53d1a9211843578393099a1fa20adc0050255051e0038710824f163460d814680a3045c0288126817302e44e14073800a01ca086c6b7019a13cc35f8465021a157425d40338db600ca0a7c4c71de905362dc84c7021105261c98d2880ef14e403b40c7800e031a0a3c5e911110516003834e8283001c7ff413d800e20ca097c62d04dd04ae09189f2824b001c14e41118d46062a07fc6231a31039e313817e817f0f6c29f40af83f6359c00c40a98b1a15aa04dc0071b6901d6352833d0c522132039d0430e1501b60398a77000a01b2039c0070c0201ca036c00700d901ce4fb800513360c346768a7680db266c18689f680d716cc035854f0ba6039a025c04b121901ae03581251e2a149c036869507a6006c22a406d8a9e1bd40cf85270a9e1484035806d03ae0f9c5aa406d8a9e198410b817c80d7153c29383510a9e01ac0cc86f680d7006c293826a80cf15a44f9405f8d22006202bc12b110e33b40958601110d01363138110808b11445af401b8c6a0c1c00d403f96020e4c59d403b8b6216a42ca8798803717fc09380070c6a00fc34985ab0076006c11185fb0baa0b2200dc03f007608f435e8635007e1a4c2d582ef008a0134097801b09ea13dc2d480410716004c27d81fb1eca00145018b2504ae3c6c77d836106ea1a5c261855700d61bdc0548c9b0a32308c039404d825e006c27b82ef0c6a00fc34985a900820e2c1b08b250eb613ec63486eb0442029c024cc0d0087004c07d403f80360bbc31a84f70dfe00fc01d806b0b52363c00285ab00820e2c7da8dff028e067409781fb164a095c34f81a3000e0cc4821403f8c6a394c01d806b007e0124026403f80360bbc34d84f7007e015c2c884f5053204bc2cb85950b1602dc00d80c109ee0bbc27a84fb098600ec09780a71e36017c16680b9043e10ec08f82cd1df611ec3ea87cf0f9218440038043053a0e8451f84b50281017e00d84fb00ce006c01d86350af2087a026c01b09ee0bbc31a803f1b3a1a6c02b859109ea0a6409780ff0b2e16542c586ff09f600ec0358023017e004c77d80a7009a019c770817500be245c487890901be0f7c1bb8d0e80cf35c44e1404d951e3b840ba805f1212239c48683770566065a01fc03f145901260ce8146807f164402685970076026a00dc03f0aae006c03585830a5e00ec177804912623f640a74049807e01ac01d8049029d01065d385aa807f155c03585830a660bbc29786351b3a00ec057814f000a37fa01dc55705de01ac31a813d0bfe00ec2d589310d361a4c02080570a5e13dc2c1403b8bfe04bc0fd82ef007604f4441822500d63ed40a2803f0292067400380130346240400381791a4a300201fc03f0bfe001409e88830aae01ac0a285830a5e3ed40fd82ef025e08946ff83e1019e01b403a801300cd051631a85ff045e15e433e413d8bfe371c73d893080d717fc1d2863500d6)) (q (ReplayFast.packedGroup 6 0x1afc35a801b0c5e04ac08d80b50bce00b40028e531d2900de35a8001000a1af406c800b003a029c35f89db139e006c09589c31e8a0352016c11d027a13240774001805e002c17d802f001618bc72980010016006c06c80050d6a1b0435e801903f63a5418680d313fa281c4fd80d700590006017800100220dd435a800b00d6007400d86bf1e361af405380d9000a399434b803d10b204a401b8eed019211f43e787d3007e29d4530874514f900fe04e8ac0807b1af400e802f001601ac00080111c36179435f83750d6a18bc00d8f1b014e03640028e650042280c7298037019211f43ea87d70e0e00f466085ba807b1ad4320884d0db60a9c5a284ed16250006005801b003a1ad40f0802f0c5e1afc35e80a701b21b04000803d1ca600da01ec005023a041405c8131098e040c04740018016006c00e86b503f600bc31786bf0d7a029c06c8005062a394c1f08085006e0324000804b00a6041201bc90d1232242406f80eb120d00ce2638b14805f1b04009800b0036036403580050d6a1b0435e86bf014e3c6c77d802f16a604ac5208b3d0b1a18443e780331642277c54640338d6a002c00d806b0d7e2cf4002812b01b21af40538f1b0d82290430887cf019a399435987e105661a9c349863b151a131c1c98197029e129c1ba80c1015603e482085af037617e2017c00b00d61ad477d8005005e00cc01b803d1aae249201ec00b0d6a1afc0358f1b0d7a029c3608005007a355c49c403d8b1a399435382b3105e200c6ab897904da258201bc6b5001a2622019c6b515a61ad4005806b005e1afc78d86bd014e001473286c10d4e05dc0358efb006628342c68efb056620b440780fb18fd00ce321806b000a278c49289cf10b202a4776831a805f002c03586b51df61af4053801b000a399412f802f13c6019c4d685b3139e02a44068a03086100be005806b0d6a3bec35e80a7000a3994360833d005e282451a81870c8602a44068430805f0cf4005806b0d6a1afc78d86bd014e03640028e65056600742b28b1f16762c0401f80ea803b16cc005c6b50186001435a86bd0332002c01b8033107a00743608e650d2600bc4d4803d00ba189c088816b102901760028140807b004c02e803d134101762f285e72032202a01ec19506ee267a017c01d0016001435a86bd033200dc019883d0fa21afc02e847908f63c5c1ba80c9007a001435a86bd00661b04186814110c200bc502405d88ba031a01bc00b0d8200da00ec00b0d82007401bc0130d6a00140798104803b001435a86bd0332002c019883d0fa21b040098119003a0dd46c1813c80673a9c05a401d833e1b04005801302320fd43018199000a1afc353803d0d9a20f43e887e7018e37846758037003a0dec6a4844306b900760c2800b8332001435a8e650d7a1afc35380a7034a0074019811900160acc02e808d014a1b642c680cf167211744168afb100e09b2067c6b50d7a029c32186210db21afc0678107089617a406e8c32819f1ad435e80a70566117406e8b94814b196c0538b4909fa2c041d5803f0355023602e801d0066046435a86bd014e1afc551808d1651017635a80c3003a00cc05281190d6a033c5a986d900ba03761ad8178819f00743958032814b046435a86bd014e16343958b5280bb069400582b3003a00cc08c81990d6a1afc3538693014a2cec02e8b52814b069400582b3003a00cc35a86bd014e06640028e650d7e1a9c34980a50c4a1cac59e898b0ac20dd40ac40a585662e5422e872b167901762b08375019d002e00e8033023214240d286b50332001473286c1145604b4005872b1481002e35a86bd014e163436c86bf0d8228c422e86a70c42002c0e58e7d13f100ce019805c811f179406a8a1880bb1ad43608a0c80671ad4019805d16962c5c35f8b3915461af40538693011e40642f280d515f5023e35a8033162e01745a586270d7e2ce4551845d034a0acc00e86bd014e06640028e650d2625fc0bc808f169218bc673891103120214064806f03c200041f085ae811f0acc5ca405d8d6a1afc0198b3915461af40538693019e03cc1ba8b490b1a023a019c6b51556017401986b50d7a029c34980cf01e60dd4047858d15a5023e22e81a50566066435a86a705d61b64569408d9666050c574405d8d6a02345858b350892066435e86bf09fa01741d580f0811b00cc0d282b3003a1ad435e80a703321afc353869308ba023467587d50f7a023c19b8179203205642f28121014a34ec01a8a56811f00cc046808f033211740d282b30d6a1af405386c10d7e1a9c06e82eb1db213f42288121164a34a411085bf19c903760cc86bf0d6a13f422881211711029605384fd08a2048476c8d29171210cc01f408f833200cc046845d0d6a1afc34981590042308c27e8b82811b00cc22e81a50566007435a86bd014e001473286bf0d260dd40ac802102f2021c5ca8b1f00c62b741d58190810f0ddc08440338d7e1ad455b401d8d6a1af405381990d7e1a4c78d801d006635cc5948b37161e041c1bb89b908f22cec3ea862f01e61f243838b3d0c4e17a40724033803a1ad435e80a703321b043538033145628ec51a8a210a7a021c50c4033814a007435a86bf1e3606640198b2b161614f435a86bd014e1afc3538ae900ba05746d887eb07b61f7c5998f190ff638b459a4033814a) (ReplayFast.packedGroup 6 0xdb40b7804f0c7a394c07e8d6701360414098802b014e163432180230112047c086801c8207039478940fd81ae1dba07dc19d0202027a07cc3df009d03de0f0888480c7018c037806681e7035401b40f18092035424740ef81aa012429d8e2d098606842468f6b01c5009e0458055004d03b61eb810881d70e4c08440e9899a0422072c4d90211009e28f802681c7148c01340e18a4a009a06fc3e7004d03760b6802681af14b401340d58a52009a049c527004d022e236802680ef18ec03b40818d46357a03ec02b014d014e225810880870324166811e803700441ba808b0211002e2ff800b000e014a005c16f0036002c03e812f00860b1c12b80d4808701f4097804304ae04941aa81a10669010e31a8f2a8017010c005407d82de0d5403e867501261bdc34b8f6e80fb1284040807c81ab0d546d081a11c51020631b8f2b01d2095c0b4407d8036114a029c26900a603cc027405381ae014c312806a80a7029406b8c69014e16343018005001e010c0008e6501ba01f402980d501010376021806b18d2029c0028e650002163407b40d78c06063a02fc2b50566017a02ac559004d003e007805481ab003c7d540d3801e3d6a067c00f0225031e00781d0818b003c09040bd801e139a010c00f004102ee007886c8173003c71a40b7801e280a05ac00f1d3102ce0078eec815f003c6f340ab801e21a2052c00f14a9028e0078a20813f003c54e4097801e2c82047c00f1221023600789b080ff003c4ce407d801e265a039c00f141901ae007895880cf003c5304063801e2512030c00f14f9017e00789f880bb003c480405b801e23ba02bc00f12f1014e007892480a3003c471402580ea1f2c012404f801e2b4a026c63b06fe04da024c467004d00f604f8048807306fc013400f800e003a01bc51d004d00a66408026804726e4084401d99aa001408e401980d6009a009c52b004d003e01b80130b2618bc0118029003200740f9800f0d9201fc066402985f6008e317800500a2008c18680570052018400e4029803a00f400280230d5a042418689a909ca1b344218707009a112c00c81fb0236198c32085bb0cd607cc22887bd00a2015c3178593001e353c029803906ea0e042d3837107b20dac1c6804f0052315201cc0391d29014e366883f0d42091c2b38b8b004e169c07e4023800a1b24084802309ca026a011c01d0c5e1b2401180610199008e3178593001e017c0f98d4f03f601340028603007a1b24084845101a6033404d80e300ba112c01186db0d0a2e2c0138dbb0b4e14a429d80fd0a39008e05e844b0d4220540bf809105f230cc3fc8293013e193c2168861004501360028122807b001436481090bda00f4082404b99ce009a01ec05b000a17940b081090bd603140a240338bd20422017c4470211009e66a8182804b013408440238fe6062a00ec5930c5e003c01286c9003a03cc01e8005000203d4025809b023e02ec08280b509b6179c753883d108a1f443fe8027005e0dd403181470066112c039856f004606a47c8402f907a1f4426d80f3000a1b240828d83032a33ac09e81310382031a013c6c9000a007404d811f09b603cc082804b016a3a9c41e87d10bce18bc0f989e500320dd40198d83038204f2012c0f30c5e012c00e86c9000200140128f6908b6026c08f8105016a279426d8ea706ea3412012c5930c5e0094013802f008216a40b48fb0805f00947f786410d920074079862f0b26012c00080050bca026c08f8105016a003c26d86a9194a051c41e85cd0fa204c401983d11d090096364801d009600942db830b005e1794366883d0fa200ce079801d0d92001404d811f020a051c08e844b13be36441bd813106ea01f409e402f809600941d5801d0d9213f40798005023e041405a8147023a179c01940258b2600043178005009603cc128800f1d0a007401283e507d200ba012c70b064e0cac002804b01e6094401e801d0b26000431780f51816014c017846f0b260dfc1b980630dea09cc256830d0296009444540538e160c9c00280f30d9226a439b812b028e30e46dd400f8402003a025c1a7016d00fe1638544807b06bc0298007003a00dc01e803f00260004002801903a6164c1008067011e012c2d38361203a00ba025c001000e004c2c9801d006e001401e803f0032014c0e9820100ce0c542fb802f809600bc36486a1023e04f40828141016a0ddc22f808d1d4d023e01e801900a6074c10083551945023641e883f0fa211e440480ed0acd019e0b38e490935014e0af803c809700140a3403f9c5e004a01ec03d0d92007400380130002164c317828d007e0f9c1b781c100fa04ec03485b706ea116c0b0830b0d9a20f43e8847901b100fe0008007007a0a34009862f0b2614b400c806907d21e64100816501662cfa01ec0af0d92007401b80070026001404d811f027a04142b984db007e179401e403f800a04f4364831501c20dd405a8d831cf2051a01ec45f09b6001405d86c90b26028c2fb8147016a025c22586a91b6604c41bd8c27107a045406380c10fa206d46c183750022018c7c88798806f001c0798012805f137c0b1402d800a041200ec01d000e0edc009401d8b6600140858e9500d61b24350811f027a050400d81050e8a1f4c1188146800300dc0858037001601ac0008005003a00bc06c86c10d7a))) (q (q (ReplayFast.packedGroup 6 0x3fa012c01907be00140018319001e1b74010864318fe203c715883500a21a040584023802a001404d806b002e013c00c8003048a00840028e2b00f6203c1a180230c1204c2011c6410c8602b43794015833a00fc7f44003800a000c00c809b006e00d40018019014a00840028023002a033c022884d0fae1f2c3a5809f004a002c035811d00ba01bc27483db00760354024802b0302038a01dc11f0176214a015c84d0ffa03040154003807601740528023000500ee0028023015e00d40108043008a00dc035884d0f9600ec04f4045800a1a940464043800a0234002809b006a1a940108005004602bc42687d7013e010c0448023014a009405b4043819a14bc27b83fe8077016407c84e8806b1b6c36c804f006a035c7f4403580461b6402780850076008c02d80630016018403386db003200d4036403b8db60064002809b0db6006400a805d004601ac04f806f0db6006400a80230db2013c0058085005a00d622480448057011c01d4023804200d40118067000a003c03f86a50016013c36c804300da20d43838061089200ac05380330a91010e002807f0d4a002c03086d900320f7c218880d18fe01f2011c04f0086012c003810d000a00dc011811c806f002c0164023800a023401180b50d4a008436c86e30f1220d4407809f00e60acc16c81e100ee006402480d50136022c1ed80370a7603a4048408b8db214fc63f83750822029a03bc023000a023405a86a50db221343f6810d07be133c07d404b8086013c0868005001600b408e8023000a023405a80210db21a94426809f099e1fb4005804b008e0f7c2308d491c4e05cc0474047909a1f2c060804901aa03c424984c306ea0314647840102f60f6c0478047006d012e0118005011a02d401086d90d4a21343fe809f099e030404d803b8892411c04c803a8087001c0118005011a02d4010804f0db2012c00c809f033a010c1ed80d90d4a002c03b802c80871b640118019033a001404680b50d4a1b8c3c4884d0fae1d2c045804300b9022e0008023000a023405a80d910a60174039801d0566022c02a82d9006e03840f086f50dca05441948edb04e9012e0258021013e008c0ce8005011a02d4020811e809718f42c4804f00421b9c02583df0046001404680b50d4a1b6442688350fda203c0498641015201f2049c00110ae1bc405c89328097002c04b804b014500d601a80a48043002c010403b809203547914025804a024c0c686130199009600580250059006e35288511b3e0b640f0801a804b001c039806b002e0acc012803b00b9030e36d86d900aa00e4027403b821a030c31480f5059a033c01d86db011201367bf876680770b34314809b021a030c06486a501160154013803702a20f6c01d81310072013c36c884b10a220346cf8c7f05b203dc053403b80de07242744025802e03d4086806b0c5203640ce805d0cb600ec009809f009a013c36c802480771b6c044803b0ecd03d632d810d01ea012c03940f58aa20332025c5310095005e002808c8007000c04980170319036e1668104816f0364069808708f102b635e80a6813b003c01180b6812718bc0014077810e14fa025c005011a024c36d80051cca0004159804d009e027c06c83df08be01dc02580a680ef16347348c7e8097007c05d809f00ba1b947fa859100563be407a804a809b008400f8005016600fc02e809f011a067401686a5009a002402c81fb00d5013636d86dd01aa013202cc83500121f240f084e901b6016201fc52f007e013637280050b26007c00080f500ba02ec04f80a5006a0214025c4bd00d500fe002808d000a007c2978093023e04c422f805d019202743e780871f79008600281050c4e04c200fc539000a04c4002800b003e189c082401f800a008400f80d7007e01060438102807f14dc08f40218a66026a00fc6e5000600140074017836e057c64a40158006008c317818c8007012c011800b0006359401040038046002c72980ad031a00541ed80030d36005c0ce80010d3a412c00f80771c920dfc085401f8db6002c062801e80770394061401f800a399400086f50a763dfc6fd40038046394c0c6803b04a6005c00a83db015a1b6c0028e650016007c19785bb0006183c6b2819d007e14f4082809f003a00242388a330f2d00fe73286db01b2027c7bf8134803f1b6c00b8005015a3994729884d0fda008c0c6801f007700541ed80231ca6064a00fc253011200040a88b6d0a1d005e0118005016d00560118005016e007c01180ad01121b6c00b8e53000a3994003818d0c06002c41a884d0e0e1fb42888151007e0ccc110869b002a185c3208d650afe395c2f2809b020a0404098401f8046001405b8007002e352c01180ad01121b6c72980051cca063400585d10a7603f4020801f0b3e1854320804d020e00ec2f281090217116482a41098db603146198104820f029c1bf85a71ade11440628d351a4616f466d404d906a1f2402685af0b5603141ba85e51866100404b40419aca394c056802301121b6c0028e65109a1fb42e8853b0002063412986f10c82183c0208e8501f706746a4801c80831b6c0028e65106a1c1c00580410bca03ec01640fd815a000400b800b0dfa1bc2044c45f0185005e0118e53031a408c1298657027202b40008e9b06d206342cc871d1d0a005c16f40239c5e) (ReplayFast.packedGroup 5 0x29c1cd87d503c21ef4008837500a6008a001c005000618cc36d80310011000e00b800700e60acc16680010176036405a86a5000a0034371884d0f121f5c16c81e1001201e4001802f08f90016027800f000a003436c8001016602ec06c8009002a007400f845f00260374013401f800a000404680cd004a003402e804d01b1005602786d90299003e0028e65001a1b6400080b3109a1f5c3718789011a02ec06c80a5056a079400381e100e6000c23e8b9506ea05d2001c005011a0364000845d08be00a400e4001800e000418c80028003005c005820f002e0b3408f80090002359c0354001814a005c00680cd0042013c166809d0dba1a9442687d7001200040f0801106ea00dc7bf8f1319d6005400e400180e60024006801700be02940668021009e097c08780a70d6218c408b86dd059a02743528171001e184c00e80d300020202007c0330156003436e884b0f262054411819d1efe014c331866b175e191401e8ddf0641000600b86a5059a027400680a50dba1b8c3c481e5018200242c9884d0fae212c3c986cf019a000400f803500220dd401b8f7f1e2633ac007801c806f003400c861301a63c4a01ac63100d208cc1ed80df02ae14ec37a81a30f61008635282cd013a1b7441a873d10962034004801f004201ac0418133048a0544053863b0bee3fd405081e101a23d4c13b40219ace0022001c1af00050036005800d02b6036c006c00d004100c600986e6805f0dd4227400d801a18a4035402b81860022014c6a5000a031c00080090016005402780bd014a00a43cd86e30c4200b2014c0090026003a012c63f0011003e02a800f004d005602a8038801f077437a4009800a023400a855f0016114401b809f08920024086800500060c6400786dd00421a940328c2d0ff2208c3f6802501ce199c2f280330c82029c35e85910bb2176c38e85bb009e3934014802b07be3524678824500ad00a6086871d009203bc0794025804200140018319001e005436e809f0d4a212c3c98e2b0f9200240868037000e047407480310e820244024853b0a8202ac03980f300520f6c0a8831f06463e04132834502a9008e075803301d9002600b8003000a39940108319001e00542af803700160314004804f0262047c36e884b0f2621443e988350f92010407280870e8202440a98fe30a7e101c6758c23012a14ec06583db07ba152c22d87ef01c21c5c0a8819b00e100260028131000a399400a803700060c6400786dd0c5e164c004811f03f6021c05f8068802b002c0028105004600540ce800502622164027802500f900ae2c8863d0632003c36e883503f61f242d78375005e)) (q (ReplayFast.packedGroup 1 0x2ec001806b0d4a001c03982b3001e01d411487d71b3e0b640f0801100360dd40ce8fbd0031003e00486310db600ac00c80df003a067409c84c510a6) (ReplayFast.packedGroup 0 0x66a8001072a0022000c00b005a00040068005002e02d406c805d059a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29132 : (runProg 6 (evenMask 217) (s29132,get4 s29132 0) p29132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h79 h84 h94 h96 h100 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29132 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3784,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u114 (R u84 Z906 84) 114),(R (R Z5434 u32 32) u96 96),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R Z1945 u46 46),Z6923,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u114 (R u84 Z2707 84) 114)⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4792,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1118,(R (R (R Z5588 u32 32) u96 96) u100 100),Z1118,Z1118⟩,⟨Z2164,Z7281,Z2164,Z2164⟩,(R u57 Z2936 57)⟩,⟨⟨(R Z518 u15 15),(R (R Z4989 u32 32) u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1389 u92 92),(R Z5703 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2291,Z7770,Z2291,Z2291⟩,Z3321⟩,⟨⟨(R Z677 u46 46),Z5303,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u114 Z1746 114),Z6587,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R Z2501 u128 128),Z3548⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3826,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z969 u67 67) u87 87),Z5462,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1973,Z7012,Z1973,Z1973⟩,(R u62 Z2774 62)⟩,⟨⟨(R u7 Z343 7),(R (R Z4830 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,(R (R Z5609 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2207,Z7385,Z2207,Z2207⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z553,Z5204,Z553,Z553⟩,⟨Z1469,Z5750,Z1469,Z1469⟩,⟨(R Z2345 u125 125),Z7813,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3385⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5341 u32 32) u96 96),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1791,Z6732,Z1791,Z1791⟩,(R u121 Z2551 121),Z3609⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z5506,Z1023,Z1023⟩,⟨Z2036,Z7075,Z2036,Z2036⟩,Z2825⟩,⟨⟨Z440,Z4861,Z440,Z440⟩,⟨(R u121 Z1274 121),(R (R Z5630 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2241,Z7533,Z2241,Z2241⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z583,Z5231,Z583,Z583⟩,⟨(R u62 Z1520 62),Z5821,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2406,Z3446⟩,⟨⟨(R u1 Z814 1),(R Z5360 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1828,Z6857,Z1828,Z1828⟩,Z2632,Z3663⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4317 u32 32) u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1077,Z5540,Z1077,Z1077⟩,⟨(R u57 Z2095 57),Z7182,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2897⟩,⟨⟨Z480,(R (R Z4939 u32 32) u96 96),Z480,Z480⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5664 u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2257,Z7621,Z2257,Z2257⟩,(R u62 Z3192 62)⟩,⟨⟨(R u79 Z629 79),(R Z5256 u100 100),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u65 Z1689 65),Z6087,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2459,Z3498⟩,⟨⟨Z864,Z5394,Z864,Z864⟩,⟨Z1894,Z6888,Z1894,Z1894⟩,Z2664,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3795,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u114 Z910 114),(R (R Z5439 u32 32) u96 96),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1951,Z6933,Z1951,Z1951⟩,Z2743⟩,⟨⟨(R u7 Z305 7),Z4799,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1127 u94 94),(R (R (R Z5593 u32 32) u96 96) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2177,Z7298,Z2177,Z2177⟩,(R u57 Z2941 57)⟩,⟨⟨Z523,Z5010,Z523,Z523⟩,⟨Z1393,Z5714,Z1393,Z1393⟩,⟨Z2295,Z7784,Z2295,Z2295⟩,Z3337⟩,⟨⟨Z696,Z5308,Z696,Z696⟩,⟨(R u114 Z1758 114),Z6675,(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R Z2506 u128 128),Z3570⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1002 84),Z5470,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1984 7),Z7025,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 Z2787 62)⟩,⟨⟨(R u1 Z392 1),(R (R Z4835 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5614 u32 32) u96 96),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2214,Z7417,Z2214,Z2214⟩,(R u57 Z3020 57)⟩,⟨⟨Z557,(R Z5210 u100 100),Z557,Z557⟩,⟨Z1487,Z5759,Z1487,Z1487⟩,⟨(R u126 Z2380 126),Z7823,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3413⟩,⟨⟨Z758,(R (R Z5345 u32 32) u96 96),Z758,Z758⟩,⟨(R (R Z1815 u67 67) u100 100),Z6758,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R (R u114 Z2607 114) u122 122),Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1047,(R (R Z5512 u32 32) u96 96),Z1047,Z1047⟩,⟨Z2044,Z7101,Z2044,Z2044⟩,Z2838⟩,⟨⟨Z459,Z4881,Z459,Z459⟩,⟨(R u121 Z1280 121),(R (R Z5636 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2245,Z7557,Z2245,Z2245⟩,Z3071⟩,⟨⟨(R Z595 u92 92),(R (R Z5236 u32 32) u96 96),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R (R Z1576 u15 15) u32 32) u63 63),Z5848,(R (R (R Z1576 u15 15) u32 32) u63 63),(R (R (R Z1576 u15 15) u32 32) u63 63)⟩,(R (R Z2426 u15 15) u63 63),Z3455⟩,⟨⟨(R u1 Z827 1),Z5366,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1832,Z6864,Z1832,Z1832⟩,Z2645,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4461 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,Z5549,Z1082,Z1082⟩,⟨(R u121 Z2117 121),Z7223,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z2903 u64 64)⟩,⟨⟨Z484,(R (R Z4966 u32 32) u96 96),Z484,Z484⟩,⟨(R u28 Z1346 28),(R Z5670 u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2261,Z7654,Z2261,Z2261⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z637 79),Z5264,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u65 Z1698 65),Z6219,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2475 u46 46) u64 64),Z3505⟩,⟨⟨(R (R Z886 u20 20) u50 50),Z5401,(R (R Z886 u20 20) u50 50),(R (R Z886 u20 20) u50 50)⟩,⟨Z1914,Z6893,Z1914,Z1914⟩,Z2672,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3803,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z940 u20 20),(R Z5445 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1962,Z6940,Z1962,Z1962⟩,Z2761⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4804,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u7 Z1137 7),(R (R Z5598 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2186 u122 122),Z7314,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z2948 57)⟩,⟨⟨Z535,Z5040,Z535,Z535⟩,⟨(R u28 Z1410 28),Z5729,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2320 u46 46),Z7798,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3355⟩,⟨⟨(R Z703 u94 94),Z5320,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1771,Z6713,Z1771,Z1771⟩,(R u121 (R u114 Z2535 114) 121),Z3586⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3837,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1009 84),Z5479,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1992 7),Z7055,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z2806 126)⟩,⟨⟨(R u65 Z418 65),(R Z4840 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R (R Z5620 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2224,Z7455,Z2224,Z2224⟩,(R u57 Z3033 57)⟩,⟨⟨(R u28 Z563 28),Z5214,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5781,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2388 126),Z7833,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3424⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z5350 u32 32) u96 96),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1820,Z6787,Z1820,Z1820⟩,(R (R u114 Z2612 114) u122 122),Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3876,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1058,(R (R Z5517 u32 32) u96 96),Z1058,Z1058⟩,⟨(R (R Z2077 u100 100) u103 103),Z7146,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z2852⟩,⟨⟨Z467,Z4896,Z467,Z467⟩,⟨(R u28 Z1291 28),(R (R Z5647 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2249,Z7599,Z2249,Z2249⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨Z599,(R (R Z5240 u32 32) u96 96),Z599,Z599⟩,⟨(R u79 Z1591 79),Z5866,(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R u79 Z2431 79),Z3470⟩,⟨⟨(R u65 Z843 65),Z5375,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,Z6871,Z1836,Z1836⟩,Z2652,Z3708⟩⟩,⟨⟨⟨Z268,(R (R Z4738 u32 32) u96 96),Z268,Z268⟩,⟨Z1090,Z5559,Z1090,Z1090⟩,⟨(R u121 Z2125 121),Z7261,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2910⟩,⟨⟨Z488,(R (R (R Z4979 u32 32) u96 96) u100 100),Z488,Z488⟩,⟨(R u28 Z1351 28),(R Z5678 u100 100),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2271,Z7673,Z2271,Z2271⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨Z652,Z5273,Z652,Z652⟩,⟨(R u65 Z1704 65),Z6387,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2484,Z3521⟩,⟨⟨(R u84 Z891 84),Z5413,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1922 u69 69),Z6897,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R (R Z2690 u20 20) u50 50),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z945 84),(R Z5452 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1968,Z6976,Z1968,Z1968⟩,(R Z2769 u125 125)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4826 u32 32) u96 96) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),(R (R Z5604 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2193,Z7364,Z2193,Z2193⟩,(R u121 Z2961 121)⟩,⟨⟨Z548,Z5054,Z548,Z548⟩,⟨Z1447,Z5744,Z1447,Z1447⟩,⟨Z2332,Z7804,Z2332,Z2332⟩,Z3376⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5327 u32 32) u96 96),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1782,Z6725,Z1782,Z1782⟩,(R u121 Z2544 121),Z3595⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5490,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u7 Z1997 7),Z7062,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u65 Z427 65),(R Z4847 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),(R (R Z5625 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2237,Z7479,Z2237,Z2237⟩,(R u121 Z3047 121)⟩,⟨⟨Z574,Z5220,Z574,Z574⟩,⟨(R u62 Z1509 62),Z5800,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2394 126),Z7844,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3430⟩,⟨⟨(R u79 Z791 79),(R Z5355 u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1824,Z6823,Z1824,Z1824⟩,Z2620,Z3651⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3881,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5532,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z7159,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,(R (R Z2874 u87 87) u103 103)⟩,⟨⟨Z473,(R (R Z4924 u32 32) u96 96),Z473,Z473⟩,⟨Z1313,(R Z5655 u100 100),Z1313,Z1313⟩,⟨Z2253,Z7614,Z2253,Z2253⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R Z621 u15 15),(R (R Z5245 u32 32) u96 96),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1659,Z6015,Z1659,Z1659⟩,(R u127 Z2439 127),Z3489⟩,⟨⟨(R u65 Z853 65),Z5387,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1844,Z6884,Z1844,Z1844⟩,Z2660,Z3715⟩⟩,⟨⟨⟨Z292,(R Z4772 u100 100),Z292,Z292⟩,⟨Z1103,Z5581,Z1103,Z1103⟩,⟨(R Z2157 u46 46),Z7274,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R Z2925 u128 128)⟩,⟨⟨Z493,(R (R Z4984 u32 32) u96 96),Z493,Z493⟩,⟨Z1384,(R Z5690 u100 100),Z1384,Z1384⟩,⟨Z2284,Z7677,Z2284,Z2284⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z657,Z5283,Z657,Z657⟩,⟨Z1727,Z6469,Z1727,Z1727⟩,Z2491,Z3534⟩,⟨⟨(R u84 Z902 84),Z5429,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1928,Z6909,Z1928,Z1928⟩,Z2697,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3786,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z907,(R (R Z5435 u32 32) u96 96),Z907,Z907⟩,⟨(R Z1948 u46 46),Z6924,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2719⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4795,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1121,(R (R (R Z5589 u32 32) u96 96) u100 100),Z1121,Z1121⟩,⟨Z2171,Z7282,Z2171,Z2171⟩,(R u57 Z2937 57)⟩,⟨⟨(R Z519 u15 15),(R Z4997 u100 100),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1390 u92 92),(R Z5705 u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2292 u100 100),Z7776,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3325⟩,⟨⟨(R Z678 u46 46),Z5304,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u114 Z1755 114),Z6615,(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R Z2503 u128 128),Z3550⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3827,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z997 84),Z5464,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1974,Z7016,Z1974,Z1974⟩,(R u62 Z2780 62)⟩,⟨⟨(R u7 Z344 7),(R (R Z4831 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1198,(R (R Z5610 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2210,Z7386,Z2210,Z2210⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u28 Z554 28),Z5205,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1470,Z5753,Z1470,Z1470⟩,⟨(R Z2346 u125 125),Z7818,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3386⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z5342 u32 32) u96 96),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1805,Z6733,Z1805,Z1805⟩,(R u114 Z2589 114),Z3610⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,(R (R (R Z5509 u32 32) u96 96) u100 100),Z1025,Z1025⟩,⟨Z2038,Z7076,Z2038,Z2038⟩,Z2826⟩,⟨⟨Z452,Z4866,Z452,Z452⟩,⟨(R u121 Z1276 121),(R (R Z5633 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,Z7540,Z2242,Z2242⟩,(R u121 Z3058 121)⟩,⟨⟨Z587,Z5232,Z587,Z587⟩,⟨Z1553,Z5833,Z1553,Z1553⟩,Z2412,Z3447⟩,⟨⟨(R u1 Z817 1),(R Z5361 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1829,Z6858,Z1829,Z1829⟩,Z2634,Z3665⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R (R Z4319 u32 32) u96 96),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨Z1078,Z5542,Z1078,Z1078⟩,⟨(R u57 Z2100 57),Z7196,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R Z2899 u64 64)⟩,⟨⟨Z481,Z4950,Z481,Z481⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5665 u100 100),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2258,Z7622,Z2258,Z2258⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩,⟨⟨Z631,Z5258,Z631,Z631⟩,⟨(R u65 Z1692 65),Z6095,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2461,Z3500⟩,⟨⟨Z869,Z5395,Z869,Z869⟩,⟨Z1897,Z6889,Z1897,Z1897⟩,Z2665,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3799,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R (R Z5440 u32 32) u96 96),Z917,Z917⟩,⟨Z1953,Z6937,Z1953,Z1953⟩,Z2744⟩,⟨⟨(R u7 Z306 7),(R (R Z4800 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1128 u94 94),(R (R (R Z5594 u32 32) u96 96) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2180,Z7299,Z2180,Z2180⟩,(R u57 Z2942 57)⟩,⟨⟨(R u79 Z525 79),Z5019,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u28 Z1397 28),Z5715,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2310,Z7785,Z2310,Z2310⟩,Z3351⟩,⟨⟨(R Z699 u94 94),Z5310,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1760 u100 100),Z6683,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2507,Z3581⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1003 84),Z5471,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1986 7),Z7027,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 Z2792 62)⟩,⟨⟨(R u1 Z398 1),(R (R Z4836 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z5615 u32 32) u96 96),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2217,Z7428,Z2217,Z2217⟩,(R u57 Z3021 57)⟩,⟨⟨(R u28 Z558 28),Z5211,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1490,Z5766,Z1490,Z1490⟩,⟨(R u126 Z2382 126),Z7825,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3415⟩,⟨⟨Z771,(R (R Z5347 u32 32) u96 96),Z771,Z771⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z6760,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,(R (R u114 Z2608 114) u122 122),Z3633⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1048,(R (R Z5513 u32 32) u96 96),Z1048,Z1048⟩,⟨Z2047,Z7112,Z2047,Z2047⟩,(R Z2849 u63 63)⟩,⟨⟨Z460,Z4886,Z460,Z460⟩,⟨Z1282,(R (R Z5643 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2246,Z7562,Z2246,Z2246⟩,(R u28 Z3091 28)⟩,⟨⟨(R Z596 u92 92),(R (R Z5237 u32 32) u96 96),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R (R Z1577 u15 15) u32 32) u63 63),Z5850,(R (R (R Z1577 u15 15) u32 32) u63 63),(R (R (R Z1577 u15 15) u32 32) u63 63)⟩,(R (R Z2427 u15 15) u63 63),Z3456⟩,⟨⟨(R u1 Z828 1),Z5369,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1833,Z6865,Z1833,Z1833⟩,Z2646,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4463 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1084,Z5552,Z1084,Z1084⟩,⟨(R u121 Z2119 121),Z7232,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z2904 u64 64)⟩,⟨⟨Z485,(R Z4967 u100 100),Z485,Z485⟩,⟨(R u28 Z1347 28),(R Z5672 u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2262,Z7661,Z2262,Z2262⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z638 79),Z5265,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1700 65),Z6269,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2477 u46 46) u64 64),Z3506⟩,⟨⟨(R (R Z887 u20 20) u50 50),Z5409,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6894,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,Z2674,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3805,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z941 u20 20),(R Z5447 u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1963,Z6953,Z1963,Z1963⟩,Z2764⟩,⟨⟨(R u7 Z335 7),Z4806,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R (R Z5599 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2187 u122 122),Z7326,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u79 Z538 79),Z5048,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z5730,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨Z2323,Z7799,Z2323,Z2323⟩,Z3357⟩,⟨⟨(R Z704 u94 94),Z5322,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1773,Z6715,Z1773,Z1773⟩,(R u121 (R u114 Z2538 114) 121),Z3589⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3839,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1012 84),Z5481,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1993 7),Z7059,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u65 Z421 65),(R Z4842 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R (R Z5621 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2228,Z7468,Z2228,Z2228⟩,(R u57 Z3034 57)⟩,⟨⟨Z564,Z5215,Z564,Z564⟩,⟨(R (R Z1498 u94 94) u125 125),Z5784,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2390 126),Z7834,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3425⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5352 u100 100),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1821,Z6802,Z1821,Z1821⟩,Z2613,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3877,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1067,(R (R Z5518 u32 32) u96 96),Z1067,Z1067⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z7154,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,(R u127 Z2853 127)⟩,⟨⟨Z469,Z4899,Z469,Z469⟩,⟨(R u28 Z1299 28),(R (R Z5648 u32 32) u96 96),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2250,Z7601,Z2250,Z2250⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z605,(R (R Z5242 u32 32) u96 96),Z605,Z605⟩,⟨(R u127 Z1592 127),Z5869,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u127 Z2433 127),Z3471⟩,⟨⟨(R u65 Z845 65),Z5379,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1837,Z6874,Z1837,Z1837⟩,Z2655,Z3710⟩⟩,⟨⟨⟨Z269,Z4749,Z269,Z269⟩,⟨Z1092,Z5562,Z1092,Z1092⟩,⟨(R u121 Z2126 121),Z7266,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z2911⟩,⟨⟨Z489,(R (R Z4980 u32 32) u96 96),Z489,Z489⟩,⟨Z1358,(R Z5680 u100 100),Z1358,Z1358⟩,⟨Z2272,Z7674,Z2272,Z2272⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z653,Z5274,Z653,Z653⟩,⟨Z1706,Z6425,Z1706,Z1706⟩,Z2485,Z3522⟩,⟨⟨(R u114 (R u84 Z894 84) 114),Z5415,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R (R Z1923 u69 69) u103 103),Z6898,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R u114 Z2693 114),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3822,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z947 84),Z5457,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1969,Z6986,Z1969,Z1969⟩,(R Z2770 u125 125)⟩,⟨⟨(R u7 Z340 7),(R (R Z4827 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R (R Z5605 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2194,Z7371,Z2194,Z2194⟩,(R u121 Z2962 121)⟩,⟨⟨(R u28 Z549 28),(R (R Z5195 u32 32) u96 96),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1450,Z5745,Z1450,Z1450⟩,⟨Z2336,Z7806,Z2336,Z2336⟩,Z3378⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5333,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1787,Z6726,Z1787,Z1787⟩,(R u121 Z2547 121),Z3596⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5492,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2030,Z7069,Z2030,Z2030⟩,(R u126 (R u114 Z2815 114) 126)⟩,⟨⟨(R u65 Z428 65),Z4852,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),(R (R Z5627 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2238,Z7495,Z2238,Z2238⟩,(R u121 Z3048 121)⟩,⟨⟨Z576,(R (R Z5222 u32 32) u96 96),Z576,Z576⟩,⟨(R u62 Z1510 62),Z5812,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2401,Z3441⟩,⟨⟨Z797,(R Z5356 u100 100),Z797,Z797⟩,⟨Z1825,Z6833,Z1825,Z1825⟩,Z2622,Z3653⟩⟩,⟨⟨⟨Z163,(R (R Z3997 u32 32) u96 96),Z163,Z163⟩,⟨(R Z1074 u69 69),Z5533,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2083,Z7160,Z2083,Z2083⟩,Z2878⟩,⟨⟨Z476,(R Z4925 u100 100),Z476,Z476⟩,⟨Z1322,(R Z5660 u100 100),Z1322,Z1322⟩,⟨Z2254,Z7618,Z2254,Z2254⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R Z623 u15 15),(R Z5248 u100 100),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u1 Z1663 1),Z6041,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u127 (R u79 Z2443 79) 127),Z3491⟩,⟨⟨(R u65 Z854 65),Z5388,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z6885,Z1871,Z1871⟩,Z2661,Z3716⟩⟩,⟨⟨⟨Z293,Z4774,Z293,Z293⟩,⟨Z1105,Z5582,Z1105,Z1105⟩,⟨(R Z2159 u46 46),Z7278,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R Z2926 u128 128)⟩,⟨⟨Z503,(R (R Z4986 u32 32) u96 96),Z503,Z503⟩,⟨Z1386,(R Z5691 u100 100),Z1386,Z1386⟩,⟨Z2287,Z7683,Z2287,Z2287⟩,Z3317⟩,⟨⟨Z663,Z5290,Z663,Z663⟩,⟨(R Z1735 u50 50),Z6471,(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z2493,Z3545⟩,⟨⟨(R u114 (R u84 Z903 84) 114),(R (R (R Z5431 u32 32) u96 96) u100 100),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1930,Z6911,Z1930,Z1930⟩,(R u84 Z2699 84),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u114 Z908 114),(R (R Z5436 u32 32) u96 96),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z1949 u46 46),Z6925,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2740⟩,⟨⟨(R Z298 u69 69),Z4796,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1123 u94 94),(R (R (R Z5590 u32 32) u96 96) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2173,Z7283,Z2173,Z2173⟩,(R u57 Z2938 57)⟩,⟨⟨(R u79 Z520 79),(R Z4999 u100 100),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R Z1391 u92 92),Z5710,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2293 u100 100),Z7782,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3326⟩,⟨⟨Z689,Z5305,Z689,Z689⟩,⟨Z1756,Z6639,Z1756,Z1756⟩,(R Z2504 u128 128),Z3563⟩⟩,⟨⟨⟨Z35,Z3828,Z35,Z35⟩,⟨(R u84 Z999 84),Z5466,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1975,Z7018,Z1975,Z1975⟩,(R u62 Z2781 62)⟩,⟨⟨Z387,(R (R Z4833 u32 32) u96 96),Z387,Z387⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5612 u32 32) u96 96),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2212,Z7387,Z2212,Z2212⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z555,Z5206,Z555,Z555⟩,⟨Z1472,Z5754,Z1472,Z1472⟩,⟨(R Z2347 u125 125),Z7821,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3388⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5343 u32 32) u96 96),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6742,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,(R u114 Z2598 114),Z3611⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,(R (R Z5510 u32 32) u96 96),Z1032,Z1032⟩,⟨Z2041,Z7078,Z2041,Z2041⟩,Z2831⟩,⟨⟨Z453,Z4869,Z453,Z453⟩,⟨(R u121 Z1277 121),(R (R Z5634 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2243,Z7546,Z2243,Z2243⟩,(R u121 Z3059 121)⟩,⟨⟨Z590,Z5233,Z590,Z590⟩,⟨Z1564,Z5835,Z1564,Z1564⟩,(R Z2423 u15 15),Z3451⟩,⟨⟨(R u1 Z823 1),Z5363,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1830,Z6859,Z1830,Z1830⟩,Z2635,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4441 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,Z5544,Z1079,Z1079⟩,⟨(R u121 Z2112 121),Z7209,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z2900 u64 64)⟩,⟨⟨Z482,(R (R Z4953 u32 32) u96 96),Z482,Z482⟩,⟨Z1341,(R Z5667 u100 100),Z1341,Z1341⟩,⟨Z2259,Z7623,Z2259,Z2259⟩,(R u126 Z3207 126)⟩,⟨⟨Z632,Z5259,Z632,Z632⟩,⟨(R u65 Z1694 65),Z6155,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2463,Z3501⟩,⟨⟨Z881,Z5399,Z881,Z881⟩,⟨Z1903,Z6890,Z1903,Z1903⟩,Z2666,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3800,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,(R (R Z5441 u32 32) u96 96),Z935,Z935⟩,⟨Z1955,Z6938,Z1955,Z1955⟩,Z2748⟩,⟨⟨(R u7 Z309 7),(R Z4801 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5595 u32 32) u96 96) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2183 u122 122),Z7300,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u79 Z526 79),Z5027,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u28 Z1398 28),Z5722,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2316 u46 46),Z7786,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3352⟩,⟨⟨(R Z701 u94 94),(R (R Z5314 u32 32) u96 96),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1765,Z6691,Z1765,Z1765⟩,(R u57 Z2518 57),Z3583⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1006 84),Z5474,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1987 7),Z7047,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z2800 126)⟩,⟨⟨(R u1 Z405 1),(R Z4838 u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1221 84),(R (R Z5617 u32 32) u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2220,Z7430,Z2220,Z2220⟩,(R u57 Z3022 57)⟩,⟨⟨(R u28 Z560 28),Z5212,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5772,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2384 126),Z7827,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3418⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z5348 u32 32) u96 96),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6764,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R (R u114 Z2610 114) u122 122),Z3635⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1049,(R (R Z5514 u32 32) u96 96),Z1049,Z1049⟩,⟨Z2052,Z7122,Z2052,Z2052⟩,(R Z2850 u63 63)⟩,⟨⟨Z461,Z4887,Z461,Z461⟩,⟨Z1288,(R (R Z5644 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2247,Z7572,Z2247,Z2247⟩,(R Z3092 u64 64)⟩,⟨⟨(R Z597 u92 92),(R (R Z5238 u32 32) u96 96),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R (R Z1578 u15 15) u32 32) u63 63),Z5863,(R (R (R Z1578 u15 15) u32 32) u63 63),(R (R (R Z1578 u15 15) u32 32) u63 63)⟩,Z2428,Z3458⟩,⟨⟨(R u1 Z830 1),Z5370,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1834,Z6867,Z1834,Z1834⟩,Z2649,Z3689⟩⟩,⟨⟨⟨Z247,Z4734,Z247,Z247⟩,⟨Z1086,Z5556,Z1086,Z1086⟩,⟨(R u121 Z2121 121),Z7242,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2907⟩,⟨⟨Z486,Z4975,Z486,Z486⟩,⟨(R u28 Z1349 28),(R Z5673 u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2267,Z7667,Z2267,Z2267⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z641 79),Z5266,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u65 Z1701 65),Z6271,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2478 u46 46) u64 64),Z3517⟩,⟨⟨(R (R Z888 u20 20) u50 50),Z5410,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R (R Z1920 u69 69) u103 103),Z6895,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,Z2683,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z942 u20 20),(R Z5449 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1965,Z6965,Z1965,Z1965⟩,(R Z2766 u125 125)⟩,⟨⟨(R u7 Z336 7),Z4810,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R (R Z5601 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2188 u122 122),Z7337,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z543 u67 67),Z5049,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z5734,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2326,Z7801,Z2326,Z2326⟩,Z3359⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5324,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1776,Z6716,Z1776,Z1776⟩,(R u121 (R u114 Z2541 114) 121),Z3591⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3840,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1015 84),Z5486,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1995 7),Z7060,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u114 Z2809 114) 126)⟩,⟨⟨(R u65 Z422 65),(R Z4844 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R (R Z5622 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2233,Z7470,Z2233,Z2233⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u28 Z565 28),Z5218,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1499 u125 125),Z5786,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2391 126),Z7835,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3427⟩,⟨⟨(R u79 Z785 79),(R Z5353 u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1822,Z6812,Z1822,Z1822⟩,Z2617,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3878,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R Z5519 u32 32) u96 96),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z7156,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,(R u127 Z2856 127)⟩,⟨⟨Z470,Z4901,Z470,Z470⟩,⟨(R u28 Z1300 28),(R (R Z5650 u32 32) u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2251,Z7606,Z2251,Z2251⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨Z609,(R (R Z5243 u32 32) u96 96),Z609,Z609⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6005,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u79 Z2434 79),Z3472⟩,⟨⟨(R u65 Z847 65),Z5380,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1838,Z6876,Z1838,Z1838⟩,Z2657,Z3712⟩⟩,⟨⟨⟨Z290,Z4768,Z290,Z290⟩,⟨Z1098,Z5564,Z1098,Z1098⟩,⟨(R u121 Z2128 121),Z7267,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z2914⟩,⟨⟨Z491,(R (R Z4981 u32 32) u96 96),Z491,Z491⟩,⟨Z1379,(R Z5684 u100 100),Z1379,Z1379⟩,⟨Z2275,Z7675,Z2275,Z2275⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z654,Z5275,Z654,Z654⟩,⟨Z1712,Z6427,Z1712,Z1712⟩,Z2487,Z3524⟩,⟨⟨(R u114 Z899 114),(R (R Z5418 u32 32) u96 96),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1924,Z6899,Z1924,Z1924⟩,(R u114 Z2694 114),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z952 84),Z5460,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1971,Z7003,Z1971,Z1971⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 Z341 7),(R (R Z4828 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),(R (R Z5606 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2196,Z7383,Z2196,Z2196⟩,(R u121 Z2963 121)⟩,⟨⟨Z551,Z5197,Z551,Z551⟩,⟨Z1455,Z5747,Z1455,Z1455⟩,⟨(R Z2342 u125 125),Z7808,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3382⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5338,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1788,Z6727,Z1788,Z1788⟩,(R u121 Z2548 121),Z3606⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5500,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z2032,Z7073,Z2032,Z2032⟩,(R u126 (R u114 Z2816 114) 126)⟩,⟨⟨(R u65 Z430 65),Z4856,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R (R Z5628 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2239,Z7506,Z2239,Z2239⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z577,(R Z5223 u100 100),Z577,Z577⟩,⟨(R u62 Z1518 62),Z5814,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2402,Z3443⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5358 u100 100),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1826,Z6850,Z1826,Z1826⟩,Z2623,Z3656⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z3999 u32 32) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5538,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u57 Z2086 57),Z7163,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2885⟩,⟨⟨Z478,Z4927,Z478,Z478⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5661 u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2255,Z7619,Z2255,Z2255⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R Z625 u15 15),(R Z5254 u100 100),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u1 Z1666 1),Z6043,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u127 (R u79 Z2446 79) 127),Z3493⟩,⟨⟨(R u65 Z856 65),Z5390,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1874,Z6886,Z1874,Z1874⟩,Z2662,Z3718⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4786 u32 32) u96 96),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1108,Z5584,Z1108,Z1108⟩,⟨(R Z2161 u46 46),Z7279,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R Z2930 u128 128)⟩,⟨⟨(R Z514 u15 15),(R (R Z4987 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1387,(R Z5700 u100 100),Z1387,Z1387⟩,⟨(R Z2289 u100 100),Z7699,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3318⟩,⟨⟨Z664,Z5294,Z664,Z664⟩,⟨Z1743,Z6473,Z1743,Z1743⟩,Z2495,Z3546⟩,⟨⟨(R u84 Z904 84),(R (R Z5432 u32 32) u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1931,Z6912,Z1931,Z1931⟩,(R u114 Z2703 114),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u114 Z909 114),(R (R Z5438 u32 32) u96 96),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1950 u46 46),Z6926,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z2741⟩,⟨⟨(R u7 Z302 7),Z4797,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1124 u94 94),(R (R (R Z5591 u32 32) u96 96) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2175,Z7294,Z2175,Z2175⟩,(R u57 Z2940 57)⟩,⟨⟨Z522,(R Z5000 u100 100),Z522,Z522⟩,⟨(R Z1392 u92 92),Z5713,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2294 u100 100),Z7783,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3335⟩,⟨⟨Z693,Z5307,Z693,Z693⟩,⟨(R u114 Z1757 114),Z6673,(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R Z2505 u128 128),Z3566⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1000 84),Z5468,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1981 7),Z7023,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 Z2786 62)⟩,⟨⟨(R u1 Z389 1),(R (R Z4834 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1205 u20 20),(R (R Z5613 u32 32) u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2213,Z7405,Z2213,Z2213⟩,Z3018⟩,⟨⟨(R u28 Z556 28),(R (R Z5209 u32 32) u96 96),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1484,Z5756,Z1484,Z1484⟩,⟨(R u126 Z2377 126),Z7822,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3412⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5344 u32 32) u96 96),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6744,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R u114 Z2602 114),Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1046,(R (R Z5511 u32 32) u96 96),Z1046,Z1046⟩,⟨Z2042,Z7089,Z2042,Z2042⟩,Z2832⟩,⟨⟨Z456,Z4874,Z456,Z456⟩,⟨(R u121 Z1279 121),(R (R Z5635 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2244,Z7548,Z2244,Z2244⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z593 u92 92),(R (R (R Z5235 u32 32) u96 96) u100 100),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5845,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,(R (R Z2425 u15 15) u63 63),Z3454⟩,⟨⟨(R u1 Z825 1),Z5365,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1831,Z6861,Z1831,Z1831⟩,Z2637,Z3674⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4457 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1081,Z5548,Z1081,Z1081⟩,⟨(R u121 Z2115 121),Z7221,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z2902 u64 64)⟩,⟨⟨Z483,Z4964,Z483,Z483⟩,⟨(R u28 Z1343 28),(R Z5669 u100 100),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2260,Z7637,Z2260,Z2260⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z635,Z5261,Z635,Z635⟩,⟨(R u65 Z1695 65),Z6209,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2472,Z3503⟩,⟨⟨(R Z885 u20 20),Z5400,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1905,Z6892,Z1905,Z1905⟩,Z2671,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u20 20),(R Z5444 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1957,Z6939,Z1957,Z1957⟩,Z2758⟩,⟨⟨(R u7 Z316 7),Z4803,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5596 u32 32) u96 96) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2185 u122 122),Z7301,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u57 Z2946 57)⟩,⟨⟨Z529,Z5034,Z529,Z529⟩,⟨(R u28 Z1404 28),Z5723,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2318 u46 46),Z7797,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3353⟩,⟨⟨(R Z702 u94 94),Z5318,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1768,Z6695,Z1768,Z1768⟩,(R u57 Z2521 57),Z3585⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3835,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1008 84),Z5476,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1990 7),Z7049,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u114 Z2803 114) 126)⟩,⟨⟨(R u65 Z415 65),(R Z4839 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R Z5618 u32 32) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2222,Z7438,Z2222,Z2222⟩,(R u57 Z3032 57)⟩,⟨⟨(R u28 Z562 28),Z5213,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5780,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2386 126),Z7828,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3422⟩,⟨⟨(R Z780 u15 15),(R (R Z5349 u32 32) u96 96),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1819,Z6773,Z1819,Z1819⟩,(R (R u114 Z2611 114) u122 122),Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1056,(R (R Z5516 u32 32) u96 96),Z1056,Z1056⟩,⟨Z2070,Z7139,Z2070,Z2070⟩,(R Z2851 u63 63)⟩,⟨⟨Z462,Z4895,Z462,Z462⟩,⟨(R u28 Z1290 28),(R (R Z5645 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2248,Z7582,Z2248,Z2248⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨(R Z598 u92 92),(R (R Z5239 u32 32) u96 96),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1579 u15 15) u63 63),Z5864,(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,(R u127 Z2430 127),Z3469⟩,⟨⟨(R u65 Z840 65),Z5371,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1835,Z6869,Z1835,Z1835⟩,Z2651,Z3707⟩⟩,⟨⟨⟨Z267,Z4735,Z267,Z267⟩,⟨Z1088,Z5557,Z1088,Z1088⟩,⟨(R u121 Z2123 121),Z7259,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2908⟩,⟨⟨Z487,Z4977,Z487,Z487⟩,⟨(R u28 Z1350 28),(R Z5677 u100 100),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2269,Z7669,Z2269,Z2269⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z650 u69 69),Z5268,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1703 65),Z6335,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2480 u46 46) u64 64),Z3519⟩,⟨⟨(R (R Z890 u20 20) u50 50),Z5412,(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨(R (R Z1921 u69 69) u103 103),Z6896,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R (R Z2689 u20 20) u50 50),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R Z5451 u100 100),Z943,Z943⟩,⟨Z1966,Z6975,Z1966,Z1966⟩,(R Z2767 u125 125)⟩,⟨⟨(R u7 Z337 7),(R (R Z4813 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R (R Z5603 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,Z7347,Z2189,Z2189⟩,(R u121 Z2957 121)⟩,⟨⟨Z546,Z5052,Z546,Z546⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),Z5736,(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨Z2330,Z7803,Z2330,Z2330⟩,Z3373⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5325,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1779,Z6723,Z1779,Z1779⟩,(R u121 (R u114 Z2542 114) 121),Z3594⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3841,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5489,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1996 7),Z7061,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u65 Z424 65),(R Z4846 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R (R Z5623 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2236,Z7474,Z2236,Z2236⟩,(R u121 Z3046 121)⟩,⟨⟨(R u28 Z566 28),Z5219,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u62 Z1507 62),Z5794,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 Z2393 126),Z7842,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3428⟩,⟨⟨(R u79 Z788 79),(R Z5354 u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1823,Z6814,Z1823,Z1823⟩,Z2619,Z3649⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5530 u100 100),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R (R Z2080 u72 72) u103 103),Z7158,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u127 Z2862 127)⟩,⟨⟨Z472,Z4921,Z472,Z472⟩,⟨(R u28 Z1302 28),(R Z5653 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2252,Z7612,Z2252,Z2252⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z620 u15 15),(R (R Z5244 u32 32) u96 96),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6007,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 (R u79 Z2437 79) 127),Z3473⟩,⟨⟨(R u65 Z849 65),Z5383,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1839,Z6879,Z1839,Z1839⟩,Z2658,Z3713⟩⟩,⟨⟨⟨Z291,(R (R Z4771 u32 32) u96 96),Z291,Z291⟩,⟨Z1101,Z5570,Z1101,Z1101⟩,⟨Z2131,Z7272,Z2131,Z2131⟩,Z2923⟩,⟨⟨Z492,(R (R Z4982 u32 32) u96 96),Z492,Z492⟩,⟨Z1381,(R Z5685 u100 100),Z1381,Z1381⟩,⟨Z2281,Z7676,Z2281,Z2281⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z655,Z5282,Z655,Z655⟩,⟨Z1723,Z6435,Z1723,Z1723⟩,Z2489,Z3531⟩,⟨⟨(R u84 Z901 84),Z5424,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1925,Z6900,Z1925,Z1925⟩,(R u114 (R u84 Z2696 84) 114),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,Z5461,Z958,Z958⟩,⟨Z1972,Z7010,Z1972,Z1972⟩,Z2772⟩,⟨⟨(R u7 Z342 7),(R (R Z4829 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R (R Z5608 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2198,Z7384,Z2198,Z2198⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u28 Z552 28),Z5198,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1461,Z5748,Z1461,Z1461⟩,⟨(R Z2344 u125 125),Z7810,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3384⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R (R Z5340 u32 32) u96 96) u100 100),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1790,Z6731,Z1790,Z1790⟩,(R u121 Z2550 121),Z3608⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5504,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z2035,Z7074,Z2035,Z2035⟩,(R u126 Z2818 126)⟩,⟨⟨Z436,Z4857,Z436,Z436⟩,⟨(R u121 Z1271 121),(R (R Z5629 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2240,Z7516,Z2240,Z2240⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z581,Z5224,Z581,Z581⟩,⟨(R u62 Z1519 62),Z5819,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2403,Z3445⟩,⟨⟨Z811,(R Z5359 u100 100),Z811,Z811⟩,⟨Z1827,Z6856,Z1827,Z1827⟩,Z2629,Z3658⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4263 u32 32) u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1076,Z5539,Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z7165,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2888⟩,⟨⟨Z479,Z4935,Z479,Z479⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5663 u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2256,Z7620,Z2256,Z2256⟩,(R u62 Z3181 62)⟩,⟨⟨(R u79 Z628 79),(R Z5255 u100 100),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u1 Z1672 1),Z6083,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2454,Z3495⟩,⟨⟨Z859,Z5393,Z859,Z859⟩,⟨Z1879,Z6887,Z1879,Z1879⟩,Z2663,Z3719⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4790,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1114,(R (R (R Z5587 u32 32) u96 96) u100 100),Z1114,Z1114⟩,⟨(R Z2162 u46 46),Z7280,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u57 Z2935 57)⟩,⟨⟨(R Z515 u15 15),(R (R Z4988 u32 32) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1388 u92 92),(R Z5702 u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2290 u100 100),Z7706,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3319⟩,⟨⟨(R Z675 u46 46),Z5296,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u114 Z1744 114),Z6477,(R u114 Z1744 114),(R u114 Z1744 114)⟩,Z2498,Z3547⟩,⟨⟨(R u114 (R u84 Z905 84) 114),(R (R Z5433 u32 32) u96 96),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1937,Z6919,Z1937,Z1937⟩,(R u114 (R u84 Z2705 84) 114),Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29132 ok29132)
