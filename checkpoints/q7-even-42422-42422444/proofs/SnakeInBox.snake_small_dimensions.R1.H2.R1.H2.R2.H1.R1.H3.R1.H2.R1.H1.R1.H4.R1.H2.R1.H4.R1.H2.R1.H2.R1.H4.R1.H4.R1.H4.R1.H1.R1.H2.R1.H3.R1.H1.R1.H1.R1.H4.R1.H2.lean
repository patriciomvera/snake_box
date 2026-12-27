import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s40950 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17248936127) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 8264979100320919928860) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 125358553464916) (lf 125908377182403) (lf 125908377182403)) (node (lf 12986944728738600517664) (lf 6124985642184786214924) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 112710479093893) (lf 3211559) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167055019) (lf 11543461932) (lf 129205167055019) (lf 129205167055019)) (node (lf 112713566560397) (lf 8486466160781729382484) (lf 112713566560397) (lf 112713566560397)) (node (lf 108203214755541699262988326) (lf 7453250307880231714852) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 46732801122323) (lf 3490133) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849709) (lf 1008922871206674484) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704933443) (lf 134704134053968) (lf 5704933443) (lf 5704933443)) (lf 62129856929839)) (node (node (lf 33537051025429) (lf 3506557) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916399583387) (lf 1035927976699183158) (lf 103916399583387) (lf 103916399583387)) (node (lf 136903762043093) (lf 1103489672657010736) (lf 136903762043093) (lf 136903762043093)) (lf 2023635))) (node (node (node (lf 1335431) (lf 3162371) (lf 1335431) (lf 1335431)) (node (lf 10773132750418740527108) (lf 8412634117704157593628) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12027736550504384708614) (lf 16107044954) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9445746396616225063072) (lf 7969732107153134878732) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 647199) (lf 3244337) (lf 647199) (lf 647199)) (node (lf 33538393350157) (lf 8265105209906579554348) (lf 33538393350157) (lf 33538393350157)) (node (lf 6376005711) (lf 9150611997831264501844) (lf 6376005711) (lf 6376005711)) (node (lf 66528037642343) (lf 972868785957175334) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10256777031044682629126) (lf 3440993) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550824099) (lf 1035951066443415604) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726248130400632900) (lf 16442523656) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16040943847)) (node (node (lf 6936696433977169445004) (lf 14362402902) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4094009373) (lf 112162668904506) (lf 4094009373) (lf 4094009373)) (node (lf 52232909840411) (lf 134703328591940) (lf 52232909840411) (lf 52232909840411)) (lf 8121147479))) (node (node (node (lf 11074117765) (lf 3244301) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912193109417990) (lf 8486529180390187106332) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 118761216065732) (lf 136355548954736) (lf 118761216065732) (lf 118761216065732)) (node (lf 1876069) (lf 7453232284685629177876) (lf 1876069) (lf 1876069))) (node (node (lf 2214731789) (lf 3277119) (lf 2214731789) (lf 2214731789)) (node (lf 6936768500368374268044) (lf 963870381587218484) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714439) (lf 9150611998930776129622) (lf 16040714439) (lf 16040714439)) (node (lf 131407411962027) (lf 909831585313407038) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14563860629) (lf 3457387) (lf 14563860629) (lf 14563860629)) (node (lf 4228309031) (lf 9150422830154240180278) (lf 4228309031) (lf 4228309031)) (node (lf 52232641470535) (lf 1103503963892465676) (lf 52232641470535) (lf 52232641470535)) (lf 13577312605488510795824)) (node (node (lf 6375858207) (lf 1008923973335646294) (lf 6375858207) (lf 6375858207)) (node (lf 12819325087) (lf 8634031091878768312378) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 1103512765085892696) (lf 6241755165) (lf 6241755165)) (lf 8121147497))) (node (node (node (lf 145136608681990) (lf 3162395) (lf 145136608681990) (lf 145136608681990)) (node (lf 1441956) (lf 100067101294636) (lf 1441956) (lf 1441956)) (node (lf 1053955576194228418) (lf 1117004865827717196) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 125909316706469) (lf 7453250302382673575962) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1204243) (lf 3244363) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 15033172020) (lf 7449600047) (lf 7449600047)) (node (lf 16174948559) (lf 1117024657037197402) (lf 16174948559) (lf 16174948559)) (lf 7315693645)) (node (node (lf 85232590957989897477251082) (lf 3506547) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1107986125593821334) (lf 8633995060882726027318) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122609976533143) (lf 1103478676735262756) (lf 122609976533143) (lf 122609976533143)) (lf 958547)) (node (node (lf 10625756950164884652048) (lf 1053928081825628188) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161633475) (lf 9150620990736868098106) (lf 14161633475) (lf 14161633475)) (node (lf 12913148743045081579550) (lf 792726996127137800) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 893021)))) (node (node (node (node (lf 155659) (lf 16040845503) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 116558702215196) (lf 11476983971) (lf 11476983971)) (node (lf 15369674949) (lf 136353669906516) (lf 15369674949) (lf 15369674949)) (node (lf 123710025179345) (lf 7231790286609372577804) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 918820095555379332) (lf 3326247) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1053944579064430763) (lf 128654404042796) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 130306155323533) (lf 1026937269984641108) (lf 130306155323533) (lf 130306155323533)) (node (lf 135805726941383) (lf 792723701350400036) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10182981046450943836164) (lf 3490135) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 132503030833297) (lf 1080980466318344244) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586627) (lf 134700912082952) (lf 6107586627) (lf 6107586627)) (lf 110620845065368920025317422)) (node (node (lf 85837127663780156267462668) (lf 11543830572) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 102816351084699) (lf 8855446061760190873654) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885015) (lf 936845487771353136) (lf 16711885015) (lf 16711885015)) (lf 1728691))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 15369281699) (lf 8412670146501176623132) (lf 15369281699) (lf 15369281699)) (node (lf 14430036163) (lf 128657893703776) (lf 14430036163) (lf 14430036163)) (node (lf 7181492323) (lf 7969759128750899150860) (lf 7181492323) (lf 7181492323))) (node (node (lf 1302673) (lf 3473717) (lf 1302673) (lf 1302673)) (node (lf 90673421238059478307602444) (lf 9150593961442522431532) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449731147) (lf 8855491114249139077204) (lf 7449731147) (lf 7449731147)) (node (lf 1621361844068098148) (lf 7453340383171314171946) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 10671546515) (lf 3391845) (lf 10671546515) (lf 10671546515)) (node (lf 3557187621) (lf 1053967664244621364) (lf 3557187621) (lf 3557187621)) (node (lf 102762974726248130400518164) (lf 666609718919331852) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16040911055)) (node (node (lf 8117414155484147122316) (lf 15435874315) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 103916332482716) (lf 123157785346106) (lf 103916332482716) (lf 103916332482716)) (node (lf 104576584825608357357895706) (lf 134703462809670) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 7986667575))) (node (node (node (lf 13221798021) (lf 3211535) (lf 13221798021) (lf 13221798021)) (node (lf 15503515811) (lf 819749693805723692) (lf 15503515811) (lf 15503515811)) (node (lf 14497218756) (lf 8412670172889455689804) (lf 14497218756) (lf 14497218756)) (node (lf 59930162520133) (lf 7453178242589612261398) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 3288473609) (lf 3457347) (lf 3288473609) (lf 3288473609)) (node (lf 8707709974640019669132) (lf 1116992771199516724) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412365) (lf 8855491115348650704982) (lf 53331750412365) (lf 53331750412365)) (node (lf 1071986469458690218) (lf 972886378143219782) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 118757994446996) (lf 3260783) (lf 118757994446996) (lf 118757994446996)) (node (lf 34638307581975) (lf 12214550582) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 134700107366420) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141303419363505)) (node (node (lf 14966595743) (lf 8412490002516081475612) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 8634040099078023069754) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 792710503452475400) (lf 14832804045) (lf 14832804045)) (lf 1153058410315284696))) (node (node (node (lf 614411) (lf 3326235) (lf 614411) (lf 614411)) (node (lf 58827831877675) (lf 8633895976193365557292) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 8855446073854818779212) (lf 1679437) (lf 1679437)) (node (lf 9003074083391570215076) (lf 7453367395972985421850) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5570256915) (lf 3391821) (lf 5570256915) (lf 5570256915)) (node (lf 16040468655) (lf 16107044916) (lf 16040468655) (lf 16040468655)) (node (lf 14027432081) (lf 9150666047623862812768) (lf 14027432081) (lf 14027432081)) (lf 15906726117)) (node (node (lf 102815008792731) (lf 3408249) (lf 102815008792731) (lf 102815008792731)) (node (lf 20938407988) (lf 8265096208204882935862) (lf 20938407988) (lf 20938407988)) (node (lf 8191327264458147414166) (lf 909818392046288934) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1007715)) (node (node (lf 15100813471) (lf 7527091322972686172188) (lf 15100813471) (lf 15100813471)) (node (lf 46734412128323) (lf 116561923440716) (lf 46734412128323) (lf 46734412128323)) (node (lf 15101321423) (lf 909834881834975240) (lf 15101321423) (lf 15101321423)) (lf 2105589)))) (node (node (node (node (lf 548883) (lf 140753462083774) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 125354795368476) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289221) (lf 126458199326806) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890896033) (lf 7969660049559096819724) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 139275) (lf 3260715) (lf 139275) (lf 139275)) (node (lf 33538393350187) (lf 918828888023990316) (lf 33538393350187) (lf 33538393350187)) (node (lf 8117504253868195217548) (lf 8412724220483030745172) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1108016365720846534) (lf 7453340380972290916390) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 117108525670547) (lf 3473755) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 1117010363385823284) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 134703462531080) (lf 14295916691) (lf 14295916691)) (lf 132507192090855)) (node (node (lf 86322065875085) (lf 12214255623) (lf 86322065875085) (lf 86322065875085)) (node (lf 846779546229620890) (lf 8855464076158700388406) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101272277) (lf 909831586185822270) (lf 15101272277) (lf 15101272277)) (lf 958565))) (node (node (node (lf 1409359877) (lf 3178761) (lf 1409359877) (lf 1409359877)) (node (lf 15369281669) (lf 1026906483659063324) (lf 15369281669) (lf 15369281669)) (node (lf 15503909063) (lf 128658162139236) (lf 15503909063) (lf 15503909063)) (node (lf 15369789635) (lf 7453340366678639755276) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433735) (lf 3277113) (lf 1433735) (lf 1433735)) (node (lf 130304007577771) (lf 8634112148975479734316) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448523) (lf 1035945568885227606) (lf 14027448523) (lf 14027448523)) (node (lf 59930564976683) (lf 8191264189316566958122) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 14429708439) (lf 3539301) (lf 14429708439) (lf 14429708439)) (node (lf 4094074917) (lf 1080990361923141684) (lf 4094074917) (lf 4094074917)) (node (lf 9003002018649834406036) (lf 1103475376589717516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 62129856913489)) (node (node (lf 2214846487) (lf 16643981319) (lf 2214846487) (lf 2214846487)) (node (lf 11732412989545260630046) (lf 131953878499386) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241869909) (lf 1103503968053215306) (lf 6241869909) (lf 6241869909)) (lf 16712130743))) (node (node (node (lf 581639) (lf 3326223) (lf 581639) (lf 581639)) (node (lf 127005875364007) (lf 954857684640104492) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979607107) (lf 9150539935839179931724) (lf 58829979607107) (lf 58829979607107)) (node (lf 59930162274341) (lf 7453250300183650320406) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 5436219409) (lf 3162439) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 1026922976333217844) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502292496) (lf 1053965465221333082) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1941613)) (node (node (lf 14496825492) (lf 3408241) (lf 14496825492) (lf 14496825492)) (node (lf 100617327796375) (lf 128655075131446) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881991) (lf 1103503964831989786) (lf 122610110881991) (lf 122610110881991)) (lf 1153054011731837136)) (node (node (lf 12819095703) (lf 10469408796) (lf 12819095703) (lf 12819095703)) (node (lf 97322144410151951708749891) (lf 1116994970223067194) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1826911) (lf 909809593067159560) (lf 1826911) (lf 1826911)) (lf 140754200461528))) (node (node (node (lf 81000833945388945089052676) (lf 3522845) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532266470469812234) (lf 837764094731173932) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 42336231399437) (lf 8855464088253328293964) (lf 42336231399437) (lf 42336231399437)) (node (lf 61029942616135) (lf 7453250305681208459296) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14161191059) (lf 3178833) (lf 14161191059) (lf 14161191059)) (node (lf 12819226791) (lf 1008918473160097844) (lf 12819226791) (lf 12819226791)) (node (lf 16175079633) (lf 8855491123045232099428) (lf 16175079633) (lf 16175079633)) (lf 16175177933)) (node (node (lf 86871888846994) (lf 3506553) (lf 86871888846994) (lf 86871888846994)) (node (lf 33539064422427) (lf 9150539923744552026166) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076798001593970114710) (lf 134701315325990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 811059)) (node (node (lf 15100813457) (lf 8264961085922410414108) (lf 15100813457) (lf 15100813457)) (node (lf 55531042021381) (lf 125358016593996) (lf 55531042021381) (lf 55531042021381)) (node (lf 1008928926440472734) (lf 999910174259494920) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 2007277)))) (node (node (node (node (lf 1204357) (lf 2105569) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 136349911810076) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630151012419) (lf 15033172058) (lf 56630151012419) (lf 56630151012419)) (node (lf 8302034753247350751392) (lf 7453160222693544607756) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 253963) (lf 3457325) (lf 253963) (lf 253963)) (node (lf 33538124898317) (lf 8855355984270085161004) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854109071898083468) (lf 9150593983432754987092) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1108016365720617126) (lf 7969903258232626429990) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 117108525670533) (lf 3277151) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691405331) (lf 128649974726708) (lf 3691405331) (lf 3691405331)) (node (lf 1744981) (lf 134704133701640) (lf 1744981) (lf 1744981)) (lf 16175194343)) (node (node (lf 103914654638221) (lf 1116992771199516683) (lf 103914654638221) (lf 103914654638221)) (node (lf 4094124077) (lf 9150620988537844842550) (lf 4094124077) (lf 4094124077)) (node (lf 1843417) (lf 1103490773510832196) (lf 1843417) (lf 1843417)) (lf 2007269))) (node (node (node (lf 2483200005) (lf 3293449) (lf 2483200005) (lf 2483200005)) (node (lf 56628540203047) (lf 8486511165991677591580) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564253893) (lf 131956831289446) (lf 14564253893) (lf 14564253893)) (node (lf 15504007331) (lf 7453160227091591118868) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695919) (lf 3506491) (lf 1695919) (lf 1695919)) (node (lf 103915728511117) (lf 9150638997438796218412) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198023) (lf 8855446079352376918102) (lf 13893198023) (lf 13893198023)) (node (lf 109412288176133265261609002) (lf 7453376422963449479230) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 118209782145171) (lf 3309929) (lf 118209782145171) (lf 118209782145171)) (node (lf 93091568025196665124454420) (lf 1117024657037197364) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 1103492968776024076) (lf 1761367) (lf 1761367)) (lf 62129722695729)) (node (node (lf 4228112411) (lf 1008922873824018516) (lf 4228112411) (lf 4228112411)) (node (lf 1432179319744348190) (lf 9150503897146556252218) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 6510321741) (lf 134704133898320) (lf 6510321741) (lf 6510321741)) (lf 16577781975))) (node (node (node (lf 1188959098322862084) (lf 3227927) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11812520100) (lf 1035922479140732972) (lf 11812520100) (lf 11812520100)) (node (lf 129206509478091) (lf 9150548943038434689100) (lf 129206509478091) (lf 129206509478091)) (node (lf 107598678076771388835266596) (lf 8781559988681230073878) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11879587985) (lf 3293511) (lf 11879587985) (lf 11879587985)) (node (lf 4228243499) (lf 13690830900) (lf 4228243499) (lf 4228243499)) (node (lf 14027448525) (lf 1080989262411497562) (lf 14027448525) (lf 14027448525)) (lf 7315742765)) (node (node (lf 32437673615379) (lf 3359091) (lf 32437673615379) (lf 32437673615379)) (node (lf 135801968320663) (lf 918834385582129206) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631495) (lf 1103496268653133856) (lf 122609976631495) (lf 122609976631495)) (lf 1153054011731607728)) (node (node (lf 1318945) (lf 85767947190300) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 8634103149472806371386) (lf 15235326147) (lf 15235326147)) (node (lf 53332690001999) (lf 765702099425329160) (lf 53332690001999) (lf 53332690001999)) (lf 1007725))) (node (node (node (lf 95118293082253) (lf 3277089) (lf 95118293082253) (lf 95118293082253)) (node (lf 102815948431523) (lf 9150422824656682041388) (lf 102815948431523) (lf 102815948431523)) (node (lf 100344827939107644646129676) (lf 9150621000632472748108) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 56631493189671) (lf 7453376406470775062560) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 12013756563) (lf 3375445) (lf 12013756563) (lf 12013756563)) (node (lf 1369121227842879504) (lf 1080976068271767604) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8855446076609906966672) (lf 9150639029324633423974) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 15906480301)) (node (node (lf 18143888236565) (lf 3391869) (lf 18143888236565) (lf 18143888236565)) (node (lf 94905178124558541550665770) (lf 8855401025763917086774) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526963769431) (lf 1103492970789290026) (lf 66526963769431) (lf 66526963769431)) (lf 2007267)) (node (node (lf 2885984291) (lf 8855256896282189807644) (lf 2885984291) (lf 2885984291)) (node (lf 14295802051) (lf 136353133035596) (lf 14295802051) (lf 14295802051)) (node (lf 53332689952801) (lf 5534689831825006821388) (lf 53332689952801) (lf 53332689952801)) (lf 1941693))))) (node (node (node (node (node (lf 155653) (lf 17248805055) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 8412553052910864777244) (lf 11476967587) (lf 11476967587)) (node (lf 14295867589) (lf 126458065109076) (lf 14295867589) (lf 14295867589)) (node (lf 12986944728738600452128) (lf 6272559594774731063308) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 112711552835717) (lf 3227943) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167022243) (lf 123156845821996) (lf 129205167022243) (lf 129205167022243)) (node (lf 121509793849485) (lf 8855401042256591503444) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407143526599) (lf 7969759141945038684196) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 46732801187861) (lf 3539285) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174686383) (lf 1026937269984591924) (lf 16174686383) (lf 16174686383)) (node (lf 6107619411) (lf 134705073578078) (lf 6107619411) (lf 6107619411)) (lf 62129856897071)) (node (node (lf 18143888187405) (lf 3539325) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276715) (lf 1116992771199811638) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564384981) (lf 1103490772168654896) (lf 14564384981) (lf 14564384981)) (lf 2023603))) (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 10773348923200854310916) (lf 8633995046589074866204) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736550504854511622) (lf 16643981402) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1859683) (lf 738667311682322444) (lf 1859683) (lf 1859683))) (node (node (lf 647215) (lf 3309873) (lf 647215) (lf 647215)) (node (lf 33538124849165) (lf 9150548925446248644652) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449747535) (lf 8634112170965712289876) (lf 7449747535) (lf 7449747535)) (node (lf 66528037642341) (lf 999890383721447462) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10256777044238822162438) (lf 3490145) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12550824083) (lf 1080987063388209204) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400632852) (lf 8255242248) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 131407411994831)) (node (node (lf 8117288054694580748428) (lf 15033491552) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685107373) (lf 116560715481146) (lf 12685107373) (lf 12685107373)) (node (lf 50033349713947) (lf 1103512763743715396) (lf 50033349713947) (lf 50033349713947)) (lf 8121147447))) (node (node (node (lf 13221601413) (lf 3293453) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 8855464061865049227292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13960265924) (lf 7896161338824648720460) (lf 13960265924) (lf 13960265924)) (node (lf 59930430972003) (lf 7453250299084138692628) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 3288473613) (lf 3309887) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488486564) (lf 100061598367796) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040845519) (lf 8634112172065223917654) (lf 16040845519) (lf 16040845519)) (node (lf 131407411765419) (lf 8781560010671462629438) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14563942551) (lf 3506539) (lf 14563942551) (lf 14563942551)) (node (lf 4228309015) (lf 112162400469046) (lf 4228309015) (lf 4228309015)) (node (lf 65427317907527) (lf 134699570495500) (lf 65427317907527) (lf 65427317907527)) (lf 13577312604388730732592)) (node (node (lf 10805829787) (lf 1117015861950873696) (lf 10805829787) (lf 10805829787)) (node (lf 12819292335) (lf 8855392020763685584954) (lf 12819292335) (lf 12819292335)) (node (lf 15101305045) (lf 134705073422430) (lf 15101305045) (lf 15101305045)) (lf 8121147481))) (node (node (node (lf 106507) (lf 3195163) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 7527091331768779194412) (lf 1400875) (lf 1400875)) (node (lf 128656686547147) (lf 8412724216084984234060) (lf 128656686547147) (lf 128656686547147)) (node (lf 1099008066820260036) (lf 7969786158045244817434) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1543675923) (lf 3260747) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 15301640244) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353743) (lf 9150612004428334268512) (lf 132506252353743) (lf 132506252353743)) (lf 7315693613)) (node (node (lf 85232590957988797898440714) (lf 3539315) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1107989974220062870) (lf 8855355989767643299894) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804653068439) (lf 936838890701586468) (lf 135804653068439) (lf 135804653068439)) (lf 1007735)) (node (node (lf 1297089471455674384) (lf 1080949679992504348) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15235375299) (lf 8855491099955487916090) (lf 15235375299) (lf 15235375299)) (node (lf 123710025162959) (lf 909820588183601160) (lf 123710025162959) (lf 123710025162959)) (lf 892989)))) (node (node (node (node (lf 286731) (lf 140753999085790) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 117658213859356) (lf 12013854883) (lf 12013854883)) (node (lf 14295801989) (lf 14362034262) (lf 14295801989) (lf 14295801989)) (node (lf 123710025179297) (lf 7305577262904345001996) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 918828891648401540) (lf 3162411) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1053944579064422562) (lf 131952938975276) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121509793800333) (lf 1035944469373599828) (lf 121509793800333) (lf 121509793800333)) (node (lf 135805726941351) (lf 7453340379872779288612) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10182981059645083369476) (lf 3359067) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16174686353) (lf 1117009263874179124) (lf 16174686353) (lf 16174686353)) (node (lf 6107586579) (lf 134701985955848) (lf 6107586579) (lf 6107586579)) (lf 13503521126143666798638)) (node (node (lf 85837127663781805736230924) (lf 425991) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 855787295844221098) (lf 9150593966940080570422) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1777879) (lf 1103500667773452336) (lf 1777879) (lf 1777879)) (lf 1108019663920054450))) (node (node (node (lf 873787397950718084) (lf 3318163) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 8486457122796149047324) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503777987) (lf 131956428636256) (lf 15503777987) (lf 15503777987)) (node (lf 6913024067) (lf 765688909446594572) (lf 6913024067) (lf 6913024067))) (node (node (lf 1433745) (lf 3506485) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 8634103141776224976940) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 9150639019429028773972) (lf 6375989319) (lf 6375989319)) (node (lf 1925227) (lf 7453367404769078444074) (lf 1925227) (lf 1925227))) (node (node (lf 12282159251) (lf 3424613) (lf 12282159251) (lf 12282159251)) (node (lf 3557187605) (lf 1080989262411497524) (lf 3557187605) (lf 3557187605)) (node (lf 117112149942421) (lf 1103464381473275916) (lf 117112149942421) (lf 117112149942421)) (lf 16040911023)) (node (node (lf 8117414157133615890572) (lf 15704580202) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564735) (lf 125356808634426) (lf 1564735) (lf 1564735)) (node (lf 104576584816600607743361050) (lf 1103512763877933126) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2040055))) (node (node (node (lf 73735) (lf 3244303) (lf 73735) (lf 73735)) (node (lf 12282355879) (lf 837764092583641132) (lf 12282355879) (lf 12282355879)) (node (lf 1663051) (lf 8486457149184428113996) (lf 1663051) (lf 1663051)) (node (lf 55531981545509) (lf 7453205264187376533526) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 5435957257) (lf 3178821) (lf 5435957257) (lf 5435957257)) (node (lf 8707709976289488437388) (lf 12482723892) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192783) (lf 9150639020528540401750) (lf 62128917192783) (lf 62128917192783)) (node (lf 1071986469458493610) (lf 1071967769371410506) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 118757994446996) (lf 3285391) (lf 118757994446996) (lf 118757994446996)) (node (lf 65425170161703) (lf 123157516910646) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038939215151126) (lf 1103492969447112726) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 132507191877809)) (node (node (lf 10671579287) (lf 8486276978811053899804) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 9150548933142830039098) (lf 4765294659) (lf 4765294659)) (node (lf 14832803997) (lf 909804095508938760) (lf 14832803997) (lf 14832803997)) (lf 140754200477940))) (node (node (node (lf 1155085) (lf 3375389) (lf 1155085) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 8855256905078282829868) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 9150593979034708475980) (lf 44535388921925) (lf 44535388921925)) (node (lf 1099008066820014244) (lf 7674755346455666966554) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 10134659219) (lf 3440973) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 16643981364) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353741) (lf 8634112179761805312100) (lf 132506252353741) (lf 132506252353741)) (lf 15906726093)) (node (node (lf 102814874558611) (lf 3424633) (lf 102814874558611) (lf 102814874558611)) (node (lf 20938948662) (lf 8412670160794827784246) (lf 20938948662) (lf 20938948662)) (node (lf 9076798002144061571222) (lf 1103492970520854566) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1007699)) (node (node (lf 10805813393) (lf 7822239228152575868956) (lf 10805813393) (lf 10805813393)) (node (lf 55531042021443) (lf 117661435084876) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321375) (lf 909835981346619400) (lf 15101321375) (lf 15101321375)) (lf 2105581)))) (node (node (node (node (lf 548899) (lf 135255903944894) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 126454307012636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311429) (lf 128657222615126) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709622460577) (lf 8191020978444014092300) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 253969) (lf 3309867) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 8265060173910305767468) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707800064226900869260) (lf 8486511196778003169364) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1108016365720846502) (lf 7453367402570055188518) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10537312389) (lf 3490139) (lf 10537312389) (lf 10537312389)) (node (lf 3959857203) (lf 123151745499188) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 111058526748680) (lf 14430134467) (lf 14430134467)) (lf 16175194347)) (node (node (lf 88521223348365) (lf 12214919222) (lf 88521223348365) (lf 88521223348365)) (node (lf 855786745484361882) (lf 9150611981338590085174) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711885013) (lf 1103492972131467326) (lf 16711885013) (lf 16711885013)) (lf 958549))) (node (node (node (lf 2483101701) (lf 3211529) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565637) (lf 1053928081825939484) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023044291) (lf 131956697071716) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369789603) (lf 882782499758440460) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695879) (lf 3359035) (lf 1695879) (lf 1695879)) (node (lf 103915460059301) (lf 8855473077860397006892) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448519) (lf 1080981565830021206) (lf 14027448519) (lf 14027448519)) (node (lf 61030076604459) (lf 909820590197129258) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14429905047) (lf 3359079) (lf 14429905047) (lf 14429905047)) (node (lf 4094074901) (lf 1117019159478976564) (lf 4094074901) (lf 4094074901)) (node (lf 9002984002601856041108) (lf 1103478675124649996) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 62129856913457)) (node (node (lf 4228128799) (lf 16644104312) (lf 4228128799) (lf 4228128799)) (node (lf 1432179320012849198) (lf 136351925076026) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 6241869901) (lf 134703731245130) (lf 6241869901) (lf 6241869901)) (lf 2023655))) (node (node (node (lf 1237127) (lf 3178773) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 963864884029063212) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 8265105227498765598796) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 107598678076773038304280644) (lf 7453340372176197894166) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10805715085) (lf 3211591) (lf 10805715085) (lf 10805715085)) (node (lf 4228259887) (lf 1035930175722176564) (lf 4228259887) (lf 4228259887)) (node (lf 12396716465226540220432) (lf 1117015860944044122) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 7584194667)) (node (node (lf 1269787) (lf 3441009) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 131953610063926) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881943) (lf 1103486373048336416) (lf 122610110881943) (lf 122610110881943)) (lf 1153054011731837104)) (node (node (lf 14966579351) (lf 918820090991247388) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 8634085135074296856634) (lf 13356277955) (lf 13356277955)) (node (lf 53332690034775) (lf 909811792090447880) (lf 53332690034775) (lf 53332690034775)) (lf 1007723))) (node (node (node (lf 81000834017446539126980612) (lf 3178785) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267569981440010) (lf 8412553061706957799468) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 9150611993433217990732) (lf 44535388872717) (lf 44535388872717)) (node (lf 61029942616103) (lf 7453340377673756033056) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10403111059) (lf 3244369) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 1026932871938015284) (lf 16040452263) (lf 16040452263)) (node (lf 15101206673) (lf 9150639028225121796196) (lf 15101206673) (lf 15101206673)) (lf 16175177901)) (node (node (lf 102265185861787) (lf 3187075) (lf 102265185861787) (lf 102265185861787)) (node (lf 34638576115755) (lf 8265105215404137693238) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777753) (lf 1103512761730449446) (lf 1777753) (lf 1777753)) (lf 679987)) (node (node (lf 1008894837821505680) (lf 8412535038512355262492) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 11953868503918561476612) (lf 126457528238156) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1843297) (lf 111057654333448) (lf 1843297) (lf 1843297)) (lf 2007261)))) (node (node (node (node (lf 1335429) (lf 17249018097) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 7822338307344378200092) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687883331) (lf 15301640282) (lf 56630687883331) (lf 56630687883331)) (node (lf 9445746397716005191840) (lf 7453178237092054122508) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 385035) (lf 3522861) (lf 385035) (lf 385035)) (node (lf 59926403964941) (lf 9150503889449974857772) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 8486529211176512684116) (lf 1695823) (lf 1695823)) (node (lf 9076870067985174806694) (lf 8191264187117543702566) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 954848892909928580) (lf 3318163) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550856883) (lf 131948912263220) (lf 12550856883) (lf 12550856883)) (node (lf 46734814781461) (lf 134704670638088) (lf 46734814781461) (lf 46734814781461)) (lf 132507192058031)) (node (node (lf 121506840682637) (lf 12483354682) (lf 121506840682637) (lf 121506840682637)) (node (lf 4094124061) (lf 8855491097756464660534) (lf 4094124061) (lf 4094124061)) (node (lf 16711950553) (lf 1103492972534120516) (lf 16711950553) (lf 16711950553)) (lf 2007253))) (node (node (node (lf 4630683653) (lf 3326217) (lf 4630683653) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 8634085118581622439964) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14564335815) (lf 136354877866086) (lf 14564335815) (lf 14564335815)) (node (lf 15772442819) (lf 7453178241490100633620) (lf 15772442819) (lf 15772442819))) (node (node (lf 927837191354318982) (lf 3522875) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 130304007577741) (lf 9150666019036560490540) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 9150593984532266614870) (lf 14966972619) (lf 14966972619)) (node (lf 109412288176133265261412394) (lf 7674755366246876266558) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 118209782210711) (lf 3359083) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 102266795671606) (lf 1499191) (lf 1499191)) (node (lf 52232775721031) (lf 1103496267310956556) (lf 52232775721031) (lf 52232775721031)) (lf 62129454063665)) (node (node (lf 6375596059) (lf 1117009263874179079) (lf 6375596059) (lf 6375596059)) (node (lf 105015911309471) (lf 7896161328929044070458) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321693) (lf 1103512764549021776) (lf 6510321693) (lf 6510321693)) (lf 16577781943))) (node (node (node (lf 1188959098322862084) (lf 3277079) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11812520100) (lf 1053936877918650412) (lf 11812520100) (lf 11812520100)) (node (lf 129206375243971) (lf 1008918473160212556) (lf 129206375243971) (lf 129206375243971)) (node (lf 107598678076773038304034852) (lf 7453205266386399789082) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 14027071633) (lf 3342663) (lf 14027071633) (lf 14027071633)) (node (lf 7449468971) (lf 14227767348) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573325) (lf 1117018059967332442) (lf 123709085573325) (lf 123709085573325)) (lf 7584194661)) (node (node (lf 50031738740763) (lf 3391859) (lf 50031738740763) (lf 50031738740763)) (node (lf 855784546461073558) (lf 8265060179407863906358) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122609976631447) (lf 1103500666699710496) (lf 122609976631447) (lf 122609976631447)) (lf 1153054011597390000)) (node (node (lf 53328528793629) (lf 1008892084880834588) (lf 53328528793629) (lf 53328528793629)) (node (lf 13624729795) (lf 8855464078357723643962) (lf 13624729795) (lf 13624729795)) (node (lf 105784551419033653416149022) (lf 792723697592205320) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 1007709))) (node (node (node (lf 112710479126669) (lf 3195173) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204227498147) (lf 112161729380396) (lf 129204227498147) (lf 129204227498147)) (node (lf 100344827939109294114897932) (lf 8855491109851092566092) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 61029808136231) (lf 7674755349754201849888) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14161240211) (lf 3391829) (lf 14161240211) (lf 14161240211)) (node (lf 11216124826914795126800) (lf 1117004865827602484) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728595) (lf 9150666050922397696102) (lf 1728595) (lf 1728595)) (lf 8855504637150434525356)) (node (node (lf 18143888236557) (lf 3416479) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178124558541550665754) (lf 9150548930943806783542) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526963769429) (lf 909820591472197674) (lf 66526963769429) (lf 66526963769429)) (lf 2007251)) (node (node (lf 2886000675) (lf 9150404801462079504412) (lf 2886000675) (lf 2886000675)) (node (lf 15369543875) (lf 117661971955796) (lf 15369543875) (lf 15369543875)) (node (lf 53332555800657) (lf 5682263784414951669772) (lf 53332555800657) (lf 53332555800657)) (lf 1810621))))) (node (node (node (node (node (lf 286725) (lf 16577847519) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 8633913981795782049820) (lf 12013838499) (lf 12013838499)) (node (lf 15369609413) (lf 128657088397396) (lf 15369609413) (lf 15369609413)) (node (lf 12986944727638820388896) (lf 6493920523659648335884) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 112711552966797) (lf 3260711) (lf 112711552966797) (lf 112711552966797)) (node (lf 837765199746654370) (lf 125355869110316) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 114912724033677) (lf 9150548947436481200212) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407143526567) (lf 765702103586127908) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 46732801122309) (lf 3359063) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879686289) (lf 1035944469373550644) (lf 11879686289) (lf 11879686289)) (node (lf 5839151171) (lf 16442679400) (lf 5839151171) (lf 5839151171)) (lf 13503521126143666995278)) (node (node (lf 33537319477261) (lf 3383707) (lf 33537319477261) (lf 33537319477261)) (node (lf 105015911276699) (lf 8412724203990356328502) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272279) (lf 1103492971191943216) (lf 15101272279) (lf 15101272279)) (lf 1859795))) (node (node (node (lf 1335443) (lf 3195139) (lf 1335443) (lf 1335443)) (node (lf 10773348927598900822020) (lf 9150503880653881835548) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821735768159698950) (lf 125359358771296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6913040483) (lf 7453232280287582666764) (lf 6913040483) (lf 6913040483))) (node (node (lf 81605370723245044590002182) (lf 3375413) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90673421238059478307651620) (lf 1116987273641672748) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302214727) (lf 8855473099850629562452) (lf 5302214727) (lf 5302214727)) (node (lf 1621357445551800420) (lf 7969786166841337839658) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10256777044239291965446) (lf 3514795) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 837769598262853778) (lf 1117015860944044084) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102762974708232082422267924) (lf 666609718516678668) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16040943823)) (node (node (lf 8117414157133615939732) (lf 15301927012) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685107357) (lf 117660227125306) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357961290) (lf 1103496271203270726) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 7986798679))) (node (node (node (lf 11074183301) (lf 3326221) (lf 11074183301) (lf 11074183301)) (node (lf 11745419427) (lf 9150611967044938924060) (lf 11745419427) (lf 11745419427)) (node (lf 14497136836) (lf 954875277229064268) (lf 14497136836) (lf 14497136836)) (node (lf 57731139264581) (lf 7453340371076686266388) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 5435957261) (lf 3350935) (lf 5435957261) (lf 5435957261)) (node (lf 8707655931444491223180) (lf 1026920777309929524) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297862) (lf 8855473100950141190230) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 129207851638955) (lf 909835983359918150) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14563942549) (lf 3162479) (lf 14563942549) (lf 14563942549)) (node (lf 3691307031) (lf 116560447045686) (lf 3691307031) (lf 3691307031)) (node (lf 52232641372183) (lf 76974069186572) (lf 52232641372183) (lf 52232641372183)) (lf 132507192107217)) (node (node (lf 10805829783) (lf 6715389547731715719196) (lf 10805829783) (lf 10805829783)) (node (lf 12819292319) (lf 9150539925943575281722) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 134706147213416) (lf 15101305037) (lf 15101305037)) (lf 8121032793))) (node (node (node (lf 221195) (lf 3244315) (lf 221195) (lf 221195)) (node (lf 32438747504683) (lf 8412535047308448284716) (lf 32438747504683) (lf 32438747504683)) (node (lf 128656552321218) (lf 8486511192379956658252) (lf 128656552321218) (lf 128656552321218)) (node (lf 1099008066820260004) (lf 7453340374375221149722) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1812111379) (lf 3342667) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 15435874356) (lf 11879702695) (lf 11879702695)) (node (lf 15101206733) (lf 9150621011627589025888) (lf 15101206733) (lf 15101206733)) (lf 7315497005)) (node (node (lf 85232590957989897410068490) (lf 3252619) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653868811560468630) (lf 9150503894947532996662) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 134701181108260) (lf 135804116066455) (lf 135804116066455)) (lf 974947)) (node (node (lf 10805829789) (lf 1116978477548339228) (lf 10805829789) (lf 10805829789)) (node (lf 8338874188302428700867) (lf 9150639005135377612858) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321431) (lf 936842186350477320) (lf 15101321431) (lf 15101321431)) (lf 761917)))) (node (node (node (node (lf 548875) (lf 140753999085758) (lf 548875) (lf 548875)) (node (lf 15235080355) (lf 10469720092) (lf 15235080355) (lf 15235080355)) (node (lf 15369543813) (lf 123159664394326) (lf 15369543813) (lf 15369543813)) (node (lf 141302345490641) (lf 7453151215494289850380) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 918828892453732493) (lf 3195179) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1417261) (lf 136350985551916) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 1053958868151517268) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407143297191) (lf 972867686445547556) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10537312403) (lf 3391835) (lf 10537312403) (lf 10537312403)) (node (lf 1080961229026328720) (lf 1008923970718318644) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430150867) (lf 134702925594632) (lf 14430150867) (lf 14430150867)) (lf 13503521126143398363182)) (node (node (lf 88521223397525) (lf 1105972) (lf 88521223397525) (lf 88521223397525)) (node (lf 855787295844221082) (lf 8486529194683838267446) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711885015) (lf 134701986414640) (lf 16711885015) (lf 16711885015)) (lf 2007157))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 11611185285) (lf 8855392004271011168284) (lf 11611185285) (lf 11611185285)) (node (lf 14430101703) (lf 136354475212896) (lf 14430101703) (lf 14430101703)) (node (lf 15504023779) (lf 7969786150348663422988) (lf 15504023779) (lf 15504023779))) (node (node (lf 1695889) (lf 3522869) (lf 1695889) (lf 1695889)) (node (lf 103915728511147) (lf 8855464070661142249516) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731143) (lf 9150666041026793046100) (lf 7449731143) (lf 7449731143)) (node (lf 59930565173323) (lf 7453376411968333201450) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 14429642899) (lf 3457381) (lf 14429642899) (lf 14429642899)) (node (lf 33538661834789) (lf 1117018059967332404) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510330671253) (lf 1103472078054785036) (lf 121510330671253) (lf 121510330671253)) (lf 8855513644349823500462)) (node (node (lf 1302559) (lf 16107044871) (lf 1302559) (lf 1302559)) (node (lf 34638576148527) (lf 126456320278586) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810525) (lf 1103496271471706186) (lf 1810525) (lf 1810525)) (lf 16712130791))) (node (node (node (lf 188423) (lf 3260687) (lf 188423) (lf 188423)) (node (lf 15503581351) (lf 11543150636) (lf 15503581351) (lf 15503581351)) (node (lf 58829979623499) (lf 8634031101774372962380) (lf 58829979623499) (lf 58829979623499)) (node (lf 59930430971973) (lf 7453223278585886048278) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 3288604689) (lf 3195205) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 954865381221548084) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 9150666042126304673878) (lf 62128917192781) (lf 62128917192781)) (node (lf 1062978719843958954) (lf 1071975465952804952) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14496743572) (lf 3309935) (lf 14496743572) (lf 14496743572)) (node (lf 105015642841255) (lf 125356540198966) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511405016791359471638) (lf 1103503964563554326) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 132507057660081)) (node (node (lf 12819095707) (lf 8633850931400998748188) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 1008908577555562554) (lf 5033730115) (lf 5033730115)) (node (lf 14832738461) (lf 76972793364488) (lf 14832738461) (lf 14832738461)) (lf 1153058410315284696))) (node (node (node (lf 42334217805837) (lf 3440925) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 9150404810258172526636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 8486529206778466173004) (lf 44535388921869) (lf 44535388921869)) (node (lf 1892455) (lf 8191264180520473935898) (lf 1892455) (lf 1892455))) (node (node (lf 10403094675) (lf 3457357) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 954875276826345524) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556881) (lf 8855473108646722584676) (lf 123709085556881) (lf 123709085556881)) (lf 15906726061)) (node (node (lf 102815008776339) (lf 3449251) (lf 102815008776339) (lf 102815008776339)) (node (lf 1531963) (lf 8486457137089800208438) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 909818392448942118) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1007667)) (node (node (lf 15100813469) (lf 7896026204447548293148) (lf 15100813469) (lf 15100813469)) (node (lf 55531042086981) (lf 13690945612) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967038159) (lf 936859778536783880) (lf 14967038159) (lf 14967038159)) (lf 2105565)))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105593) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 128653330300956) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 131955757547606) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345375905) (lf 666609717644263436) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 385041) (lf 3375405) (lf 385041) (lf 385041)) (node (lf 33538124898341) (lf 8412634126500250615852) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854109071898132620) (lf 8634085149367948017748) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1071983720075411622) (lf 7453376409769309945894) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14295474325) (lf 3539291) (lf 14295474325) (lf 14295474325)) (node (lf 3557187603) (lf 125351037190196) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 134703730999304) (lf 14430134419) (lf 14430134419)) (lf 132507192090831)) (node (node (lf 103914654638229) (lf 12214255627) (lf 103914654638229) (lf 103914654638229)) (node (lf 1548349) (lf 8634112154473037873206) (lf 1548349) (lf 1548349)) (node (lf 1777877) (lf 909831586588475454) (lf 1777877) (lf 1777877)) (lf 958517))) (node (node (node (lf 4630585349) (lf 3227913) (lf 4630585349) (lf 4630585349)) (node (lf 1026915284114751620) (lf 1116978477548650524) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486466157489704943750) (lf 136354743648356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772475619) (lf 909804097522712588) (lf 15772475619) (lf 15772475619))) (node (node (lf 1433759) (lf 3440955) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 9150620983040286703660) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 1117010363385856086) (lf 14966989007) (lf 14966989007)) (node (lf 58830516477995) (lf 8781559999676346351658) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 100615985488019) (lf 3408231) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557072917) (lf 1080992560946430004) (lf 3557072917) (lf 3557072917)) (node (lf 9003002017000365523092) (lf 1103486371706159116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 62129856716849)) (node (node (lf 6375612447) (lf 16643981323) (lf 6375612447) (lf 6375612447)) (node (lf 1432179320012849182) (lf 918836584605384762) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 6241869853) (lf 972891876976427088) (lf 6241869853) (lf 6241869853)) (lf 2023639))) (node (node (node (lf 1368199) (lf 3195157) (lf 1368199) (lf 1368199)) (node (lf 11879637157) (lf 94564040212524) (lf 11879637157) (lf 11879637157)) (node (lf 99740291233317385788735498) (lf 8634040108973627719756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 107598678076773038304280612) (lf 7674755344256643710998) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11879456909) (lf 3227975) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 1053944574500094004) (lf 7449485359) (lf 7449485359)) (node (lf 12396716473473078771728) (lf 1035953265466703962) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 7315742821)) (node (node (lf 32437673631771) (lf 3457393) (lf 32437673631771) (lf 32437673631771)) (node (lf 135802505322663) (lf 136351656640566) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 1103490771094913056) (lf 135804250415303) (lf 135804250415303)) (lf 1085498367919390896)) (node (node (lf 14966841503) (lf 954848888547082268) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 9150593969139103825978) (lf 13624713411) (lf 13624713411)) (node (lf 53332690034767) (lf 972862187813158920) (lf 53332690034767) (lf 53332690034767)) (lf 1007707))) (node (node (node (lf 86321394720901) (lf 3211553) (lf 86321394720901) (lf 86321394720901)) (node (lf 102816082665643) (lf 8486340038001930223660) (lf 102816082665643) (lf 102816082665643)) (node (lf 100344827939109294114947140) (lf 8634112166567665778764) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 65427989127207) (lf 7674701306558673305632) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 12013723795) (lf 3293521) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 1035940071326974004) (lf 16040583343) (lf 16040583343)) (node (lf 16174948497) (lf 9150666049822886068324) (lf 16174948497) (lf 16174948497)) (lf 15906676941)) (node (node (lf 102265185853586) (lf 3219847) (lf 102265185853586) (lf 102265185853586)) (node (lf 34638576050203) (lf 8412679167994082541622) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348821) (lf 1103478677137915946) (lf 53332287348821) (lf 53332287348821)) (lf 111830139851395718072385586)) (node (node (lf 1335331) (lf 8486322014807327686684) (lf 1335331) (lf 1335331)) (node (lf 11953940561512599404548) (lf 128656551526476) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 53332690018385) (lf 1071967769371164680) (lf 53332690018385) (lf 53332690018385)) (lf 2007229)))) (node (node (node (node (lf 1597573) (lf 17249018081) (lf 1597573) (lf 1597573)) (node (lf 55528357404677) (lf 918820091930968092) (lf 55528357404677) (lf 55528357404677)) (node (lf 12027664488512300269574) (lf 15435874394) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9445746397716005126304) (lf 7969687071156861091852) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 385031) (lf 3178801) (lf 385031) (lf 385031)) (node (lf 33538393350181) (lf 8634031084182186917932) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436465227) (lf 8634103163766457532500) (lf 5436465227) (lf 5436465227)) (node (lf 62129454243941) (lf 909818391173873702) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1237015) (lf 3375457) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 136347495645236) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 118755510910984) (lf 48933972254741) (lf 48933972254741)) (lf 16175194319)) (node (node (lf 103914386137229) (lf 13691314252) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074925) (lf 9150639002936354357302) (lf 4094074925) (lf 4094074925)) (node (lf 2040025) (lf 1103500669115629636) (lf 2040025) (lf 2040025)) (lf 2023543))) (node (node (node (lf 4630814725) (lf 3178765) (lf 4630814725) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 8855446047466539712540) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564335813) (lf 131957099724906) (lf 14564335813) (lf 14564335813)) (node (lf 15772442787) (lf 7453205263087864905748) (lf 15772442787) (lf 15772442787))) (node (node (lf 1187857) (lf 3162431) (lf 1187857) (lf 1187857)) (node (lf 103915460010125) (lf 12214255668) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714443) (lf 8486529212276024311894) (lf 16040714443) (lf 16040714443)) (node (lf 109412288167125515646877738) (lf 7969903271426765963326) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 7896026205551422750854) (lf 3391851) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691405351) (lf 837769592289312822) (lf 3691405351) (lf 3691405351)) (node (lf 52232775720983) (lf 1103500665357533196) (lf 52232775720983) (lf 52232775720983)) (lf 13577312605488510992464)) (node (node (lf 4228112407) (lf 1117009264881107028) (lf 4228112407) (lf 4228112407)) (node (lf 12819325111) (lf 8265096210403906191418) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 1103503968992739416) (lf 6241820749) (lf 6241820749)) (lf 16577650871))) (node (node (node (lf 1188959098322862084) (lf 3293463) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1360036) (lf 1080958476085526572) (lf 1360036) (lf 1360036)) (node (lf 129206509461699) (lf 1026932871938129996) (lf 129206509461699) (lf 129206509461699)) (node (lf 130307497681093) (lf 7453223280784909303834) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 14027202705) (lf 3162443) (lf 14027202705) (lf 14027202705)) (node (lf 4228243495) (lf 14362001460) (lf 4228243495) (lf 4228243495)) (node (lf 132505178595533) (lf 1053968763756265562) (lf 132505178595533) (lf 132505178595533)) (lf 7584194637)) (node (node (lf 85231410240267290920763402) (lf 3424627) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1107989974220161190) (lf 8412634131997808754742) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 118211661586583) (lf 1103503965234642976) (lf 118211661586583) (lf 118211661586583)) (lf 974965)) (node (node (lf 53328528777233) (lf 1026906483658752028) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161600707) (lf 9150611983537613340730) (lf 14161600707) (lf 14161600707)) (node (lf 12913153249393756454942) (lf 909817289648668680) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 1007677))) (node (node (node (lf 112711552868493) (lf 3227941) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167038635) (lf 116559775957036) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082885) (lf 9150639015030982262860) (lf 114912724082885) (lf 114912724082885)) (node (lf 108203214782563847118798918) (lf 8781559994178788212768) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7748434236364146507923) (lf 3424597) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1369155862660497424) (lf 963886874261880884) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 5839167571) (lf 9150666053121420951658) (lf 5839167571) (lf 5839167571)) (lf 1957999)) (node (node (lf 33537319477275) (lf 3441021) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178115550791936065562) (lf 1008906378532306998) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709622509781) (lf 936842189236469802) (lf 123709622509781) (lf 123709622509781)) (lf 2007219)) (node (node (lf 3422871587) (lf 102265050841116) (lf 3422871587) (lf 3422871587)) (node (lf 117111747289283) (lf 14227816532) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332287299617) (lf 5903624713299868942348) (lf 53332287299617) (lf 53332287299617)) (lf 1153055660864929980))))) (node (node (node (node (node (lf 548869) (lf 16577847487) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 112160655638556) (lf 15235063971) (lf 15235063971)) (node (lf 13758931077) (lf 131955623329876) (lf 13758931077) (lf 13758931077)) (node (lf 123710025212113) (lf 7010429357724455305228) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 774704907479523460) (lf 3309863) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1053937981860438178) (lf 126455380754476) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 121510062301325) (lf 1008922871206723668) (lf 121510062301325) (lf 121510062301325)) (node (lf 127008828350631) (lf 7969786163542802956324) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10182836931262867980292) (lf 3424599) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16174686381) (lf 1053958868151468084) (lf 16174686381) (lf 16174686381)) (node (lf 5839151123) (lf 134706147319918) (lf 5839151123) (lf 5839151123)) (lf 13503521126143666995246)) (node (node (lf 85837127663781805736280084) (lf 10470088732) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015911211163) (lf 8486511180285328752694) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272279) (lf 1103496269726875696) (lf 15101272279) (lf 15101272279)) (lf 1859763))) (node (node (node (lf 1597587) (lf 3227907) (lf 1597587) (lf 1597587)) (node (lf 11611185315) (lf 8265096193911231774748) (lf 11611185315) (lf 11611185315)) (node (lf 13893165251) (lf 126458870415456) (lf 13893165251) (lf 13893165251)) (node (lf 7181475939) (lf 7453250294686092181516) (lf 7181475939) (lf 7181475939))) (node (node (lf 1187975) (lf 3424565) (lf 1187975) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 8634085127377715462188) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6375989323) (lf 9150621005030519259220) (lf 6375989323) (lf 6375989323)) (node (lf 1621361844068098150) (lf 792726999885283370) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 84023517546408279781031942) (lf 3375461) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094074931) (lf 1035953265466703924) (lf 4094074931) (lf 4094074931)) (node (lf 102762974726246480931749908) (lf 1103463281961631756) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16040943791)) (node (node (lf 8117414157133615939724) (lf 15436144742) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12684992669) (lf 12482986042) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357961242) (lf 1103503967784779846) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 7986798647))) (node (node (node (lf 13221666949) (lf 3162383) (lf 13221666949) (lf 13221666949)) (node (lf 12282290339) (lf 9150666010240467468316) (lf 12282290339) (lf 12282290339)) (node (lf 14497218758) (lf 8265096220299510841420) (lf 14497218758) (lf 14497218758)) (node (lf 57731139264549) (lf 7674755343157132083220) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 2214731785) (lf 3547567) (lf 2214731785) (lf 2214731785)) (node (lf 8707709976289488486540) (lf 1035927976698888244) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 9150621006130030886998) (lf 1712209) (lf 1712209)) (node (lf 1071986469458690250) (lf 8781560015069509140550) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10738647188) (lf 3244399) (lf 10738647188) (lf 10738647188)) (node (lf 34638307680295) (lf 117659958689846) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426780905495) (lf 1103492969312894996) (lf 65426780905495) (lf 65426780905495)) (lf 132507192107185)) (node (node (lf 12819112095) (lf 94568469331996) (lf 12819112095) (lf 12819112095)) (node (lf 860289795624386718) (lf 8412679170193105797178) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101304989) (lf 666609712007053320) (lf 15101304989) (lf 15101304989)) (lf 13872496543863466164312))) (node (node (node (lf 352267) (lf 3277083) (lf 352267) (lf 352267)) (node (lf 58826892337187) (lf 8486322023603420708908) (lf 58826892337187) (lf 58826892337187)) (node (lf 128656686538946) (lf 8634085144969901506636) (lf 128656686538946) (lf 128656686538946)) (node (lf 1099004218327990436) (lf 7969849208440028119066) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1812127763) (lf 3375437) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 15704342580) (lf 12819243183) (lf 12819243183)) (node (lf 16174948557) (lf 9150639026026098540640) (lf 16174948557) (lf 16174948557)) (lf 16175177963)) (node (node (lf 87421711769747) (lf 3375481) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120623157) (lf 7896161326730020814902) (lf 8120623157) (lf 8120623157)) (node (lf 9076798002144061571270) (lf 1103490771497566246) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 974931)) (node (node (lf 123705863954589) (lf 100066027552796) (lf 123705863954589) (lf 123705863954589)) (node (lf 1613893) (lf 9150666026733141884986) (lf 1613893) (lf 1613893)) (node (lf 123710025162911) (lf 909831583300042760) (lf 123710025162911) (lf 123710025162911)) (lf 14020074998952721350716)))) (node (node (node (node (lf 286739) (lf 140753998954686) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 123155772080156) (lf 12013887651) (lf 12013887651)) (node (lf 125908377247941) (lf 125358687682646) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025113761) (lf 7674512144379207122956) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 918828892453707908) (lf 3244331) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26941055131685) (lf 7822338316140471222316) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132676) (lf 1117009263874228308) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 135805189808295) (lf 7453250308979743342630) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14295408787) (lf 3440987) (lf 14295408787) (lf 14295408787)) (node (lf 1466419) (lf 1026938369496236084) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 134703328296968) (lf 14295916739) (lf 14295916739)) (lf 13503516619794991923246)) (node (node (lf 88521223397517) (lf 425995) (lf 88521223397517) (lf 88521223397517)) (node (lf 855787295844155546) (lf 8634103147273783115830) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101272277) (lf 1103512762401538096) (lf 15101272277) (lf 15101272277)) (lf 991349))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 15369347237) (lf 9150548916650155622428) (lf 15369347237) (lf 15369347237)) (node (lf 15503843527) (lf 126459138850916) (lf 15503843527) (lf 15503843527)) (node (lf 15772459235) (lf 792710507210866700) (lf 15772459235) (lf 15772459235))) (node (node (lf 1302663) (lf 3211577) (lf 1302663) (lf 1302663)) (node (lf 97318390292621) (lf 9150611975841031946284) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 1026938369496268886) (lf 7449862223) (lf 7449862223)) (node (lf 59930565173291) (lf 7674755355251759988778) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 12282224791) (lf 3506533) (lf 12282224791) (lf 12282224791)) (node (lf 33538661834773) (lf 1053968763756265524) (lf 33538661834773) (lf 33538661834773)) (node (lf 9003002018649834406084) (lf 738667312957390860) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1974385)) (node (node (lf 2214846491) (lf 16107233392) (lf 2214846491) (lf 2214846491)) (node (lf 34638576148511) (lf 128655343566906) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321755) (lf 972888578441543754) (lf 6510321755) (lf 6510321755)) (lf 16712130775))) (node (node (node (lf 319495) (lf 3293455) (lf 319495) (lf 319495)) (node (lf 15503646887) (lf 918828887084269612) (lf 15503646887) (lf 15503646887)) (node (lf 58829979639883) (lf 8855392030659290234956) (lf 58829979639883) (lf 58829979639883)) (node (lf 57731139018789) (lf 7453232285785140805654) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5436088337) (lf 3227973) (lf 5436088337) (lf 5436088337)) (node (lf 3288719403) (lf 102260621656116) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192721) (lf 1026943867054456922) (lf 62128917192721) (lf 62128917192721)) (lf 1071985919098699946)) (node (node (lf 14496825494) (lf 3342703) (lf 14496825494) (lf 14496825494)) (node (lf 105015642841239) (lf 126456051843126) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441748167) (lf 1103492969715548186) (lf 119311441748167) (lf 119311441748167)) (lf 141303419117745)) (node (node (lf 14966579355) (lf 9150359765465805717532) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 1053944574500356154) (lf 5033746499) (lf 5033746499)) (node (lf 1008927826794610844) (lf 909808493555515400) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 136905708437720))) (node (node (node (lf 80999653353768227677749252) (lf 3490077) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267570048622602) (lf 102266124582956) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 59928551710789) (lf 8634103159368411021388) (lf 59928551710789) (lf 59928551710789)) (node (lf 57731273482311) (lf 7453232291282698944544) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 12013707411) (lf 3490125) (lf 12013707411) (lf 12013707411)) (node (lf 16040452267) (lf 112156226453556) (lf 16040452267) (lf 16040452267)) (node (lf 132505178579089) (lf 9150621013826612281444) (lf 132505178579089) (lf 132505178579089)) (lf 16175177957)) (node (node (lf 837756402579759250) (lf 3473785) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638710399003) (lf 8855392018564662329398) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798002144061472918) (lf 936839990213214246) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 811091)) (node (node (lf 123705863938193) (lf 819740900128636956) (lf 123705863938193) (lf 123705863938193)) (node (lf 46734412128261) (lf 123158993305676) (lf 46734412128261) (lf 46734412128261)) (node (lf 14967038111) (lf 972888576092618760) (lf 14967038111) (lf 14967038111)) (lf 2105533)))) (node (node (node (node (lf 1106053) (lf 2105585) (lf 1106053) (lf 1106053)) (node (lf 55528357404707) (lf 131951865233436) (lf 55528357404707) (lf 55528357404707)) (node (lf 1630279) (lf 136353804124246) (lf 1630279) (lf 1630279)) (node (lf 9445746397716005191888) (lf 8781316788803793485836) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 647185) (lf 3440941) (lf 647185) (lf 647185)) (node (lf 24741897609229) (lf 8633995055385167888428) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 8855446078252865290324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1108012517094375590) (lf 7674755353052736733222) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14295408773) (lf 3162463) (lf 14295408773) (lf 14295408773)) (node (lf 3959873587) (lf 126450683035700) (lf 3959873587) (lf 3959873587)) (node (lf 963886882651390098) (lf 111058929401864) (lf 963886882651390098) (lf 963886882651390098)) (lf 132507192090799)) (node (node (lf 121506840682645) (lf 1116992771199516679) (lf 121506840682645) (lf 121506840682645)) (node (lf 4094124085) (lf 8855473083357955145782) (lf 4094124085) (lf 4094124085)) (node (lf 16711950553) (lf 1103496270666399806) (lf 16711950553) (lf 16711950553)) (lf 2040053))) (node (node (node (lf 2483134469) (lf 3260681) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 8412724189696705167388) (lf 1368103) (lf 1368103)) (node (lf 14027382981) (lf 128658296356966) (lf 14027382981) (lf 14027382981)) (node (lf 15504007363) (lf 972854492306014220) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695903) (lf 3473723) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 8855491092258906521644) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 8486511197877514797142) (lf 16040730831) (lf 16040730831)) (node (lf 109412288176133265261609034) (lf 972870984980430890) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 118208171532435) (lf 3457383) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538661720085) (lf 1117021358502264884) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003002018649834291348) (lf 1103489670241091596) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 62129722695761)) (node (node (lf 2080595991) (lf 963886877550231636) (lf 2080595991) (lf 2080595991)) (node (lf 1432179320012783646) (lf 8265060181606887161914) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 6510321749) (lf 1103503968455868496) (lf 6510321749) (lf 6510321749)) (lf 2023607))) (node (node (node (lf 1630343) (lf 3162391) (lf 1630343) (lf 1630343)) (node (lf 11812520100) (lf 1026915279751774252) (lf 11812520100) (lf 11812520100)) (node (lf 113813212455107) (lf 8855401037858544992332) (lf 113813212455107) (lf 113813212455107)) (node (lf 107598678058756990325784612) (lf 909809595080851478) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 14026940557) (lf 3260743) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 1116994970222805044) (lf 3154468903) (lf 3154468903)) (node (lf 12396716473473078755344) (lf 1053967664244621402) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 7315742797)) (node (node (lf 50031738724379) (lf 3482023) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802505322647) (lf 7822338321638029361206) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441649815) (lf 1103492970118201376) (lf 119311441649815) (lf 119311441649815)) (lf 9445818464107209818288)) (node (node (lf 8191210140627843104918) (lf 963856087936040988) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161584323) (lf 8486529196882861523002) (lf 14161584323) (lf 14161584323)) (node (lf 53332690034719) (lf 909815090625380360) (lf 53332690034719) (lf 53332690034719)) (lf 1007675))) (node (node (node (lf 112709673787525) (lf 3244321) (lf 112709673787525) (lf 112709673787525)) (node (lf 129204361732267) (lf 8633913990591875072044) (lf 129204361732267) (lf 129204361732267)) (node (lf 100344827939109294114947084) (lf 8855473095452583051340) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 57731273252903) (lf 7453367399271520305184) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14161207443) (lf 3342673) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 1053954470104891444) (lf 1450033) (lf 1450033)) (node (lf 132506252353681) (lf 8855491124144743727206) (lf 132506252353681) (lf 132506252353681)) (lf 15906676909)) (node (node (lf 1286173) (lf 3375485) (lf 1286173) (lf 1286173)) (node (lf 32439015923739) (lf 8486466144289054965814) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882133) (lf 909820591069544490) (lf 66526426882133) (lf 66526426882133)) (lf 2023669)) (node (node (lf 2617548835) (lf 8633895967397272535068) (lf 2617548835) (lf 2617548835)) (node (lf 13758931139) (lf 131955086458956) (lf 13758931139) (lf 13758931139)) (node (lf 53332690018337) (lf 118754235842568) (lf 53332690018337) (lf 53332690018337)) (lf 1941725)))) (node (node (node (node (lf 1204359) (lf 17248952545) (lf 1204359) (lf 1204359)) (node (lf 55528894275589) (lf 8265060165114212745244) (lf 55528894275589) (lf 55528894275589)) (node (lf 12027736546106338197510) (lf 15704342618) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9445746397715736690848) (lf 7453205258689818394636) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 385055) (lf 3211569) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 9150539918246993887276) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 8855464092651374805076) (lf 5436465223) (lf 5436465223)) (node (lf 66527500755045) (lf 8781559997477323096102) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10256632915856606773254) (lf 3408225) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388627) (lf 1026943867054456884) (lf 12282388627) (lf 12282388627)) (node (lf 51132995510293) (lf 134705073340424) (lf 51132995510293) (lf 51132995510293)) (lf 16175194287)) (node (node (lf 121506572181645) (lf 14228185172) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074909) (lf 9150666024534118629430) (lf 4094074909) (lf 4094074909)) (node (lf 51133398212635) (lf 1103503967650562116) (lf 51133398212635) (lf 51133398212635)) (lf 8121147495))) (node (node (node (lf 10000375941) (lf 3195149) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 9150593952646429409308) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 118761216065732) (lf 136355146301546) (lf 118761216065732) (lf 118761216065732)) (node (lf 8634112179769926238370) (lf 7453223277486374420500) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1140957193) (lf 3244351) (lf 1140957193) (lf 1140957193)) (node (lf 130303739076749) (lf 918834384642424884) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 8634103164865969160278) (lf 14966972615) (lf 14966972615)) (node (lf 131407411962059) (lf 8191264200311683235902) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10805764245) (lf 3441003) (lf 10805764245) (lf 10805764245)) (node (lf 3691405335) (lf 8633913996089433210934) (lf 3691405335) (lf 3691405335)) (node (lf 48934106488855) (lf 972854493581082636) (lf 48934106488855) (lf 48934106488855)) (lf 13577312605488510992432)) (node (node (lf 6375596055) (lf 1117009263874179083) (lf 6375596055) (lf 6375596055)) (node (lf 12819325103) (lf 8486457139288823463994) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 134704670769240) (lf 6241820701) (lf 6241820701)) (lf 2039929))) (node (node (node (lf 145136138895364) (lf 3326231) (lf 145136138895364) (lf 145136138895364)) (node (lf 1441958) (lf 1116987273641361452) (lf 1441958) (lf 1441958)) (node (lf 113263389532354) (lf 1053954470105006156) (lf 113263389532354) (lf 113263389532354)) (node (lf 130307497681061) (lf 7453232287984164061210) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 936845490254913676) (lf 3195211) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 7449468967) (lf 737332) (lf 7449468967) (lf 7449468967)) (node (lf 15101206735) (lf 1117021358502264922) (lf 15101206735) (lf 15101206735)) (lf 7584194605)) (node (node (lf 85232590831888008332066826) (lf 3473779) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1107989974220161174) (lf 8486421108292781178934) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 135804653068487) (lf 1103475378200330276) (lf 135804653068487) (lf 135804653068487)) (lf 958563)) (node (node (lf 1297054836638056464) (lf 1035913683047710748) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 15235342531) (lf 8634112156672061128762) (lf 15235342531) (lf 15235342531)) (node (lf 12913153249393488019486) (lf 909818389160312840) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 958525))) (node (node (node (lf 95118293049477) (lf 3162407) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816082649251) (lf 117659287601196) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724082829) (lf 9150666036628746534988) (lf 114912724082829) (lf 114912724082829)) (node (lf 108203214782563847118798886) (lf 7453232293481722200100) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1220629) (lf 3473749) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 116554273030196) (lf 11879702701) (lf 11879702701)) (node (lf 6107603027) (lf 134701181263908) (lf 6107603027) (lf 6107603027)) (lf 62129856929895)) (node (node (lf 15944730714125) (lf 3473789) (lf 15944730714125) (lf 15944730714125)) (node (lf 105016045559979) (lf 1026920777310224438) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564384981) (lf 134701583761450) (lf 14564384981) (lf 14564384981)) (lf 2023651)) (node (node (lf 6644097059) (lf 837755298638151708) (lf 6644097059) (lf 6644097059)) (node (lf 125907840311491) (lf 123159530176596) (lf 125907840311491) (lf 125907840311491)) (node (lf 12986944728738600517712) (lf 6051198665889813790732) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17249001663))))))
set_option maxRecDepth 524288 in
private def p40950 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25cc418805d000a3e4282ac3090175414e021808880b7012c02d505181ba413a7dfc0a51f7e048202dc05b000e1072827c05505ca02ea823c1b900ca411a826c5f309a1412e020808ea0930d24443504781ce0d247ee504584e6003c0ae504389d202ea820c02f00e540fe06484a510513f3624e804b1f9940f6025841ea0770bbc81cc28b005240de25e8466a06b0bbc145485190a20292819c5f303c540ae8158494a06317e42ee502f8086021a816c04b024140ae1ea8466a0531acc22a4829809620a2813c8470149409602580609f233e4411e495b92f6256c3ba5023809600cc02c5021906a22827c1cf8300c1407e06382d1110d4076025805aa037012c01a805a9f3b17e426a488780963f1448d88870476003c0028f9c9f8b012c41c885d1f89235646a82409183252c460501981ce06dc03383750692057480690179f8221927d2c015014a3e9441250159236224a467c965119d404e10182c691b7231446d4849909202927d3c375014a3e9c0ae50119fbe077a807c04b017e01bc02d8841906a2102806c0e7023d09ae1ba826aa01716bc28185d30b4d402666a844d18d9401e033826aa00b0b2c16482e30515400e1cb8baea003252c448484591ee23144224fff9126246c4214ffd820630127fdc0d5056e3f527fcc20905d60a2a7fbc7e712d225ec4bc4f8b8b0a186a417c82f120124364bd890c92d725b44b5484f909e029247dc97b11f5222e7c5888a9feb092c1ae4ff38d4630c27f8c4eb0ead3ede0698fb69fdf12140454fed896e02ea7f5c33504413fa60548f809fcf09b4446c0a51f4a22327f2c97311153f8e0ea80ba9fc307ec33d8242910725944414fdf90ee20d64b288349fbb01340528fbf024d22ce4c288b2913f223444f82fa907f25d441f4fdb9f0a0bea7ecc89d05f93be63ba87e71df225627ebc6551f2f1dd47cb89269fab01040434fcf844e09627dec067009e07ec7e7826d11023ee64ba888c91ab3ef4441487f809e3f3a415c0430115208e43f8887104620ac41888d91f71212e42580a490530294423884b104620a441888d51f733ee402e4fd392ca23527e8c87f1f9f07ec11e4fcd879e107a7e5c3cf0a8a10927e4c2ed05153f1e026802f017e3eca42cc04d01920294423884b104620a441888591f8b0164001811e913f25d444f4fc3896202ea7ddcfbb01493f064b288589f0f03347c34fbf90b23ef64b2884a9f772134797811e914720ac4514fb9800e107a7dbc1931f01215e4b988569f6b013401980c71f6701647c1c0a51f0620c27d8c94b10cd3e667cc887e9f5f06dc08f4fad92e621fa7d5c97510c523464b988d09f5302947d3c8631f4b25d44244fa3819a3e860ef80a51f0621ca7cfc829106a018242dc85b129622127cec11f00b23e6e42b8f9992e620c242ac97510a93e5e4c289589f2b20ac4434f9385e20d8249ec97b12793e4644380a51056213a7c7c2ed05113e360fd823a9f17208c44e82f89f1303cc0ba4f8785f23e16052889d1f0725cc4234f81807e021a4aac73f105b20b44aa4f7f898e123a7bec4bf0c2d3dee40b871910191f363cd84030b9214ba2c0c79b0b021f327bcc20b041a1e2a417c82f12e13dde09983609eeb01ec24c4f7387ce12627b8c157030d3dae06d81f28c071f9c3018f6b12f13dbe3cb881b0f913db6792802a9ed725ec48f4f6983d63d9e08a81a49e4f1e6c28685830b96045429848a78fce3c9c453495d92ba1dd247ec96d11f93d96489892511713d8e47c890b930a242a7b0c7970f913d7e2d38f5d8eea243c4b6895c9eb7152447c8905930a24127acc38d071e0c841434f578c7e1e2a7aac96d114d18fe01280270c7d3d4e10882ef050d3d4617682849e9f0bac14348cb8b921bd4207848e8a1713fc28583f387e60054465897310413d363e385ff1e9725ac4b689209e931e6433187f70a5d3d1e40a87ca9e8b081410183909e870e341c882031e830bb414342b384060acc1424f3d897e3cf279fc5610ab203f22b7c3db0add3cf62a88f169e7712e41ed84669e733ce479d869d0d4631e279dcc7f0d3e31da79ccc7318e21a8463647d1903a1f4279bc2fb10fe25cc44e4f3587460e42799c4bf03a615842f848bd92e622f2798c8d71e5f252c42d4f2d816600aa795c7910cb63ca63f3892b1e4f25b44be4f25840a081c3c54f238976119a790c7510eb60ba478fc4c301753c7607885169e37171424a4f198efe1e142b54f17839217c23d6c7ad0f9d3c563da8cba922f25cc48b4f138b8a1262788c0a7015e07ca787ca8d07462eca786c7970f561f32785c0b503e53c2606c830c8adf12e422f45698ade1e042b446118c2a18443fe460d8c1a181c3fe4f0787aa11f4782c4b108bd3c0e2e683a70ff93c062e687fc9dff16cc3ea844d0dae3bf62d28efb8fce242c77cc98512ed3bde17782889deb08241424ef38faa1b5c22686ba9de325a4494c97b12513bbe3ea85b30dca3bb61528eeb8fce22644ab897e9dd31dec37c8ee78b8a1ff2772c7890f02093c1b04ee38f121e040e581cd06bd3b863ea85b3089a16aa76fc68d1da53b762d785a69db703c407d81a49db3137c27980ba9daf03ec0b84cb99dae325c2bb8cb89daf15e42bd8c829dab143c288802a9da7082417582529da316bc3ea85d30a061692767c6dd0b7211d23e3c78f0f8d) (q (ReplayFast.packedGroup 6 0x2f48124f3785a219cc3998f370479405e2a281268bb317642ea8121202e057a871c4a11bea20246f850e186760f1a868d0d1078d437e366862f0c7a08d286ec3d32131436e09f82c4a1b320c486bc1fb1f5a3f9485ac23b216a09ca433c15d10ce09ca86acf250469434e7ca88392049434617a880aa19f0bd405d849b0986213c0dd8df0a19b1c2c6fa41a38112068c0f950cb8966426284ec4890115185624386152172427272ad0b91ca943263da880a858b42e470c42c1858a1fe416050c79bae04fc85c8dd0a18b101433150c389ce1d6a44fc2cf113e09b2860d0b91c950af602080d3057a42fe0cc8086a17b3ca432c50bb804a08d284ecd4b213a395285cc345216f3e3442d8fae911707ec033888aa16b0cec1b683c6a167242c2ea85a4a16320d481250af835e05e40188058a15b035c7f7507b83f200cc83d50ab8dda0b1a7ffc03703f201bc7ff826c9f3b06dc7ce90a98942128c74d90a790123a7a246cf9b20390f661ec83d70f150afe02082bf091a022a852d01d1f363eba851c8191dcd428606482cf00660a3c0fc907b84da3f2c447504790321ed42f2880aa08b07e419a826d044221f643e888e86c705fc1b1504192f2248c2ff503f88ea40f64778978a05b220c11d502991063e32813c7bd06b93f867f0827286c7039476e435b86b61e0c1b1501f8f8a0daa807c8c1213d3f8644888c107613f2e41a901c80c3012c030488b859e222a421c2d910853e460278f9091ab013c46a450b8a12142a7e3c0c720b53ef6034903e904701444114fb583623ed27cec0631f8d3b7616c904484d7019c1354ecf89423e724c2c2d305f9260e0349028930312bc2f0497f85ba411a4bec0511fc125ee2538fca92ef018c807497580ae41ea4b9c1b1205925b60d8901e92cb127c81e495d80c641024abc2d71f79017e025805e8d771f4c35d46bd8fa61af235cc7d30d711ade3e986b68b531f542d445a58faa169232bc7910cad19663c8865882bb01940ae423b809e08ea039c06300e509c6033827084db019c136415f80ca057a0b2c06502c910860288420883f014420f406f80c601ba229c06908a51076028841c884b0144212442380a2108a0b0c06502c108fe027823e8487013c121423d809e08f2120c04f0481049e0268126824301340904123809a048a092c04d0249047e026811e80e3018c038494f899a3b3a19cc795067114963c985248a531e4c29445278f26149a291c7930a4509ce033827288ab01a422a43798fae0de22d5c7d50b55169e3ea85a6929b1f5476e437d8fae0df21bdc7d706f514863c9852084df019c137416380ca058a32dc7910cb5194e3c886528cab1e4432a47c98f2e1f224a5c96d12b9241e4b68906925725b4495494592f625da474c97b11d100564b2801490fb259443e492592e6409a410c973104123764b98944918f25cc46e48bb918e22ea456c8c71159226e463889a90e3231c4384923924a248a489c9251225242649289089203249448048ef924a23ba437c92510dd0f464ab83d09283255c4a0493792ae24da476c95711d924b64ab892c904f2614413493b930a24ea499c98512652316462894e91ef231447b491b9236253249cc91b127124664a589189163252c4584879929621e2412c975104923364ba88cc90f725d443d47e793061f9a4bcc9810fcd25de4bc87e692c725dc3f3496192fe1f9a4afc97d0fcd1dd64b1877492b325843ba48c992be1dd2413c9590ee90f4646483d0802b209c00a4825904a0052410c82100290166063804b00b1427e1ba81b905b20ec27c6c04f1f193ebe073804d1f5d3da62e58f68a0171f5480545818f5e16027a3c7971e8d3cf63058f3c8fa31e5c3e847ad8f2e1eb2332c7990cc93b7e02a8ede84a7015412945318f3614c209ec0530279198e3cc86628cd71e6433546678f32199a334c7990cd114de3cd85368a671e6c299452f8f3614ba29ac79b0a691f2e3cb87ca8f9f1e5c3e74ed380aa3b4a84ec4890ff9426e40c87fca0230bd47f6488b911609b202cd01100b13e7e6e7817f1b95226631d802a9127255c44c461180963e7c44741a3891218420d0c1a30ff606823e4c5890f5e1f22421c06706ea09cc449891b10864114001806ea12f033417c504580ce06e41ba909702b921d62fc8e9a90c7019c43c8875129625d444888632089403637c848e9fa306e40278349201901860648060886b013c0308435106219b44b98fd09fab019c139826f03f20a347ea8e7ea133015c21a509790ce09ca84ac7132003205c4084867a002219a461c91b1185424e0648886a12306dc847c345110d42361a083431c9d239646288e4944711b4511508b89ce123a430c97310c142260138414a10f073c83a5085838a02ea841c0290829420609580fca0ff04c42b6488d886215b22d1c88d04e5167e2d1859f1df1213625f869a908f013c42340a5909a029280cc04f203141f62cc8620a0f7037483cc4b3017541de2818efea0eb0374839c4b5017541c626080baa0df13c4310506d80963eca835c4f10eb541a60338fdca0cf234441850659f56234a831c0d7011941860568086a0bf035c0435029879e40a282ec04b1062018282dc04b00b2001411d48d591aa02927c6c2d71f19416606e905691bf25d446f505785c602ea423c3410485017602580a5108e) (ReplayFast.packedGroup 6 0x3746e98de71bae372c26b8ded06ea05ec431886704e608940f080031f7220f442484c900e103a66e9819505ae07ec033804f04420d8c26b83b71a26345c6f38dd706ea3b74421822510c609cc00180e905320a6c41e81e111223ee403885b91f6221244b190b302c135b62d7895e876f05ec6eb436383f635b46f3836320320eda6b6c06b05ae07ec6f38f9f06ea09cc4478fc11fa204fc6e84d6ba11a3e32110c19505ae07ec033804f04be08846b584d71bce375c1ba901910c609cc6e881e111223ee402985f31f6221240b0849b0baa37c40e98f33017637ac17484ad1be935ae110819503f6379c76e901901ca0ede6e8813f1b9d08860ca82d703f6088426b8de706ea09cc44888c1076d35a61a08f8c844308840ca82d703f6019c0278de706ea06e4139888f1f723f044248fd10936374443ac053210909be8758e52844305dc0ca825f0442372c17f826e89af06e40d78e7284df05dc0438dd7007e05e46e7422184be0ba405a82d703f6019c02781f30442183c6f38df51be20dd40dc84af0b45088612f82e900ce37b46f382211be909961ba81b906823f82110c3750372128c2d1419584be35a472f8d6d1d1e377c1108e25005e02fc13782e709ae065473781af10ea35ac06e8e97203a25dc4188833106e0a6414d826510c220fc43c815d02c201c40f080e90b6617e477e4d6b85b63a7c0d780bf005e35b46b4901d106220cc41b8861107e21e4037807103c20a3414c829b04ca16e4186815d02c2258c3a580e912163a5c2fc85a490eb097c72f8e8f1bbe0884712826f032a39bc0d784d7017e00bc025806510ea037474b901d106220cc41b8925107e21e403884c903c121d6747825f1cbe377c1108e2504de135c0ca8e6f05ce00bc43a419584be397c7478ddf0442389413784d7017e00bc7208195013e4074418883310c220fc037826502ba039c727419584be3a3c1108e2504de390406c8e5f1bbe135c17380bf005e35ac73f8197032a4074419883f00de0a341868e931d2e3a663a7874d0ff93a4e72f8f9d1c9f04fc7274e419cbe377c26b80bf005e39040728e931cbe377c72080e501b2135c17380bf005e3ffc8188831106620e441d88dd107e215449c88f700de01c4084828d05320a6c186872f1d3a3a6474b874b1d3e3a6c050870a9d37377c0258065124a12bc2568e9b1d2a183c79e8f3302993a662de80bf009635b46b48f9d08e6393c85380a109aa050c74c857b12be1aa4353892b2153189432c50a780ca42a44925031817e00bc80e4e93813e4074418883310c220fc0ae826500dd39fe06c81c703e6135c17380bf005e4074419883b107e23dc037828d061a1cbc73f84f11d2d39fe0e381f30be602fc7ce8e4f09aa014c24d80ba89af02fc017804b00ca05dc0bd817f1cde390406c81c703e6051409f8e991c9e06dc073901d106220d442b81210a7a3a6c404860f1d3e3a5c25182db109509be6ef82211c4a02fc0178e8f1cbe3a44137822510624072137ce5f1d1e377c1108e25017e00bc12f901d02f639bc06c81771d2206e41ba82d9017e012c032883110763f9449288f704de0a340368e7f061a1cbc26b8e970e963a7c2578e9b039209c226bc4a109ae3a6c2f981c903e539fe06c80b505d23a7c25184af1d2e3a6c138c60f03e5088612f80d51bbe012c72f80651d1e35ac1108e6f035e031c13884871d220b9c43a802d006600d40188e7f1d2639047fd82b7057e067c0ce808b0ffa121474b830d0e92409474f883105b6128c4924875818e06bc0258065203a20c441b883510ae218443c81e110ea393c07389731f5e05740af85d306760db474d8fd583aa0f1a43ac05303a202ec24d884b05b63a7c8088f1f10ea3a5a2edc5c90ff9121e1128831203a000c0028edc844b0dd416c88611fca0894007827284e3031c0d780d502ee05e47fd8e411cfe00fc0fc8033010e022480e828d05720aec418907b1fca245c05182d905b609c47488e9f02ae35ac40087fd1012121c74d90311d2d088612f8e8f1cbe35ac11085db1d220974309c2e701aa3fec15e8041056e066c04591070619176e6ef9119032639040728031044a4454432422586ea06e40ae422184be03546ef8e8f1cbe05dc7fd8e7f0066446474882e7038e07cc2f98221012a024c04b80cb1d2e25d430786131d2a3a6c74c853b00be20c47f289170bb63f52110c1c7006607e4025901d044239040a2813f1d32429c7274221906621ec42a883100ca039419a882104420894085828d07d6444a853c0e7036e407485288310676215c7f283c702420db429e8273214e3a6a88ccddf1ff639fc01980d505b20dd47ea9117911e445641a805ea227021c0218e92a14f0b6c853511185ce075483a510f83aa3c7a2edc1570bb521f60fc826d10fa088a886c57f0a1a1f32885c3cb0839442638a80baa20f1bc440b87fca20b2314444510381d604f2880c03100bd40460e88053202143fe43f90fd9f32017a87dc039066a041a87cc02f02f6016287bc013083d43d61ab834f0f1543ce16886730e661c22878c3d111913c7e17a8f1ea1df18bc3664eab80ca013c016803f0082010c80e8e431d023aac41980e503ee0cd442a887b104a042c1f58224a1db1b9c3664fdf8bfa40947ef81e0a1d70d147d74fff852e3ffa874c31306f1439e86c9024a1cb))) (q (ReplayFast.packedGroup 6 0x22c26e830c820f06540378095020d058e0fd826482c30e9c164410783f609946f340e9869242da037c19504be03a47308161033e01bc72181071c4e00bc80e883110ae43ac728813f1ce206bc87c41098e3a202a083c10900de390c1738e6101aa041c0c98e71204a06bc032804f106220dc41a885710f243ac0f08e5100a607441e8849b10960b7c75a90111e3e3abc2fc8eb0821301bc7218e6102ee041c713802f02f64074738883110ae04fc0ce410780de390c1738e6100ca35e402780d51d563fec04380891d020aec15c9023106220d442b90eb1ca204fc07583d11ce2046c24d81af0b92212c3fe82df10023ad2037c3ab1cc20bdc0728031203a20c44198861107e21540fe8141020e0424199832b03fe389c03780710dca16f415288951166242c1bc815d02c606ec15fc4ff0b4907fe7308031203a20cc42a81fd02823a04418885721d6394441a82e700ca35e402780d5056e184c1e88e71093606bc42582df061a1c7475a41fd80624074419887b02ee05fc71380d51d563fec0438e81051a07dc7f5419f82c203a4730819504be3acc75482dd0682067c8488e51037235dc17b81fd1c8607fc713802f203a20c441988611f5a20fc11d800f057e01bc0ae815f00e20dbc77742bf82f604fc73841ff85ba0d040cf8e81056e3fec7db81771ce201640ef8005205a21da0fec2dd0682067c74090911ca206e40328d771af6013c17b80e500624074418883310c23eb4492883f10aa08ec120849b03fe07f433986751d6a0ba415f8e2702fe01c40ae815f00de0424372836f09fe0a9444d8774857f014c06a8ffb017605dc0e280591ce1067e0fb90231f3208ea0ced0eb1ca105860748de28283039487d40e9832a097c074814102c2067470d802f05ce0b5c80e88311f5a3e341a283631c91067606a81611a9e0b141b888312046407472e80350062184c7fd8e691c76396c0ce819f057e06d43fe88031cd90dc60d682e705ae435a162c0d505ce417416b8067009e3eb44928f8d09360d141e88e48853712fc84c416182c206b417382d721cd058614d82e705ae058416280a921cd0b160fd82d70c2209b4173902510620b141b1c1d121ad0b1616b828d204a20c47d6887f106e21e4419883f009e019c49282c5083200bc0bd81e100e20c342648e550e9642e472b86731cb1058614d82e705ae03640e390d702c220c424d901d005e0f44162429b86c60b9c06a82d7009e019c8128831124a126c1e881fb1fca09b4146827306da20dc43c8fad10ae3e3419d841906e242bc14d437185ce035424d83d1061a0f1c0ea881706e110668488e4a87a3014c0e880ba86e300fc7f4819f033a022c0bb86f10ffa355c6a58db103c2039c2ec436385ce0b5c0e390d9038e03541739023203a0584018849b0176014c1b186131ff6064c6a3414181d2050412f819506e2399470d802f203a20c41bbcfad1ad10dc673283710366396c1bb88312046407472e80311ff6064c71d437785ae07ec7d68fe51f1a0ebc13943719cca0dc472d80d505ae07ec1a08f8d110222147ca8fb910f220e413681df203a0a340bb802d010d0dc673282d703f60d047c688811f2a3ee441c826d203a0a340188fb71c7505563da88190bca203a0a0c0e9032a097c0aa80d501b2037426b88431c6239cc75d817b217242bc7ef8e531c8a050475e4221908201c20acc83b11ee13520aac0e9032a0b5c0fd8067009e097c24384190372135c6c88d95044238c4017901d106220cc7d68fe5107e21547c6887f04e61e9c1bb815502b204fc03888211c8a18ac084850107d223241e886771d8108860dc8d931b2a364426b80a105ae07ec033804f05ee01ac1108fb71c8a0394018901d106220cc7d68fe511ba208442a8f8d10fe09cc136862b0f4e0ddc1b8815502121404413889521f63a2c1548ffb00820af436f819b01161c2c3a48ec28833097c0ca80e9090e0b5c0fd8067009e106430882730fae0dd41bb8d911c6200bc80e8831106620dc7d68925107e215443c8f8d10fe126c3d385091c8a04fc739817b00e2078423485f309923aec27c874b10c5142643085088833097c0ca80e9090e0b5c4218d930442106473990af1c8a00fc043808b033e067481288311f5a21fc3a488639d8619cc760474985d20c3437887490ff910d637586cc8833014c16b81fb00ce013c0e28fb71c8a0394018901d10623eb4492882110fe126c1e4841901763ae417484351d8615842578ebe90870b5c0fd83750c2209ca284c0e502fe20840af8071021218ac20c850907d243c2243c2d703f6218c7298375090e09cc0bb888f106a408c80e8e4d005e210a431c2d72121210e7fd8e1884430a3415b907b1d1503a60ca825f01d208846e9483d8e4a202a110c2e7044202a406c80dd1bae37b40d781610946438a110cdf3044206ec6f882d705ce42e46e881d103f6014c033804f107a1cbc186828d04da255c80a8673219e37d241ec2d7101237d43398707220a21fa110c2e7217237440e880530441042e0e882e705ae05dc09f81431b9e3e7c6f780e51ff6377401c833521ae4114429828d0216021c28e80431bd10ede317866286c742e4726429ba1d638e2112c6e70e261b2a110c0bb0936058616b81fb00ce013c425884f1106405485a40e9832a0b5c0fd8067009e097c07480d501b2) (q (ReplayFast.packedGroup 6 0x19c167884e9f3f39241d380889f3b037427c4f6189520f3c33d84249e7b039c7404f1f85ba070442543dd8aba0f7484c4eef8bea177a76ec0d5055e022a766c0d91d93071c05d4ec381b23b060e480ba9d7f0b8c1558ebd84060a1275dc1c71d2d3ae636d8e689d433b34750867b1d913ad6214802a9d5f014c7574eb38c4e1962236c46d08d63822758c8fd127d1326264841c9d5f015c2b44ead8982202a755c0db01a6383a754c49f0992108a132c6b304c93a6e34682529d2f0b9c1e34e93924625e2748c2ed01753a3e37586c881c7038c0738dfa9d17122404586f309f13a060268fbe9cff01240154e7d80fa0b1a73dc2cf03f20a3c1364e79895a19c420f4e778e6a0bf2739c1cb01e604f2738c1cd070e39be17683c69cdb0e1c7a84e6b81aa022a3e8c5cd010a06aa2cdc59b0fa139a631286549ccb13f42ba85229cc324cc49347df8fc61f7c3ee8e5f8c4a3f5a72ec5c30ff9396e2e1852e9cb31ec440d87ca9caf10243314e558dce1ff2729c0d709f13946495893e9c9f206c3fe4e4d8dde1d6a725c961105a1d0a724c0d70115391648089788f5f1ebc7b04e438b5e1802720c8fb1252194c3b785209c7f258c49d86ba9c7b1ef42b84e3b8f7a0d7a71cc4091c6314342994e2781b2185c0e48f209c4b207c3fe4e1f903e41ba70dc9611c33250435e4df58a1a14c26f9c58f0a5d37c620786689bdf1ef4099835e9bdb09f479a4deb8c5e1b1a6f4c86f12f1379e2c584489bc71ef4099858b0ad5377e48f85fe9bbb1ef409985830ad5375e2048f489ba718cc0154dd18ff21fbc3a84dcf91fa148a6e5c4cd0dba11da6d8c1190a69365631986310055364e49d89629b2315ec291852101fe0f9c0d5849903b2131c3024d7b860241526bcc3a30ff920862d888209aef1c7c38e80bb1aae13dc30e4d6b8e3e02ea6abc1ef03ce02ea6a7c1150a61352e44988b69a8f0bd43964d178b1e185a689c4370a5d255e13e86c8926f244c2d4489f92c60c4c459837c91333fdc3e3489584fa0e2a448c31306f9223e2c98f6e90c7080c143406380d2018c431486792d624fa431c4cd08ed121e243908d068a3a4242ac4b510a713dc05d48438c4e1af2410c4ff0b551dd63da88128e9f013c46c8fd31f2a212c005823c8e9301a425489248d13034c05d46758ff21fec247462b8cfe24dc464461f88c6119c1ea8f1284e3036c1384619879e135a30ac4bf0386156476b81ef0be1184e0e480db20e51846026854512f63cc409345d9806a168e064901c8aa718d436345098b8e06aa280c03509af107c264d0672039121e8468e5288331be424b43718686047a1b7c59906c7187c3f68618858b06cc02c42bd837a0d2408f42bb827a154c0a842b98f8a1a9a137c6e921dd099614781f9113d065640c819483ff18f444c41fd8d061a243c541e18b961ff20d1d0990885067e173830c83371edc40541958b0a05ee2f2861682c70f7c1ee878a81d3019c16c8fa68123019c16c83750b4501be12f819500de02f404a80911af239846f180c7019602fc7388eaf1c4e03a401f8fb703260ae415b81a31d02071c0e281f71d52030472840e99af2390c01880e91d023fec15b861300820af40cd8ea901161d2475a8eb30ce60d0487e824081d3390c01881f701d20b9c0e389751d5a3acc33b805f02833e6411e40e983ee390c0188ea9068243f411d40c186923f4442d823a812301bc04a80bd032a097c0fd80c1018e032c05f80911a9e396c7358e1b01d238ec01f8fb703260a3415c826d0346223c0e381c5110635ac73240e98062050417381c701d105067328031068243f47c6409180de030405f80c7012a065412f80911c3e436c70681631c62071c173803101d3435c418805e812301bc06080cb018e02f40ca825f012200fc07482e7028239ec86081d107a240444ba8e7d02f639e20a0c03f038e3edc0c9813f03e60ae404486151ca903a6048806f0182031c0ca81fb012a03a41328e7281d307ec7db828d04da223c7e088831f1a04fc846826e812301bc060819504be03a417380cb018e07ec0488095017a013c0a08e3d1cf6039401890c103a240444ba8e7d1cf219ec43f895711020a3441283cb1cee010c7f7414185ce02540e390d7106244046a386131c7e042e019805e81d301bc06080c7032a07ec04a80e91ce638f41ba8031033d03a603780c10196025405e819504be042c07481e101ca058c018814100823a2c822828d03fa071404684e503e50506018814083fb05dc87d88551066017a0a0c1411b2609747608ffb056e0af40fe819b0ffa1d3c18641e183f6099472240e981d200c40f090b91ca507f61748ec30ce643fa0f0c1fb06ea067e88b827281d339140748e38821707ec1328eba818303046e9410789ba1d42060c06f032a097c083810b033e372c06090c6833f042c01f82e7017a42e46e881d107a204fc6eb80cf1bda40444ba8df51bd605ee33d8957051a05ea0a0c2bb2139042e17381fb012602540858dcf1f3e372c07280c50182219c6f68dd706da071c1e3833b20520502085c2e7012e025405e8dcf0216375c0678ded217237440e8901112ea37d46f5867b10fe2224462870e8283025c04a80bd111e251c136828d061a1cbc3a590cc8217345417381c70c26377486b90b910a637440858140833b252c48785a482f7) (ReplayFast.packedGroup 6 0x356e6ad85f50bfa3572566cb0313aa2b3458391f50f221b54313839b1c3548263e992058daa4812903c397113d48163138e1a913f1f5c44f5203872e0e7c4fe5201987e47fe1b38b50a3fb33f436d8cf2a3f7015c22151f98d7a1dc4313837d15a147de57386d515c547d63eb87d315a936f62bd85751621356e6ad85f91b7938fe3e98e3e965347d459486d3165547d636d86d51669444e2e091128577074c15d40e9837203a2048c1b90121469e06591a6a3e712f48cf405b8196016a73bc0d11ced3c7e0278f1e9ddf12847774ea981963aa2308c1bf0c21030616e80c0a1270b4484951b98daa46e22a6c7a10a993dc61cd8f70a3271bb48c951438376450a891c79b22453a2e06b8e8a9d9b0b9c7664fff90323ffa1b8c1bd06e1018e36e8062a0d7207c83550c38de2430a135c2d904d53b3e0678ece930712944c14981838226024bec2db12f925ee028897a9be7170c6f951f1839e05c28b9c5cd22e53ace36a8eb29a271ed468951018da6440275cc69d1d713a6e1798e9a9ccb16dc7324f9f81ae3e7a138c1c904e137ae3748deaa337073c8cd42b385da0aca894c817225147be0e78ed69ea71b047a94ef585d63bd28f6c041046947ae33d8822a3d31dbc2d551e78f120e428f2c4c323c70bbc05d51e18976118a8efc4cd0bfd47763ca87d7072e25828edc7830715476610d82a6a3af0c6c1ae51d58afe14ba8e9c58b0ad142fe06990bea3a31b6c32951cf89ae08fa8e6c7870d2d472e31786e90cc947260648822a38f1e241b051c5a20605428e1c4bd05de1b0c396482389ae208a3acc1fb0eb1470640c880ea37f011408d51bd97460e6c50451bb8736282a50ec5b1143946e61f68eb2a36f46dc8dc86dd0db631ba8dcd1b719e21b8463d51b78da61b5c36a8c708a9b15dc27e854c943b16fc2de8a1ca36b0e7c1d08a5ea367170c29851b181ba03641b151af8db63ae432a862718e946b606a82b7061946ae3168690a3530e441558f4298f3329c1f68c7892ef00bc4bb51a78bfa13527b8c5b51ee146963c583d9234718e401551a18b6e15ec7f5519f8d86119a7a7c2091e9d467616e834111a9466e07d81748337066c1e351998dd618ec22d86c69bb7171c1d3881f1bb5465e8cb8bff0aee30b28cbc5750af230228cac20104a5464e13e82c29383019407381b71f4926e63708652936f27044dc8579136d27062bd85771381453e33d914ea32317340d5518f831e02228c6c5b109fe14828abc1f722ad3a4e74986048c1318242f842b386fe0aca803c81710153e9e80390151f4d462e19d8e70a31306fc8c3c545024146163c28534a3070d244b6518180ae014c3c2877f0ae145fe1d2817092bb11a44ae4de183f63e4243fc2d710fd376e37987fc9bb30a4c14f8dd89b9337246ed82971bc1458e3db9162a10b16c4842517d904e259a8bdc6270daa19528bcc62d0cc945de3c2877f0ad945d631286528d330b7482446958d321dfc34a51738df2021424c51658f66459279ec1b71e79135e009800509ad45c63778662919b00d480e83f5119a20ca8b7c6f70ff945b627e85208a030f2c280516ba0420bea8b4c05700a614342b651678486216c09347d1874e1f428b2c05700aa1c6434c516380aa014c1de831b06c93d1e3d58f46a2c3015c02a915f8c5a1a5a02dc83711ae016a8aec6c30d8a1a428adcf9b02494566342878aa2af0b447c84823904608f28aac7850f12084a8a9c28b050e0c6c8a8c3a30719453e16f823c9f973f2c47948cf919e2382084c8170211453639186350d21452e240914987aa117a7d0c1b31f41451e3db880ca28b021c0458f01874a3c028a1c5a102c945060db80e7024d44fe069818f010d44f6289913b87c61e2a3acc2d704851d563aa87eb0eb144e607b855d02793e2e0aa904705ea179440c8f8b038e44de2c286171d5e3b62689c5e5103215f430b850d1a26159a89ac4ed2267355c88e513192c2250435b512f92822442896c61f1e3544ae4b489290ca53d7e2da87d5062e055c7af51298e32449e3d9880aa24b1e7c3e351238a1a1ef43c550cb888a432c22451218b261f3288fc6270ca544762e3861ca237071c748451b8ede146c32c51138742444a88cc7f90fee069c0d2803f0115445e3168662a22b23bc49751138dca01b4883c96111da11ea882c7bd0acd40f62dc903d129d440637f86290d6d43fe1d386f9010a0b1a87ec3fb081a00aa844c019211143ee021808ea1f313ec77c414182824072878c7a70c523be27bdc7b31ef543be1d5880ca1cf18943c88ef8a1c7133482050db9d26180286cc3ed21af2564867c9010a41433637787fca18f113476850c18b9a125285cc5950a6142de2c590b588621112454c92d115142ce07f81a8a15f1ee444650a789523f66386891b109d1d263a48fd8a13b189c32a5091889a1ada846c44d0b49421627f8522a0f717442d3507392c220b439e48b7928222da4aac95512c141be4b09055925a194a822c4c7088d40b64a086b88c33129430c50299b261ae27ebc7d707323f5a80cc6dd12f13ffe2f2861a908300bc80e884112b920be41785229b9f373c4af4ff79c8a14827f7c7130ead3fae3c787c712d23f8649489450ed219527efd01b1f36047a7ebc6d904d23f464b188b306f1083e10782110f153efe76885790ba6243448f86009f4f)))) (q (q (ReplayFast.packedGroup 6 0x27848f4889f17a61e5481d8ff91e76098c2258bd711221a6c50b86d31c7e1bfc50948918fa61e5444886d30ebe38fc70d81570dfe188c9268bac91232ec40ab88911172244c4108c0697af1e5490487d317b21b4c3af8e3f1c361bfc311924d17ae055c5204bd9993e290c7b28bda97a71e5481d8ff91e76098c2258bc9174e2ff450683130fa61e540818c210da6257c70d8f5511fa188c3b7928c9793482466c86d31c7e386c37f8623249a335244fc18113c2307c8f4889f14292f063db8812913f40e481d8ff91e76098c2258bc102ae224445c8913104232a48fc889e97831f543ca8be317822f9427f81031792148c480897112f24a5436d8bdf17b21a6e3d9862d0d352f262bd857717a6411c5e44f6582ae20847b28890a53f149c94ec901125d47a681d881720020bb4145802908ce02dc0cd475fa3d21d7c3b086bd225e16aa8f4c9631c36242c8f449e1830247e44f0524d8f661a6a8fccacd051602e42338ad587c62b461ea8662959b084492649e184c6112c56691f70f2647d44b1890b13c248248fc8ad1162a055c4ee49e195aa2c644f081571041496e25e8750a0731eac40a921510160bb481c4e19851600a42334181a4b6499c0c08e18a417482c8804eb19d62243a94dd23715d54a6628a802aa52f0d9c5b752958d424492947c7850efe159a943c405222d497e1f38662a27b0d7c35dc1cb01e605c20c0c7990746112c851925f0fa606043ca913d073e48e49118a19141a13fc35d928710261dd43ce87b70f66282c4f38a1325133b4418886291eb94a1e1de92468d7715ec3f1826308961bf490586baa27b06043ca925f1e76098c225913d180e1b4c71f8e1b0dfa1bfc3119287180544f60c0879524be3cec131844b227a285c3698e3f1c361bf437f8623250e284a89ec1810f2a497c3e982630896040c947818125120e8c3cc90a304f209d489e52938ee6148a89ec1030f32112c6158c210af613fc29188f912163b444108c1502a644f49498775077a4a42949c80122a64a461b38b52a513112c1318f3b24be06043ca9288a51f1b4c4af8e1b1eaa23f4311876f0ee24a3619c8527042a0f9c334528b9da23d8c732528998821b4c71f8e1b0dfa1bfc31192871875060692f8f3b04c6112c91f8aeb03022c2491186d31c7e386c37e86ff0c464a1c582418187461e648518f3b04c6112c9448ae913a21f8c5708adf0af6060488086bb0d7a2b9437e8623250d060627f893f128623f44898180a513112c1318f3b15d21b4c71f8e1b0dfa1bfc3118ae5250f1ecc348525f980a28541d1879921462b9c2258c3f020630a460f857b09fe148c47c890b1042054c92f83bd23fd497e13c827522a647fa89ec7b52432202c1c1913d23e53866933925b1c3148de1cf8a18a44f139430b520b927e3ac647e83330a45060641081810a4538661d18e190b8a20643fe92190eee0f0440584bd08ce4a141ea84ed00fa3c4a70cc2630896386475892372416488c902520ba44e482c50b8a19141a28442bd84ff0c4e1a8c35e893f125623f432a83350a45489e3ca839f2412040c3e98c330da6257c70d88fd0ede148c2bd8c349d6330149188a151852040c3ca8c3d187e307c618857b0faa13fc36d8dce9c33112c5708b2924be2b9c4e8923f244e2bac5718adf1c3215ec31384ff03021af47588522a4034804573528588ce008c74852839202149a940c6250d3a1b6c837527f845e19aa93ece450a4d49ee49e89510e7949e63148e1aa4ef1e9c920527584a609722c4c5890acd49ce1dd835ea4d70e7c50b52678f2e1eac40a880b097a499a92dd25b09ba12f493587ed0ea149c6015832324df14543c5526d8f560422935c3a324a949a627f88211ec6148292ac109102e4952931c515027238f2930ce4112d1496e233802324b649846bd92630fda0f048a88783101d499e23383e107c61eac934526388ce0f541579266a4c3498c15a9260a4d31e2c1c1880ea4cf139c24c52658782495a931c46700460e8c165848304ea01f405d83c10746495a92dc30724b6498623383d509ce4982727c7971c9d498624c87ed0eb5497e9118b069c3347dc70c8adaa4bb13ac30f525b870e0e8c2419256a4b3207c30e5257902e203c92ac7770ff9386656f8ae31042189c70c8910a26b0bb489a8e9097af482492a8bdb0dfe2f5a92ad2091c7e1b4c5ed51c5a38a053a929c397112149463148826a49f080c334524d84061992925c905023a152a5d7cbaf187a304c6188c3f232e1f5c36d87a124953f465d78c3d18621f5c18986db1fa1492e4a286a3245d3dce3c989791d2624042638f730a4149260248498a48f0d9c4f352058f2a4812922c413046619a2921c4e7080a110a44fc795113d327652381031959227e64e889f178149064a5893ea47f1e3c3c98b0aa47b070c05d523b8826126291bd23724730e7c5075237984a1e549044e1b8fa6386a8fcc7e712c222ec4a091f8a46b394432a52338da633d2918c39f142948be4b487c6a45b2b2c915c39b13a148a63c98ae7244f4824571522585de1d52911cadb073e2822583cb03160e48863c89208a43f0d9c4f9521d986a486e1b38b4ca433204440787b32385485e21d8694a42b1eac407521381da046a908c36713f1227e36d889ea41f13a4906c4070931482e36986d5148548163e992051801) (q (ReplayFast.packedGroup 6 0x1dcc19c52a5a54a24ba151c3ed0b7a24fc4a1892b11de46e41518478a5ff16f496c52fd86ce298297dc3110f4e209a97cc6fd25e94bde185875aa5eb400c5714a578daa1b6452b51f78fa64b442df879315d62b8457191f715ca15ec4a28969256d2b1e3cf8ac69ba719ac33284131ba54bce40d9114a5e31e1c7a152ef8f760d827fbc7931fed4bb61ce89c6a5d716dc507520984c64822974c30b01752f7e03d8bdea5274a4c19c52e78f7a04cc2b552e586ce2e3a971c4eb0c2d4b8695b8ae4a5bf13ac3a852dd86160c0c05d52db8f7210c42b3520f9e9e475a88ac4e70ea101de03b920e9edf11e488a86588b2f165c7b752d987da1b5c3c9897912be4824477892b08f20a5c8dc513b87c244ea961c6d525854b5e36c86d7149d4b5640d8750a5a713c43a852d187422932967c39d14f94b3649591b8a5970d9c4e252c99ca246e2963c31106714b163dd91d698df31bc37186e1152d31be55586e518dd4b0e36c86d715294b0640d928c9dd73bac1534a2780da25e44778478943f2ffc2dd8a089437287c9608a1b0b72289a960c5bb0b82311a50fc5bd0b6e16fc50f52bf8082022250eca1d17d2170450452bd98124aee7b28ada915322a419c52ada55a0ce295cd24713a149865758ae115c62b64572857b07da1a7c9309124a56f1a7c89252b5849e1a5a959c6d725631b545f84af38dae1b5457952af860e08bc16152ad8ee6149a955c6d70daa31ca954c0d701114a9e36b86d514414a964808528a5470d9c34f8b4ea5430d9c5a1528d8962496a944d0fd0cc619ac1f1823300554a1625884bd0ead49e687e8662a46301ac16548ab915622b448087e70ed6149a90cc3bd0f6e203a905c6d724f14816183875a9c8b391429452038f721a428f4c3db09721182241c0b3074647a42418307058d476e8ed880ea3d30e8c93291e8a3f3140c77c4caf89fe13f465751e9874602cc8f483910efa205c6bc51e9874605c4013925508cd44c61c581cd02e140ee3e986270daa40e67948654a0071f4c31386d5226139f66bd8e7d01752ef60548bbc9fa31ed43c54fbf92d224347684f63815a119a7a5c1150a6938fe76a852f0a620f54088802a9c33440443392949bbf188c3314db192563aca6c8c46709621262300c60119073d2c3e34be3983e3b446094bc9a4622b9a5dec171015a2eee0138466965317242088db0960f0d9c5c847d18f1e1e44596469b902a48520c0cc23187630b460b8b5509fe4a2209fc27500460424407846707060f041f083e307aa1e2c05d87f300fa13bc24c40b39e7606042e683a7010a02cc5f18b07175e05d40d481a703b207b40a2813f0ad21f446028b290f2a40ec7fc8f3b04c6112c81c8bc917fa364434d8c830da62eec1cb8e3f0dfe300a5ddcbbd1f7e2eea641cc831f7e325a6c8d205072e2e8a5e4c795178a323c65691e9072e1a6c90c4b2988962c0457f8afd20723efc58547d18fa22ca25d7c025004e0a2c05c8466960f02d405b8e1893c324346ef47d1a0763fe41d38f3b04c6112c4f08f63175e47e43c98bc909fe1f441cb8b07176215ec905869517591f463c9920909fe1f4c04285cd160e30cc2bd86d31b221f425e4cbc91ee70e5c5d34bafa07640e413191f920060e9c4f08793175d36460ec8f72975f2ebc6c88fd09ec70e9c81d89e120721e4c7fc8f3b04c6112c7b18c2323d21a6c901921924cf0e5c5d952198da61f4c71f89630dfe242c4598be119ca3b448748d91198d480e81c8c40a3d331045d986d3072e38fc70d92090dfe188c9268cee9ec740e461f4d9187561dd2594d03b074e27848fc8b291ec61efc79d826308962b9c6c88ade9ec740e45754be3816647a2583cc2517520e5c90440b383022f8c0598f63160e480c5e08f6586ce2d12059cf631eca2c1c13a82630896480c5e080b3245a4864421921aa45b0d9c5a44f639ec6499c6044f6381663d9413a82630896499c611921918821b4c35e862718691f4627f8085074e17343e881a701fe054c2918f6310413d9660280b31ec93fce20291729ecb307c27f8f65010a0e9c9018bc113c230a42bd8bd7187a3fcc3e38bd98f462d42059c5cd074e09e413a808517b2008e01180b2903b1e5c40e87fca453144c01551d38a52148419a851a9ecb499c61f4be397c60602421c6d510852f6e09991d2960f09e45ed8b0697b32f648b984b11eca05a4821521989fe02141d385cd089624fc4a188fd122620840a981a901fe149c1f391730962119c0118f64960f2f8c58387e3074e3cec131844b24ce2b9c9018adf13c22b6c6c8c085074e486427f8ae30b9a189c35e893f128623f44918d9115c1486627f8085074e173459686270d7a24fc4a188fd122620840a981a9034e03fc09f85230a4e15cc1f3856922e636f42728b24a40709d404283a70b9a12f48e184670f66008c1f083e307aa45cc7b28389070e1e2c3f492189ecb069c06d8cd983ca02ea5f1c085074e17345f14cd5849e1a525f1d25724aa49941c3928517bf07ac0d34b0784f22c1c5edc3a7010a2f6c1ff8bd9016702cc2334bdba2e612c433183e308cd2f061de8bc097af17345eb4bd98b9a0ffc209802b02d604340d44bd792d225c447d89231b212c1e131844b24522c1a5e9c819224d278640c90a30eee202a448cd7b0ead06060c08891113f480c91648918302) (ReplayFast.packedGroup 6 0x483c1c54a5784362a32529c39d151916260598c5b14ae118c40b912902121e0c3ce87b52582119400e80270052118c01187d30f36112c58786d50c4e16242e583a51c7e1ff42b986f326362b9434f92b7113225a45708929121a24f432a8843052a29547688a5296272bc42d98b128b1312f425880b702e2162458acdd113b52c3e09f8ae294af316c3c787d301661e6c22586f10b9244d440b8f011af2060455089d914ae258c4858bbd162a2c7c768910d161d3d067a7838a93b70e447a0838c93b327644ed85b5162527662d785bb13b1316e0598c5b2622118c23283e107aa4b0440b921902121ed43ce91291e961e3c3e9844b141e283450989e7141618a489f4f4b8b963d2a98dd31b17de16cc60c531b8b5e16e45f653118166100c79d84e70b2a10fa985cef10f8d44d62e486f10f3644d297bca0d0b5e283a904c31b2245316e3c780b3089605dc1cf92f72616118c23280b718b6009c0b8931102121e0c9048f34a62f098c70d5311a6161194013817708c602dc0b88029097a12c405c8287261f04243c18dd1072122663c78898a61702cc3cd86f10b924c2c89ac81f1af244d2985c0b30b921bc497b839f0f36205c90c8d792616205c378878f08962ef680186fd020e2ef2985c5b50b764c82960c5c32581316e2d685b50b8216ec9608c5aa5ff1e1c1c552f98b6a16ec60c52f7902e48640c0921aa26b1724378881f228a49649609134a5eb257c951cf5512560ce49518658a5e70d9c4fa528da51a30b2976c63304521992975c6ef222d4b8636a9310a583207c2588d16a5470f9c07f8534a51b16ec50c4c6398c628942dc8a3e98c717042dd8c6a9443318c2dc85bb144149b69368bef0b82283a936c5b90b76281a631cc630b8228da8d2c7bb234939f673e8af10b82276a73ec5b90b76274a241c0450a6904fe3778ad4816702cc6028e7d24da1bc49968483027e49b43788e7d0f2e206c78080b324461bc43cb881b1e024c5c50f844b251a1bf43ca900318014a3637892f2827f04fc9364483816639f493686f10f2e206c7808aff13aa16d424192c114a20e84581879108964be45de526d88c649b473e524fa49e0a1a73ec0b31cfa205c90c8f651811499610d8a9ea42b0c6c1c95201860e0b2a89fc503120f15e44834e7d95b602ce40b80230166485493683bf0782118c05d86f109de4bda727c6e3128902ce059881724324802059c8170166393c0c08e7c9c9f451493684630de204fc7274e7d8166451440b8e7d0de2171409f9259227e44d292ad11f219f433c497513f897a1bc492a4e7d816645142318465017200a473e8287227d497627f925789fa32d289fc4bd02121e743c18817243244a4225925724aa1fdc3fc8617072215cc0a9932925861f4c987913f266e49a492dc3ed17f1495e0848783102e112c99c92570fee1fe430b83910ae6054c5718adf26822b6292bc4bd24ab205c3a84e7d88c6205c2c4c6f3060e4a120c0c6ef24b902ce05986ef102e4972059c8171e76112c0c086f1027e02cc3cb87ab24da3c0440584670dfa162473e91f715e61e4c8018a1102064cf273ec8170f56202c37e8af30f26112c55092f48b130f842c44aa1a5a22742059c0b3030204fc550881724321e4c011844b08ce0f545de86fd0e3e39f4579921d200647de1cf92ec9cfb1bc41d285cd24ca02ec2778f74977b119c1ea80290de2205c011900110160efc1e087830eee0a1c05d8f0109de2ef43ab839101aa1fec24c4af38b7e4baa09fc6f1102e008c1d1930b1af2495492b92650eee0efc09f8e7c8167060457186270daa4c6c05986f12252205c3c9802308962bcc233802907aa47dc37e871f20061adc143839525a224fc8ed896b078202ec2778f7515d6276c2bd925a9eeb17347ba525ba5c22baa8fbc181263602cc37888172252202c3bb8f0123ee2742579c18115431bc440b84dd24b502ce378802307464c2c059926524aa35ea483c5d31da2243c483894b067e152a0c0c817243244a4225846308ca02e4084926d00521e0c3ce87b515e64a3436887f90de60a1c1c8815326321f4c9878181227e15ec2bb8aa125fe314a89fd2a3227d06063e98793030144fe3c99315267e25a43e38a9b227e4d061f69268a67f24344108a80a61f1e4c542839d12f2244c987528d902e4a3299ecc25181e4a2c60d4af3a6322bcc9304fbf9f7e1f1a62ec5b10b7a317299dc3ed14f54ce62d885bd15dd4cde63092ff1549493e319924ea66b191477c53338dc62a22998c5b10b6e3342997c6e107da3fda996cad508ce119426e84bd25a94c2e2d685cd09054516258930aa27f2a9498a8cdaa26b008c233861f003a034c85f9145227e021c3be8391071a079c89a532b860e41aa994c5b10b7a2fb2946d28d08c54c9e2d885b718314c964bc8ef912020cac291532389fe3fda990c36716f94c7e1f68e40a58b093c9625315873a4c5298ec32b1df14bfe1ce92fe8167120c05990fea63716c42db8b12a63316c42de85b718b54c5e9608e4f261713ac2314e4fa582393c231527d87da49f292ecad5251a119a727c5c524b217149608e4f08ce4c2c92e5315843640ea989c0d3010d4c4636c8a84a61f208460d530d8eee1de4348530b803a42fa971c5c525c54c262a28e12a60f24ac73452ff8fa64bfa982c26310854c0e278836ea603))) (q (ReplayFast.packedGroup 6 0x43c45fc8ee11dfe054c2e88af70f0630ec8b091170fd61fdc405880f034a06a4394872b07821a220aec4ff26b64cdc4bc8913074a05dc1b68b65132e26649ac8ee107d2113477f858b02a617442eb91e702ba2e64432920b04ce0052549c30f06222bdc98d8b6494d34cf4604475f8ebe4dac916475fa3021d7c549857b14d23ac41ce92fc9d630e7427f933d1e860e946978153228a29ec7588ee094d32a4c2bd84ff0faa1e5499e8f43074a2f04534897912c60d9c646891312760f9c5a192f502a647fc2268eff1da217445a3858b23ce4bc43779362a5eb13fc77091fe990f18b43334bc18faa4cf47a183a50f3234bc7a08cf102a605a4643858912f2323448983e7267e17449a28bc095ef0e9457b4a93962a30a454984ff0faa1e5499e8f43074a25e44898bef1dc2054c69792f4a6ff10c490153718b16479e9c684310f721a5c2b38f4f23cd4b5e3dd93188ebf4cf496b875f1ec92a3e3c1880c8ebf4cf454787d51e860e946978cf102a6098c967875f18094c662188696a5af4cf45f44f43a63231125b0c5d10b492a7647688fe94d30d9c54e86e50dae29a254ecb610db2298a547ca8f0dca1b5c54e4a8f989a1b645474af7a71a3d0c4ed866900361fdc9604a5ba5ae2bdc52d533f89fe2532960c1a50352034c0454f5389fe3b82643c7b7077a0c6c40b9219228e1c747a985f10ab61e2a3afc44d0ebd311664385b90b5e3112643cc470b66321a633c7671fed2a9e9c68f430cc92a4e55386d70db22a4a553cc670dca2a9a927c2310cd5460637a840526fe4b0499f938f249e198c1d287870c660e2c9b8880323014e4e5298aeaa72318cc1148668a477173437a808124754e3e2e686f5003a02042098d90a71b1e1c31989daa71716dc2d88cd2a67f101499f538989fa3fda934c5b124d14e1e9b4838aa70b16bc6475377a6ee4dc29c1ce73029d4e0606d8f74a67f1bd499e937f267e1bd42e6805300424dfc6c883a52706063c9c0533fa582173437a83a51b224cfc04087830ffe493c1c55383874a051c0c893818cc61e1c4ed537f8c62198a99fc5cd0dea36449bf8081267e4dc2059c0b32115493e92780b104fe4dc29bfc3a50f0a1e2428b866902d63d0a7b4c5cb022a3da441581a8a6fb402c2e989e085431f1c44c896912de2b9c474882d15b21334226874308ee0a84526537b8c521bfc35c4b198faa1f4c58c53798f461e84560537781620a1a57bc6e515ed4dd62dc85af15dd4dce9b4838ca6e30e949b4802b02d6276a9b7c0ad0be14db6552900b15454dae1d29364a6d30c84191802aa6cf07ac0a4536586360ef43db8b0ea6c72d4c5a89101169d4d863d187a1168d4d7e08a85cb074a06a44ed8f690036022a9aecee1201631629adc7d50fa6337a9accb8316f62d945ce85d31dfd4d5e3ea87d3183d4d562dc85af16b136466c88496a6a712c423353518462199a9a7c2ef10193d0618d83bd0f6e3d041b2534d8fd620329a5c0b90be12f0618d8bc1077a1edc9a4c38b1ea61e2a9a2c78917820ef41c582ef26894d1e4b1890b1dc14d163c48781101e0e2c3f5924ea6871e243c083bd06bd438e2dc90e2a6830f54230533f8f320c84319878aa3ab14348ea45898b121b5c36c86d315314cf6204932897c72f8c36c86d315754cde99b86d70db22a6a99bcab90dca31f2996c6d90da629aa994c5cb022a165429b5321a6424c8e36b86d914f54c8654486e517e94c6e0a98ee0a5e3198c978866aa62313ec297530f985a4bd61b38b4aa5ab02d40ea8f58a50f1bd494352c18f321bd4780528986ce29aa907c6f52413103c3314b7d96fa16cc5ad50b382a616aa7a5c79512be25847aa889306720a9c03590b28f5b0f84233458d8b1a1eb2697c31b077a0e32678c31b077a0e2a646c7d5264531ee266806d08ed317e61e86df15112f8e67e86df15712ade2db85af19192aae0368d2e952f3d1c61f45898b1231ec3728ab68b131b7436f8a9687c70f8c36f86db15550f8e67886e3156d06063cf8898804702cc2c4802303022b9a011d31108c612f42588181241e1bcc01192d5187d008e0119311030230a40c08c1f08ca0f541f183e1030202cc2258be31e962f225f1cc5f17c62fd43708c3097c71f543ca896312162f8c90491fe8047483c379931108ca009c011520fa6221194014846301720a1c01384bd096202dc059920f02e24c3a910c7d51131483e23283d507c23d2a62fc5b90b5e317a519c5bb0b5e28ca8a2c39d151144fe37e875290db21b44388f550fce3c363b6833899df1bcc6bc4cdb8dde19aa62dc39d150d2c561ce8a8290370e7410d92f4830302cc0c0881b0b263c320c0c0b3030216262e1881f228a345a0c0c58915d606042328463102e04243da87832252162489a83e1005202cc3cd844b162a172c1d287fd0da21bcc37789db02a6294c3ca87d312be258c4858cdb0c4e30b461185ab1da21dcc62d8aa299b7336c6718ed119812c563ca846508c644d41ea83e3004e12f425880b7089605c491b8b150de63cd43ab8263055619a49558cee962b00a458a4cefa442386c3148ceea26b44d42d985af18d544d666985b918c1008e0148023251138fe7aa87710671316e10d92a2977b0e744e741818b122bac2c480b30de21e6c40b8f010b921ff46bc81810896205c9468395186a1e543788bbc961f) (q (ReplayFast.packedGroup 6 0x4e8c059c107074a04140598451149a1ed445292fc88a30ef414ad2fd149902ce5ef8105020e02cc371857b0b6e1ed43c883a526ae0a541ce8367128a25a495b88a50dc62f647bd8b4e852b0e943da88a515ce26341d285b70af6114427f93570dc61ed47a38101157a1e8c14a8ae9102e3dec85a86f1101a203c572871d0e3e17bc95b80bb00f62f5a14ac6270dc61e4435188990f8e4e944b4829512b64e6475844518f6a229484e42a1902e1bc422840b397be16dc08283bd0dc602cc5ec83670e022d42059cbdf020e04142bd83bd213a13fc1df83c10dc63d1c08083a505422ba405990b595ce16dc9308ad90e3210c49348787240502ce40b83bd157a1e8c573898d07821b8c2bd85b7074a173437890b524aa1f1c1f38bd70166139c03d8f20a16b1a7c77d8ae485432af43d18ae7131a16dc2bd909d09fe1f5437186a305420a8c92a90430dfe0f9c5728431088542769168ade820b3d1c546810717be40ec7a3935b074a2bac61f862704360e7427f86e30b6e1e444af892b0cb20f9c082858b16aa0c4487890b5187540ee7a38c229f4f0fb48dc929d23193bee40b871922521d4c888875093831d9432a44c58e521312151c6e30f223e9c4a289632076254449d873f051e4e5214cc6270dc6308c62089c117f211341f68b0f05461af414a829897bf041c1d28efb17bd3e9e91a8951125224f484e829527293bee77d87b5114a4aea77dc3bd25753ac6486893d0b4e4e542e886fd1025337e1678fa697bf3d1c6044af7877a22924e0c8172741147e9ad87910a3e189c55c8cdf073a3bea28fc94d073a4db428f8a6c929b257c4bc939b1226402c5c1451fa736243a083c1071e8e2ffc58a8c2d150630a46068ae10dc6086c8cb87a1274a1a7c3518c2718563dec1de8b4b129a0c4428f444f8f52435a083c101020e1b8c9708a88820f4e9c9d685b7089e4eac083894da3fe4bf4380c8170f224a8498a86f106ce1a7c2288b4e820f4d5c2bd8791131a2b9c55e937915ba2b7c31384fd120e112c2268ad90b9a1bc43808153020d1c062e985b726fa3ac457b4107902e4e843be86f10b9a0e941c8838d07822f7c748871d020d114638c9114889f0e949b2844f17b24bf2227d3570af616dc3c88a4d13162b9c5748abd26f22b7456f86270d4613f42e98907274a1f1c44c844f08a20a5410e8217053a25a44b78967121a24f44168905129a4e543a1854b0e02133c4e052a184360e7495091ff259b1e443e992cca3430c2c27a8754a2fb45f43e34bd98b6e1e4410d839d25221a8c8d0931517b14eb69d385b70f223d1c1d28c17187e2a3457584fd0fa61b54313839d12f2257c489939b16aa34bc0a9900b18454eae40b83a5077a1edc6979219101a05a49d4c71d0be14e9e7a38c0917f62b6c53e8c05232e1e8410d86e3274a1a7c3518c03180e3dec1de8f64a74b1f1c778909ca7473d1c61653a18de23c0296cc7a9062225627b7d29d1d652c3e3e992d885330a647b748a586362c3a28fc6270fa61e4427e8827124e2294759851f06712c5658a8ae0a73f24ac75c539d86221e449cd84fb25454e6e18887a912954e660a9830f07194b6622692d8a72f133474952358c4e1cfc148829d246a4e521f1c3e30da61b6436a8aac9df73bec8054f4b84363d2a9cac6270d714e3e1ce8a848f9f1e043e7538d8fa63ca488f47b18f621f3a40ac5b70b5e32222c0c8150b01335e3ea87d319ad40b64b0862720594dc62019328a6bb17b42168568a6b312ec2f85345897a44ec233504389b2410a98dd12f0d6d41c602b9070a63300a428b53058a4e4a7488f4af795ee4cfa23ac44d08e94b36966895ea4d311341f6918d24d223fc0a98941260a0e42961c791262931be9618c6ea5eb2fc453d931515b14bc6221925182c64262905c7912075479e27e8c0aa3030fb492a4f7f8f52152a7a0c6d30db22a2a758c3e71efd04067a381009c331ecc4064c698a263f424f0c5af13c216925e0c5130f152c6648585a695ef243c47e918c954f4b04549c043035129a6266874094b7103433349998b7a31a24cbc405091d1d7e2dc85b715d914761b38b9a87df12ec230410182022b7c0808aeb2302040499e923f15c2296c58c933d1e860e945738adb09fe15ec56c844d07de14744878911121a23f4476891f0a46463457480ff07ce133470c84770c0a2b9403581d9222e1fdc0d5451d874a2c6452d844d07de15ec27f88211da216940a985d115d23864572937115b90fbe2bd86ef102e0fbc4878911121a23f44a0891f231a0f9c8b886230efe1adc37e87511016131c2e885fe87df1bbc27f88210b4a054c2e892f1154e44a41f3830f231a2b9447c879f24a10fa6316937e862b1c74270875084cf1ee498c4101a3021d7c6118a5302010576218844682034d6c99b8795267a3d0c1d2897911de244c53484ff020215cc61f8c2d0aea099c5fc8ee1089a3bfc0a985d10bea11d423b851d182e479c18a815d14d90c563ca831121e230ea0aec3ef089a1e5499b935b12be3d540ae8b99062a482c14b833884cf34bc0a9935d020b04cc7a0410194d213fc99e8f430f2a4d6c99b8979122624041d28c8d0a460f9c07f8101020a30fc6168bc11526099c54d8a6d1dc2113477f90f102a63b442e88ab526e22a8a133c79526b64cdc4bc891309fe0f9c54983a502ba) (ReplayFast.packedGroup 6 0xac08885309c4b171c712517d835606a40f28174a28b0214860511d82660d6a86cc78906b942e63ca92069f4b07b41b1413b827638f2077c0ef01e21e2a7b7c31f06b933660f58cd8828b069c0a281a88833173420c4d579bee25dc71b4cb381ea15b25acc1fb01212b4631786ed04fa1b2436684bd16b22b4422f4b598dda09f41d38085045e0b2258cc8070f15187e25f844688af3c6c30f84571e452bde27f85b116310a56214844684ff0a5405985c704fe1e2457b8d4e966323dc269427f852a09fc3cd80b3103e4e842e38d1326d62d6405981ed1aad09fe14a8af704fe32ca26dc69f0d462cc213fc79b0166171c1d2881922c64d3c0598d7704fe0efc26d46bd84c61af27b3c7810a5d32ce14a8af71965355e05985c7074a04549af8537035639cc9b3882a99673c9c05985c71966355c73981150295355e1d28f66996707b40594bdfa28a2b9a5acc58f01651af622586bc96532ad410d8b32853307b4310427f816620642e383a51aee0e2c14c827f05de20343c0852f16520ff49bb42998532136e40c85c709b62cd630b86210bd2355a57bc0b30b220a52429c3e526d1138e27188529383189c35b47018a3a2cd2151c4ff09fa32ca14cc021050d0a5614c82a3063620744e086270daa1f4c151831b0efa0c3c14c80b3052a207c9d08700951316c42de8b588e031c0497e909d0b624a82380c79115be2af456c933909fe1e8c86c429593820a8c18d830f05320a543c8909d0b6213fc38093150d464a42380c6270fa61e445748abd0d461e8c8be42a385460a649b589c10e0220768ff8ae68e034dac14a936b1aee0e9484e9269016642742d886d5103e1c0456c898d103927069b589c0903b4e8437887770b2e20724e0d2bb05311d1689487191ef613c42f48755077e4ba2151c29905462ba41b3936b16a50a8e14c86a307c60e9457b82a30b622b7c60f8a8104360d9c9d2874516910a8e9ab86a307c61e441518ae715120e7410d895f113224ac4e042a38d460a8c526936b25f90a8e9ab80b310320e943c885c705464c5437e8adf24c2263493487b3224e4bd440685e9077e355c9524af78d462b6c6028a7d04360d9c9d28b450e8b1e7457b431986323e92244c58517bd113e27f91e685330a6485c844f09111bee2cc8e1e889f02cc2e3877d074a207c3fe93a106360c3c05985c726b644bc60486fb187e113c82387450329113e3c88627184613fc7b78aa31536113c5364f6f8436496c7b746fba6b61e4457d8b3715922c741f6862709fe435c3d487a716222ccc2f2912889130a6485c877d0166171c1d284890df6426a244c0b326b6041c3be87910b8e0e949c98c09184616c427f8c8d12f20f9c48089130a4603fc0f681a52322054c2d388210ba2112c24487eb09ca123a244c5c70ffa122488e537d8b8e4db62c381ed1ffd113e1f6844ea17302cc3c190b8a69f1bec3fe417b903205ea9a3cabb04362ce27b7cf6f23194b561d2816925a92c6658c8962a5471664224512fa25e16c42d98c50a25f323c2de8c6085330a649518c230b623022896cf971d7135de1d283c102d20e3240ec4eb1aee17a405d807b2259165e1df871f10190a6698880b31032171c1d285970eee1eac3fe86fb225e207439787ab0eee30fc14c8c08a25f1eac611481d953e2ae49348a9a8b2f4c442cb8c3f225e4c442cb83a5181249a45fc45978166171c1d2881d0b2e1bea897d12f184535de40c85c71aee202a988c0b31032171c0f692a589ca41f2951c59b01654986573903b15c948d627f8503190944be05990b990321f2a81dc69d0dfe0a8a770c3bf269e0e2a26dc4ed09b602ea483c5cb0a61147e8978ee0820b16bc60d4101a4362b8a059c3a526ca147c08281010166486a28fc0b302022b8a082c101020a02ce059851f06363d1c9878ae10167147c059890720760c6c8ff503b81662a5a529c1152171241e57380b3a07602cc2e58a530c4e1b543e9851f06360c3c3c48907213a16bc97e881b8f22206a483c0b314a6147c18d89072139480e35b912f0b51468e04581a694a73d1c5468f472406294c05985cb0c4e1b543e9851f061e1e243c8821b2546257c2d78c229e971f4c2d993468a3f3d2c28f8f4726d64c3a31bc7b90f1618dc8d1508b8de2100c84550b58c72092434b4f4b8a3e2b824a6c3e72621147e4a68f4b0a3e0d9c9b58b50929b02cc7a5894d0a3e16bc3ea83a5216a4d9497e50b58c4e1b543c8821b073a257c49590b50cb148b62bc8adc9e972b9c7a5903b9e4e02ca7a5c3a526ca253428f80b3120f2af49bc86270faa1e4456e8503120e11349b88ad8929b4dac84e851f81663c9c9b5903b0166172c7a392030a3e054c7a5451f94a616bc3ea81070f22147c916821b1546140c4a6451f820e1dbc313851f199548b62d787d514a6041c3c8895f16aa4e7460b4f4ba0760e941c88263240616bc3ea80b30b963d1c5298107151a0e947a5831116a9480e7a38aeaa32f1b549d251158afe37d285ac3e726513dde3dd824f0c6e10ac34b4eb18de244525efc431087d2f663de8f76914b0fb495291b8820f1b8c36a8ab88167041c08080b3074a2b8c1b393651699041e0598101020b3d1c61a40b381662a0c0598bdf020e0412228c3671645041e3c88c2918322b842d88367262a2d2c34f86a3077a309c7bd8c2a820b))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4c1348b2ea8c7032439d9440a8c300a4010801b074a4e1aa2fc50d28bb1ef4099856c9e9b1e842e98f4c919f1fdc3fd82c687eb0f3422988cf07e937762868ddca8b7011c2974f5ba2da13f47ad54598a0642328f8c27d071e0e2c07c91f0a5a318d496854578dea19aaa2ac5cb0a69514e3888552a8a30bbc9ef50d985ba0902765c78121b13b1e25691ea9d8b1cb4261880e9d3f172429b4e9d8c2e036c30d4e959d2a3a74762867b1d953a567638e950ce23a7a763c6770ce63b1aa27c20f0509513625d9148a7cf170c9f3544b841e3d42810d01d20420be2a24c3cf094a107aa23c0f702794d062589340a88b0c5c1bd54438cc250aa7c2c2d51f0a39daa20c2cf05f9214e429838aa87f3fec1578212a87b12e41ed9098a8771d3c20f9439801a004c7c85437895e128c2ff4e578dd2395a387c4af0e1d50d634f8680a8672d0c1b38ad8a86304cc0a7516b819245ac80e4e438ba6390aa17c2f32329420e0249083046950b624e84d2a857012411a53cda79a0f1aa14c5c309e2207c68b54278d461b6c7f5c7911fd61d943b19038a84b13c495154238976117aa10c46b0e79507e2e48498a50b18d43494715a50a1c543634fe389de3f8aa0eced304b1506e2cc8fa4a8330e6c4a253ed8c4e24b44a093ed0ca949ee93d86b6a82f01249af4e5388fe394a816c79120592a762de8575129e2a748b651c985a24722a0accf30dc231f2a09c28104ea02caa08c1c301b63f0a018c03101ca05e4063815f27824072a07c3451f19503617580baa81712941e7841c84230a2414282110d8d501e07991f0a3f706dc0905017837e405a749c6ed0c5e08bc3324e578c5e1b224dbc7130ea51cde26686028d2f1ba43178e5686c3500c4c689a10d2e500402a805306ce264c1b0878928151abe38986c88d2f3d1c4c69401134626dc02a80531366267c1b3899322c60d844cd830f072e1a5c0ec814701fe501c7324697a2c6266c1cb87d700aa014c1ad83ab27e613f42db87a10f2a015c357916d07ce47ec2638e930c0a1a5c368891f134e198c4ad862513491abe1cb87d70f2a23e448088fb1166209c4b88979123e43a435787c70da2181413189ab0e6e1b2438989aea8171654029814f1a9e3c42a04c8372039501e02a8903115a0ce410a825ca80b18d44ab503d8dba40f2a00d40128073d1c4d95401931a0d9c3db8992a7ff0e941c64d4f8b96353a9fec21b1d71477e2dc91dea7f7055c8054a538b96294a9fcc313072e0dea4e1c9c30bfd4fde2049170a7eb3ca44dc53f380aa014c3c3877f06c14fc63eb8313104d20be41787c6a7df151402d53eda3ee085413182c2a76f1c4c6f553a381120b2a44ac3a31129255e3768956919b0f2c46649c387ce131c22149bd8812445a4dbc539136e26f42ba89c2a72b0bbc10791529cef0b5473b5093868a424a968c6e72745165e40b85968833021420c49c18daa27028fbc6d52729422e2e4908a95e70e7c9684a1f95e6287a550d1f71541491637c9244a3271bdc93f511f8daa447a6f8c6f51be143c61d1919280c716e403150a78dee4eda3e8c7950fa1344e2e18d129f771f4c878459f8faa167a4c2c069214d124e0268fba8923124c3fb849089930b4c42788a31309016e02d8f2f12e6004400184c89e7b019479e53eb9c4a02ca727c7911c9d4fa6218858b088d3f863c88fe0a7cf163c30d53e58f661cac40653e38b0e3ffa9f0c66325da43f230ec5eb0c394f7e06d8feca7bb20341778ee1071e03e40b853db8b2246ca6b5c71d1ad54f661748ec2a6a304cc2c5814c9bbf257c47e85231fee0cac1f38ddf1df1458618f831d0f7645843168f7721fa4d4493053d7a7ae33f436e8c7ca7af1b4c36b8c7ea7ab04e48bb53d3a4c249ba9e8c12b06c14f3e09992e70f1238ea9e6c3030e361d529e5c7810f0603f29d8c6ef0826493a9bad369005604340b5851527612c4e9ba8b12880318c42008662a74b4e945f685bd17f93a0e05481eb1d054f269878ae0991b16c464653c786b6095433293c58f0e1dfc1af53c3848e084a9e0cfab10654efe345878aa77b13fc29353bb87a6498234bc7bb0d2d4ce69b49338a77304c40a753398b963b5499c802aa76f18cc1158664959b2b3414553b5838e06829d9c02b02d64dca9d8c12d01f92f063de8bc0a75f05ac9d6c10d21014eae08a81ed0b22186c0d0919b0a61481e1349206a74f09a415253a58b6216cc5f44e25874a38925dbc4010a1e14d25dacbb5179a16cc5db4bb58b5e16e45da53a38e221b22232c13f08c94e863f781aa9d4b3a9464c85b918a13a962db85bd18d53a1e37786649d0705d40d34e2d83aa0e32714c7ef0ea538867108ea51c5a0a5c7434e219c420a3c14f8e289c4338841498e82a73b29f42db8a82a73309a41bc53778092198a9b3c1cd02e94d7e1ea802aa69f0f54942845ea1d30e5c8744b37966e297a136c6b304d90f861f0845e90a71e243c38852a47f1e5491f52578a8a3cf2647d23524ae323a99cd19102220e940b580fd0286069298ac7bb24c21e2a243c44d090d4bf615d8146a5eb0c4c7eb52e986c24a8607b878a966f2b5c1348b36a4df1ef49375261863a4982856c04321594a460e9814ea4d304ac0a45261863e00aa0c7c18f01e6051a0b3c167021a07940d0525ba1fa479e3de8515063e1e2a8c8c5cb1daa) (q (ReplayFast.packedGroup 6 0x19cc43f8889118a1c1c35586b32a773cec70655058e660b440fa800503f6380c1768287051a0bec45088351e6f40746e347078e6619cc168870685131ccc33982d122ae019c032800b1c0637ec79b823d070e0bb41468889051223143558708a2af0b440278f91109e455c7ed81f503f6246c6ff828d1c061c241598e6d1ea21aac1c189daa1e719cc0a0950491eb028470795331c160f6c25c87330ade119c23486ab09a643cc48d88f48283000400581408d0719b402b868d1c020b4439586131c1e371c89c86831c1944e6034849d00b91a0e6e3868d1c0219b40e48d271012381c89c8df90d060d2470490d91f32176289cc4310cda44e419d90d321b1424e8498df8aa73024ca9bd0251b8d1a0e6fc856f0d1a380402b93d91c0a0b4423e8e0f01a2202470381bd0d1a38040e48d271c0e15bc34190491b8d1a0e341805707aa101c201843122724c5407b8516a27304f489c80f503f941268248df8aa6b3854a99ce770ce20b5439a849f113a2374386552f9c0a0b5439a80d11c2a54bca98c8d9107239e4003901caa5f228c17e552d8e621ccc7078e0505ce25d2a95c67b079612b421255298946032c39a81592049549e40b80bb1ad6042425a8756aa470c2c1304bcf8fa62f3a1efc68d05e613041ef9523213200a41e28252aa4b54642aa8a4caa470f7c0e881c72a43162c0a7551f986a5476612857b18011556a8c83991595153e2aa854f0f1515662ac855f1ef10f7e34683df2a2250f2a1ac625286954061d19500aa37465413055178af62b842bd8103141d54566048a1902062baaa89ca7d150615ec54650ed8aca1e2a71dd2611c753d0e098814c97bf1ef42b543df8d1a1304a88909907be43b440b95110d1a0bcc26090990052094c72c90dd07be45c400e80a90dfa1edc40785d103a607240e785eb242a544c0a3814f01fe15cc21d85950eb60c1ca8a849118de3d0c5ef95172a322b745728adf15b218a4281931aaa330e741cb8a6eaa2f1f4c24887d10ba225e44899517089e373aa8bcbfd17d251645fd4bdf89223d0c6378bdf2a2d2f3e3ea87d7179d545e9ab8c37187e30c43cf869f113154563a583070116021c723c5cd091d11c6a8a8e4708e2383aa8ac47308d63832a89c68d0982426401490dd07be45c400e86f30e8e08d41305511902e51aaa87c37504e53f2e0658fcb285954362ba8c08aa1717a4084550980921052420c0bf1081120602187990f361202a83c047023512061ea8480a85b11aca16550585be0172a81cf2f1b5720dc02f4d73825605326b3cd670ce619dc6d54d679ae619c46b34845908a134a942c7112509540679a81cd071553fe0f48362a9fb07a430d54fb8f160e0c36654f9842a43c27a5c6d71e95539637794e4a5d718b438c87b325d61a4237dc5c703da1bea83dc50320f553de1f38c8ca9eb0c4c77c54f3880a4c2aa2bc40528ad4e5e2dc9396a9e3133430254ef873a01b4081818a9bbf13f46ef54ed89fa15dc29154eb8b8e426aa74c40923a9539e1f391d49d63205c758531b889a1b5c98d85a4a5d7205c97586ef086e1d42a72c81f0e324b4a801c79120053c0e37c8f02a9c71e0c3c38690a9c3093c12f447b80da11ea2cec59d0f61537e28185a6a39b1e0c8e654dd9bfe193c70450658f0e0d724bdc97b20ca450aa39c7b30c6a51ca6e9c6f51ba5536e3f787f924094c2e37a8662a5f31b5c3e987950a0611349cd893f0d6d4616087812d0b0605326f8c5c9081e46146f84bcd8fa61b5c2e0894494534c2c88f4a018b7616dc51449ff94022f342dd89fe940316d42d78a00a5ef4be497b54d984de12f422f54d784fa0e8c8788cd1859203540444a3b8c6608ac6f84a33946628ec2da8cd0a9ab185c3fb8750a9a71f5460554d18b160542a67c3ed223d53362fc81b503c552eea5d8b0aa997085413054c98db62262a63c4590d8d53161b38b8c9de33bc475c52b58ef21ddc21892b4a9871fa43f8875aa9833e6c09154bf89b62c9c3508b2aa97b0d9c5a354bb87da2beaa5cc42d0ad952de06580c91b0d08fe0fb823ea96b12ec26186c6a60f0ccc19a930712bd52ce18390c29f2f3e5c32951378fe61fa489b80ba9ab7419c02f4d598ae6356c6ac85f70bfa36da240c481082952c62429052a95f10dc6d054ad82062beaa55c6db29531894837538d8daa4e32a53c5ed0211529627b948a947f040c51f54a3816e1fa43f884b51e4152863cc87970f365272a4fc7770ef607240e2856aa26f178c89b549d994232b434e8ca6a9371c7c3a954998f321e6ca4c8c9b8d421a8c64d54998f321e6c64fcc9f0d3e3292a4bc7770ef610b42b384b5088d5256181824b04bd387e3f987e90fe2387a713d3d90ea1387e278906b1c4e387aa49c4f50eb5524617980baa91f1fcc3f4948d89e6522e0f886209f0b03447c252038dae11342d99202a91309a41be54878dda18d43645485871247bc9a454218dfe508488054838c6a520639086c8a8ff0c14165547d80f20b2aa3dc2f727d907863cd83a703c14b161de92c4a74f0e649d350ef8dfa43baa3cce41245d51de13c8f34a8eb1bf439e54738e421a42a38c22f28df1bdc332546d8b92103c29753d3a7a600aa9ecc4c327b151ae3da85ef101d51a637787509c5b073c71654678f661c8434951a5a4c24692a32ca87186e09a45d64b2f94b2) (ReplayFast.packedGroup 6 0x446c0e881cd03aa37f46fc8dfb01c6384c12a8dff00664074852883110720cec42b893904a625cc8c4866d0a7a382c708843929ba1a9421d87311c1d3cf60328f3d20da14f401a8e112adf10e4704470780ae02ec74882f105ce380c70087071c0955b616f849b0e1955ae3388d5b08454c261048e03040237fc010956b0d1a082c9848e0aaad714e401495692542382aab4c4c1213155960518095059a03748278975096e12c47058e171c1a19c41e78fc71b8d48f67048f071c191c1670a8df90676371c065814701b2409441888571f5e37ec38288e784aa37fa382cdc705ca01540a383cb247911e606c88748797127c0199543107623dc41c89391062237446880cb2aca385c39886711cf2135426986a51f9a0f2c2dc86e108f2239c49d87050e1a0b6c42155658066550c41888d1097a130c7068e13281614ec2a28e112aca37e2ab3c1431bf955960199543106e21e40a18dfd299b032ca66451780aa0d443c583d901ee3b5428b55638e6238521dac18910d622cc92983b4aac30d0c6fc4fd98876383a068c2eb1c06019c1728e0505e6385c02682cd01a2128c39a8fd8aabf23143865167837a01341a4800b10963f74441800f0485002e004800b22cd39de1788e771c01557616682e505ce380470381fb06924506121885b2281556e0d881b30d1737e42acc3531c0d082e6e381f9042a1a347058e150cda02f40568033203a18644188833107238347f2820b10f6228c70282cf051e39ec11182fb0d56537439d83d51c1e11f4230420b81ba383c105849f0946382c3468e16841703646fe80dd1c1e02f405480330cda019c693820b1c163aa429c855905b20b6c7038e170d0a1a2c8ad8df9254315148d3c8091c25456e1a9813d01ea4a822acc04b1f6a24946fc81af036637ec70383531ce5082e06c8dfd01ba383c01995430cda0854418883910763eb449c88f7041638043468e171c2a1cc435291a729ba153e21c8e10841707e416b823c824b371c01980d91bfa037470780bd015606c4aad8e01024a127424f955d1c1a382c129943d067614e48ad901c824b02f46e380d91bfa556c70081b10066019c05680ab1a4e153c705820b04a60cec80e8fb510620b6442b8e07024a0d341aa853924a1153e06c8dfd1b8e06c4033804b01ba383c05e805b0a8a408c7098831106a249445f82db2aaa381a105c0bd1b8e037470780d91bfa556c700820b041a00a40d880ad1a4e42642a785390ab238448118e130bfa20c448b85deaabb349c24e849f094238347058e130ab250f2aadc1b105ae423aaacc6711c29551629c85452a89552e0da8dfd2a96371a931c2f11a4e009407c92630f1649bc3dc8252a4c70384012853905e2015434282530676048c79788372ab220249315559839a1304aabd4510175554e46888572aa60cec1a981251bf1554e76f8ed31c1655463368422a92315847095451817a54da737c38703aa39baa03d08f1c014d16355828a80230044009812110b608f28e7c8d711b23cbc7ca8121001e08f2833d54d239d419619d836d077a0ed47034509a80e14241d28f888763019404d80011bf60ec402c836d02df05dc0b744d181b2051c1ab813302a202f423684391c160f3c7e3446d81ba383c06c8dfd017a02b40548e0908da406c41d88f709a217cc2fc85f11c253f1e20f8fa1a0ce4092341c3531c0e0bcc1a8835906ae04ac09780530676349c25e80bb017a1a0c70881431bfa3e847e38e029f4306cc03382d9014a3e844608177213e0ec46fd836d02dd3f1e3619344917f019c16c884a8d0702f4aa788371162407c70a4357825e014c19d849b1b8e22fcaa983571c1612b4aa88e17292238021abc053026622fcaa98dc7012e126c097833b06ae50f486e8e0d1c1212a480d80bb1c2e20c417982ef1f5a38047c68e0286af014c09988bf02a21a0c7078dc7012e04bc19d8fc71c2e12a42578e0d1c260d5c30982511c013f1e33694510d1a380c70090d30eb11a0e04b80a1093e127425084a31c1638347098e17287a4f643418e04917f371c04b80a302660cec45f8e0f093e12742518e0b1c1a385c21c943d1c1219b4346901b1c0220c47d68240917f126c099812f0876382c25586091c250d5e11b8133117e382ca1e84372ab21eec90b8e090d260d5c83248bf8142028c263812f0676555c703955b1bfa0ee445f883511063f1aaadc0531d565542aacc133093604bc029943d0876554c39580baa0b30b4416b8e0520b2380aaabc4ab095a384caaac8091c2d554e0998151012e028475580d9093e127425084a31c0a382c7068e131c2e1a0ca1e5551812e028c24d84ad1c2e02ec1778e0303f6434c11d435782660cec1a9834f06ae38040a88053012e028c24d8d271b8e00d480e88311f5a3e341208e030cda446c9288eab093e382a73fc3d91cfd553e02a8d27204640746ff802d040200d401583d91c11553633b8e14aa9738140688033203a20c4468952f1c2e130c25e8e131c1a502c2a2853b1bf255260a18e10aa8f00cc30c5545827a37e2984d10f2611550e065901caa830b4c703553f81a21cec26a48e1879e260c4708fd31cf11eb625d87aca29f04bc1af4f91809e21447c888e5002611526f0c0671bc139de8a788a11ced453e33d84ad1fa6220c20f8013229d54f606882df1d8d4d0623e93408e0f))) (q (ReplayFast.packedGroup 6 0x19b43468e0b013a25ec8d3409da2a23d3c1c9409b84a60ef48a99214802b025407080270032007c70082df05ba0b4416b8e171c0e381470180151b8e026c1b69369070e0dfc6fd809d235237fc4048e1308ce383481193c12285027670082dd1c0e0b7c70b91a71c020b5c70182df1c2e1b0c70686ab05ba381c04d83871bf60db41688e05002a371c00f8ecd1bfa028c07085a122862194434883511ca115400390ea813738041688e05001e0b3400a8dc705ba381c00f8ecd1bfa3f1470782d71c060b7c70b80a3012a009c0128d2705161b041e3831f24de202448b87211c2603dcab48df927de382a00ace0105be385c25e8e0d0982382c1e784c31c260b5c70182d11c0a0b74703809d01360b3407080250e4a0a1c14582ab06da0e1c6ff8dfb03ee450c43280150066371a7e2c2df1c2e003c25b9058922f201c360878a918b202c3bf86c6918712f42fcc6bf08cd177e33982df047a2224462956c87730b7c2a2867b228105be25184ad1c1e25d470540599bfa02f40d8833b001e3f14461906500b2038eac2811e80b306c4070800301c605bc02c43b5806607140078e15076a40748278831106e036418288bd122e21e4abe8dfd1a4e177c70381b3299a384c40285f9067641941dc8ef522b30b6470145f985e60aec01280f501ee456412945df85e6003c69383531012384c40384a1036a17e42ef853922b608343428252876b13041e58e0a858b20dc4588879106222f40de82c506d2078c2dd83310769467e25182e11095461ea9f8e149fdb0ba47f650eb818e40727edc6fd082e1a526d5c8891f5a236c418841f000e017a466ce15079637fa136c2db04d908e6033828f1fb502be7ca8758801f003c70781c5015e1284709919f1b8d030680d8e08815f371c0078e0f038a02bc70080c100ca00040048dfb039607346fc8e07091a0af2060c00f1c1e071406080af1c0206b402e82dd1c0e07440e68df91bf64094418885721d507160658dc6818303046e340cf88d215ba060c0c1015e380416e82391c0e5614ac340c18cda030470891fb00022332060c0c11c1602bc70081ad0872385470490f3006a385c836806700d201947018e0d1bf650f48e181cd2a2103060078e0f015e380424f80c11bf207440e28e071bfa0b740678dc712ff553441140c1801e383c24f80af1c0206b40608dfd019e25fc2a28e1303aa073c7038dfb01c60b741a48065092525fe6d5800f1c1e03046fe897f1c0e075470985f9093e06b421188d71232177a6d5c0af2a9a38024bfc00f1c1e03046fe849f019e02bc70082dd2a9a459a060c00f1c1e127c0578e01038607240e38dc71bf6384c70380cb0a8a25fa007cdc71c2a02bc700800f018e37f40e281c3038e37e46fd8e07069255e40608f2f000a36aa007c00f015e38040d694dd1c1619dca1d82dd1c0e56148c354dda9ba3834034919f1c26003c8fd8e112a1e406cab7550f80d202bc7008831106a215c78f8e0703a207346fc90eb1bf547ee0578e01233e384c8128831106a215c78f8e0703a207346fc8dfb0a7a038c8fd54dd815e380400781ad086e382401a90f31c2e233416b8e030d863cea466c0af1c02013c0d68fb300ca37ec0e581cd119943ce16f90f292e7083c145400f92e6385c04b919f1c2612ac705800f20b9467e0578e01035a074c0ea8df90d32381a4b9c097014602bc70081ad095e384c0e981d5119b4124703400f9f5a215c05180af1c022334336887f047a0904701800f233e37e41a48e07038e07546fe8e1312e614f421d8e10a33f02dc0e98e13094e38341ed919e919b215c7f28097015e38040d694dd1c0e233470981d30d3237e2a6ec1c703a207340ea8dfd1bf2038c7098973094e14e4a1e8e0c919b025c05180af1c0206b405b84a71c1a0f6c82481cb1bf6119c8f986ab1c0607eca8746a58fee1d6a057c1ad2b1a215cac08e0504aa38546e386a52afe012cac48e071c2620dc41a88792b1637f406381e32ae653342f985f71bf2383c70881cb1bf60194466874b1c2e02bc257884a919b02dc05484f9087610f42348e0b1c125374466558b838a5584abc5581ab164c260648dc68d4b563442b9581035a07440e691871bf2038c70586a50242385c9848e9aab17564445088352b15564617b95812b22382c13082011d363854ac9d5771c2d56466e39589106a012cac688572b0206b405a91871c0e0b4cac791950cda55fc70984ab109600347e3558f85ee09828c3c1ad03a207340ea8df901c6461c709558d9062562eac48dc6aaef0b54abb558980c23814085c255021637faac0cdc72b12095470280c92b024172ac4cdc71bfe00cc02f88312b030cec42b95791bfa55ccac05579838a070cabc558783a20734abcd5791bf1561679788372049560e250906cab0304bc6fc557f83a60724abecdf92af755cc6fe52579232235a7ecc4ad09463f647054f3d8a8a108a352c6a5038e3cf46fe43719062215c1b846a59b8e381c17095731bfa070c0e48dfb1c2612bc92b80331bfe095435280c91c09495e0e180e32a060dc279ec1d51c2612bc0e68dfb00ca06b46e380c7015e495c79e8e0a815f02bc70a55799f5e37eaabbc73305f955d621b8e08aae70764ab8c11d028d1a960738065035a0d0c24940af816e02a405a80af1b8e025416d82e105aa380c7038e050412) (q (ReplayFast.packedGroup 6 0x384429d8fdb025a32c2074c49b013638040798dfb002a03a40dd8e13098612fc70b8e0b23d6371a074c0f31bf6026c700849b00ca0054027884b106a54da048c09b1c02013c0798dfb00ca03d400a80e1004a0eac0dc815f0d0e211c7d880910936130426184bd10a2382c7098e0d11ca16848a183cf06ea177422a409182be1a1c0798dfb03720eac04d8e0100ca03dc07a8015004a349c048866d03fa382c0b28e030d1e03a435586c31c26383425585a11f2105960dc8015004e07ec1ba8de110fe12944408e0d1f72119c355827281d31a3c360870e8123007c00780bb02be1a1c0798dfb0136380407b80f5004e0fbc46980911c1a230c7914091804e057c469868701e637ec03280150372026c700804f01ea03dc00f800f01760fbc4279015108e23047d883ab01c200946928d27110a1a3c701880503f60dd4074909f04d61e2c048816507420d2c1a386230db2167a442c04f1a4e1aac402878b0d822212469c15f0d0e03cc6fd8065002a06e404d8e01009e009c07a80f7003e003c05d83ef10a223944238fb1075603840128d271c26234c70685a122860dd4701868f0d821aac3c58455079e382c2b2956891a737ec23388c3809e1aac361888596b2380a1f7cd2707de384c25584a71c163834414d569118643b21f7cd2710c2382c24f8e0f07de129470643ef905213bc38983ee90c31584ab4484782be20dc0798dfb0372019400a809b1c02013c34380a5003e003c24d955690531cb435fc6bf0e1f20143c54687803e003c05e81c5017612dc707415f81e637ec0dc83ab0136380407a801501c2007c012800f1c2e1a1c05e81c50176383c25984b50962382c7098e0d0cf61684414853b1c22057c4a488e30e1e260c2eec6ab0d1e380a0afc1c51c1e12d470984b11c1a168404b8fb11232057c2ee81dd2acd20a67b0925713011a1e70b80f31bf606e404d8e01009e019400a88291092213c052884b1f2a24647e986870a722184705867b084a004c42348618a7203cc6fd81b9003e003c2b085571c2638444c08eef0b42383c70690430add1a1e0798dfb00ca00540dc809b1c02013c424884f12362184709868710cb19cc70a4687802a1c3c355868690c3026c700804f01e637ec0328015037221244258fd3109e3e54013829b1c1619ec1a08243a1ee090a424c0f501e612bc25684a91c26382c7068f3f287920a63d988288d0f03cc6fd83ab0136380407a80250d1e380c1a086869053385c0798dfb03720eac04d8e01009e03dc07a8015004e0094693878b0c6a1a3c70181fb06ea20a413986b31c1a3c8c4094461804e007c007849b094611848218e0e9053019400a8fb9109212b4254953b1c151a3e1459151050d1a1e3ac900f1109026e095809a85c312b46e395591051026e07b80f5004a349c129809b1c160b6e343868f0f15026e69380f701ea009412982d71c2e19b40798dfb002a105c04d8dc710c20b6c0dd8e13097612d47068e0f05c254ba430c4ad01c200940e28e0f096212d47068e131c2a0f3c2d0841f11c2234c7018fab11be450c22a836d26890b6e69382d71b8e385c256866d00ca20a2071c8a32aed026e6e3801f001e02ec05e8d2701ee03d4012825305ae385c256866d01e637ec03280151052007c00780bb037606bc7098dfd1d563b0ca974015859a026c16d8e17004a0054071872104a5038e19d82db1c2e005404f809501c2218470282d31c0e0d4c6fc80e31b8d218600782551bfe371c70a83b52aca383a16dc8611c16028c04a82db1c1a0f3c6e38e150ce23f1a170ce0b04a609543368dff2a8e371a16dc86101360054166802505b651cc12942db81360b6c70186c505aa38141708e07002a0254693833b063e0d4c1aa878b1bf203ec6fd82551bfe371c01990a490c3026c00a8d2710c238344348e1705c221947034869804e009474d868d0d7e0c7c4344865859a007c00788611c1a12e405d809b002a009c00c80251a4e0b6c16a8e031c0a1b14766886504a61a3c182828524e2456c0a34865859a003c16a8e0512ea383c4308e0d002a028c04f809501c20cec1a98df9023e15bc42f956308d22cc2430c015013e0254070886106760c7c4bd8e0706a621946fc8f311c2e0b6c16a8e031c0a3afc6ff8dc700661236246811e9e6337e4013868d2ad2145493180fc92f70c7c04d8015004e349c17082d91c2e380c34686c110d349bcab44865877a2186225809b002a0b340138019003e00940078d2704a63a6c31a85530d1e385c6f586cf0dd61bb470a82e105aa0a147038e0526d254b44ba82550f16383c6ff8dc71daa00cc7e584151c11026e00a82cd01c2007c007809b1c2e0b8416d82d51c0e380c7028ff91e9e0e1c1b682ab1bf637fc1828e150176371cab280331c1e0f2caa18e0b106212fc25c88611c26450c706420b90d2049a04dc015059a0384012809b0982130c25e8e0b1c2638341058253067621946fc8545202e21a6798940a90cb009400a82cd0416094c69380f301ee0d641a98e07272a4562105c72901370054166801f004a003c05d809b0516380c1678e050d0a082c473468586161cb204dc2cd003e003c05d8015004e00640128d2726d2026c16b82530e5a0c2c1de95411c090b5e34293be8137009c00f801926d20db400a82cd01c2009407b80fb1bf2119c6fd8e0d0136) (ReplayFast.packedGroup 6 0x4092074c091009e37e40908e0f093a383407a80e88243126c07080a1009e37e44188857024214e4048800f0876384470a853d1c2607f4702828909e617c2144c839114620c47d68097093603041448e010d1a564a144c0c10cda02440278df9003e003c1a4887f1c0e3a4470141fd809e37e400f800f057903060278df901c2009c0fe90990a720ae47078dc70512028404b81211f360302144c02703fa0ae47078dc7086e382401a804f213214e46fc80e10512384c0df950302410a2615c8e0f03fa02440278df9003e003c1448e05057b444406e8e07209e0d24700428983fa0ae46e38e15009e37e400f800f26120a240d881bd1bfa381c755910f0e0e385a15cc02703fa426428a80910676013c6fc8015003e349c15c8e130aa2157c15e80a1036206f40db8dfd1c0e37ec76680f91c0a1e2c7378623068e380a067c035038a3f2c26980cf1c190d1e6e38e11038a131c6928d291c2a1124812873b07ce20e441d88a3127223dc17d84d509a61b94148828f0bf6257c49587c50cb21aa215ec02703fa42640278dc7038a14e46fc80e12b0a048215cc1c5009e37e40df84a11b8e0a2601381fd213214e4079c04f1bf20054070812101e63a020fec0910676013c6fc80250172094c074c3451c0102460278df9009a00540708091093612fc25c84b30982384c7068e0f1c2e06fc03481c510a23f7447b853d1c2210e47048e150e6250b2048c0e91e5e20dc6e381fd1c020244139ce0502df4c2481240c1886e030207acd270946385c4348f3a8123003c69380f505ca413c4ba816f0122383a0fecdc701d23cbc41b885d1f2a005409181fd1c0a025c07a41fd802a416a091c5a3000a08ea074c04f1bf2009c0078d2704e6381c14480a1036206dc6fe8dfb01f203ec0748e010246426415c81fd1d56026e04d8e168247013c6fc80e10a72048a15cc0f51c0a00540138d27213219b40fe82411c2e222439a955e81d3024c17880e88513013c6fc80e1023d09ce0278df901c206f408f41b98282235207ac04f1bf2038407a82e905ca0b9c1718e171c02381c7018e150ce61d647ca885d0579059642d875881eb013c6fc801501c2007c00780bb017a03646e38dfd0362047c24980f39e5e0004a0440e9803e003c05d804f1bf203840138d27037e06c40db8e131bfa37ec30a80f91b8e0b6c84c853929824092048c49d1c2e383434688690d090176ab0804f802a03840138d2701e603d407b8dfb00ca0244074805d1c2e0ba417a82ef05e638147038e031c024c241ba804f02ca06e470588611c2620a47069143094e3ea20dcc09100ba385c1798e0105ea381c1778e031ad2024402e8e1705e6380402780f31bf60bd470382ef1c060dd40fd82e91c0a4c2407480b900ca0054013888111063ee44258273094a1aac1a341658122017470b82f31c020bbc70182e91c0a4c2417a8e07017203cc6fd80f701ea349c33681fd02ca382a02ec09100ba381417382e305ca381c7018e0103722204144866d06821d62144c1b91102024402e8e0505ca38041738e0705c6380c1448e0b068225f2144c09100ba381407982e701ea1bf405c802721323cfc3ba41b981e637ec048805d1c0a0b9c70382e31c060dd41728e0103f602e400a80271f7209cc35586b3068d01760dc8e0b00ba380404880b9004e093409690988373371c02580f31bf64c240748065002a12b442788a3261255dc70a405d81d202440798dfb00ca005402e8e13095e21949848de11c060bb48ce8e0680bb01742518fd9095a21247078e111c1619b421b8e091b8e385439985d9107224e415c405da61203a40dc8e0700ba371a135c7331c29017607480f31bf6019400a80910172009c02e8e0b0cf6467202ec561213219b402e41b9a6120a2470a40e9812202e405580f31bf6005400f8093037606e47098e07221e0bc470b8dc71c0203a47638e0a81d3003c04dc7071c29024600f800f0136380407480bb017a09ac70b834b1c1a11546fe80db08f2381404888f51c29024600f800f01d202ec22a8dfd1d5609ac70b84791c0a1cd425180bd0122381c04d8e0101e637ec03284a922ad11561a58e0d04d6385c04d8455109211842cfc63528cd12a61358e1701362194700445581e637ec0d7809b1c0209ac70b88650136380402780f31bf6019400a801f001e03a405d80bd109e246c22a8e0b069638341358e170122381c01384670d561c24a968e1488ab09ac70b801f001e03a405d809b1c02005422a434b84d6385c00f800f01d202ec04d8e01002a0d2c7058455817a0fbe7638dc6869709ac70b84a9003e003c07480bb017a0244703809b1c02013c0798dfb01ee03d400a80271a4e0d2c84c866d0f661e2c31a8e152a5a261438681af128e37f44418479047a5414702434b84d6385c254801f001e03a405d80bd0136380402780f31bf6019407a80150a723cfc70981bb0b42029448c85e0868f119c706426b803e003c07480bb017a0244703809b1c02013c0798dfb00ca03dc07a801501c2009c0128d27100e20243c58e13037617e470684a70b42029442788511f6224647ca88e5228617841b6853904d60a2c70190e11f1909ae355863508aa55a41e78e0a82bf20c4a9b40e981d2026c70080f31bf607143438e0f1c2e12cc25a84b11c16384c706867b0b42371c0638dfd0286)))) (q (q (ReplayFast.packedGroup 6 0x1afc233400b80ba002c70980af1c2e0ae4006804d009e37e400a80e100b603046fe405b8122382c02d8e01003e02bc70b800b1c264f647028dc72a9a4722060c1b11d0102be02e800b1c260244705805b1c02003400a83ee80bb013402d8e010122382c0278df9002a02bc02e8e170cf6459c70382e705da38147018e7710fe383c44488db1ec254ac91e40af8172013402d8e010016384c0488e0b009e37e40708093038a4c247078e0503fa0ba417181271c2e380c42e867b015d0176026805b1c02013c6fc801501c20bd41778e071c0606f41a49068809b002c70980911c16013c6fc800f0a7214fc708804d038a003470780b90c1101360488e0b009e37e402d8e010016384c00a804d037a381c4048dc71d8e385a026c04f1bf2016c7008345009e37e400a80e1009a385c15c8492809b016c70080911c16013c6fc804d002a19ec02e884b1fa6220c121405d8122382c02d8e010cf61bf40058e13004e019c03489a91c06383425d84670d8a493202dc00b1c26016c1758e0300ce00541728e052612013c6fc804d05e2381c0de892510e602e4070800f00ba37f474081bd0a7240cc2f8405d80b6013c6fc80b90016384c0488e0b00ba14e429f8e110c163c5a02ec05b05ca3814984804f1bf20bc470381bd05d6380c03380c080b7002c70980591bf603ec07c804f1bf2005407080251a4e0034074805b1c2e0b5c15c825306763f740de88091c0d016e074805d0016384c00680911c16013c6fc8dc700b637f46e380911c16007ca978255119a3b0a074cdc70122382c0278df90a7e384429c805d0016384c006801501c2009407980e9036206f46fe8e070c16059470688091c2e01740488e0b009e009414482530e0a54ba144c0911c160f3c0058e13001a19b47e3416589763c5a079c00b1c26009c00780690002383480e84bb08be20ec2f8846911ee4132074c04d09262144836833b11b6001c129866d12c901760058e13001a0244705804f1bf2007c0078e0f0c2612d46fe81b11b8e03cc29c853f0c123842006c01f001e02f40e280bb096a383a005c0591bf603ec07c80911c16013c6fc80251a4e15140058e0100ba0bc4006833b04a60b5c70b80e92612381412a8dff1c2a371c019956a81d301646fd805d001a0cec7388e0300ce013c6fc81bf0122382c2a280c1802a0384740400d8016380402e82f1009e37e40df80911c16151402c8dfb01f603e400a80e1004a349c80b885f11b603047ee806700d200347018e0d084a0e1c3368ff904a61b141aa878a818302447058687018101760058e010122382c00f800f1c0e017407480bd038a4c247078e051fda0b94060ce172ab20302074ce070122382c070804f1bf2017480b885f11b63f040058e01037e151402c8dfb01f2013400a80251fba22fc0068e03084a0bac33682530f6e0d7a005c28901d238140488e0b05c2385c33d8165009e37e40df8545002a0384060800b1fb905960488e0b009e37e407082e305ce380c703834902ca405a170c0e91c0a013c6fc81bf0122382c2a2801501c20ba43438e810573009c03380691c0647cc70640e981d2371a090c6c3206903a6984804f1bf200540df908e814b1d3ca1c842480b303a40528e1700b238040278df9036e00541748687211e371a074c04f1bf2016470083451c0a03a402c8e010122382c0278df9003e003c090849b093e02ec7558dc712da37f2090ce050242381c98480a51c2e013c6fc81b700ca0244705801501c24a847ee412181d24c2402c8e0105720244705804f1bf2007c007849b093e02ec7558dc7230637f2074d309014a385c02c8e01009e37e40488e0b004e02e417a8e0706920ae42528e0d0e4e119a052c0591c02013c6fc81b70122382c00a867b095a02941708e05261203a41a481211c0d0b8605280b90122382c02c8e010cf6013c6fc800f05c60b9c7018e0703f655741a483b90a7214fc0748e131c2207143048e0e814b024470580591c0219ec0278df9014a0d1406040e98122382c256804f1bf206dc00a8065009a214446d884f1f2a0164700867b048503060488e0b009e37e4070801f001e02f40e280bb1c1e12d42588e130c22383202cc0911c16013c6fc80e1003e009400780c100b202f40e293091c1e3814172904f1fda41d412984b11c2e384c19d8e0d1c2a19c4308405980b2385c052c065009e37e40db801501220b84705405980ca013c6fc81b7002a01340608059014a3cbc070802505e6094c19d811e80b30244705804f1bf2007c012800f093612b424f8e171c1e0bcc9ef8253017601646e340c182a6013c04880c102a603a41788347009e37e40db80650122382c02680152a6e20c449284ab234d0d1e048804f0d0e030215cc04f1bf201940db80e1002a124a074ce0702a60244705804f1bf2007c00780c105e603a424d849f017603d6755957a81d3013c048815301820bcc3438df9036e0194026801501c20294797805d023d03069e594e30d221e1407e40918122030402e8e068183013c6fc804d01d2349c06080f51c020ae46fd81b7002a01941a3884f123638543468e170cda003ca96870c868f030407a8e01049a007c00780bd038a02ec15ec4b31c1d0ae607c80fb05b50a2602783451bf1048617382ed1c0a380c9848de081eb013c6fc8345012103a66e380e9012e) (q (ReplayFast.packedGroup 6 0x440688e0105a2371c984800f0936029402e8e071d22380c0798e0f0216385c21b8e09006a40744188e151f5a19cc43f40f381e6384c00880d11c020b449848dc7014a017470380591c16015c251910f1c2d042e0798e130022034470082d12612371c052805d1c0e01647058057221d03ce00880d11c020b449848dc7014a017470380591c16015c00784a1095e129c7078e171c1a0bd47e140e38bb255d2052c0591c16015c6e3801101a23804984800b001e0d5c09e85611c26128425784a71c1e385c7068fc3204a404417788311c0e0ddc70140598016003c07180a100b2029429c83570279038e0688e012a9a00441688dc72612208a052c05900a6029425280e31c19029600880d11c020b44984954d0149038e0718e0f001e3f0c00880d11c020b446e393091d8e385c70a82ef0cee380c43f88891f5a236c4188421000e168a02cc01101a2016470040e38022034470082d11b8e4c2424f897e81c303441a08e0081a303841798e170022038c707873509460bac701806705e2381c16680552612371c005800f01e637fc10095351c16042c70980150cda10c4128813d1bf206f4068410b9b8e012c00581c12b06249401688f103c5038e070801105e6385c13582cd05e6385c1758e0302164c240718125113a5102092c8dd0e15038e1798e1705d6380c6e39309095a382c21b80e28217371c98486ab0d6638349a08e09006a407441c88a304d65102079c033051e4082071ce090bb220e4451944081c303840718e0a81c303847078055001e41e2071c0e11c1e015470a80112612371c00780bb096e385c071953081c30154008930905ee371c025800f1c2a1cec05d849b01c2049470595331c2e049c26184bd04a6384c706833b01e601a40858df906a61324703410b8a8a082ca05800302bd038670a80e1085e382a070c66d1b8e004498495331c2e12f47068fa11f99004670280111c29030626384711f960f34aa186ff1062231c229404f8bea0564aa140119b8e003c008866d009e380402a80c104aa37fc0708e0b0ce2385c00681ba81c3371c07082bc809f004400786730cee385c70582e920e100460088053029a01362cc858b06c1004611c8e171b8e003c0088e01009a415c05d8e03009e434c43f4011802208e470b8dc7001e413c2178e0b038a383c2588e0d079e39e446d883b021507160e281fb11cd057e46d883b2a8500466e3800f02be380406082e504aa37fc00881fb1c1625d40708e0e83f7371c01986191c1a12c40ddc3cb1c1d057e11c8e17001e013482b80bb1c06013c43f8fad02bd013616f8dc7001e02e424d80111046382c4ba84bf0972383c7098e0d0e6244e42ef81bb038207ec6fd8e071c060e1c75f81f71bfd00466e3804d002108e66e3800f001a0ba470780bb038a126c26084bd0986382c7068e131f9a01a446c8fd31f2a18640198dff04aa380478f887f1c0e380c3928ebf05660e1c1c191a883fb52446fc41e380560f4c1ed8e09285a38320d7d30903c505966fe800f036a06bc7098dfb097614242f8412785ee385c25e8e0d0986384c1e7806903ea01440e2849b0016003c6928d29046e08041048dff1c060b3c147954b0472213c4258cdf0e7640547e98e7b083a107c35a95450a8615042a2862b1bf20dcc2ac41259c0a1cec2639309098212e470b87551c1a049410082091bfe099470141258972383403484bf1c26130470b873b0936094c07989ad1f0903ce0df81c10d15038600a8e130942071412a8dff0066030426084b91c2e383470a8731203a3f2c41d8e0911ee13542fa854e802b12fc06080e11c2212fc02a804b001e381407990990ac237e40b78835024a02ec00a8e14824b071417882eb05e6381c7018e17037a019c8cf40f387a6382401a83db1c1a3f2c074c73b1c29038625f84390aa23824a1e80351c1a38540608e050e763f2a060c00f012a413a057d0b11141025e3508e14812b09546ff803301b237f406e8e0f017a002c04a8ed3076a380c80e8e17024a20ecab18df911ee3b3c15d8e12812b037470780d91bfa556c19d82551bfe012c05e800b001e40944188835117a02546fc83531c0e0ec48cf83b51c2d025605e82551bfe4094418885701b237f419d8033024a3ebc7018dfb058a082470383051cd900568728837116202ac00a951a812702f480e4091a61242c202ecdf9037a412202dc62f0cd101668498dc6809b014c0638dfd261238140e28e0f012e025405e800f009e3fb44ba9075009a385c7058e1311b219c47ca80592ad60014019823d1bfe095470040598a765522008d3091c0a0714707800f009e25d47058097012a37e400885451c2641d402a8e010cee0d146d58240802337e49848e05038a383c007804f12ea382c04b8093012a0164709907500aa380433b8011239e107a02ccdf9261238140e28e0f001e013c4ba8e0b012e01640268f3d00aa19dc700405991ae236c797883b2312000c02f404f9b8e4c24702809705d20b941718e171c02380c339887f009e36ac705404f9b8e4c2470282e51c020ba470b867305c6380c43f8fad10620714707805f006a55d2026c00f017a071470793091c0a3fb470b89750176382c2588e79079e383200ac33b203d003606e8fec8017349c01380911c1601646fd80f901f6002c24d84ad0956129470b8e131c1a) (ReplayFast.packedGroup 6 0xd5492885392a9e554c4184001802237e400280bd1b8e0004050800900063aaa004c0112af9000ea0380031c16371c25084a31c26385c3468014800700446fc8005093e03d2000c0111bf2000c0798003002237e40df8e13002601747008001012600241a6800f1c1600147558dc72a5e5552007c0051d5600446fc81bf1c2606dc6fd8dc71a4e005430a82da801300147558003009e20e445180111bf206dc6fd80130002024c7028dc71ce2380ca318e148007004c02e8e010002024c70280111bf2001405e8dc700963ecc0168003006a00cc2498e091bfe0cec04b4001802237e400280bd0156371c007806700ca026400080091c0637ec80e83871062215c870811e80bb00446fc805d1bfe07dc04888311f5a0d1411d409180ba37fc6e380330121017604a8e05002600446fc80051b8e026c02e81bf0362384c6fe8eab009e20c441d8fad11ee0294705953d2aa9029600280111bf206c46fe8eab037e384c0db8dfb015a029c6e3800b1a4e18540528e0901d2033a052c04907a600ac0fa8f25047a157c33690dc80bb0174002409b802237e400280bd1b8e019c03280991c0637ec8c58886812b00446fc8005017a371c06c8dfd0362423a049c0111bf2001406c8dfd0362017605e8dc700963e0a009c0111bf2001405e8dc71c0e06f400986991c01004e0088df91b8e00140098e0501b237f470380bd04aa37fc0198fb5203a00241b84013800a02f46e3804b002237e470381bd0126212c44189251062004c70083490245004e00980111bf2381c0de8dc70096001405e8093124a20c402e8e09012a00b40198dff012f080400280ab014e371c00582530cda00ac9af83d31c1a3ef47054095802237e470381bd1b8e012c00280bd01263eca02ecdc7006a0172049ce07002237e4000800906e2017600280bd1e6d004e703801300ba3802048c0930009017602e800900020cec0088df9037a001405e848d1b8d01760088df9037a371c19d805d10b23812034c2011cfd01760028dc7049e0252009c011046e0d6a008c01101223802008c00500260364008806900ba2344002801301ba383c0088539093e553421140918026371c12a8dff006600146e38013012a19b406e8e0f01b2004429c8ea900d305442ab8e0a80bb20c4027d4510009004e00880131c16158470985571c22371c702809110ee23cc0278e0f094217d48c3404f8022004c70585611c26155c7088e05000a036c6fe81b50bee06ba009ce05009e380416880110a72017441888d11f5a553411e8013084101761398dc6809f38140088005017a02ac0538dc70016349c09980691c16155c2ae85650ac238447bc8e1304a63a6c2198e1700563854257802d0e66013c02e4069800a02f46e3905d11a20044099853900d2384c00280ab012e19b4a8d4097895623442114069802214e400280ab0016349c2ad856305763de47558253093e5542008c005017a029c6e3800b001e349c09e833b06ae004470580691c0a026c700835306b20d4470382d32a9e20c441b8839117a22c4451836b05f20bf40528dff040239fc70480970a01029614682d306760014055828f1c060824142836d0765026e0088e0b2a9a01a470282d11b8e0044705800b001e04f41ab8005017a208a034c0111c16002c007813d06ae0cec00280bd1b8e01a470383531c0240944188fad20cd01a60088e0b0016003c09e8357067601a4700954d000a02f46e382dd01b237f40d981b880d3001406c8dfd0366371c06e8e0f0016003c09e833b017a012c04a866d09a238348728683106220d470b88bd0762467a008c00b001e04f41ab833b000a02f46e3804b0022050c21c8dfd1c1201a470780df203611b441888351c1a22f47d6943d02ca19b404d8e0721b20ec4700919f0d06385a04dc00b001e00446e3813d06ae001421c814300d2037c2368e0d1c2a50f433681651c1202f480d88311f5a0cec1a9834f1c023e3411f90f31c0637fc70b8ebf05661b0c1c391a880d310ec008c0050022017675581508023001402e80111c0901766e38e11098e002c007813d06ae001405e82f701be07c4812883b11ee461c2fa8f331c2501662bc857b17f5004606c8150800b371c00880591c1602947078069000a12fc2608e131c2e06d40df8dfd1bf2050c70885f52a51001602c8e0b01a2380403480051bf206f4703800f00ae3a4470180e110623eb4a07400581360294707805d00b2382c02b801101a238041688dc70016003c09e833b01c220c47d68f8d0476090470180050cda50f486e80bb1c1a382417780c11c2d03866e3816f0021026e0708e0700d201647058057001e038c6fc81bf1c26443c04d40e3814a383c02e80591c1600446e385570ac2384470985f5012223cc8c340e180d2016470581bd038207f2034c0e31c06017402c8e0b00ae00440688e0105a2371c984804b001e038442580691c1a12e405d82ef1c2e042c33681408217034470088651351038e02e801101a238041688dc72612012c033884b01c3371c0488010814b017402c8e0b00ae00440688e0105a2371c984804b001e12cc05280bb05de380c03380e1109620d407140e1814a016470580570966003c05d82f51c0e0bbc70180d11c0203847c68f992a7103ce0d88dfc814b385c0088dc72612024470a88a12aed017602c8e0b00ae))) (q (ReplayFast.packedGroup 6 0x3fc88a48ab85a603fc9a88b44914b1fbc3fc875a914332a436b8c4e911b1fd43fc90a7222e18b492d42d38ff60e8c1d382d301fe27f45658103222a2e8a169c0ff02f60e9c1d1828d111a545c19d87bf0b4a0d9c2c594d113a23d0c0f980d302ae02ac06c82d2913b283c2bd8a08911b0cec07f87bf0ff6445495e4889845e0c1c66d8753214e472c72683b18d6a0ec2443c7b50bca203c7ff81c7057912ce3fd87ef09663df2119c2330cc5221636986d715f1220e013801d023522063de95070a2a10dc2b648738f7a21ca43fc7072776448a119cd95046619aa43bc7c91845107e0ab8bfc82f7161c20f87fb02f521ce2b680e105e2157a432d26110c9215e59d885715950b4e0b983c71cc638746ea8e67018600bc1699020883f1fbc2c387fb0bca3abc30d8e9d02aa21cc2b484b3083d21ce808904690d3089c116802a90cb1ef47c98e3a90c3143472d485f898e536a42ecbc30d422efa42dcc4d0da6313a42cc787063e49e242bc3671e1d21463d7884fa8662fe2425d40122d1212682982c0908f3b4c12982f31cad20d63f787c890532c1c595482386ce2b9a40dc10f022e00aa3acc12b2349118637084608843036c21043d3873e0f4a229c5c508a508e63dc82388e9f0e8c8f8473d8db24e9a38ac5b328b11c3e3cf94348e1b1b9c38a427f8c8209fa305c39d0c1518263048f7a895f1654257412389e6048a0dbc817036d155614685548e17081ca214709a9325282383c58328bd1c162cc948e8d7f12c472946af8dce1aba170c055281909062bf8e38847f20641704193832608fa0c6c18d04810ede37483b68d6f1ed4a5341cb83963e2235ac0d729611ace371881a8d530efc9ee46998f26435a347c3a527651a2e18f92e88d0f1b548c046858b622c3a341c6d5260919de37092cc8ce716ec63d46718f2622aa315c6d524a9063e2e393aa81db03b40c746198fa640ea30ac5bd114918463ca939a8c171b8c8ec4609a2ca3bea2fdc019217517e62e292a48bc316e46e54315902e0c522efc6f7255d177636386cd0982478a2ecc0d320a5169684e8c228acb034c8c74563808a3db22b0c2e51d85157e3c091c68abb171437a84e5132d156e40f92e28ab344a41688f7a8aaf16e41f6857b28f10aee4bc8c8d12260aec2d245518b6e319c0fd454f8bfe16942a2c4c70896391a2a1c5b929e1150617b84c70e8514fe31282fd0d3a4a740af453d8de6078229dc6ef2925147e3cc90cc8a131e7c34f85018dc622620bed00b02fa390a06fc07901bd135644c87c70ed244aa268c4f50993112486e8446895f045c2058532838b1b740e244ab8f26373a254d447220614c2253c40b0a6d12861fc852e893704540a844938b320542246c5911a9d11c618d83bd06ba0d7c35d809c88df1edc697831b077a44f2236c22f28ad11862de931e88ab10c43dc850d0acd114e2cc922688731be46bc442587421b7c4af44238f3245ba210c4b70025107e0aa8013208d07d611481f4837b1e6c0de441d80fa115a1f7c3551da60e2a1e9c1030b7e061a1e6cae907972d4c1b38c4087730d9c5cb43b58daa4cca1d9ca110db6285a1d8c2cb05820e8c81a4377880a45c21bace270eb50dce2e4852e80cf019c7f343718dfa19fa1acc313072e0ce21abc5d125cd0d5617882528697113428f86b686931bac780405b8dd2016a1a3c7d7062e256a1a2c02d0d250d06134925285fb15d404a42f98f0e0c7c18e90fd22e10bae2e9904085c31ecc2f48729101504e65ef910502723ad216fc9c7073227f216ec7931c890b6e0358dd91b910b461788fd4859f1f5ca0c42cd88ce1242162c7b3101d0af6868880e857711ac23790408573069c01f81a48567011402081a8851309a4050427381e248a2135c6b9116e0de2132c39b1bd23dc2128c0ed02e1090e01f92a8848303b40e18170847f034c11ec03f011108ee40f8e548473162c446420b8e2608263da8817101907f636682c9097a452a0fdc57b113107de0ea8f7a83eb365433341e38dda09f41d182c8838b133439e41c18b1611120dfc6f1103e3b9a0dec81f1cb906ee36a902c83731bcc1169200836f1c4c40641b38dce514c968856f22b906c640b8303293506be9f092ed1b2a43f4927416f825e0c6c93941658e2e44220afc3ed137105663168a5a828710c466a41418ece1d8c2df8dce827701140a641278862457a092d02b0931048e0f8836e823f45fc1c5410b8b0a04cc9ae40f58bde04ea079c4bb1d8100460088e2f1c460a3c71540e989ca3c4a071c1cf26b103863c0878906bd03463ca9206819f2064a8594a5017501a602a806881831434a3640a587421b9451340a387421b9403685c11dd50286369937a8137100c74f40998efe1e046eb40978aee025627e83ed0b7a1482049c6ed04fa1b32048c0a72702036ca0b849480cb1bac37c80b280bb4e2c9c28c98809f1f543c98af680971be48a2402d8f0e1dfc1ae40158dee08bc8bc401385ea3b22008c0111d4e0a5c7444011853e0a4c742400f8fda4e82005c1cd276900261d280812765001622c80038dd6154a000c0111bf255c4000800501b238141698e07059e380c16a8e1705a23804051809f002237e40018e0b009e20c49509552800700041698e07059e380c16a8e1705a23804051809f000a02f40568dc70016349c3468edf069a) (q (ReplayFast.packedGroup 6 0xe6c1cb89e491bb13dc3ab48db997233a46668575195923561238256917f1bb431e827b0d9122f615a826091730e8c13e90aa823f047c1c948ab8c7618f440d45db8f36176a446c10d0341220640693d9101d072e0e581a085331fdc3f5829890fb442c01a8d5a90ef207c2e284eb0eb6125406a884a90db205c4db485f8f2a21b40c542338dee08cc85390fc90af09f472b48518f061e1c349484b892a40bc2474835810a1be46c84821904231cc3728aae90431b8c3708a9a820f041c55786d919e51f2637186e114f5019e3f787f900cd1ebe25e91488d631b744b1465184f618f49e146058ba23bfa2eac27b04250dee3c0880a85b30f0c9f242d38b1e1122106c24704b905ee18f9080809f165404d401f803e05ec3f7804f0f9230b2027c04f0fde007c43b4067860e08bc8e582d30ea5013e41a801f00ce31040278c090a1a1fec4d987f90afe475418394db09ea10dc3da81b120fe549a0eec30704c1019e00f804f106a30241068c3b0ff60e9c3ea817b25ee0dec3ca839500ce30d434e94e72955019e3fd801f009e20d4a748c08809f1fbc02785730f5e14641bd801f074e1fbc1468f0f143254540ab835727f20eac03387bd0b1a4cfc48a887110ae0f4a033c01f051a3c3c1bd83a71432055c28c951506ae4fe41d5817b041a30ec27f87950fde2d543d387b50b1a3d7c31286292a3e3a4c61f404f86f6007c0bd83a7051a013c41a8f0f02ae2862027d2f70fde1f2427f85190f2a0e547878a19136254541ab9085009e4fe492988f912060b644858871115a169c41083d306b217542eb86b103ba07e403345f78db6439a1bdc83506f516a63ea87d7159d0b3e3c886db059d0ec63c8938c86f7007c57541258ff61fe409242d3874e1fbc3fc822f24fe393485383b0841b007c41a8aeb02f6007c1d38835251a08343dc87ef0ff20e5414687951e1e308c61687d70626055c1699515181213fc1ab837b0756163499f890f12263d5447e83590a4e08548bc89790ca230d22c6c5d1101d0d5e45a88b911fa21bc489908507a617dc99f404f89fe055c3eb804f1b9e17dc13240c18b060302169c01f106a0a34787820d1846055c18987d702f61e541d3928d0f721fbc3fc839505a625e44b1891311660dec1d5880f101a174439085a9187e11348868bf885a70b4c1d593f911720d5c61f87211016154c2e8844b126d0d5e36a86d7186a2fe4316920885a73dec4068c410e421b4c61f420d874e007c2c68a18830f13fc4174037969a1b845a1401f806e05ec1d392f71102061c3eb801f05a61efc3c787fb072a0d9c1ab857f23aa44541fc910d109608342d28b4d13ce2d0c08781570dc221a41678979217225444378263031201ac16082f7060e0f3435183b3899a1d0a106c57f109608321abc037110205ec1d392f7030e1f5c16987bf0f1e1fbc1ab83b314124af460088d303b2099436d86e1180e52cc5f443b386ae007c1b3817b074e4bdc0c387d705a61e3c3f7839509fe15ec43f8dcf120623ec438891f076607642c588d3169a1b6c3708b53296621421d9c3a71ee2181442f83b286af05ec1d392f7030e1f5c169878f0fde0e5484e8c1b17fa15ec2c5943103b20d5c36d86e1184252cc5f643579b9e436c27d8356806f05ec1d392f71102061c3eb82d30ff61fe41ca94e9006e2ff42bd8e9324fe11b460f83e717da1b5c16e40378ff6007ca74817b074e4bdc440818706261f5c16987f9072a0a3443e8157006d21f61d387f91412227427f822f117900de3df8037116a22e447e886f10fe3dc442b92bc806f190418987d70f7e1e3c1bd925307560b6443e84ff0af621fc6e7890311fa21c44878821115a0624358803706b121f64cf92bd1bde0c7c0d74037806e21f2440c7bf02f622049e4817b18321feca748bff09fe061c1d392f71346007c4468c270f3e0e9c507815706261e3c1ca94711d26188c45f8c28910305ec612817b0fde220436d86e1185652cc5f74881803e061c169817b074e4bdc3eb87bf0f1e4c3c60c8a0f04ca215e2c588aa830f05ec1d1818717511ab620283b6830f0e8c3df828d10ae04cc0c38bad1dca08e20c3c28d07461efc1d382d3030e2e8c2bd885702662e9c43f890112e21fe494a92b717622eac2c5935124fe2204a6d41878746007c3fd83671676266c106401f82f60e9c0c38017003e014c7888147029e160c08d418787462b2c46a817b074e276416987fb072a162c5708adf02ae1ab41068adb10fe240c438818711570764a1846ad91aa2b7c0ab817b15c21f5c1d389d90f7e0b4c3c787f9072a2af43d1831711b64af427f857b10fe373c47c890b1166209c410837d0c461ab422582631155236e55e831711aa2b7c0ab858b0fae05ec1d389d905a61e3c1d187fb0fde0e5488a810f23aa4434a7483f915b22b8c43486e104ca1f9c0ec88711176053c0c4944506fa04c403583ab04c61ed416082bd101a0ba418285ed017521fe2bd9084841b143488a91d5095e0fe443f881b24c208345ec48d5874e2742469c1332a41233622588b78e42154a169c8b705a5231e0e3946a91571b3457342d391560b4c55e48c3a4c200ac31e9122918317446f148bf8fae3be44a588b5121e0df435885aa917b19ac8bc866507ce284c311879f0d3122ae16983a71156040c4f388b781fe4d42455c8ab0ff6) (ReplayFast.packedGroup 6 0x1d1689485eb0e89023606a808c86ff0dfc5e14acf8dae11343149316802f005c567496d802e25b273cc01723c925ee00b897a944f005c5134421802e10824a4c0171291251e00b89468a27005c28948ab802e22aa461c0171185158e00b85629103005c4404561802e1582434c01710d1206e00b881a8467005c1194865802e21923acc0170eb1177600b85dc90b3005c42c4375802e0dd273bc01725b90be600b82f881e7005c0794273802e09ca737c017226518de00b86368273005c09c40cf802e033a0b2c01702c9002600b80089ccf005c73f4e63802e505a006c0170019004e00b80129c77005c71d4e5d802e549a729c017226d394600b93149b2b005c6ca4e45802e49c271ec017294538e600b938690a7005c4294e1f802e387a717c01727bd38ae00b94109ad7005c6b541af802e06ba347c0170d1d389e00b937499b3005c66c4e1d802e4ce270cc01726bd385e00b91908e8b005c3a24e15802e4982709c0172085384600b93689c1f005c9b94dd3802e374a706c01721f9382e00b911a9c13005c82b4e07802e3b0a702c0171d21380e00b8ecc9af7005c6bd4689802e1a22309c0170c25380600b91109bff005c8434dfd802e3c8205dc0170175376e00b8ed88057005c0154957802e3b52112c71304fa376a071c713102e255c13e87870efe089479a80e3101537ee37986089bf3205c3db83bd24324ea44064ddb9786202a13fc6e70c1108ee2e383a51bb608ec13f4def877a0552271c0170f6a1adc2f281550b0e165c1e084e3017607c41b14de986360ef46f74b3583fe255a326c01710322cd221cc43906924c42321c6250f4a44b2029c0530c86193434c47658d461f941f684610eca1d9c86791d0937316f41f680570eca1d9c86789b888c31184917441d802e13ac37888170bd635ec3ab8713083a35aa6f0c3ab27f11c3640b8f030eee0c1c13590ff04061c346ecc28b206a0bb4406470d802e205c781830721fe1de43bb86f10e2606dc38682770eae3f8c4054dd7874e021420c81a9089642ca425c84b1bae021a069c5c509d61bc42ad862108ae034c85f884b1baf00747914dd58ba22692448c6eb29011926448917a868f0d1c324918c9b9f1be404282c89b9720b436d947b0e7d226e127859e9123226c4984855802e205ca85885511210846176821107c2512a6e4c0d5034d2f0e1128bc30d5d36ae1cc93989acf359c6d54dc78dfa400a6d5c44d138d231600b86e70e26205c3a8886d118a1b1c888877f036d35a600b87b7228e44444054d678dfa411a6adc02526310626036818887c31e041f0897f10791b3e31a87210d9d34a631291f89a4f15dc4174d258f0e20243644d178ce20ce266fc27d25fe024a65cc08f21f6010402d4cb18f1607fe00b81fe99531c84a024c7b83e6471260fc0e30d8d2f7e1df872710192f0e31d942290db1b9c43649b38e42449a4d7c6ed0ff907d600b81f4935705ac44643798f660b1440583ab0dfa0de43b886b8934f18d439086c90fd6449a4d2c7d51df9268e1fe83729343207c969499f8ec61dac417499d89fa12aa4cdc6f10bb5264e36b9090931b395405949898f36170c84d49878f321ba43fe45578e5a202a1b0c1a51f3e0682135c3a704d50aa636d87e70ed21962135c0850df20b2a058c6d91f75008647f86db0d3a0082053c8191c31015e370855680ab16fc5e14053a66a3fda026c6e10c4a4fd2010c62520a9005ea018017135e01344d386a10162029c02b80550042097c10a82f7061a08bc4d286db1d7224b4494896f12a24a543a185732089013602b805500a647344c68f4713660d9c9778992802f005c8b289a68043015412e401784d6500c02b8055183e264c9f980170d3e359c12e825f134a085417b830724864fdc8b88989133a26344cf83e7073a16f41b08021112e3d5447e92ad22da03fc9a889a08043262402b9243133a1b9437782a8802f09ac60f899327e6500c02a80170042097412f8307046a4fdc4cf8361009a015c02a8ea086c3015c2b9857b088e13c44d142a985520a940368263130e395c9f589ab0e7a266a135d40300aa014c13583ab06b62f7c4c9426b80ae01540298c1f13260d6c2af898d04d620244c48e3d06c23136379932a9843170c68b426b983e264c37e839d22c61c4c4cd89ab062609a431486d904d5307ea018bdf86ce26325e1c57722d92f06312869d0ca52efe14183909527011c5494b598f224a025a9c6c70d9a0bbca274b31842a515a587c0fb25812bde2e58536941f1edc5074acf8f3603bc295856294b70f14a884a278f6a165c40b82090ea21d4c40583c120e9283e05989fd877a06da4e3d11f1ca227024dbc58729fd26b67fc82c29353055c85c4985873a32324c1c7e90fe6185a44dc89b0e79260603680008a2f04cc28b497f89760f824bec11f02e925ee3de856d22ee1e244a449758de641aa4b6ced50a6925265e093d2928f206c299493782e603f2492c50317f9245648a85f0923730342bb8bfe923320649f245138472144c94c40e98df203a248ac8191019240e2668bf881e303c48df48f58b6618a437f931a884320648e0861b0842185a479d1bf2a0e19a2229c7cd08061394229850f05361102478c7d50b6652aa245c48b20a5239e04984bd12ad239617b94f891c72b641cf8a0691c32c941ac8bd491bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14e0e580531ede06ec1964555a1f61122260c4fd265d0cb6278881f0b32111c22490dd097e1304a6a41bb8c6e014e0298c251ede014c34f8c2680a7014c0e58fb9102e3dbc0dd898d065a283c2aa8c31102e14f463787d30f1e30bc5718bab17e21e7c3148397062616e477c84fb14a5155640b853d0d3e3ef461b88170aa9283e273908b08063ed22aac53d0b961e3c5728a87175a30441cb83130f4215542d78c1c8aab189c3e990f90d650cb640b853d0b961e6c3db8a5b0d6e14342bf91d51cee3a741fc90d511aa385a0ddc1bb03963ee440b8f6f185e3004618879f0b6e1f4c3148fc11e620cb46078bab09fa15541cb8ae28aab1e3c4b193f115c506ee02981cb1f723dbc34f8f3103750cb63db8817077a48647678df8837732046018c37182216dc3e986270f4213f40dd8bf305fa0fb499788ff0d3224b48dc832d15c906ee61b87d3102e3ac4a5986fd141e2a1ca3285550375312e2db85b918953cc60e580530d6e162ca4a8cd92861014e0298f3118493ed6a1e844299d740246754f319f6a014c5088f31181e2b8c0e588171f7230c47e087d30b761e3c1cf89630b2a242c7d68c1b1da211345f84f319e623ed60298c2500a628440e58fb900a6280440b8c01186215ec7da8c0f09fa3f043e98ae31f870e7c08184aa9f831b5c97094b317e13ed67da81ca80a73dbc34f8053184d3ee63738fb880a7014c34f8f6f03961e3c79885951f5a284c97b8c1115ca2fcc1cf86e1183a174c2818eff134a30dc22588c49f7b1b8c36a8ab09f731edc40b8713036e3e643a84c818af215ec640405383963ed47b7869f102e1e3c6018a13143e15ec60887a115ca13f43db805302062eb4732831b077a486447c835f0ba2492a7dad495102e296c35b858b1f2a39dc2248a6f04c2430c8414fb3896a1d427d8c30721e13ebe94e86589f5b139c7d5c40308913ea66138579182129be3798d7b0eb50b7e16f839b074229ba7d0c595088d3e6e3fc86089f330f141e18f949e97055c7a54e518f36255c728454d882e15327cac4e109ea02ea06fccd9017635ec06f4f93825e0d6a7c8c3c301753e3613c82c29c531fe47144f899c021d42303c81f0fee181c3a84f858b920ff620885310a5e0ff440d44118b92143c4ab881b082214da7c1c81f0de24b7a7bec1e9029d3a76a2d85308d4b207c8d884f70d4a3a727b8c7f70fda1d4a0a1c71902853dbe7b081ca9edb0f440a74f6199aa3dec1e28e7729c13d360898e149e23075405d46378b0a04cc0aa85e5208e4d74a1881230025072e31b8f1103953cc62bf850d0e0e3c9c6ee9185095e50c4216842900563a9c703824704bd3c463518c398d3e30e277ec3f9005518de77e80f58b163c2c3c2824f086247340a192b527aa335439580f50c6e02ec223844501ba3c4277ec1cb0d3e1a8c77e8c38893707b424d4919847e24647574efd9e9a3bf47a6881912323cc27a6c1cb0d3e1a8c7a68c3880a71f5c0294f4d8f76093c7bb8f2f29c209741a288691e120c3406e8f4d0f3616542b1c151089214ac2b14f4d9e9a072a029c3970626014a7afc24f04b93d3644d92c507c61a8c3e08c070f1e30f45d88c2b182a2ba43e98627072e16dc27e94f49e7f10b42234f3d8b0a07b4a184f378bca1082788c04904b53c3e797825d1cce00ac0b18444839730cc78781cb123220647888f309d5f166440c8ec31bb63aba798c5990f76093c7bb8f2f29c20974434830d1e1213cc0a884490c4214b48df43458f760b9c17483449e5f0c7c9e8442190321082788cf1103963bf648c864d9032171c2cc864d1d86376a0e5c1cb186535ce3958d4b8e5202ea0e5cefd0d4235cc5d58c2f0f76093c7bb825d29c2085444d8cd51a963dbc1ae835b1d9621a43be831d10a2158c8f6872b19b2072a6a5c2f707560f141e180bb060a2b8c5428c3104d21cf46a590e89e431b749cb4d7398663bf46b94f1f873e2b8a77ec6a1258a30ba6b9cd7314213356217872919a935ce7888f77049e30cc77e94e104ba0bdc5d58d730b7630926b9cae307361f5c10a878f18621b4c4af89611eaa224c1ac873d01fe040c5428c0110d216546b94f1198663c3e3508c2e9dfb3bf46194f0b849e4b5a77ec6a1113630ba77dca010b7e28da777c7f70a5d218626691128afb15f44304eeb8742393a1a3c4ff068d3b9e40f84eb0b8a188276cc6d527d93b561d380850b9a069a6ebc5cd1bad154e391914d0972154a767c31b03a6073c04e83649d9b1aec1b24ec98f2241ba108c8170e261b9c10881b69d8f0bb45e14c1f8e261b9c10581b7212a1e0c3bf8c1f07193b1610580e2931b14f43cd85cb13193b0e2f594fc9d0b0e94742441d8bd21072112c81704493b063898750931b0e944c64ebf84d247da108c21117853ad6762880c9d5f522c05d4eab85ee43c2210c4211015210e13488429d530bfc18280ba9d4f02ac785419b9022071c0cd4ea1844e40d41634e9f8f661c844094e918bda02ea744c5cb0a6214448be46038ba6180a742c1150b9620640f68591035618848568af68a8315048b9491987862462740c5af1e9939fe77b8f8f102539ee0a8814d03ca04f26e7c3a7010a45f22b8c3a71b9d002e00782bd0016203a246c1d10ae10d86123802a831f172c0c7848d022a16440f68af70c42186c021848523360d82326c5c70c99) (q (ReplayFast.packedGroup 6 0x229e5f885c1142122865008efb192115568318554911329042e08c6c90bb1e843d18b7690b7205c37988888cd7283c16145df80a65312033c067060e08bca0e85de8cc30d9c5b6465f9396296232ec1b104a514a63df83cc8a2f035c95f44f78b0614342e489a309df206c88a434182ae0d02259c3a11509108e5328b8f13e62d743e99112883f16fc7e143d78ed614821a7cff705ba13f40818ac081a31b6406842a386ce2b8a07dc0b52695014e07d84ef0f6e014c3cc84091e921654335824f22c208c41148f0e847b1bbc7b741a3881219aa07dc05301f618bc37491cb076e51c4976862f0f321edc0d1831f0f16009c095835f26863d4472b826f0e4a386a0d1c6e90c5e1e641eb419b874e108a09ac13506bd051603385de81f7408427787b700a61e6407d88190376051411481610b32107c1e183bd1bb6112422386611c1a0fecab4829b01de066c9344161903206ec3db94952a1613dc05d414581f620640dd902109de1edc0298799162e1664a2b851704ba107c3c2863104960ef41a990cb0c9a376c4b9902d029a197422384c9205608f425982c881f740843db80530f320584117823104520a8c0a2831f02560d7c1d583bd01f60f9c330840501de1e2c4cc8589029a13ec5e78573189e546481d8ff7065640d207dc145063e1edc095835f077a0f141d58f2f0496009c029902102c208c411482a3045e08542778799219615cc07d87850c46197c80489990b120d3c07e8153189e1e3ca8c81a3179e1f0419587e71df240d445d84fd12350d3e029902102c208c411482a3045e1e643db84ef028a0c7c797824b02560d7c1e280fb0cbe40242c489990c46009c8658573077a08543c780ff021a0b7c0d18ae715ea2aca1a6d5690536202a0d1c34d179e1dcc18984ab10b903ee01387990cc603bc3c5930b0fee1fe40a380fb258207cc0e580db03450516029902102c208c411482a3045e085427787b70f3236547f181af1c1a40bc36887eb0fee1fe44cc841f07860f141de814504be0c3478480ad01ba110c928830f069e051c07f8c4f069b1e3ca8c8339179e229a0a2cd95205e38343cc8353069a058c9b38443088a39240a291bf1ed6051a20fc7b71d6a203412582e904bd0a8e3db86ef102e0be47de812b1e5e0d7c12a8f991c99058681084ef0f6e014c3cc8b1728ae098412e89990496091c73385170f0a18c4819812b278a0f141de89731e3a1974821902b0176058408681cb029e15cc02994570f6e13bc58b85170f0a4084130825d0496091c31890331cce04ac9e283c50f320ef44b98f1d0cba2664821902b02c203fc1f383ab0c461e3c20f87d910b633dc29486a10f3e23e4151882711420c4c5d841618032051c07e856502c207ca20fc9990f1e03fc086823d05920e545e787e705ba22ec42e841f15ea2c04584903d15d9107e9fc841f1411410e1f383ab0b1240b47848573028e03fc08682df207647d416e8b050d422c2281dcbcf05ba217418990358f1e217453e8fd718093c768c98f1ca06706bc70686f71e3b0c3405680dd0345145e12e82471cce092c130879928e2199c3c5840d0a2e0f6478e8f09028d40be1ff930aa05b0984784814ea0570c141304b178dde2c5c38e94950f6e3a1ca9187870176408e1e2914ea0433d7c02987b7203f093c31687990d171a2c7bb8fe29fff536472b4e8b8e4a117a70dc40508bd22864428ae690b7216c36e88a09ad3010402281aa965f33640d54b1b9d5e17a42104b17902e1d446b4875295eb2b9c58d86a115ea113458b4ab39c362cbc3508ae894eb2ac455943658f6e3ad41b2880c89df014c2778e8a933326643508a749d17014c80f879902664d442c5814f26ba3a2c20683fb1c7621947018cd904c2541c33091e69d17162c099935d029e4d4431b81c1089210a406d84f928ae3ffc74583c503e50d9617983648217055482383c302161cb280fc053102e296c35b9495203b02ec80dc30b0a7533de6258cf70dae31da27bce7709ee393280ac4092029403e777900f0a5d405e1cf8bcca02b163c6f98eef201f143c2888fe29e9310242ca90cb0c62143c7a4466b8cce19ac3c286310c661fdc40d853489df10242bf94e90fee13ba804ce1318c93ffe37a930b035e04ac9e24fed97ee1b945454c3d9f8a30f27f3c4fd0aee3f9c7fb862324bd3f9e3c793249f8b1b5c5fb4e678f0e0c7c706866698cb110ca1e92511c8e41842484c4f95d22b4e3508ae495631b4c36f8ab094b329641cc83a115a602cc4ef4c4b8da61b7463a4a75989631942de8c9293970e741cb839f14ea02cc4e549999332325c2dc8c4e933316dc4cc4b1b95f22b9c2268b1a96a71ef43cc862f0dd2472c1db8fc528e24bb41ebcfe31cc6399c1eb831b16a53c2e3168f0a9fc708c4114802a9fbb08c40154fdb8dd226f2777c6670cd61e147774e8b876e01140868d950056198c98590a70fee1fe474584f901663a0a559ccf70db22aca7ecc0ab017213e27e9c35102993f3640d93da9f970c1c11782609f8b1e6431791e698a715ec2bb8c529f830a1c17192249f7b38346ca86629edf10242ca84ee9e63162ca5c435b825e0eec1ad4c81821a49a248dcc1315ba2e941a08a7e80b3016448d4a0fa57e0b1a277c4010cc61e14319894689bb13bc26e80ba839702b405b81f283771edc1e285eb101d) (ReplayFast.packedGroup 6 0x4f2457387d30f1e25e44778053286620a657380530ce6113484e44238846014c7b244238f8a014c92389f30d421ad40b6858900a61e3c1cf810306ce108c48d8a011f860b7410a84ff07ce321c5c0442393e61a8c35086b502da16242638053084620a25b5c4df0ad231ba595c05317221a7c5cb4a39945a1a84515ca2b0b6e16fc51c4a2b992616ec5154aed86ce27d43c78b6d157e280228ec51d24222bb41b3878f17122dbc2bd8a0095db1b6494449d395da27542de89d295db16fc2e08aec963f16548074b0d820653b2521c34f168928f62bd85771619284e3c789791202040c1a794ed0af62dca1a7c78f12f224041a7810314020f9ca768215190e2dda4f9c05302da14a24eec9f313ba16ec58f49f386ce2e142dd89f28d2b2dac4f98c6d0d2a2dd2211c78f08462e344f1c3e7216d114650989e308a1284e4f18b889113136c59545138f72144a414c36716d62e3c4f98b750fa61a5627e8fc28a3f1a5468984e5098e05b43df878f236e3ce4509851f14860f9c41486a10d462224675903e905305b40298c3910511a5640c85c30b1e1ecc21085eb1bb61cac9f282f1189e1a543c284371be5278e2dd89f906ce278a289c431038242d41fb8407005604b42894a2d947a28b42dd8c96947b16dc2df8a3c98df05546a3904682ff05fc23b4c6d96d615dc5ba456989e610c40aa85e5208e161480885688e031f4c3804a438b1e432c2878df29427214434f86a11e3e290a428cae5073e284a35ac85100a622f4853822f23261ad463682ff24e931b6a0e82c098cb0fbc12e4c5798ae1b5c6644ac382a203ac0a74a6f9e3e2842428c16d002a214245ec16d10a3014c3df83cd0d460402215d1bf028d0b362bf8e3082db0b34537805302da536c45e8ac282db10ac0298ab309ce0b341838a6f08561bcc029816d10a208b41138c650ff62ec2632c2cd00a61bcc537830709ce13d43358ed304bd214642882591da60bcc160825300363e7a0b6c2cd09ce29bc27a830708561bcc0298f711c5221440b6822d176131762ca8448989f1a5490b8693086e3d9a624c40b008a14da5d8c9570943165429885950942206a215c2cd08562b1640b94b294df37ec1664a499ff209624d6c1d303a2203a4ccc5ef219110ae1668c4f074e014c45e842b015202b427a8a6e917b0c1c3798015045e2142215cac3059a0c1c2158c4f037222f42b98c5c917b2b14130442b88562b0a428c2591da60b0a215c7c508551c6e2bb8b72885710ac1668c4f074e1bcc183805304b608544d6442b89c20b3462788bd060e02ec38d824d04ea2924428825908563cd40b58868917b014c1668c4f03720c1c1d38169117a07440ea81c70046266410a8bb12a02098c15a81a718923dc25d8c7890f0e384421583e5087a053a45ecc4f02d20b340dc8307074e1bcc02993ff071e383c3c1878704c610ac34886fd117a2ec416541b9874e01fc0dc4a6f902e29ba62ec447089210ac20a4bb1842a2ec2627c2cd10b61bcc3048ac298931bf45d8c7bf02024af4a19881d259247da562c21500a626b63df8101257a50cc40e8fa7213926660ee82cc84b726b412d416d8036089c9d141378746009c00c8e391c1e09d40b680ba81fb0c8c28a813702da03f2166c2cd047a2b122acc7b50ab1265ea8d825e8ab302ec1e885ef0ad5147e3ea87d319ae1a7c66e42cd859a1a942ac832c859b2b143778315102e0b340d781b10032147c80d80bb0116059a28fc6ef09ce17342028999132d0b3656286ef062a205c16681af25da06c4143901d06460f040b68392859b205c56286ef062a0b341d485cf0a3d082640b946b1ad60822166c4e728ae10141bb90c31ff618c41664b5b98ba31242d98c88902b205461246a589e2179435b90470b0a0554352801306c5231e2c588c727712d5e1e09510958f1e8c563485d8f3e217257ac4490b163192578c4ff21190a562c58294958b156456144b389662842561c05302021a7c560cb4f06ce2b9255fcb870af62db2415caf710563a22559cf27151304542ca8a6594a6144473d475f86ce1d7c58085bd15e129665448b448c2b2d2c2dc85b716ad08e695e85b7279104c609882388ab3185437d861500a602cc2ac4a498d2a1d541268f94948307540e8856893d327a42dd85c116b5283e4f385bf168915668948f7b03aa15641e382e704bd27c61da92e11861185697586148e8b17044e846158c2a014c2ca89f10e323dec89487452342075463d49f18f7214342189185095e070485a8efc93d327a42dc89f092371f4c5a848bb885e17c2342c13b0469185615080530c2a22ec48d868515da17044ea468580a619de1b388ba8c2b1854327c0532575185630a89d10c2a2b9c15080530d0a0a8c3278053054218545738aa10cee50ca327c2a118de185457387d30f8a2b8c32780530f1e2a84a198a4d1fee444c27e84c727d22b72342cabf158a29241d086851585185630a82a100a60d9c4f489f313ee271410d839d0ced18561b382a100a6283c3e2810316a22d3430a8b428e8b3dec89481d509e21d149e64a0f94c2086c5a64a099f2a1d52500c103073e257c7e18f552601272e2df89e680ab015456e49999e76110a4b9c8bb123625cc1b389d492e717041b38aec923716fc2de836713a522ee45d8b570b8227aa45dc5bf0b7a27a2093c7b9024d))) (q (ReplayFast.packedGroup 6 0x28c2294d331156e3252244c819110d108e1e083bf01750b161e08e2d05890ebe4928bfa82db163c2728faa80ab1fdc3c580ef161d002e0b680530a52015445e800b00a61a8499e83af06fa429ca3891930c460f9c706810d09121f943ee8ae5184e2d3c6018c1d0f460c442bd84ff0d310fa61cb8bac875f18b400a9525032a171c2cc81ed091204340d787eb0532186c27984df25aa02ec126842286fb316c5724379849209721a7d2cf15b506560599524824f4e3c571408f87ce375a018c03114060e84539403187320e6c4e4400b80a627cc3508ac10016023c02a937d0a99002e4f986a100a62b0402a808f0016014c00a80b3024e014c0ca800b02da023c02a80310d2a005405992870c2a27cc35085690c9e2074a19801500a62af43e0878f12c624ec45980530f7e4f245a38b3b14c2438c7f382690ba21fac1bc4195811e4cf402a41278fae1f4c59f408f80a627cc3518b4d001722f40ca800b267a0d3a005c00b0fa6208a005c08f250e06543af87c502da0654047834f00a61efc018800b257900c6943858b27d2049c21883e91fb212dc12481c119b22b0c706400b93e605b43508569032a023c00a834f01660d9c3c78ae712f2248c48089631166056494380530cc250cc5268acb15ba150c8ef84cd062e09a47eb83af1cca07642e885d30f660df407f800b1cfe00c47248de48cc3014c32fc7bf2791177e59085b7160915a63688569250e45e411785888ad333dc2368a74832b05b402a85c7011e06542a6c015250e014c2cc81ed091204340d7829909e64e0c88c44238f66108a28fc58b09b23cfa28ec7eb0fde0b0a26dc5c727c50f8e2cc84e507c512260f6849288ab0c344cb4451847e20645e9872b1cdd06565b58194856f0adc73543b98afe1152169c56927d107468e281d1029d05fea76916d01fe0f9c0a68445023a153202ac055011f014c4f986a11581015645e8015154205fc1a788bd05a6023c573816d250e221480a89d30fa6014c3c7895f11fa01544ea89d70aee45b41f392a280ab1e3c3e9928713a6257c47e805485a718b43cc85850f7210c424490b51c1a1454659878a80ab4a8c9f483e700aa4aea047c2d3011e0e7c0b68a170d422142169c08f073a0e7c0b6805324d60b4c00a92ca85a71a8c1cf8053243d023e16989f30d461a84047834f00a64054a6242d3869e023c2c789f30d4640540bf82d30806014c9f483670b861e3c5c78b7516ba1ecc2108b7f0ba241da047c053011e0ee422886a10cc216fc979445182da014c94b816d00a616fc90843b9811e014c1dc86a10cc21a841a7817f00a64a8c97986a100a60f9c57681030fa61b4c3e282dc87730d9c0bf834f2546014c0b6808f165610141dc408f917a4a1c0298677011d108e3958692811f1f1445e8015250e0564047816d0b120d3c0bf80530f1e16649f48447254647a41f3842308a2257c1b388fd13da45b44f544518fa636d469f8a231b5d108e0bf93e9117a4a1c0b680150b1219b40298a4282b308c40ac43b98f8a0ee21a7c8bd069e10240bf8c5c869f27cc35080531582108c1a7801515410d3e4f9834f0d462b8a211c42313e60d3c28e88bd13a22b84573878f0da61f4c00a897911de293456c8ae70da620a21a7c34f13e61a84428834f073a0e7c3f1851d13e61a8c0bf805306ce114400a89c4869f0d9c1a743e3880a11221a7c4db069e14744f986a30d42014c1f18b8c89b70d3c4f986a300a64a1c28f86d325c90d3e28e89f30d4205fc02985df0cbe312c1b38b6d13ea2afc5ca81030fa60d3c26d82dc8d6b162c96d465f86ce05fc029865f27d21a5634a871b16d11a562bd857916cd197e0b685df002a162428e817f00a6197c1f3869513d627dc9f487d3271227b234ac5df002a05fc9f4851d02da16244f985df0d42014c5a2891b1425197e0b685df002a162428e8053190e085448d89e70f1e28045a245df93e605b48db85df0a3f014c4f986a30a3a05fc1b38451971e1f4c9f4869487c711b41f143b986ce0ee422884db87ce379a228cb6f13f22d8c5cd81030dae1f4c16e43b996de27e45b18b9b16f2040c36b87d3133905fe0bf84db077205fc0b6805308a21a8435189dd0a3e39f49438b210b76277a28fc51f0b5a53a47a4451f80a64a1c1b389e887730ee40bf84dba02a147c0bf43b982fe05b438083b909b6197c35088a1164d197e0b6817f114222221dcc70102fe1ad402983b90d42177c598865f221a3d2232fc65f15621e3c1b3897913ea2e1c5af8a67172a23bc339844d1701177e35186a10bbd0ee638083b902fe228620485951ede1fdc80743b982da014c1dc869f160d1c060bf88bd081226f43fb8b1e82ff014c0bf851d09ca25ca28ec16d143628e451692870d4622820bfc17f16e62b4c0b68ae882ff05fc27286b516e60f8e1f180530a3a1a84351870116631f4c576c36717291c061b38aed16622e3228ec16d00a61c041dc851d06ce1a7c10a945717210f8e0b680530fb20f8c53a94570d42085428e4b7382fe108e94388bc82ff108c4e8842316e605fc0b68b6b15ba15dc56d417f88462b9c029816d0d6a16243e984c70f7e1e3c550895f12c625e447e890b11de4af4a19909d210a11340bf8f529487290c3e991fe94870e7c1b38a4296e7108c4e886b51542108c4f986b502da162402987bf149a) (q (ReplayFast.packedGroup 6 0x17042d98a0c8bfb0d9ca1982a313a217041d845d9830a344c0be44a1a4d62ba20c2c18515da128457b926d02fa0614550865f26461f4c005878f06ce1f9c4b0887111da4c8c4e88ad9149a01b42ec83e708120ec457145d98ae638c407f8adf031611342fe8476894306145768af724da12840be87d300161efc3c7836728661b5c4b091850bb208cc15145d9803e0ec456f83e7089a42dc8018ae50dfe27cc1e644a195ee0614259857b244605f400f857306ce46142508df51c6253440a687f707f2072c75384790bb221a416544a195fa2b2c28684af003e28c4250802b0a5a10a40e04afd872e48aa57bc17d1e4e0614576c7bf279215ec95e43e9902e203a06fcf9501bd06161f4926d030a4c8c3e987a30016065444c4a4391322bb462243e982fa3c9c0c293230f46002c0ca87d30f8e4aec5768968830b0fa493687d30f46002c3df8185148512ce91c8ae0830b1e8c00587c707d205f40c2801510a2162c471896f105a002c117885b1d1a0cc4570899b15d10fa60be8f270fa61e8c00587bf0f8e25a41f492bb09662bb63c7894503f616f45f74a43913212ce36b884e87d31e8c00587c712ce06140be87d30f1e290c57684b315ee13fc4138629002a0fa257bcf7315bd2bb60be8aed03092bd66bd947d01752bb68c9840d07f6429c7134a439e4e4aea0c2c00b030a290a569d22308c2238a521c7a30f7e4f2415192bd00ae50ca0c2c17d0f46002c793926d030a1f4c3c787c7113225a452192a6830b05f479387a300161efc47187c712d225c4474892306ce4f24532909d13a22ba42268543030a1782227c4e5103217e47db844f092128de66785b5146d2afe623857918852ade0f68ee69563166494384050aba139430c43778dde1e649438377080a139c3c3877f24763fcc57a4a3d8a061d7a1cdca3d15fa15e4580436f822a0e8c518881a82ff39dc3ab417d82fa0dbc005839b0f461efc1b392bd13a22b742df85770f8e25a44b388fb120a16640bf4a7794761044a36439b82fa40541cd46878dea103ca36939108211866a1e8440889f3cec22043af889e0eba1cdc17d06de002c3df839b06ce0a8c95e89d115ba13f42df85770c561a1c1f38599109e1394224439b85460d9c1b789d102fa170c005813d022e0e6c5d88aa1149a2ac43df9425213a0f342da861924162b0410a8378827b16448d98151029a14440f4813c8737189c36a836706de27440be85c30b221f4c005839b14ee2ac61f3840307621704a194a7786ce045c5d889d10f461e3c297909d09f616d477c84b314eb0e8c518439b822e170c5d889d1072a0e6c5188aca929b1f4c3138653129a209a539c7d30c4e3e5a268c0ad09a1290e3e98945179a4ac20bec36f0f46002c3df83672792274452187c712d229941e6836715ba1e8c3e38969121a25c449187d30b761b4c44c817d213929963df836713a24f242dd800b0f1e29cc1518a6510b650cc0ca8bcc94e724a43e9917b1dd608540ee8a4c94cf3fa47db91c494cb0ddc3bf878709ce4a1c20286ef0f32216c9d88af4948748b45704a31864209e41c8950104a1280e014830710d21bcc1d18f8c86df0d9c50187a300162b740d2c7bf03da16640d28ab301fe4af40a791c50aee13f40e9882f06de16f4272884e834b171c0f68599029639cc0d281a10fde17e430d862103a63e7c00c813c942708542a04a038cbe0d9c50987d30f46002c3df8a0314624af40fd86d90dae28e6427846d149928c63e987a30f7e28b695e81fb0daa0a8a501c7a31426016400587c712d223ec1b387bf0fca4af4501819515ba45b41f3919294071e8c509805900161f1c4b4893d14060a8c4ef81949407284c3d1805900161f1c4b488fb06ce280c1514a13822a284c2b98a649447174c2a749f5a45e4ca41f38929121a447c4fa4a13822a1e8c00587c712d224342ca8af707ce28a44fad371267a2fc46128c0f218e306a259c31113e9008e7918022822304640888d94831312cc5088a85114e06245f84a05a2e638640254a0395ba2b6404b8ada8a83150413548778dde21dc7c188bd206d280631f8fd093f31b640fd49f78da63f121f4c3e915c927d618b8aca93e70c1c3798817227e3b624cdc6ff0389090e18386f3102e3b64165899b0dfa090c3ab49ed902e33ba4f5c5ef1d21277e36a89de93d31b5c5b149dfa32e189c514821507ce1af24eec2e504a51eb637f8dca8ceb13946f987ef0cea1eb461049d792ae09e48aa4195832a2a824eac795202d0d16172834487770eec76749d390323b0a4e6c79527e1126e2c8849a93931ed479b49b98af626e221cc5cd0871237640f88dc938b15e474049bd917a374a4dbc6db178125ce1d18cde8bcf179c4db492585ce3c2248dc0ad1c7906ee40c81ba917b18c4817454f8b5e153a450c795260d22261c39484910f16dc5eb475d8fa640a22a8c57b0aa107f60fe86c884cb1f5c132409180f60242052c5c1014905063ae814083f716dc0fd48858da649ea354c0b50d510d2e36b834a90531704a7748238b664c6a3e0c6ed29ad1d7e3ca92fa8e572b0461d46878b7a1a1a339c6e50ce51c6e1ce8a608d7b15c435e84188e031c041d0839914091c0653b839b139919de8dd8ba48cc330a46028e651825193e37c807d28fd18561ec8047808e10522b4c0bb03e247122a6c5af0b76) (ReplayFast.packedGroup 6 0x115e2bb8c0e87d3197c5f685b5140d06962018674830313ac22b855a82bb28440ab8c1a82ab1e7c3d08c10828309ac87f91730096080c02483d51cc61a3c5d740c18f6e0fa2052c1411131019e3d08579113100de0528b51006e02942a880c1141d00de05284e3034a00dc00580670f1e1f4c35e932d0f7e0f342c3904702aa179437e82f5024641cc18684c702ba265a060c03703da136c0d24067814a138c0c0803700161bec1f1878f0c56030449a85fd0f7e00541e68067158208bc3e186290dfe2c0433f46fb806e0694506818089c700dc27181a58aa202943df86fb034a272c95e41a5806e029400581a48df700dc0c083e30df51c6e07f882e8df7154401b87d3014a002c3df81a50bfa1bec5a392bd0f4215dc44c46fb814a1b5c5a141a5968e1e840d246bd8e362af2315c6d313d1154601b90150303060405287bf0aa218ac95e85b1213918ae79389e70b824434a194551830200dc052800b0f7e2d1c3d08551257a16fc0d289e68aa32acc276c9e70b6a4272219cfb7010e13b4310437385e62032121cb430b82279a0c0c10103021efc95e8037014a002c121943306e612cc01b43738daa1f4c5a387a10aee22640d285fc848704041f694cf076224bc2fe890103da171c04b93e3168d060601b80a5001604040c09433014a00dc55985fd00160ec41f3823989ca4a8a0c0c101156617f436a85910fa61efc3c783b112c20f9c4a08e5b09f64274a12844d1dfe0f344e091010ba21bf45e98ac081831f4c37d8944806f030401b80a50f7e08e49e485bb26e2279a060c037014a1f4c00587bf0182090c9e48aed257a0dcc03381810db229820c0c8990aa21e7c1f38ac10c5a4c2a033c7bf0fa6019c00a83cd15821b4c0c04373806e11b40ca4243818202943e9800b0f7e04049e492bd0daa090c1d881fb07ce1e7c3d08ac1216e2d1a121c7bf01824af45768101006e0294005824312d21f1c89287670f422b0431589e3168d030601b80a50fa6002c3df8373018210cc9e48b470f4215e444c86d90da60f340338a608867103c2e485fd032a045420c9173176e4d4a1b9c037014a1efc9e483730af210ca1b9c1010daa00dc05287d300161af41d8889907ce1e841b98b468d7b00dc052800b048625a43e387a1086744345a34243927a24a43f18b4d032a189c88f917b07ce085435e85fc806f0294121800b086600dc3e987bf279250cc95e86d703f615443cf83e7158242dc9b04037886600dc052800b032a2d2c4259433002a2074560895312d64492425cb4b0af62d1237dc8e3157a27544f344338df6029401b800b086511de1f3910688671f4c3df878f279250cc36b897912c223bc416881d086615cc99e840913ce4274224844d098e11dc0368a6088671e3c4af896b12c220b43df8899224a1e74560862d25d60f340e290e30dfa17448d58693224e4d8421982490fda13ba40ec7bf00ce00541e6899b15811bee01b80a5267a17f655e839f13cd00de052803704874d545be4037814a1f4c005878f16962d0c01b8b4d157a26e49618b4514c217f44f3839f24160ec44bc8961042a0f9c48989410b2a2d242268ed1168e007c71890b704864d8a2fecb4b13722d147938b4726c215e44fa434791f60d1a2f3c6530ede149a052c0a5103906d626686dd038a150c8ef8743286e0b540da8fa28bb315dc230437789fa221a047d085231a03fc04742a3984e15ec601418589ce11220bec3e714250296052817d00160614151837709662a847a087d30f46179c0608a1f15da22621bbc17d06ee02942e6936c86ef05f4793818505463d043e987a300161efc0ca93c903f64af2151c0a505460a3423487bf06ce28e2151c0a502fa061400582a306ee12ce2c385c513910dde37c801f0f46176453784a1221a2bb43e38a2912de0f9c85b8dcb0dfe21421b9c5830a1a0dca151c0a502fa17349b6817d1e4e02943d1800b15da0a8c3e3886713bd0616052817d001612cc0c280c106ee21dc55087d30f461efc1b393c9257a27e45264377814a0ddc0c2c4b3014a1bc40be800b030a179c2c385c51dce13ac2ad81f11096115a2f3caa10bb344342f34185896602940be800b1e4e06140ca85e6896712cc033c01500cd12ce0be84e30bfa002c0be80a50bb2179c3d1800b0966488c2bd87c714ca25a22f3c7d30f461efc2f345fd82fa443405245d9803e1e8c79381850bb1179e51693c88bb3021437887bf27924af4576909d09fe221c3e34465810a173400f86f10f6a1c3435b859716ae0c1c57a8cd909ba43fc6b489ab040628120c2c587156d02964fb89f308ca16240be8185001617642c390470dfa287455087d30f7e1e3c1b39433079a427452689d120e6113405284c707ce1122232c17d030a161c2f389f7001617f423283672866427452689d1089a01b42aa8e348bfb2a8457b8aa10afa0f9c2fe45e78df60612271c81f09e2179c3da85e509c60af24fbca310bb206140058afd13e628743e987a30f1e005462689f706ce25145748ae5126a18a437f867f045e2c0611b825c95fb17640058a3115ef4e9495987d30f1e0d9c4af8adb15b22b8c49594ce946327cc2ec817d030a238c5188a6f0dee2bf400f801506ce2b2c0d7822f004a0c8c6324a31a44605f400583ed1ace4272506c6f703da534408681ae93e706149be817c8cbf)))) (q (q (ReplayFast.packedGroup 6 0x30f436e86d317e9286e3c783d712d21f1c3b18c6687af23ec1eb4a158da61b7462a4631803e11bc8c9801f0dee0fec20689f71c2a3fe481383c3159916263b3904686a7472c5508cc50c622c5c2c483531436055402c866191321f1c3e9896915ce23ec50a8ffd0cc10d4e58b8cc30f6e472c2cc881904c233ac12e82e5029e0d4c75a4b17962e330a318ccc30c6233ac46946319d0e336c318840d0efe1e142c581331e32234c79888651c0e0982675c26104ba0b947844cdf87c21b1a088c78502225152531c11b02a123ce07788f2805b3fe4a3790a71f9200b251aca6314692cf63ea87d71679333e1418e1c95f304b4086814894bb25bc416896911d2333a527ca4f14ba1b9457c4a638dbe1b745314cdd847e452445b4a4f8dba1b7c52741fd874609f40fe4cd7839e02ea1ebc3d7128933460e5814a999f253c0e2844b0dfa37aa664cecd22a1331e37086e314c533168e5800a9987472c01b4cbd98a201b454f497f9cae37ac14280b922910106639917d0082022a448c635112225fa659ce13093132967db94309947356c7bc4c9f902e3b024d3c9a70f1525fe31a897f0f15325e05692f0992b1edc05a83c51d69269e109895692ff269c4bf86ce99270f0c8e04c9181524dba644c6e117e931ee2b2814881bf1bcc40b8f9501be1c743ab4b6988b202ea112c27d16d2089263bd50102e131d65fc8c3f089a308a5e5cbd5178a15d45e54c7385664b02638c7270e4a02ea637c31707325222636c26915eb3f5c877875c856f010415b48bb8de62bd2348c7b3224e4dfc406869103aa22ea627c713102e1ed4627820a98cb30147f64c5ba5565052627cb2b1d8e202a625c20f1bb12e8663b86e119d9015e5d08ba31752015c5d54b6384c629ae225826e946b29ac3728b62944b312c51a85b31449312e2e085b518c1311e3d48c16988b2a7c5518575155125563c78954834b163c0d2434b8c52055c1a545078a0e0fca5e8cbd118d530865b88c2116f501361f6804c98872d1c9fd8b3a9733310c5bd87a51731310e3d387a9198d0a6e00e829a9873332c6738575195530862ba8b8a980b1b7c36e8a7a97cb0f9c1db4bd784e20dd25e8c57518b129c63ea87d714e12cfe1db800a946f2cfc54d86dd157515362a68a36978332641f68c6a906b173441a4bb7a4161ccc39e4b5f90321c84a4389b3014e09dc5af4bafa3fa1b549194bad850609420bfc6f1102e1c4c26e817e974f1edc8114b9ba276125a5cbc7131d612e562e98ce28913161c2444b918b8a2c6a5c7cb270f6e2c6a132c5b504c92e369cf895e97132f2c1448cca891317142444b878c3e13225c0c4091ddd2dfe3c890bc84130bc41044b7d86c22f62595c8170e262cac0db484b909631fa5bcc97912c2240449686590ede18942938ca69637166458d49df93be2fe25bbccc7194e15d46724b738d9a1b1c3938ebc96df3ffc1ea826e96db18ac5b5ce8b0d99280628a8a0086e7094c1aa837296d31dfc3574b678d3a30ea5afc5eb078d2d763eb87d317c92d4677b8f8f10192d3e40b8e54969b0a147a880b501721c9c48a881294731b2451c86ca968b05cc0e68b43839e203a59fc6e50dbe31fa075c02b04e603ac2b54b3188ba1c943634b2b9faa202a521c80528461b1a3b3c1bb1ad502563e3896911f624a48cb8e69198631d404a8ca283131e3c4bc889912021d9c3cf8a4282cb0594364415d8fce21c45d5815d0311232e79488ca812f31dc66280971949155e2f88556964f1edc1e18ff496433c2412b4b1f8f421e7c65e4b0f8c4a19fa247d05f091d290e50f85231805186630c848e8d27290c4b442d18f661c8431a86930c6a1c843d98ef5134e1b24168934c960f2e443508b8c96031f543eb8ba6952b1ecc3908a948423205c38987b504212bf640b8713042308444054af7975216dc5d14aed8dd6428a545ca8b0dbe1b8c6194a8b95161b6c54247118e222ade31a937e84a30e4451d825095671bc42738403283d0a1e05a828714752ab60508caa82bf0fb494f815e953316f49974a958c6a3a3c77a869294cb101c2244a3b871607341c8472d8e5a2aec36d8aae947318ec22f4a318b321fec3f7948c90eb036c43a4a2d9f3a0982514d291238905d60b18f2d24a1022e8be808b015205d233ec6250cfa398432a4551995615445e24a138d3a372a4e5c9cb13f233d228dc96105ba3fdc496851a941f0ba41864a0d83e2053a33bd1bd0aee19da4fcc6db0dc231fa4fbccd1058527d636d86e117ed13064af8db1098127ce64f8cac93d3036c26449dd84c2277412e44c1995631f42608cca93c713943758f1293bf0fb460449d58dc61b6c54549cb8dba1b6c63949c98f2240e24d5c0b501520c32255d25d0955266e84c844092a71f543eb8bd09197482c79591af1cd20fb465148878176376c2178446886b116c21a48778afe0fe4433c4290889212e1f68cac903b207436f86dd0db62a5240ec81d155a1b94638481d8dc21b8c54c472d8dbe1b8c67a403180622262380d3e51a962032018c701232e00c237dc6eb0ceb172424b465f81964092315c1ff0d9117f642e88988aa309a454f44e381b613e226dc2e90e59115e22b8df088cf13ac20e925888af103c2e486f5176e3644020896d1476021c05680d708ce232a227c4571801069640c8403034a1f3404d8ee9089d) (q (ReplayFast.packedGroup 6 0x547405286dd03ba30ca0d1c1330b0e283440c8aaa82bb00b40268bab0fae28446008ae302063c7c453878f150a1b940ae41878e26411a088c7a10bb1013608881a3009904461f48187009a04447af815505de014c5038bef15b22fac5f98579224a25a447d8b0d17d216543888bf70db622643ea8bec8e2309841838e8d043629ea0c3c2ef0222013446993511d4e072c64180ff1ebe014c5f48bef17e62fb42bd879f030d0bbe02682ef0b861edc40c8b5e85df0bbc088804d00a63d7c0aa83ae8c6f15dc91043af940e2fa456c8beb075e040c69342ef8c6e0132132c32913910446388926d022104f67ca844882230134029871104ca0444370878f027a1f0c177857915ba3d7c60894d30c4a282c2ca94a913920f9c10d832914fe439c60584fb095e14bc3fb87fb13ee11bc13189a917490bbe5708c0d1ebe309c17787d518310bbe31289c90652439c2818c18827b0134029871104ca04442ca86e106763fac09e821b17f61f543b1874505dd2fee02988991ebe055209ec36915ba22fc45887a11a3a20dc26a803500bd0446370805919222d447f58bff17f6086c3d080670f8e19843eb896f027a20b40884265809a1c4446993511d4e072c1328c838e0e37748c281170852381c46ac8d500550996026802d0e224d4407f88d303b21b8402987bf0f1e220c02390b719061f0c44e818d1922325c4dc8c0317fa18943ea82651392015c10d831b077a4544a894c9797fe057c6134c9195c226e456d4c83809a1c4446981d90dc2014c5a88feb17fe2b6c10d8c3d14fa077460348bf95c2019c56e471187d2013445f85910b861b84029878f0f6e206448c8b1b156e0f0c9ab8711228e0f9c1798ecb1cb52d7e58d82e98786092c8a382e904ad2ade40c87b7163602ac55548bf917e0132555c1bb0f6e31c440591470bd23e42540c589021522fe029878f117e3d7c4d1c6e100a605544d18adb180618941968c07075e2ff43ea89c9065217da4d1c6e10f1e2d442bb8add1416057c60848bf8266161c50688bf1ebe268c370871107ce509408549a39bde2c0245fc1bb18e2411a438c6e71fdd21561f685268e230ec4a548c368d03207c3db81bb0e26525442a880a809b00dc0268aa10126227a33fcca916bd013601b87bf009a0236351869f079a09fc560404d8f7e213c370804d279249b401b878f0cfe0d9c04683cd099a1c44049868116751c463df884f06ce02341e684cd13ce1b84530821b0e22358c8318aaa811b279c1308307011a268c530467f8f7e0134427926d0cfe21c2340c7d70d0121c63df93c9079a1b846418711899a1e3c340d58f1c9519fe3df804d2792213c4dc92bd24da165455e87a313a21b8401b878f04c20c1c046825d149a08dc0368e371a8a37342bc8945190224d4388872b0c4a52a4340867f095a21f242fc721156d1d165808093150104466038ba3022229f2121c60915c904f65d18fb114f9013601b87bf18ce0f3442786db009a170c2c8874506ce090c4f38d1313a612a45068c71027a471407f811703b22ec445f8a61043601b442f47458f7e213c3a287bf009a16442e183cd109e344c4e984a9141a04f48e280ff022e07642e1859113a61b6c01b878f13a231c45d888bf149a01b40c588710fce320e3ea8ade809b1efc1e686db0d46213c95e8a1d16a215dc0268c81a97a2b72026c04d12ab1f5484e404d8db61a8c01b878f009a2b041308ab705ee1bf44aa4c67881a00da34ac3670d292c1e0298b069557086c55541db83b63e1a62ac21b1fd530f63c78f210a861d8c641415f8c4a0134081815e96a30fb450d4b318e42411a58bc599110d268e10d806d1c45057e3b5815e91231ecc448461d90321872233c5c508cd267e3ed899e83eb006c0fa49318c762cc221ac63b086923c628789a290ab1bcc42a48e78dba438a0cec7d50339034e3f780d291431b74a1044538b22114a444c79111e10aa649882a890bf0e7c42f48598f223e5a067c9d3019d1f0634f88a087030e04444474f8b9a373a321c7910c8502462e680908ccf0e0c692435782060d5a310c31d10b1103638986e7134108ce13e874f23b5029e39080a6812709f43e08019003a024c3c38c771bd9024e04988e708bd044675583b2805b00b47af8cc2805b08cc016840d0222199a206c409046708cc8c9823319b6330c3cc8ceb11a60974333826104961e1c3bf830d01ba325a119c02d081a03b666191cb074e1bdca3790a70f0a1e1c1199005035e03b49d642338f0e1e149d78232881b00b466191cb26420fec2068b170c4206540598bcf187a15cc6758b50987b00b46618cc50d2605542c5813326ba219466c8b508c4310341fd86210ae600b466181ed16a332041b0825c8c4330f401685c7239605dc6618cc503da16643db881916a2188261ed1cb19864dac0164bf5902e525418a8ba720391a4e34987c690b70f0c125911c8c63324473c46218c4242b47468eb71c6e0a5c6ab436590323a140c742efa6ae22640d1c39508de227a016c1a30059047e3db831b077a451c1b28eb502560bbc08f45d58a1a160c4a34353848e1752016ccc3198a0d4c8e5863110b61edc566946f0f0e2c9c5fa802d0ff62c6c02c4acd959a05545fa889f143a4d5c44c4bf5874611ba42dc85b06a518c68e58cc30c620d4a016c6f72326103401689f6959b) (ReplayFast.packedGroup 6 0xfe43c287890a22385c43482470426095c4eb8edd089d104632086570cb6189436d8ba086a71be42e484030b2a013c29788f1021e1e143c4841110d2091c1a98257287e364209ac0bb078a04d20bac155082e15bc0ba87870d8e1bf433e8fa888e3304c2bc8c2888cf171c0f6907c889f165408a8e8887fb1734040924887d31734040920c86e308d410190de868f08d46ad90d4864b05ac1c842cf88b600aa119cbfd0b5e2ffa105c4e91ee9076e3b28b50836b257c71f89c882bf1bac22c84b71c8d05768cc8e8f050600aa071c6eb1d1e1b1ca098b68814b1f5c1cb894480c725c4491896f105a25a44748063036902360ae868e8017029400586a3011a1efc5cb83cc814b02343df81db279202942bd8579064a4af2052c7bf006e0234071879b0b9202943d187c712d224a40af820b1952078c4f6872b042a3ae41e6420b8f7e076c9e480a50f461f1c4b4890d06ce2744071808d221a2b2c64093fb2139057e3df81db279202943d187c706ce27442dd823312d1029604680e30b921e6c3df81db006e02940af820b1952078c4f6872b042a0f34107cef12249082e3df93c9221a32043d087c712d2243410540a58f7e02949e4415f8f7e02340ed93c915422984371815f01c600dc7f58215041e32044aa8066841f17243cd850d0b06445427b87b51d3a22ac14183211ef2269a0afc7bf14c21b8c55080e30f36076c9e4808d006e1bac59e84ed0a122264033872b0f3a3204a41850d041e13da071c7bf03b600dc04692bd02be1e8c1b387c712d224a41a382cf1952078c395821501c50b3e3df89d103b64f242db8acb06e20b3c1e643478f7e076c9e4815f0f461f1c4b4836713a24af42db8233949a2554775415f8f7e4af40ed8037011a0d1c1198ca903c61cac10a912512d224a4071ceb9079a057c07142338f7e076c9e485b7154208ca1a3c7bf03b64f2495e85b7113e0d1c1b883cd0db6286c59e83e703f6019c3cf8c81216e1caa1b8cac501190d1e3df889f03b64f2495e85b7046729843718a1b1fd642741f3821b068e4de485b8ac683b702340ed816d0b8a1efc95e85771f1632020edc08d0b8a0dc41b38037213a27442da87a303b61f5440c86eb04662a842808a4c86e3023401b84ed03b6427440c85c50dd63e2c64087a1068e08ce1d182331af20efc3bb8b1a868f1f54550837083b7023401b909d0dd60fa41b389d1159616d418b81db075226241a341db8f7e023401b909d0912320428187a1113e1f5433f81db0e5617dc1e64347811a42741f4836713a216d42448c810f42227c3ea834687d31efc046848919021e8444f8037213a1f5427683e903b653241e643e9811a13b42448c810f42227c84e87d506e31404530434791321e8c3c886e30f8e29445258a55068e25a219ec6eb18e2531a192d10d1901099613290e685df17242ca83fc83c71bac1d1827d03c6020c03e84351c2238e451d842318e21164365424384c6520a105cb491886279a0edc81708ce107427590951d7621c20bfc6250ebd057e40b871304161adc4cc83bf02fd05761418e38814f1e444a28fe10b52086c53840a58b7616bc4f7408d8c8250cc3df80a5011a002a052d2b90b821b8402682150f7e00dc052839f014e4f244dc8feb257a15cc2bc879b190246143da850d095e3c9486a8cb1176200ac376801f064a1fb421482330cce159a053c0a506ce4ae41cf87bf006e1704370804d042a1e3c40c80a70dda19fc560862502be272495e87d70f36170c6bc8b3a814f4ae4052839f0b821b84026821506ce3fac2b98819006e412c53080a700da0e7c2e086e105dd02963df803725721704370804d042a262c4c78abd0f460cf464893c9014a0f34266815d15e6227c0ed822d195215e45608c811cd224a48c2895128ea2cd20aec7bf0dc20854227815c814b2af43d180370dce090c734892d12de1f1c052922c867b2af43d1803725721b84026821507d20e5457986ed0cfe2624560909d2446189473484ff0222249c3ef8c8112660cf41b8904687d31efc01b92b90b821b84026821507d219fc56086251392113e3ea85a487d34ae42e087bf18ce0f340268215284e15cc40c80370dc2412c526806d05de029e3d9823f014e2cc41688bdf078215a2177c215158218946a289c883b70e842e087c712de25c44168923038a0ecc2a1943705aa076a0aec8bf1e5627241f38625216e2b02052c6e702b90136016804d17e20fa4052804d005a113c51082ef00a628446078c251e3e1c44033444f814a01340168a11181e3c7c177844f18621edc60d85030ec611c45d547638f1e3d2a227c053014a00b40268c0f0f42229c1f4844f0e8b2264388c7d51835113e22785c3156d17663c28cde87d31b9436e86d7014a013401683e90bb230c461980e3150917661f482ef00a60294026802d1422303c6128bab0f4215e43e38969121a4fec60d43e98dba1b94026802d1866313454242ef805a0134080415d8e26289c62740a5814a14340ae80370e0e4d442578429021e38545be41dd848e2f620aec02d009a029408087070a1a4d442578429021e230a052c02d009a2b8c4538a111e3e05740058c310dae00dc09987d31802040c05285732a3a3d7c5068a8082bb00b4026815d1bd204020aec02d009a2b8c5088f1f114e30040818bab0fae0404029815d0346))) (q (ReplayFast.packedGroup 6 0x31cc4158c490e160fe477180b3199e1b9c0b2408380ae08543e480530f7606cca708195056e081c93680831fd5081e059844e8117010402b8013009a04542e5932914a6102c7b485111dc637e404540418b2a004c02b86410ff21fbc3fd8f9b0082312411a94950052080412f809707520d6c7ca87512ad2111a04bc7f90b2a04540a8814d062a11e2020c7fb009a4ca4205820d1761004e02087fb00ae004c026932908162ec42ca82470942095a009c59500821fec3fc839500ae190440e80530f2208541098c4902aa08d40128247040e080c04b81152652294c1d2815107ce13ec76581eb082224b44b787c700262f3c2388f2b14e62c4c1898bb4802718ac36684bd0025025e3208057046a080c1038029004a08540298b6d012d128608a8d4f02a2249476540418082015c230cf5f042716543dd879b049e3ddca708f2f068a0c3478480dd0ac5010602b82130b2a015c3208461029a05442fd812f08ca172c99481eb18920104a1583f901660234123819f04bd11960e589e903e5118602b86410b2a011411a8029040e432c3db80168427013408a85cb2652294c55383f908161e143c4851112ae022c1238213199e02ca034c79b0a6e3f4c034443f8b1604cc3de842d1e622f6c3bd8789096a185421f4309848e3f3a0edc6db0b7a076a113c5c51231015e02b81e98f76093c7978f7710d23d7a04bd26d0fb6020e905847080af015c04b8f3d00ae025c0998587141a234c0f4822701061d8a113c057012e234c0f483e50266161c506804d044e08b4284409780ae025c379897513420c243b3409780ae025c0f68599029e04bc1f28ddb170e3e921f2c24b05fe097a1e2c2010f6e2c6c1e1835c812f015c2f18057009a089c11680e10b321edc40c81bb012e1fdc3fd87f301d2376c3068c9281d32e1c2648ead088d03862e18bb080fb1e8c469405780ae1f7c074805701c201f408dc58b0a3e234c280817b04c101f602b80e902360384029822d08d204cc146858b0a3e4d443888df7110603c44208e3b1c6e01f42ac411b81d2015c232811a82f715840bd411b80ae234c75380e90a3e15cc08d902b04c227ac0bdce03279d046e02b801f01d211bc44f80e10a3e1404123823726a2220c07f88d31d4e15cc50f87bd00a6085411680f101d65174309841708920f9c08d857b02f61b6c615417b9e5619c43b683390b51046e08d86db180d046e7f08f2b126a1f543878c8a81d3190402b80e100a60134113822d01d2046c18386f30f7a296ca4a88172926397208dc04d042a287c4fa8feb0eca238a074c1330f7a15cc46993510e22220c02380eb0c261122070d10d003e0134113822d012b1c1c23784290056255c0bd40578236015c04a87b70e19025602b830701d201640aa805308c2098410a867d012a1f8c41340df8de61edc40b831501be05bc3ad875319b204bc1e28ba70516053c9e280c101c238541ef843d23c20f92230c4ed00ad05f67348bf308c2300a02bc11b074e03a402c815500a61f1c4b4896f1252243441680570df2021434486db0cee05f472083e70a82085475c86550ede12848cb8c368943106422d8869021a375c60e405782aa014c33e89f500ae199a08dc4a1158a128418386f301d201341169495102e1d6c7ca8f99025e2e9c060831f0c26046c0a344ed860e21b2250c0e9143e01640aa80530f8e25a44b7892911f613b42b48543042a15ac1d181e30df2198442884a10f5a2f222b5c05900a61f1c4b488fb0ad21612276c9f509d903a60748489a6e212220bdc31f0256043c5d3893681d316541a9804d044e08b45d887f70fda03a418394950eb63e54097814f038e072406040e986a60134116822717621fec3f68957042a49b42ca80530f6e11bc5a2889f0fb6482c23880e90a6605ec0bac3f910d103a64fa87f70b2a1e6c087852d02ea1112041c083080e03a21bbc3770f8d13763de858702663b942f2856a88cb0c1c37c801f0f7a119452d9495102e21c472e846f09ba01f43278ea10ead1f6e4fa8fea8e1b1c340b78df88cfb1f943f087db0cf91d969118765094121c640b871310e206dc40581d509b921961e28f92904f465c6448fea8fbf4d4446981130f4707940f587638b1604cc388935d01751c46432842910e51a266158c0706ee305233bc15500b21f1c4b4896f125220b434485df0cee39a48ba85b7042a0f9c2a08b228d1325a449489670fb61e440be85b7184e30343128e6909fa0ca4413417d92de20b44b48929180605f4603467d80b21a4a33bcb09160a05f6734817d22e9199e0aa805300b22b6c32dc46115b1195e3ea8aee814b22647f58335133d015e0aa805300b21f1c3c88969014a190402b815500a61f1c4b583a70f2233c413e809526ae0cc44af450191a6140488e8e0304ad178e2f1824b0f6e2e422f1c1bb10321edc27285c50df2166479785f90472185c0f883f70bd221a417480f30d123c6a2b4ca1f0db615a45744585943e227c02c87c712d223ec44c87d70b520cd45d28ba91cca2e8a2b4ca17182a2c3460345439cd221445158fea8a13161405d8e530bc610b409c928f0f12252204bca1d13ea013410a8053103206ec55b8acd023e4d5c33b87911392257c465862511fa025a280c7bd26a23cbc8df44ed943a013410a815500b22b4c7f54489874e4ca42ca8a530816) (q (ReplayFast.packedGroup 6 0x30ec61687df040d011e2ce8069027a07a432082370536020c9a888d302fa162c0e580468537004c6048ea5052a0a6634e89b716b20ec449787d70ed624042908c39044e2f2a14ac0131875095e1138caa846f004c2ce89f91d4a19040c980e10ae6236c9a888d3087e011e2718449052a011a0c9c7d70fa62f9c1138cfc827b01a40098641012e16747529393027a212c0c98c790c4a1a74a5d82371bd2254c52b89c8846f004c2ce813d10963a949c98bc1032631e4103cc17181214fc5fc41938b3a190404b8791258a53847af82f7042a226c5ae89611126064c99d8a9e83270a942a883ed18fa1cf45dc413d8b3a004c9c98ea50c82025c3c8819326a2234c6f4885b01fe3c244a994e10279064e2ce801327263a9432080970326081c5bb88db16b21f54611420d964a36f45854207a7263a9407087690ed6081c1068659046724bc48085211811083659489b7125e240429092651615081e6748ccd18fe32b49a38faf05f903863c8896112be24b447e8207136e0382103cb3923a632b20c9c59d1d4a1e443208cd5258a53847af8f771f3a0854a84889b08922d742b984c0831b3994551413da9962de2070cca723a62cca04ac12f1ef901a603480898112045c2e18b8f063a0382044c5910b864f6c3c087890376108459385e9017607c40a8406980d202541038117021e07a42ca8353046e064c379830709a2098418483e5011221a45d888cf07f21fb409e812f029e06340e38bd7212a454a0c9c207022e043c11b8069012a0d4c00985950f624a6c0f4879113f21edc0c9820d00520fe45d887ed192a0f9422284270aad083604a8207021e206c434820c83271edc08b810f046e0d4c2ca87b118c603fc3cd86ed0466089c014850f12622ec465889530fda1fec187895f12c63d5448582990326085419c88e116222c744f293fb15ad064e12b82cb06a2064a14cc7b703d23e74074423781061c1c214802a8327064c0a74233821e045c40d88691c2a1942103c09500d207a42ca814d02a204ac0978ea7039611e40f980db040e0fe4205886911a9089e18d83bd1129025604a85950f9a100c3c48ba7164e384c22441b38b92123c33a409580d21edc2ca8233044e525440b81b3022e0a641d4809501d213847ca8f99025e030478b814e844f08cc2ca87b70c821e6c11b811705320ea404a8227046a4354014852b21950256041809485331edc1de846f23ae1fec1238bb0846f16540d9d351036508ce2ca879b049e33547bb94e110ca0d1473b8f9d1e1211240a8814f0a56102c3ac422784ba0984123824b10360c341fc80dd18b9084e10d8aea840f14cc1ee844080d312240344097903a39644104069a6e21edc08a85cb040e294c3c48511164e1654034815104be3b2c0f58f09077a025c415420794a64ca412e85110a1e102c1b041fb8f22397a0dac24f25dd06266298abe82cb086c0534045808a08d2053c7910369022e371839d18a9015e555810a8027059400984b300ae022c55080130106059432080390a72014c3df8791143e234c9a8858b03b23a9c0e580ff0a0208dc127817b03f627546f48b01050a029c0c4896112f224d43e182a3113a544c496886f0e1e2c3ca548e69031612b443e821505b507ee273826114ca08d20eed327046505f609987bd26a2162c0868113005609cc214856c82cb015c3e48641002600e409980530106022c550804d143a085411a8feb0ae604ea045c7df0025020e18e81dc8073443428685831e4e1e6c09987bd009a04ec86a40138106004c02b80530676022c01c85c50082039620383f71c2a2e3a020c4e50b32171430c84410fd60a64a1e85f90c2e124414d93128073055402c87c712d224a447d890d00822b94570898f15ba29344c5836915b6189473286e3115e059432a803907d6085c41280e520162b7a020c15500b21f1c4b488fb0f2201043ec86e314fa2a0c5438a7f1cca189427e832b12b501063e3896912520104734865506fa300c613876903f50106020821b2739059649491750bbe3902045c0830026015c02987bb049e3d7c10a94e105ee022c962859f044e549402c8feb273a2bdc32485288117190454592850769020e00980830b2a3eb2041c05713aa020c55080130b92014c2ca804f08063e1447887cd022e0c7412384fb0f0a3b2c2af812f08c20554045819f010e095c10a820302ca36443f587f904a2114c0be84710c4e45ec905892713b227344ff417d9fd6465c51941658dd63a3c17a8cb2811702b4274899a81074dc4009c0570f92004c04180530c82022c550804d143a08548418feb0f8602944d183ae814b509495194e109e60d14186408b8026020c02b864103da16640a881130f6e206432682e9164e1df41a340838106022c10a80570f92016402980a51fd64b14a9240a580a6538417b808b042a015c33e87a1258a226c9ce8af70c92304a045cf5f0107055402b87c900b2014c33e87c712d224a40be80410106196c1a7408380a619f402c80570f921a4c26a87d50cae0fb457f40418662086c0528a7c8027004c24d804d0b86164462480e1063a0f12009c79b00ae014c32080130f921654020808b042a020c2688165154249b47f5920b08e21b9c0d98045046a0dc40148201287a432c12f84470a5a3a620d9c151029a04bc23241658b2a04542e5932914a6) (ReplayFast.packedGroup 6 0x49c6198a850dbe064c7af92c511361184a708215179e300417b85b700ce3bb45e38269197d064e0098c330dbe2c7c0098c0f0af2064c12bc01300a61d12125c6ad180903de3cc87bb1eee4a1c8b0824f0c5a03dc01641938b7616e440a8a1126e22fc202ec05d0b3a30b202ec05d0f6e525440b81e3026b1bbc17c901b035e0c5409a405d80ba1674575405d832616743ca81cb16a63c2c0d1859d007a2f8c6208a8d187630fc5d986ff0c5209a43ae85ad29d201720c9c59d15d6078c3db8193203e3d7a0c9c1e30b3a056402e859d1876078c0da859d03462f8c0ac93930326092c62041a38f6e068a125d3930f2a2d744b0894104962e245ae87950f4a15d414c8629187d092e2a88aac836b1e643db83b7239618bc3748405045206bc310812b0f162dbc9a18b4c83271e5454f8aa30aea1e940da8ab90fa6064a0dac3b707ce323455240f7836a0d747f180f721e905662ca8f4917023ddc0ac862d0452394210cc4ff0faa323482089a507ce1512103c7a10f3e32da01cc013007230020f1c59d0397004c61a41a386360ef49b28b270fde3ad20c9c6290531063625c85dc82f73d0462f416f846a50ac241413d8f261e54581413ba36a2ef204bc6e107da025a09cc791040d04be1cb8aea823722a475c407d862601f2070c0e1136d03c6281819c80d32d9c620405f8dc6017a009c01300d2190407880e90d4a011a074c32d10321edc2cc809501d2376c26f84f30786092c555914709b6097a085c21b0c8503d659c869d166503c62cc80950f7613740f494e11ebe02941a29083080e2c5c382834681c3078c49740978f223cac4af8335125623f42f3407d843607ea023c1a3021500f601e8a5f07322b5a01ec39d072e29e2009c069002600f472c804727264a6c6048c2d060e06e40f4826100fa30ec10a862501c20f9c1f6813d012e2bea070c7e31f5e064a04bc6250fca1f741938bf9182e0fb42ba8236808f00f40348641008e04cc041935111a6162c0be8883039614040bd8261027603c434281391c761bcc4018bd6808f00f4a4a8069102e011c379830729661d6c130830904be21b47ca8f99045a04bc5d380c101be0c7c0e4842a808f004c034803d01c23d8440b87b7031a011c27390c31d620c2c6b58865174e05bc77a83df08860fdc2038e14808f39640098641012e004c3c8804707da31e4a5d8bd118b218943d282990faa3182023c013008e1894575801304322dfc08d80f484331edc00987910fae1f4c10c8207187227f45e542198fa6004c10d8fb9157106360098069007a3964604413da966139c3f68fb52019046e3c8896112be24b447e818d0cb1038672c805c808f2ad437182a2807b004c070803d02360f9c023859d27264a6c0f4841922e630ec22584c70c4a1a7410c8257027a30fa12bc31b063e106422d8f4d0e9d08665d38b271c25046e2ce8c40807b167401e405f8436272201ec0e107ce011c0348641007a04cc04188d30b1605f40e5850102f6017c342811a81eb086c554405f810605f49a888830b16234c3de8261089208b413880ea807b01a402380e104ae004c14d86db00be00f407a8b2519ca32ec34e84fd0f4a017410c87d70fa62f541138ce684331894132413d8dfe221207ac29b00260a5407a87d70fa62ecc1138c3e81eb004c57585b70db61e444bc89010c4a1a744e48013066a03d201ec46900262c2c4dd89bf190a329c02e813d0d3a18943d286db139200f410c83290bee1414283405f802630b4070801300d2095c14d8c0907e21b6c19d85b706d62a345758c3b1162086c312869d106e272402f8d22831b086c19a818c8537004c620429989fa4c744ce42578b3a03841f390b70f76093c79780e107ce011c03480130c8207a4a708f5f0e5a26ac1a291ad061a085470984490ae6017412b829900261e4444d92c516ba25e44af89011eaa0a6c5888a2f02064a4a14dd51513390a662e6820b0ff20194741425780263022070c59d01c108de27e87a50d31078e480852481c301a400980e127264a6c62081e9187626dc49789010fbe064e6168c090fca064c106916d1621064e19980f59cca305a070c013185a01a40238193002603d4604829b0db61e4411b80e101064d440be80ff023608545bc87690ed64a7c32c40e18db6004c14c879116ee038410387d70fa608545f081e319f108de034801318120a6c36d82a526a203fc12b8b330d3a08da152c6db00260a8c4db8b59125e1f543b589010a4215d465a42a38f222ca45bb82068537004c02e40f583d253847af83451e12085407a8c0900ba1b6c3c882a9115a081c2b9820d02a203fc956833912021db44bc42078a361da43b590cf0cb1064e02380690026190459c8ce9195a16dc1038cfb032604cc04193510b1605f44418a4704ae1cb45d7811b027638ec9098e15075637b46708be702ae0d5c9fc4257a6a203fc041817d0f2219c408d82151e1a2de211bc6250f22194ca54892f0ed64a0a0c9c625002632b467485b71672190446d8ccd09fa1e948b688ff11f224b44e68be703261cb41138bae8327004c59c82370cb2064c9a3420780d2004c6568ce90b6e2ce432081e9040e1cb407a88db046f1e4416e83350a35081e3eb92c517cd011e03480130b3a277c023413d8fae1f4c12b8bc4808f004c2ce813d03d201a4023929b1882))))) (q (q (q (ReplayFast.packedGroup 6 0x17041a943518b660d421e6c01315810f1e0099432878b004c84e43c380264c3a1dac01324390ece009921a857f16c415f43b18b624ef21d7c6e7193d0e6e42e8b988733009450141f5804a07d21cbc2a316710016391800486ef004c2d243758daa25321b8c399176d01563fc805486d700fc21943698f260f5a1b1c77f14850d8636a8a7286bb1a74444435b8dba0eca1abc3a711750d4e372847a86a31b5c23a434f8b7240620c0c6f103010d1e31283ed10b103b611780ec846f18a411b43458c52264a095c22b02550cd63df833380264f22198d00320e611ac764432b877a0c6c9a48ed71a5d0ca63ca839d0dbe25e2193c3bf1bb500d601780351c650c7e29785370f12143c5d6881a85fb2c7417e8b10863b0d640098b40861331c459a42fd85fa2bea08fc11f14d90c0e281864285fb1c5457340638b72018a17cccbd00da52b2171d3770cc90b6e17182db26050ba62cc8a2885c753942f2832c85bb0c6c66442db8b321bbc40f82db0c1e0dd216dc6ef09e2207c0f48750856f004c42742b385020ea2154ca8f0725047e08f8b92854b09d410c42a38f7e0a6214dcd91010e3d8c0d9429980260f3214ac6db0201023e27f808e846b00a400e823481eb52fc07a427380fe0b1a138cf951af63932136c5c50b8e0132132c03718e908860fc826c841b1ebc4bf40bfa06202fc11040c587360832038c0c5108a01c212bcd490ff903ce0798613009509161228372849f22f47f189bc848f381473c891484571ab445e84051069086637c8e1307d22812103c5030c2107f61318a6b0b5507ce00992bc83d3207c30b836303e253fc3fb906b060641c42234101802604020f1c0131902305a0e5c4b51e2104f63c8813c81eb03d459641c792721a9a0dcc4c713c104ee09d91b513c906d66f5856f2355068e37b862f03fa016a0cad44d1e0e185a0c9cbd118a105f6063902482f7032c0638e7482c3004c0054159802600da0aac0130e55050e1598203046904fe46286e7193e12c443680dd0e263c1451c8029003a04fc1718e09050a08d41e0804d074a307a09ac5791f7d04ce36d8b8c825f1bfc509412b87461e64317885704fa491421a8e391c2237b4a808ed71631047e10d8ac881ef086c85440eb8b1e026a074c0ab01520f1a072c1630699037e143817113b5025618f8f568107130c426405d8f2a4bd2029c95f11fa54542934047942a315a020d50d182d00c637b8633045619a2009c0310026313402387df0081011e01880130de60c1c02087bd0266020c2c5935111a6098402e8883045a46fc71d80eb012a2f5c40091a080270104023803101be022406f80530082004c04180e526a2234c0be8c33184a29bc5f8805d03b230042bd8c3c81cb010404180df00a600c400984f703d24d44469817d0a9a30bc6128c0101fe07643cf857b105e180427d88c081bf00c402081e302661bdc11781af0b1640ac1308095278d01763838429103501060188041189a017401880df011308bc04440df806201041838013184a03945f8949501d228440dc8fb90612037c12f40e98026010402e8c0f0f42014c2bc87c712d21e3c78f8bcd1f7230c2072c041158a00c202ec0e500ba0102072c0411cb2072a044d4570059010601880890082005407440a5903206ec08f40898062010437b8015045e16740ac846d23263a4c0d7802d07ce51c4130902b02560bdc9e280950ae6310460b93d701110256561814d038e04340f940899d4a48fc1de8b5d00b225144af895111fa45b46538cab1932314437f8a6880b304bc9338ad6808300c402081e901d101062ce8041002630cc6078c25186a2fc460d84cd00a6271202bc7d50c05010601885e3006207a437c801300820e9c0429371181e30bc61287a503c6014c02c83771801010601881e90b3a004c2a68353181e30bc3d28c3500a6284402c8c0109fa20bc0818ae28063010409980310b0e28342c480310082011e0998587141a137440c8056808300c40208599065a538404a94950616221a020c04118ca00c4023808901ee03a2044c0410062166402380530026303c5f887a10112126c0f68c0102a215dc27e85bd0e35022602387a100262fc4093803100a628442e08089180218dc60d40418062171407280a50081011e09a81431e16050c018813502c2011a0a1c1350f32050c3dd824f1ebe18b4345414381d200c209ac0310026166c61a41058faa174c47340678aea174c10c40398c52208a018c0390062004c612805d8dde0be45fa403980721e6402e80830266234c2c5935102fa3a9c0c9405d807205640ee805d007200c40ac8059162a03dc1038053036a068c5e7817b113100e60188013184900c602e8067292a205c08286b714b639dc05d853b0d6e525452d8e770286205c02980131f723e5486188a517e24c8412f8261007230bc9b285b9048e08540be857b0f3e2f3c018410580ce205ca4a87b7026a019c02e80131f72049c4f88f61163e303c082857904ad019e03381550f32020c099885b11a6162c9a881939e120984118827312f6378c21486131fc6112438591e682ab019c02e8013150a00e4041813310b6234c2c593511bd215ec1428f090d0a3294710406780ba019c07b806702aa3d240ee415580ce017402981551e9201640da817b034606545e7889880cf0174029878f0026) (q (ReplayFast.packedGroup 6 0x3143ce829f0ba6402c2a4854b01ce105c028841b01421eac0ee923f0f3a205ca599393020e3be2050c46908e21eac3d98c3b018a07743ce810b080e0282085c79d13861a62050ccad194232ac050864306c207e410f828a80cf1dfca7940218efe1bac86280210dd61eac3da8c8f08e21ecc61d80c503ba48fc3db879d0efe019c5cb8ce9173e333467a8ce1062218943ea85d30c224b6434c819d121e240448483e70896402c732854b0d8e054c64e811d100a1c94393820b19b2075a033c0210f562e5c65640218f5630243d587b503c61e743d587b7247e077406287b3187611c43da8c8f00421bac238877f218a1eac1da40218c4a1b6c010829f07ce1f54033810b0ba6107c23a89fb083245cc22581b888eb189418892d90c8617dc48083371cc9042e3ea8b8b0c224b6448789010a46023c51f40678faa019c5c58aa90622042a033c7d50d3a1b6c375841f00be273c9c98066804300848b644718f562baa0c9c03d016604ea062c7ab018a064a237c7ab066503163da87ab018a1edc34a41938f6a01043d58c2c831306240c9446b99460dca232c6dd0e6d113e5618a62832b170c2c881951cb50cf605b833c87b3203c261880c85970f645cd4145828a0c1c1178a4884e30e8c37b881728e21e1c3bf810904e2203c1e084231af6113c06b822f059509c61d186f70452205c716827088c30c640e78dfc88af205c3a9880d1f12202a229c7d51ad902361d2808c886b3d1c0f9442d8bde1234a354237954608dc55c440b8212205c05d8d6b0ea60b9c4064401839e0e4a0e5c8170e960374406880b05ce072a00bc401103618cc33180170cc9042640b871d1f6604221fcc713276e18bc40b91711e0e51a21f9c7b9216e10c485a942a87d71e64479428b85160fca1e6c5e9048d07f62da88b31216055c0fe9252866b520c3f8889083ef07dc89443018db20c4c6364229902e1c7c1808752841b08a4374862f076e2dcca79820c853f3d1c1bb429789f614ca149c293052e0a7c6ba42939abe0a4c6b043298cda1a9a176c2ed1c163db218cc4b519ad0b3662d82db27ad0b061f38cb283af31c440381d6834708bc0d1429d8f7e07ca0afc6eb08b2057c363428b931e0a2c009836713290a2e7a389b4843b16bc3ea8328842f37b413e8323071e0f04184413f80263b4a045c27d0dda25cc40086ca8007000c3df8013001600dc13d83330116078c79381dd03e626e42bd83c7172e0ddc15186db027e25c495b820f90be055209fc7d500261efc0058f2703e615ec4808913231a21fc04783e7216e0f343e08a4c81171efc199801304f600dc00585390f4215e43e3896912e223ec4868923151207740f9916d137213f41f383c70dd6288c1bb400380060cd43df801304f6002c09f81f31e4e078c1078579078e16e4045420f8026002c3df8335000609ec09f937103e504fe2db857b0115000e19a87bf002600dc13d813f072e083c1e687210c6a085c0018377089604d49bf81e2842f004c00587bf042d083e3df813f072e09ec009800b066a083c10bc3c7137213340f98f2703c627141bb420f8026002c3df937103ba07cc312879f0f7e04fc1cb827b0026002c01b83350dc61e3c2bd87c7041e25a44b78971043a085c720882d12460fac1458e4f0faa0dda145c3e7121a1bac234828d0fba1af414e898f13162b7c39f87430a1650dc38184cf0a9e256c2eb8318827f004c01b828d172e004c09f803684f7004c01b87bf0d3e1a8c1e6827f0531096e2e686eb1c8e126404082ce84071bc47f841c3820207061da8b2c82eb404c1654149a536002c53740fd90ee052407e91d51e4e007c3fb8175059a043c2ea886914ea096a0bac0fd18ba05d421680fd0afa44341838f9c82eb03f40e0414981fa15fc886850d02ea05244a3417581fa15fc43341738016040207ec50d095e44341fc80fd0292461401541498dda18f413d845281fb03f40a4850d0f361ed47bc825c81fb0fe42868fcd07f213bc0a482c107f214342578f270afe443400f87f70a5a27dc205812d02e6334407e41738fee401414580ab091503f6096801f0a1a12bc886857f1c1e03f463d8ea90595052616083f9081214342578f270afe007c3cd81491c1e384435d8203215e28020a4c3f90a1a12bc2bf879b02923c94015881b025a05320a4cf270afe05d4096810f279605cc0e1814885830b041fc918510d10b06793910d0afe0fe4204850d095e004c3cd8457085a10c421a80e920a6156417382ed058110d63da83c1086a05c422d44579e4e15fc3da83f90a1a12bc2b6812d0d76115c22dc02b1c2251da22bc7b50a1a15fc2b3880314823c9c88680130f36312c0748e971091080e101802a88170b34205802a88a72dac364444f902e3932102cbaf27ae08ac5f1405f873a017a101c205040631dc7a244418faa28f221fc3e706a110d601280190c7e3912219c5ad0a5e07721cfc39f012d10ae7018880881f1edc8e0429b8b9223c422b840f0dea045c14d44218f6e0e8c69783bd19e248640e78631101910460358476880f27cc64d949c880b1a8c61d41ff82d610d41a481ff0dd638e440086c880bf189402f43f1874e26ba0cdc5c703350f96317920e86c31e441b040bf8b662bc2017c02f017d09ce1d38272826b1e8409a40f78dc603da1eec5bd10a90f5e0098c8086a7) (ReplayFast.packedGroup 6 0xf14023937d00c60134151406380c616c414e40638f7e07cc03e80672a4a1f5400980370f7e022403186a105a20552044c013006e092c14a4067802600dc023881900762f7c033407d8f420f5a033c5c71635018e3df88990aee078a029c7990dd2018a026c0470076004ca8585c7103200dc0c38713036e1b9c5cb880b147217ac738824703de03a446e83a51b91011e023801300160f8c0804047808e206401d804d002600dc005810105b61ba431783eb092608341db81f117be337422a40478026011a01dc7770f6e008440c80b100fa00ec028804780160224080403b80fa008401d80670162011c3db87b30f6a1eac3bb809705b61ba41cb8a4f02aa1a84029839529d62a8204bc07d004200ec03380b1008e1edc3d987b50f56025c062881d00a6049c56c811115b9025e20694be80fb1eac01d8aea80cf00ec2388777004202c457683950dd6171401d804710321edc3d987b50f561dfc033807d0e2613ac363820308b22b8c00581ed0c3a39da03ec39701ea0a54029c1e3078a15dc3ea85b10bf900ee01d806700a500ee3bb802100a600ec40c87b700fa3c0c085407d8eee008405880530076011c40c87b70f661ed43d5879d0766002c1a4815503c60d9c13d8b0109fa298459d86e300f9014e01d80470f6a041c029803b0162008440c87b70eee025c028810b80160eca04bc05300760ecc3db80210076025c085811d0eee002c11d952506ce331c13d8fea812f02c408e86e700a600ec02380210eee0854136804d169e38941ca81b9020209ec1e38b01012d0476029803b008e1eac08e41b996b616f42d8821b15210476080827b0532076c1e3410b86ce2962029c03b0162011c01088190f5648fc3db87b50f3a1ddc16d86e900a6066c031952502160d9c52c8a35167a377c5a3410b8076011c3da810680a700ec01082db0162011c3db87b5053e1f5427f8053020f15dc1eb40539d260d9c51a841f13cd00ee058803b23961eac0108107225e02c401d86e905b61ed46478047247e1ddc1178a37076e083414f83e700c61f5409d8052820f019c01dc0b100761034010403b8f561edc5aa804700420a7c3d587b5191e1ecc61d80b110321e743bf8777020e171457684e50b32274c5188467067a00ea083c31113962fe40e187d5068e1a7462040b18f6e00dc05880210f561ed464787b3008e48fc3ce810b15d600dc61a80370e5e2ebc61d80a126b61a7408e831110b20f9c1f68239020e31f208ec03716a9042e3d587b7006e3104062c0210f661ed419640b180420b6c3d582990f564d6c05880c502162bac01087ab0f6a323c3d98c3b0f6e04742368a6c823b18a491f879d062223244a0910108961572085c7ab08da2ae2062c7ab187e1eac010912f01621ed464787b3187648fc3db879d059a4d6c0628b55020f18a49ad83111192250463a9100818b1bfc40c8b1d14be2bec0cd83452536364a058c7ab15d61eac3db8b55073a1eac3da8c8f0f6630ec91f8311018a44bc0588c3e818b00843da8ab080c70e94a7540518b8e0fc201dcc7101763a3c13b82b280431eac0f98021000604043d587b3018a0084083805112d200ec3db803703ba1dfc0318ae102160f1c36e8be506d1042e01b811d02162b6208ec6a128e20df2085cbe514b9018e01d80210f561ecc062810700a225a447d81dd0f6a042c290852307ce040c59f87ab0f6601443db8367078e26440318b4a821713f41eb41078042000c3db80370f56041c080403b8042000c08080210f6e00ec01b87ab020f0fe414c403b8f6e008401b86eb000603140ee87ab247e1ecc3da846f00a225a44b8896b11f62434491803b195e0a5429083e7053e114c6078a2314dd00ee3d587b3018a0084028896911f600ec1f38105a31a0f12028d29502a900ee23787b7004200dc23486ab000603140ee87b50f3a2cfc3e3896911f624341eb94ed22da00ec02889c51da2132c1fa4051878a0082023c7ab03e5008623887ab0f6630ec06281dd247e1edc3da879d0efe323c01080511e2a32145bd8cb50faa0c4402385210d32240431286291982332c1fc8e93199a0874551404798b20f9c1f68cc1076e45c48c980471996064c7dd405180421eac3da8c8f0f6630ec06281dd0f6e1dfc0288b7117162e0c5b285d3020a148447c88fb1216247c76880bf23be112c5ce88c5173d04161f383ed17260edc8b88b9d11ea2e7a028c29f0f561ecc61d81050c4a0144238831100421ed464780c503ba48fc3ce85d30882067448e81070bfe240c620410788961eac4628c74820b1eac0f9829f0f5630d43d5847100a20c4401087b5191e03140ee923f020e1eac3d98c3b0efe51c40c9933702161bbc7dd8c7d020a33f2085c7ab0efe51c40c994f70cc5041e3d5847100a2174c3ea831100421ed464787b3187603140ee87b70f3a1ba41db92ed07ce0fec42386991eb60d8c33c866f1d45014623880210f561ed464787b3187603140ee879d0efe2ffc6698c6b00a218943148ce319ce1eac0108c6b07f233a436e8cd317fe11c40628e93076e2aa41f3898480a31f54188869907ce0fb46719171076e33a467386ff25f100863d587b503c630b43d587b31876008403380a10f6e01445aa40a18c4a18a4679405188e21eac010935b247e1ed464792d91212184449f8921121e0c4403387b31876))) (q (ReplayFast.packedGroup 6 0x4c03487990eee1fa40248437019a34440628029004e08d4146809f06e6097a04fc4371a2201a46c180c9087a409412f930d106e20e412684b710f2228c076817719b2027c6aa40cd8092037421b80690f321ddc3cd80d71a163454070866d087a512412f930d216a346c46b88d9049a12dca15887911460a34073908901da05dc66c8d09019a027e84b809f03bd039e3cb879b03e6139428983330aea078a070c01300d2097c10080c681af004c03487770fd20314014825f06e601a43cc80e104be10f40628235051a0f24013804901ba10dc3f9866d049a4c3425b80ed02ee25dc07380d71d5e13e2076c79b2a0e113c43a814c81cf01a46998d39019212947e340e187ee0316024801300d21e643fa87970f361fc420a843d08d2121427484e509b2097c100942b051a0b1c4348841018a3b4c17682e1025234f42898d351a561f141a18c2081bb1e643cd83d508fa1052023c3e70f321e5c02380dd0386139419980030f2e1e6c0f9879903860a64034825f040203846e2869d187642dc98681e3087615d46e040e18f2e1e6c0f98299002601a406390b7261a078c21d85751b161ccc6df40c78eee1fa41b9404780d2097c06384b707ce131c3cc87790eee1df43f487970f361e343f8877b04020bcc02380d723da02ec15a950101c21b340168445085a2ebc02c8b5d0ae60a7c0f981e30b621664175833281c311fc06e404785e6080406384b70dfa1e64070844b01ce01141f387f30f321fd43cb879b0026094c59781c3154211142cc81dd200651cc02340e780d21df43fa87e90fe20b1c8e18121058a384c06ec7990f2e1e6c06e40e187ce1fcc3cc87970f361fc424b80dd838607cc1f682b6818f01a412f820100263a6a062cd211082350a034c0c50eee1fa406380ed0f3600b4063806901ba1de43f894b481bb1fa43bb883c80d3031c3bb87e900d212f425d880a80d3031c05680b90f2e037448d84b509860c34986828d187601a49868d211b7237146d98da90cbe19ec4188d711fca095409f8d65044235fa034c7990f2e01a461a40dd820a15cc06280c701ba02dc083844307ce131406287f1062a1e643cb8c3b01421e6c647935b03ba2ebc14f80e101ce01a4119917480d31e5c03440e18f2e30ec3cc8dc3002603d4384839b1fee1a64620832f01c230d2083c7770fd2041a082c0c5018e02dc3bb87e901d204142238107801a202a082c7770fd203b62178427069903a625a861e81bb02dc05680b909be16644438b871305031e06385991c3e1c143f987e901ba3b0c75440dd8eee1fa40cf8a0f1019031e3cb80c706661e5c06281e30ba60a7a06ac7970531031e3cb879901da1e5c0638e771d521e6c0ee80c50f321ddc3f493930e5a10ac07482e7033e037406a81e303e60ccc14c84fd0aea041440481071a0a34043988d06820f1e5c3cd81f30fe61e343f888e71fee0b0415b41058aea1e346818d1f1aba35044ce88e7030600ba074c0c70eee1fa406285f1101d031e00980c681cf1e643cb8b951981031e3bb87e9085603143bb877d0fea1fa43cb879b018e039c082802d101e074c7168a29028e01642b98953053e03fc3cb879b191e07743cc81e3038607cc199928b0a4623e448281071a1a365c0bd8d5302fa127441d84ab153223dc074410796aa0d0c7bf41058eee1fa42c640e78f36077406287770fd21e5c26381e303e60ccc2c6857509fa1ddc3f485ff123e23ec29180ff028e074c40740c7835a02a405a83d103aa07340e881470ae603fc082843b087a1e643cb879b0f1a078c0e181f306660ddc27e8e650ba61f544808d1f1b8635746a68d511b4e367c06380e70a8e19147ef833f12b104160ea879b03ba1e643cb878d03c6070c0f9833306ee13f49458e650006174c3ea89011a3e36dc065865f093a0f0441d805911ee25e454c80e98db6134a071c7971519031606280e3018a1de43bd937f04ce4fa409884c320a1038e3bd86b4818b1e5c0808c3b01d21fcc3cc879b1f1607740e182990c4a041436d8d050b1636fca4b80c501c63aa412e9393042a2722082c797020230ec074869d053104063cd802c81db000c0e140e98b160314a4b8e7681c71e5ca4b82e5018a414475484471e12053c7998d5906650316a4f93b88113189c198406389fa1842023ca97005b056401680890f7e011c1fc8063066607cc14c81550af64a545f2896911f615ec08240638076018c0ac8721250e06d2044c01302e500b60098037005a011c00186ad0201019e1908bbe805b004c01b80630dd200b401381ae805b00ec0238013006e019c0018089005a03141d28f4500c61e64317823101c61ba43478fe31c220f04077878b25821fb41f085d9116e1c9463880e901aa265a074ccd9034100b60238003005a0402071c0b917be1c9ca0987eb1471020604085cd0dd605a40b583a500920ff46b48497270238ac6389413077e038c3c3897c818b004c01b806702d6018c37481ae816301ec37582cf09d2430204bc5cd0dd605ac1d281ff05060e24165802a811300dc568810080fb09f41d286ed01120b2445c8305045a01f2044c3a500f201fc03ec21702d605a4184406780ce03b40314067808e000c0808013006e08348e54063808e01360018100808f004c01d8047009a00dc37685c7103207b458d85f901721c9c13b8a38809b) (q (ReplayFast.packedGroup 6 0x1c5c51c402d8e26115a005ca9304b5000e00980030f7e070c01b86970059000e0938013000600dc005881900a104c60898a04825705a40b58085074e1be487f8175054904a640c9146822f07b42cc85c7238a045c17487ef29f9049e0b081290f7e049c0f941298a3200b2093c3650005048e18b8af4824316c414f411d83da171c9be85990026274c8e2411783da171c24981131452053ca0d81231ce613948d141118faa140ca6f87a51eb9043e27f85b7057500e67bd880f101a30ec2e886fd0071042e15882ad013d041e2f583cc820b0e8c35441019e8e078a003c007059503be003846a812f001c04b4051800e0142076c0070655039600380e4812b001c04a40eb800e26ba073c00715f9038e003821081c3001c89d40dd800e27b206dc00729d50156003805481af001c21c40d5800e428a065c007037d032600382d6818f001c48b40af800e53ea04fc0072135026e0038e448117001c1c04073800e3c0a038c00727d501a600380ee80c3001c634404f800e3c02026c0071ef1011e0038162807f001c3fe4025800e1e2a008c0110b261f3c890401182da4dc4008829f0026100c2e4910d0b2a013c29780ff09f6009436886f50df21bac0ac928d05be1f443ea897912c61f9c4af8913116622b401f804d008e018419c83110639018608f821b0c8e18445514047814e0594023811f0f522a8a026cae113ca2b5c9fd8b10808f257c4958963014e059408f8ab906220dd201fccf3165a29145ee8341155d0096012859502da1a1c026402595d600942ca80470d0e00fa023c04f0b2a4dc4009910d14ce2aca01fc5c9080616542978025009e4dc4008879502da4a3408b81b308960b7c27d829f221a1cb419989a50063174c0f1402588060bbc0b68013221a00c40268aeb004a311c5aa4025802205b420182ef006201345d9829f00224dc40b6804f05de100c018804d03864a3444f85c90b2a14bc27d88f1021e1f54189818510d20a641bc85f7187500469b88007053e004c2e4910d00c2011c00180370dd600446bc812b195227b40458025160e112c5c2813516e900460098047006e00fc3f7801105dd00fe0098047006e165437584030b9214bc3c0878917be00fc37d8cb30782203440786c323de0e4a01fc5c9080614bc288878501361bac886803f20be0574390861880c3001c20185c90b1e03ac0d28aed1032278c1d1836a808f018402383e50385011e0308595008e0702030c4030b921654027852f11e21e043c4836f00e201a40308f811b221fac3fc8ee104a2218c1868f4f04b101c62e484030b2a14bc3c0878502da4a34478804f06de04ec27d8117021e1e44320829f0dd606cc18f815d08961fbc389872d00c2269463885d10782203a034c0232115018620184e90891011e53b829a806b1c4c803403391360b42017c1030672085464381f513b9009619d81728023009414183212262019a003c00700d2097a003c79b000e004427881dd09ce01a43cc87790eee1fd43f487970fe2004c016802f0c120dcc7698c3b0036080435782c31c92027c5368a9f15362abc52f8ab9188a0c441f687d3046d00be003801109ea00bc3bb87e90ef610b41048f94805f01a412f802f097e001c03487e90fe21d6c27a8753006a00cc3bb877d05e63e541ef835f1dbd00d617a8f10806700bc0e980070eee1fc427a840a805f004c00380690fd21fc4130875304be44a4a174011800e01a4a61400780d2097c008800700263b4c01980690fea1fc4161802f0f321fa43cb81c301c6002c23380028067004400380131da61e5c3bb87e9020230ec122803300d21fcc3bb8d6119fe357c1488b1b0f3607743cc87970f1a0a6409981c280671e643cb80468023004c10080c7000f01846908069005e52dc008828d019201846dc80331b8a1a346d484430cda4094418883311a220fca2489651b660f24003848100e6350a019c2d50e6a02bc17d401184920324030802f0fe61e643fa87e90f2e1e6c3f880d500221a346dc8dc505aa128c39a80331aca50ac8f68045006a36846a1849904ae45ac239807105460be2019c0330f2e1cd41cb82d50f321e6c8b5821b005a33d2008c069005e0354a5b82490192018433687991b7236a49868443093e1bf41f3942b09ae359401985a3106220cc468887b289236cc24080cb1afe004485089c7044503560308d20819b0a8c9a340c980c201a46c6406181aa01a4030802f1b0e1cc46c7868d0191032e3618f4e819300bc03480611a16361c2218d83093e032c3368fc7204a0f2400383cf1066361441f84811a6601ce03487990f360924130942b2a120a34234807280c319b401780690f321e6c06494b7019a1ccc39d8dbb0d1a3694221824904c250ac1468061106220cc468883f289236b41ea84812a12257469d40cd819219b403082a3038e20e2064c02f1a321cec06a40c58d3a101204fc069052634cc696828f1a6100be017806904c1012606d8e0a808f084c61a402f808e012410a809f005e004c03487770fd2097c1228996805f366468780691b020324812883111a21e643cb879b0cda42dca248da1088a366c2b9859903ba1afc1998299038607cc0f18d37153a1ce40178841074204e204fc0470092343c0348d810192409441c8939002610eca57825f1b3a080474d87c51b461ccc19480c68093) (ReplayFast.packedGroup 6 0x30411e87d1032600d40aa8783053e094456782b6804700d438e84c88037205c016802302121d6c2158817005a008c3ad830b006a025400d8789009a0c8c1908003075e02cc12e8045028e26b42054045808a08f48df4023902e1f2c40b802d075e006c1908fc10ff2038c01a80950f1201342cb8023006a265a011c02d075e0304378803502aa0c2c3a38e77013a12ec25f829f01be3a5200dc02d075e006c01a80030166008c04387f913b60a1c0614087805a0ebc00d8fc1102e04243ad830b1cee02741e08400804700b41d7801b1f82165c00188170dde08f4726830b013a084c23083928037006c37792ec8037165c04a8035132e165c0168035102e0c2c04e89eb01ca008c014801b08863e8420a4023813a006c001802d075e02cc04380290046205c37884950b921d4408481250426022a04ec8171016203c1e08d6a811700a400d838b0116383a04ac7b7102e0ef41ec802d075e48641dd9147000602cc0768e77114900b6009802d014200d440b8ed3019e02542cb83730642032c05a80b907822d0c04e40b9806a4654a91840a816b000c0598035102e1fe407180c30721025601680a1019e00d476988170f0602543fc80e307160efc7ca40958142033c01a8783102e06c48ca8f95078202740e788110e960982016c0a1006a0e8c01687830f6e0e641f7402d816a1bcc11483a3014200d40168457012a1d2c7699195058502d63798229014200d40018817131a00ec0848457016a2d5c1ab8013285d02d601d842101dd028601a8003102e02e45ab83c1016a3b141d1827101ba35dc4c68169061e1e0c18d813d071e203413186fd1e8e030414f87d502aa070c050839b03f249048fb40dd816a0e8c05c83c101ce03743a581cb20021e0c71640dd81ba205c1d186f30bb6000c1e08ec5012a16b413880a9006a1d4c33586fd04c603ec34d80f881f71bf401a8805111e03e60aa80c10fa202840a482030eb9039e00180b9078202d406e8817007620343a590c30b9d02d612f80b9078202a405a874d0e96115c800878306320e4c073886304b9039e05c83c10e9640043a684570f0638b43fd80a9016a0c641c98003004208f43c0828302de0972071c3c1016a3d640e791da8173000c7ca80b90e3e165c1df87b50be24002061c1711dae03e406140df889a0ada061c63f004901360268372806f3d1c061803701821c4c373881701be038c073877f0d5e1b1c07d80291e0a508c22f8757212a02dc74b40fb80060a147a880fb2129037e01b8b970181030e01b84ed018100de01b80c30db20592061c175037205f406f8037006a055402c8003102e1cbc0b283130fa218a413481c10186077401d8af48187070c10d87a706261f4431487d3053e030c7aa892b12960d6407b80ff07ce165414b40c3843609a41898897116a24fc305873d18de36ac8fb88430186056c1d6874881bf06e401b803502aa18a435580590006205c11e81dd007648fc06f817b0272082c09140df847a059401a8155247e00ec00181dd0c52205c18040378d5605140e1881700b21bcc18390c3006e1d4c37e86ab04ca400a069c31306220582067c0351da6205c357877f0c7a0dca065c0350dde4bb432e40378006205c0ee853d03a100d638c80351ef607dc50482f104bd00d613f82a125d637ec38c8f7b225238046e881f70006205c34887870c7239dc25f8cd51d2e110c22380b301be16548444003881a000c2cc80ca8007166c15b8035053e166c06080370d4a07e440b803b019e202c001950b09e2181c3aa82e71d5d033e2cd829f018200dc01d88170d4a07e4001880909e2166406940378b8600dc38f94290b1e201406740379a26170c2cd82db03861b8414f85b308d21f543e889a10dce1bcc060862703ae50a42e889791dfe244c27d87730a060834359813e806b11a440b8035006e042c2c7803a806b1c4c0c386e708d2060401d80351786041c18588dc83031c4c3738469102e06f40c08035101a0dfc07341818dce11a440b87130bb21dfc0ca86c682171b9c38985d9006e1dfc01d86af0d8e170c72d810b269d00de11286811656542c01b40d383d2202a065c55b01963b9c0c0841d0332034a06ac6f901a908760d6821b0365085e191832484270f04010840a80731c540f14003800600e2050c003014108460018c208083000c02041938006064a102c0030409047e001811e841b000c17e405980060162105c003166d00f6001803c8277000c09d4209800652ea101c00318b508060018a2483ff000c42541f98006323a0fac003146d07c6001872c83df000c46f41df800654520edc0032469075e001939283ab000c91b41d3800644d20e8c00318c50736001929a838f000c8da41c1800626c20dfc003199906ee0018b108373000c5d941b7800631420dac00316c906ce0018a9a835b000c57d41a5800631620cfc00318fd06160018c6a8307000c523417d80062baa0bdc003159105d60018b5482e7000c55d416d80062aa20b2c0031519058e0018ce882c3000c5a0415980062e7a0a7c003143104fe0018aa28273000c52f412980062792082c79510c20f9c01740c1800630fa04ac7b7077a03041dd8f7b0636454413891ef012a05c2064c3bd025206ec40c831b0f6e454408282dd1dae032475a4135842a321a093d2ed15f23ef201bc6ed04ee)))) (q (q (ReplayFast.packedGroup 6 0x961d280db001a077400380190faa48fc4bc89130b56054c1c689a50ba2002c01d80b30506504c0028013004a1fb440586fd0d8200dc171809b007f0ccc7688100806f1f544b0882d12c605540e18035806a00a60bf8174804b036c0ee80190faa48fc4bc89130b56054c769801b007e20046f58143004a2c8415c402580560434960400b801a00ec0028007074a036c05982832826006c8e186c51026202c1e083830fda0384012845f1e0a02940058a930885009622c80bb00f633640d3400b9e5a01a49604005874a036c00681dd247e00ec00380b30036520c45b81d7089600a40f8829f003226942e880051d3e0e0c0704005800e003414f8019074a036c05981d7003600a40f8923f03ba22dc2259483007600dc2e6800505061c8431a83a5001638440ae808d004a108c0f58eda803313fc0f9400b803200143ea8979122626942d585d102a63a7c15c8049001500de2a9845e8053001c1d280db01661c8445b8635001a00ec8d580a507b64a1c22f400d800e0e9406d80b30036003445b8fdb0896001c14f87d503ae07c43e8802915c216bc4bc89131da23c9c0dd4029800e07c4225829f07861f542d7897912263b447938100801f001c0b2400d800e05941d280db02fa004c00681c3000e1a5c059400d82aa001c14f81d700361b8c10d8f27001a16bc1e1400d8c4a1e543ea804d12c6056422081be800f004c006800f0df202142e680730ffe00a40b58387070a15c400388688053003c1d285cd010a06a400683c1077e0434089845b00520862007c11d00fa05f400d8037001e0a7c0e1804b856e1f4c3c8844d05320ccc21a84ff07da253c81e88eb125623f48dc833707b9003e01b81c300fa189c0be879101fa0a7c0f1808f056e1134281817506660c443d485d3033900361d2800d00960ac406d826304ea0abc13c800f00f201fc04185d1003600dc0e1808700f9020e2e8807d02fa00dc0e180fd01920a7a03cc00d04c609d413c804b05620aac157800f00360e9406d8037038601f436a86ab02fa1e0c3d987b500760e340aa81e1053e01e406580b480ff0034131827504f2012c15882af001e203c03f8812801f006c17b8037038601f431386d5002200ec00788130dfa1ae449e829912a21cfc3a080c5098e0c1439483e9026e2812007c07301063b54007816b1bfe04c2041c0d901e5012e006827904ea01f4355804b0df2021413580c30f6a037404185ed012227aa06ec5cd010a1be413c83a51daa35a41c480070d1d0246309809117764302061c3a501aa09d403e86ab0186020c07981c926dd020e0418140818704ac76a408384ea04ac1d2838d0f06204c0f28e2e809701f40be80370386012c04180c3053e02d600d80dd10261ecc05a815481bb070c2e8811d0193189c3c8808f02ea0adc0808311089a1ea407840c3803603f482387750ba2021e14f82b7086a0fb40614083801a098c01b81c300fa189c36a817d0d72250c48980870eea1744041829e810f00dc0e1807d0c4e05f40ba82b702024be414f404b801a098c01b81c300fa189c36a817d0dfa1ae44a18913010e054c025829e817306d410381a4809705d415b92f90095021e03f8037038601f400686fd02fa0e941c68783101e174414f86d50c4e098c35c89431226020e0ba82b725f202fc064407f806e070c03e86d50c4e003413186fd0d72250c477817d0036206414f8333053205d415b84cd25f20d4408083ed01fa10d203cc819006e070c03e86d50c4e1ae44a1891302a60a7c19982b72016012e7a980c8801b00dc0e1807d0c4e1b543e986ab00360e94043838f071651840a98169053e0c3c3c1800d21fe012c3f587ed0a3a09cc163821510d201e42b2819125fa204c37e80cf1ae6055403f83e710a625b40ff8429018a0e6c0ed81fa80ff3acc493893b068a0ada006c3a507161e0c1c7829f02a600dc0e1807d0c4e00343f586f90097203c40685d10dfa480c15b400d874a0e2c3c1838f02d25184043800d05ca095475482530ae20b24394807f0aca064497e8812801b006c1d280db05ee0e2c3c38783061e0e3c14f8169006e070c03e86270daa1e4417f8ea9060a020c4098d73097a00340aa804b01720ada041c1530036174418c84bb010627ac0258155011e02e408881a480fb01f406040cf897a118a065c6fd018218a435c82990666250c15b80b911de113417b92310bc100de568827101820e9437b80db006e0a7a064c0c9086900de115833305320adc00a84cd02aa1bfc01b40c981fa0402061c44d053207cc15f8911066623b44a740b9816a0d1449e8951053229a419940b58dfe0a62038c6d1040a09c403840a5816e02b40c640a18366067c10e81ad073a004c08d83110369027622680c0812b1e44a3980c10c4e1f5409d802116fe258410e88ed06a1023e2d785b30309022e11380c881131e5496c4087874a085a02bc5af00ad01562d8808e809b1e44099404580320152001c003014900de1a2894311de10fc8c94035835a055400d8397038603d41ae81c504122624570402d802a0552011c7d30fd61bdc89381c30fa2055406286ff011100861008011086a16fc0a7401b8036004c01b401b8036205c01686f32409006e011801b00061654010402380361e040018021102e00b43da80230ea21fdc29887ab075e02cc37881d11ba2) (q (ReplayFast.packedGroup 6 0xf62bf8017077203f400893e907e603a4516401780be15fc01e94e90fee026400b403d8afe1434033852f053e1f54219858101fa00f43e881c302aa017c07f801103ea004c032896112be25044168f5500d2031405088a1018205f42c08011008d01a601e81c3019a0e5c9638158807b00f4012813a80cb07d43ea808f00c9019e1f3858102aa070c31287d101fa00440fa81d700ce1964495829f0faa023c229806880cf03f41f385810386004410e80cd06ba0a7a02fc58101fa00440fa857f0a1a0904718890703860f9c010829f0faa04ec02f815500cb18945bf8b590199017e2bf829f1c620f9c2c082410386143448380fd002207d421893e9098e0252027c7b302a900a60148058803b001c00280b3003a47041938450809300943748004802b05f414f87d5247e00ec18880490386017c06082b7086a113427f804f002a0552027c62924ee440200ac02b03be0adc0a787f722f218b400a904b07d6013a024c2b7053e07cc27f87d5005616b41f6804703be03041d886830c4e2404062808905a60402023c05f0fa2070c023802b039a16b415b80490666170c14f81df086a1f5427f927c80930adc015814f00be1f440e181cd0b5a1fdc032816504360a7c3ea80490146090c0aa4065806e0a6415b802b029e017c3e881c3008e07342d6896312c2257c485892d11fa01940dc806703be10d4732839f0202217c0624067853e03f49fd810080cb32a40aa8eb900c30854049405f808e00ac0e685ad009a053c15b817d06660a643ca80372396014c117816480a725848e588ed042a19cc5b180a2809b170c02687f70c5e00ac01d83eb029e077c15b81b9034632e4027c98102c901360be87f70c5e00ac2e1803b07d60a7c0f984ff029e055c0fe886b07a60764249404785321b7415b402b8b9a00ac01ac2b70dc2070c36e86e505323f2c0b2402b8b96171c14f80350056011c91f81f30faa0ccc08785730b5a258c48580bf01820afc22587f7003622dc14c815508ca01140ec81c3158606ba023c5cd056d00d62e880350b8e0a7c018c0310665010e37e8d7318e205541a280c0806b172c3f6803b0fee001401a819711a6231c15e40358b164d4415e89ad03ca052a015c7f7000a0162012c005053e001c0eb8035023a02cc3fb802b004a074c00781c30dc61e443ea81e312f2244c49180470232010c0ec83331c8615cc253404382321fdc3f583a5057206ac0a98169008601d4a6f853518e217441bd4047801e070c371800703ae1e4408e802503a61f544bc8923122602cc373803503c61fdc01583a5008e076415c815320160cca023c3331c86015c46d84cd031100d614f8007023a02cc373802503a6070c00781d71e4e07cc10786e30f221f544af892b006a011410e804c808b0fb41ae402b80a6001c08e80b3000a013c31a8025066a1ecc14180450056011ca394053800e047405980050fd6075c027802503a6003c0e186e30f221e0c4d987210ba22034708838307821b3c14f844b08ba26942f88f270031013e00d829902aa047401281d30386003c062817d00be00de3ea829e806b0e5c0ff80f6804b04740328004803b02a40f38169223100360bf81548017001c375931080130a7c02983bd081e18140604005853e003401d8007074a036c059801b000a07c40fa804f001220044018e571bd60a0c736800a80130e9406d80b30c5e01846bb838d0716504c141800902be19a405d808100f6025a004c3ff08261a3a002c007001a006400283a501b6077491f803b002602cc012844b005200d43c4878706421b1c36680af0dfa0e240338037003a173434780091526125a033c03500c30c8c0d74035800e0e9406d80b3006a0a0c01480250896003400c800503ba48fc009801b00ce0e3403786fd1002031c360804f006e0ccc03985d30202472c28a80611fb901ce91f87d503ba0a6421a82b7021e11948e585730aea078c0ec8231024d01be3ea8155003637ac0e1804982ca0a64024817c80cf1f54014800d247e0e9406d81dd12f2244c00380b3006a0a0c6bb80190076054c73685a70ba2204c4078c710fda019c03d8077012d019e1d280db06660e940038013001a48fc06d81dd000a00640148035007602cc1418e6d0faa25e448981530b4e174440986fd006e1b040b5900b0202472c0308fe2806b00a4012844b000e003400c87d5000a05541d280db03ba48fc00980b304de1b2c1c581c30dfa200406b896112c620b401a4029800e075a012c00703ae0094003800d00321f5400283a501b6077491f801301661aac4bc8963122616ac0a98067071e0e441aa878700de1b243928801009e117c0be815515aa00a40e14025800e075c0124027803605cc1ce8396804b001c00680190faa0e9406d81dd247e02cc4d289790ba2244c2d5815300160094013863b0d8e06bc00ec6fd003a009c00383a501b602cc141800d00321f54002815503ba48fc009801b038600dc0588c711aee0c3c87387a7023e01340ac4025801a48fc0038019074a036c0ee89a50ba21f544bc89130b56054c005803b282602cc012878707063844363880f0e4a1fb466c82b8804b003491f800700320e9406d81dd134a17443ea8979122616ac0a9800b12c600140aa801301660e34012804f10021b1c31181750ebe05f2034c16302da2b84024c21b0099) (ReplayFast.packedGroup 6 0x258c4bc890b120205d400780c1002a05941d3822b01aa070c199801700820a7c42f84ff0019005e02a829e802b001c004817d01a606e401d812102ea003c060879500521f5c4b0892d051a00540e193fd152a055200ac1b902fa048400480d3007605d400780c10d5a001a007c79500521f5c4b0889312c624ec4af80070056003c0b280d11fae0a2413481530756055400a81c30dea45e41278215021a0a9c03581a9111a059c3f781eb0e01005610d83711d7d003e00387d7074e1be411581c30c4e04bc0aa851300c60402004c0690dbe059436d81c30da63a4c060400782fa002400b81e3000e0adc000836d00b21f5c0348795069e244c14f84cd0b72002401a8057201607640a98015022a003a00ac007056e00041b680590fae01a43ca834f12260a7c9fd814e801f4ca420881a080130adc000817d062600d41b68059000e17cc3eb923f03ba258c459890b12be23f47aa8961128223b403484cd053e07cc27f800901fe040c007814f002a030400c903d1fee15cc2ba815103c607640f281eb08ca31c42e885a11bc21dd200cc3e707da008a00ac351089a3eec1f3803f216e0552004c4ff06b20ec41ee821507ce070c004805b0181003e003806900020db402c80350fae17cc91f81dd12f2248c14f800f0b16004c0f984cd12c223b401d94d1029a3d0c0ec812d08ca174415e87eb035e070c1f6804506a20302007c0130be600c410891de80130d4422683e707da440403281c2800f006c14c8009000e0ccc060800f03861f4400082b7053e16cc226836d00b21f5c358900312161bf437f904702aa2f4c2e88038801f0adc40c819b018200b414f844d004200041b680590fae00d437f9101128247744b081290ec20d2a004c007066605940be80c1053e2064000836d001200842d985b1031e06da004c29f10320004134803523ba01744a083ab00123bcc15b40098dfa1bfc027880c800f0ccc00380090002070c14f80130fae0db40b2803302aa05f4189805f04360c0c0f14009800e1f440e18333053e206400980010fae00d4028802103de05f4189867f001205541cd8d2903c5001e003862f28e20592003c333002600041b6828d009a001c1d48f8b022d002600d801f008e03aa003c819009a261a000c29f02fa00040a780070ba206e402480c1001e0e740338795056e3bfc24d8018800f06e40248015037200143f5921900920304007839d0f2a0024003802f006e00d437f8629003a25844af8941068a02e200ec1b900ce16cc2d8849b036d00260008007037200bc01a801b004e067c1cb81bf030616cc3ca85030092019c01280090182056477f83110ba23eec00ac1550f660072000c013000e071c0dc802f006e00d4000804302fa01a402581650b6a25e448988ef12be0adc080817506a600542818057201618440e1817904361914053404b899a0ada021c79502f900060be817506660adc0218061000e071c01a80370b6a1e544bc8913103206e4017801b0002170c2c889d309520a640f18a0d0a06012c05d8155077e014c408815320f5000601b8795006a001c0e385b50fce22b44bc886f0001010e01b8795006a001c0e385b50fce22b44bc886f008600061888177000e05940f981df0b320002021c5b5006a00dc00381b9005e071c3ca82b712c225042e1859113a612a4506804280c300dc3ca8035000e071c2da89611282206405680b70bd201844058043056d018600381c7006a00dc3ca897910de20643c0803b27b64f9c07f81d902ca062c03682b680a70efc0298c7105e6033c24380c080a70efc40882a90ba20a0447a80c0809720643d9823f1ae602ec1df880c80470edc0e1401580a60274339400780c206e40608015002e01a40f18035056e0a7c003817d03aa1e5401087d312c225044bc8913002e0e8c22680710e2a00fc37e85d10046262200ac29f0182005406f817d006a012c0e182b7000e0ccc0be879503aa01bc0f9800700421f4c0be879512f223bc8c983e706a217d4646406f80421f4c4bc8913057e10d2025c01b00950056003817d03aa1e540608035002a1bdc0e182b7089a00846e3881900760084823880b03b6375200ac01b000e022c1d180c1006a027c037801480e311344e0807080df1134003817d03aa00843ca87d312f22584489894100de1bf48018071868a00b40e1406f903200ec823880b03b62d8200ac01b033e00540da406180361bb40dc817d07460184023809e80c31bb40028ca90346070c03480c500c101a600d8298808b1f541f68045207a23340aa4061838632a40aa862502fa075401082270fa200d400d8299056e0ccc266806912c201bc17b835b12a201847f0406f84fa0e8c37686ab051a19ac45c90f1015602f428b91951b1235bc4458d7c80d324b4416865511ca1d0a033c049000e02ca017c17d002e07cc0178025000a003c1ce8795009202cc3fb829f01821f4c37a87eb00e216c44bc89130b0e07b430d85d1017e0ada032cc8702a900be00d829900260192000c13b0672086c0e182b70aaa01b4414802f00020764561950680cb05d40b2817d0622053c00b81f30dbe017c09d879502060ccc14f87d508a63d5419c82150436070c0829457056d017e39780171f1605d400ac5c5002900f60e183b723960f9c10a8d16802f006c689857f002e10c401e84090889))) (q (ReplayFast.packedGroup 3 0x8400487e712f222b448080030ede1dc431386290a4e0ce40e1815507ce04d2001c0c1001e48fc00487d3000200840e689791202257c0ef84350076000c0808005247e00040e6802102fa00244bc890112c6077c21a852707ce42dc0aa8de90ebe05d2001c17d000e03043e984fd1cca184419981751032171400182d91635003e91f80090fa6000401081cd12f224043f388ad12be05f40ef843503720c4c1ac8013042a05d400585271f760f9c0aa8c870386189c006c611216e0402005c435000b13fc14f4001802600341b6800500160002006c17d00360f2c0f9812102fa00ec00381b90fae034c01487950012) (q (ReplayFast.packedGroup 2 0x1a000c01b053200040108009000605f40ea8435029e077c00281650f2a004c0ba8311006e10947aa8339043600f2002c03702fa004c0ba83110002077c21a81d50f2a000c01080090fce258c4bc895f115a240419c800b0a4e0f9c74981c302fe192c0068154800700040ef817d086a073491f80c10fa6) (ReplayFast.packedGroup 0 0x7a380010022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40950 : (runProg 6 (evenMask 217) (s40950,get4 s40950 0) p40950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [46] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5951 := (m.poolC false [54] [57, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h84 h90 h96 h100 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40950 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3246 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z4972,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,(R (R Z5611 u32 32) u96 96),Z1746,Z1746⟩,⟨(R Z2477 u64 64),Z6888,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z291,Z3500,Z291,Z291⟩,⟨Z1064,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1064,Z1064⟩,⟨Z1957,Z5756,Z1957,Z1957⟩,⟨Z2637,Z7506,Z2637,Z2637⟩⟩,⟨⟨Z450,Z3713,Z450,Z450⟩,⟨Z1212,(R Z5375 u90 90),Z1212,Z1212⟩,⟨(R u57 Z2091 57),Z5935,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z2829⟩,⟨⟨Z658,Z3878,Z658,Z658⟩,⟨Z1481,(R Z5483 u109 109),Z1481,Z1481⟩,⟨Z2271,Z6502,Z2271,Z2271⟩,(R u121 Z2956 121)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3317,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z885 u20 20),Z5006,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1789 u36 36),(R (R (R Z5629 u32 32) u96 96) u109 109),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2506,Z6955,Z2506,Z2506⟩⟩,⟨⟨(R u7 Z315 7),Z3547,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1090,Z5278,Z1090,Z1090⟩,⟨(R u7 Z1986 7),Z5777,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2671,(R Z7628 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R Z515 u12 12),Z3760,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1279 121),(R Z5398 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2157,(R (R Z6022 u68 68) u116 116),Z2157,Z2157⟩,(R u127 Z2862 127)⟩,⟨⟨Z699,(R (R Z4434 u32 32) u96 96),Z699,Z699⟩,⟨(R u62 Z1520 62),(R (R Z5510 u32 32) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2310,(R Z6622 u116 116),Z2310,Z2310⟩,(R u57 Z3021 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3375,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z942 u20 20),Z5042,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u100 (R Z1866 u68 68) 100),(R (R Z5650 u32 32) u96 96),(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩,⟨Z2560,Z7101,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z336 7),Z3610,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1123,(R Z5318 u90 90),Z1123,Z1123⟩,⟨(R u71 Z2022 71),Z5805,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2758,(R Z7785 u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u76 Z576 76),Z3806,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1346 28),Z5429,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2200,Z6090,Z2200,Z2200⟩,(R Z2902 u64 64)⟩,⟨⟨(R u7 Z725 7),Z4594,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1595 127),Z5547,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u62 Z2368 62),Z6698,(R u62 Z2368 62),(R u62 Z2368 62)⟩,(R u28 Z3080 28)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3441,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),(R (R Z5209 u32 32) u96 96),(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116)⟩,⟨(R Z1920 u69 69),(R Z5730 u109 109),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2596,Z7337,Z2596,Z2596⟩⟩,⟨⟨Z387,Z3665,Z387,Z387⟩,⟨(R u7 Z1149 7),(R (R (R Z5345 u32 32) u90 90) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2062 100),(R Z5835 u109 109),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u62 Z2789 62)⟩,⟨⟨Z623,Z3840,Z623,Z623⟩,⟨(R Z1391 u92 92),Z5460,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2233,Z6358,Z2233,Z2233⟩,(R u57 Z2936 57)⟩,⟨⟨(R Z780 u12 12),(R Z4948 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1703 65),Z5579,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2427 u63 63),(R Z6818 u68 68),(R Z2427 u63 63),(R Z2427 u63 63)⟩,(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3257 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R (R Z4981 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1752 100),(R (R Z5615 u32 32) u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2485,Z6893,Z2485,Z2485⟩⟩,⟨⟨(R Z295 u69 69),Z3506,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1073 u69 69),(R (R Z5243 u32 32) u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1966,(R Z5762 u109 109),Z1966,Z1966⟩,⟨Z2656,(R Z7520 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R Z462 u12 12),Z3722,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1224,(R Z5379 u90 90),Z1224,Z1224⟩,⟨(R u57 Z2100 57),(R Z5970 u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z2848⟩,⟨⟨Z677,(R (R Z4202 u32 32) u96 96),Z677,Z677⟩,⟨Z1490,Z5491,Z1490,Z1490⟩,⟨(R u100 Z2276 100),Z6515,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u121 Z2963 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3322,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z894 84),Z5015,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1793 100),(R (R Z5634 u32 32) u96 96),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u57 Z2518 57),Z6978,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z320 71),Z3568,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1102,Z5296,Z1102,Z1102⟩,⟨(R u7 Z1993 7),Z5783,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2692 u20 20) u36 36),Z7654,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u76 Z520 76),Z3776,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u28 Z1290 28),(R Z5404 u90 90),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2162,Z6031,Z2162,Z2162⟩,(R u127 Z2868 127)⟩,⟨⟨Z703,(R (R Z4451 u32 32) u96 96),Z703,Z703⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5514 u32 32) u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2319,(R Z6646 u116 116),Z2319,Z2319⟩,(R u57 Z3034 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3384,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z947 84),(R Z5193 u90 90),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R u100 (R Z1870 u68 68) 100) u116 116),Z5711,(R (R u100 (R Z1870 u68 68) 100) u116 116),(R (R u100 (R Z1870 u68 68) 100) u116 116)⟩,⟨Z2566,Z7182,Z2566,Z2566⟩⟩,⟨⟨(R u7 Z340 7),Z3627,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1127,(R Z5325 u90 90),Z1127,Z1127⟩,⟨Z2032,Z5811,Z2032,Z2032⟩,⟨(R Z2767 u125 125),(R Z7828 u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z3822,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1358,(R (R (R Z5435 u32 32) u96 96) u109 109),Z1358,Z1358⟩,⟨Z2210,(R Z6162 u116 116),Z2210,Z2210⟩,Z2913⟩,⟨⟨(R u71 Z740 71),Z4931,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,Z5555,Z1659,Z1659⟩,⟨(R u126 Z2391 126),(R Z6720 u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R Z3118 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3449,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,Z5218,Z1032,Z1032⟩,⟨Z1924,Z5735,Z1924,Z1924⟩,⟨Z2611,Z7371,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z405 1),Z3672,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1165 71),(R (R (R Z5349 u32 32) u90 90) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2069 100),Z5850,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u126 Z2803 126)⟩,⟨⟨Z628,Z3859,Z628,Z628⟩,⟨(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),Z5466,(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32)⟩,⟨Z2237,Z6425,Z2237,Z2237⟩,(R u57 Z2942 57)⟩,⟨⟨(R u76 Z791 76),Z4955,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1717,(R (R Z5598 u32 32) u96 96),Z1717,Z1717⟩,⟨(R u127 Z2435 127),(R Z6857 u68 68),(R u127 Z2435 127),(R u127 Z2435 127)⟩,(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u127 (R Z3261 u125 125) 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R (R Z4985 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1756,(R (R Z5620 u32 32) u96 96),Z1756,Z1756⟩,⟨Z2495,Z6897,Z2495,Z2495⟩⟩,⟨⟨(R u7 Z302 7),Z3522,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1078,(R Z5260 u109 109),Z1078,Z1078⟩,⟨Z1972,Z5768,Z1972,Z1972⟩,⟨(R Z2660 u116 116),Z7599,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z473,Z3738,Z473,Z473⟩,⟨(R u57 Z1239 57),(R Z5388 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2119 121),(R Z6002 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2852⟩,⟨⟨Z683,(R (R Z4317 u32 32) u96 96),Z683,Z683⟩,⟨(R Z1498 u125 125),Z5496,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u76 Z2281 76),Z6577,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z906 84),(R Z5030 u109 109),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 Z1799 100),(R (R Z5639 u32 32) u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 Z2541 121),Z7003,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3585,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1106,Z5303,Z1106,Z1106⟩,⟨(R u71 Z2007 71),(R Z5791 u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2729,Z7675,Z2729,Z2729⟩⟩,⟨⟨(R u76 Z526 76),Z3783,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u28 Z1299 28),(R Z5409 u90 90),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2185,Z6054,Z2185,Z2185⟩,Z2884⟩,⟨⟨(R u7 Z710 7),(R (R Z4461 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1574 u32 32),(R (R Z5518 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u62 Z2354 62),Z6662,(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R u121 Z3048 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3390,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z961,(R Z5198 u90 90),Z961,Z961⟩,⟨Z1888,Z5715,Z1888,Z1888⟩,⟨Z2579,Z7232,Z2579,Z2579⟩⟩,⟨⟨(R u7 Z344 7),Z3642,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),(R Z5334 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2052 u36 36),(R Z5819 u109 109),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2772⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u92 92),Z3827,(R (R u76 (R Z598 u68 68) 76) u92 92),(R (R u76 (R Z598 u68 68) 76) u92 92)⟩,⟨Z1381,(R (R Z5439 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2220,Z6282,Z2220,Z2220⟩,(R Z2925 u116 116)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4939 u32 32) u90 90) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1680,(R Z5564 u109 109),Z1680,Z1680⟩,⟨Z2401,(R Z6758 u68 68),Z2401,Z2401⟩,(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨⟨Z269,Z3458,Z269,Z269⟩,⟨Z1048,(R Z5227 u109 109),Z1048,Z1048⟩,⟨Z1931,Z5740,Z1931,Z1931⟩,⟨Z2619,Z7428,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z422 65),Z3689,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),(R Z5366 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2073 100),Z5857,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u126 Z2812 126)⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z3863,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1455,Z5471,Z1455,Z1455⟩,⟨Z2241,(R Z6442 u116 116),Z2241,Z2241⟩,(R u57 Z2946 57)⟩,⟨⟨(R u76 Z802 76),Z4959,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1732,(R (R Z5602 u32 32) u96 96),Z1732,Z1732⟩,⟨(R Z2449 u109 109),(R Z6871 u68 68),(R Z2449 u109 109),(R Z2449 u109 109)⟩,(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R u126 Z3293 126) 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,(R (R Z4989 u32 32) u96 96),Z873,Z873⟩,⟨Z1777,(R (R (R Z5625 u32 32) u96 96) u109 109),Z1777,Z1777⟩,⟨Z2502,Z6911,Z2502,Z2502⟩⟩,⟨⟨(R u7 Z308 7),Z3531,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1084,Z5265,Z1084,Z1084⟩,⟨Z1976,Z5772,Z1976,Z1976⟩,⟨(R Z2664 u116 116),Z7619,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z484,Z3754,Z484,Z484⟩,⟨(R u57 Z1251 57),(R (R Z5393 u90 90) u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2136,(R Z6010 u68 68),Z2136,Z2136⟩,(R u127 Z2856 127)⟩,⟨⟨Z692,Z4363,Z692,Z692⟩,⟨(R u62 Z1509 62),Z5501,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6602,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3357,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z935,Z5037,Z935,Z935⟩,⟨(R u100 Z1846 100),(R (R Z5644 u32 32) u96 96),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2548 121),Z7047,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3595,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1116,Z5308,Z1116,Z1116⟩,⟨(R u71 Z2016 71),Z5799,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2741,Z7776,Z2741,Z2741⟩⟩,⟨⟨Z535,Z3799,Z535,Z535⟩,⟨Z1313,(R Z5415 u90 90),Z1313,Z1313⟩,⟨Z2189,Z6078,Z2189,Z2189⟩,Z2891⟩,⟨⟨(R u7 Z719 7),Z4562,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1578 u32 32) u63 63),Z5540,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u62 Z2362 62),(R Z6682 u116 116),(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R u121 Z3058 121)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3425,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z5203 u90 90),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1900,Z5723,Z1900,Z1900⟩,⟨Z2585,Z7282,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z368 71),Z3649,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5341 u32 32) u90 90) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2057 100),(R Z5825 u109 109),(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u62 Z2781 62)⟩,⟨⟨Z611,Z3833,Z611,Z611⟩,⟨Z1387,(R Z5456 u109 109),Z1387,Z1387⟩,⟨Z2226,Z6330,Z2226,Z2226⟩,(R Z2929 u116 116)⟩,⟨⟨Z758,(R (R Z4944 u90 90) u109 109),Z758,Z758⟩,⟨(R u65 Z1695 65),Z5573,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2406,(R Z6794 u68 68),Z2406,Z2406⟩,(R u62 Z3181 62)⟩⟩,⟨⟨⟨Z287,Z3472,Z287,Z287⟩,⟨Z1054,Z5233,Z1054,Z1054⟩,⟨Z1949,Z5745,Z1949,Z1949⟩,⟨Z2629,Z7468,Z2629,Z2629⟩⟩,⟨⟨(R u65 Z430 65),Z3707,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5370 u90 90),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2080,Z5864,Z2080,Z2080⟩,(R u126 Z2818 126)⟩,⟨⟨Z653,Z3874,Z653,Z653⟩,⟨Z1469,Z5478,Z1469,Z1469⟩,⟨Z2248,Z6470,Z2248,Z2248⟩,(R u121 Z2951 121)⟩,⟨⟨(R u1 Z817 1),Z4963,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1740 100),(R (R Z5606 u32 32) u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2463,Z6884,Z2463,Z2463⟩,(R u126 Z3208 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3247 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z4973,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1749 100),(R (R Z5612 u32 32) u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2478 u64 64),Z6889,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨Z292,Z3501,Z292,Z292⟩,⟨Z1067,(R (R Z5240 u32 32) u96 96),Z1067,Z1067⟩,⟨Z1959,Z5758,Z1959,Z1959⟩,⟨Z2651,Z7508,Z2651,Z2651⟩⟩,⟨⟨Z459,Z3715,Z459,Z459⟩,⟨(R u84 Z1215 84),(R Z5376 u90 90),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2095 57),Z5943,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2832⟩,⟨⟨Z663,Z3879,Z663,Z663⟩,⟨Z1484,(R Z5486 u109 109),Z1484,Z1484⟩,⟨(R u76 Z2272 76),Z6506,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u121 Z2957 121)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3318,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z887 u20 20),Z5008,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1790 u36 36),(R (R (R Z5630 u32 32) u96 96) u109 109),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2507,(R Z6957 u116 116),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z316 7),Z3550,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1093,Z5283,Z1093,Z1093⟩,⟨(R u7 Z1987 7),Z5779,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2677,(R Z7630 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R Z517 u12 12),Z3762,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1280 121),(R Z5400 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2159,(R (R Z6023 u68 68) u116 116),Z2159,Z2159⟩,Z2863⟩,⟨⟨Z700,(R (R Z4442 u32 32) u96 96),Z700,Z700⟩,⟨(R u126 Z1535 126),(R (R Z5511 u32 32) u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2313,Z6626,Z2313,Z2313⟩,(R u57 Z3022 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3378,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,Z5044,Z943,Z943⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u116 116),Z5708,(R (R u100 (R Z1867 u68 68) 100) u116 116),(R (R u100 (R Z1867 u68 68) 100) u116 116)⟩,⟨Z2561,Z7112,Z2561,Z2561⟩⟩,⟨⟨(R u7 Z337 7),Z3611,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1124,(R (R Z5319 u90 90) u109 109),Z1124,Z1124⟩,⟨(R u71 Z2023 71),Z5807,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2761,Z7786,Z2761,Z2761⟩⟩,⟨⟨(R u76 Z579 76),Z3808,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1347 28),(R (R Z5432 u32 32) u96 96),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2206,(R Z6094 u116 116),Z2206,Z2206⟩,(R Z2904 u64 64)⟩,⟨⟨(R u71 Z733 71),Z4666,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1597 127),Z5548,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2386 126),(R Z6702 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R u28 Z3081 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3443,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,Z5211,Z1023,Z1023⟩,⟨(R (R Z1921 u69 69) u109 109),Z5732,(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨(R Z2607 u116 116),Z7349,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z3666,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),(R (R (R Z5346 u32 32) u90 90) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2064,Z5841,Z2064,Z2064⟩,(R u62 Z2790 62)⟩,⟨⟨Z624,Z3841,Z624,Z624⟩,⟨(R Z1392 u92 92),Z5461,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2234,Z6383,Z2234,Z2234⟩,(R u57 Z2938 57)⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z4949 u90 90),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u65 Z1704 65),Z5581,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2432,(R Z6823 u68 68),Z2432,Z2432⟩,(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u127 (R Z3258 u125 125) 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R (R Z4982 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1753 100),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2487,Z6894,Z2487,Z2487⟩⟩,⟨⟨(R Z296 u69 69),Z3517,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1075 u69 69),(R (R Z5244 u32 32) u96 96),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1968,(R Z5763 u109 109),Z1968,Z1968⟩,⟨Z2657,Z7533,Z2657,Z2657⟩⟩,⟨⟨(R Z464 u12 12),Z3733,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u84 Z1227 84),(R Z5380 u90 90),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2102 57),(R Z5986 u68 68),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z2849 u63 63)⟩,⟨⟨Z678,(R (R (R Z4261 u32 32) u90 90) u96 96),Z678,Z678⟩,⟨(R Z1495 u125 125),Z5492,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6518,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3326,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z897,Z5016,Z897,Z897⟩,⟨(R u100 Z1794 100),(R (R Z5635 u32 32) u96 96),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z2521 57),(R Z6980 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z321 71),Z3569,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,Z5299,Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z5784,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2719,Z7661,Z2719,Z2719⟩⟩,⟨⟨(R u76 Z522 76),Z3778,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 Z1291 28),(R Z5405 u90 90),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2171,Z6034,Z2171,Z2171⟩,(R u127 Z2869 127)⟩,⟨⟨Z704,(R (R Z4454 u32 32) u96 96),Z704,Z704⟩,⟨Z1553,(R (R Z5515 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2320,Z6650,Z2320,Z2320⟩,(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3385,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z948 84),(R Z5194 u90 90),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1871,Z5712,Z1871,Z1871⟩,⟨Z2570,Z7196,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z341 7),Z3632,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1128,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1128,Z1128⟩,⟨Z2038,Z5812,Z2038,Z2038⟩,⟨(R Z2769 u125 125),(R Z7842 u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z3823,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1359,(R (R Z5436 u32 32) u96 96),Z1359,Z1359⟩,⟨Z2212,Z6210,Z2212,Z2212⟩,Z2914⟩,⟨⟨(R u71 Z742 71),Z4932,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),Z5557,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2393 126),(R Z6725 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨⟨Z247,Z3451,Z247,Z247⟩,⟨Z1044,Z5219,Z1044,Z1044⟩,⟨Z1925,Z5736,Z1925,Z1925⟩,⟨(R Z2612 u116 116),Z7383,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z3674,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2070,Z5853,Z2070,Z2070⟩,(R u126 Z2806 126)⟩,⟨⟨Z631,Z3860,Z631,Z631⟩,⟨(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32),Z5467,(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32)⟩,⟨Z2238,Z6426,Z2238,Z2238⟩,(R u57 Z2943 57)⟩,⟨⟨(R u76 Z795 76),Z4956,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1720,(R (R Z5599 u32 32) u96 96),Z1720,Z1720⟩,⟨(R u127 Z2437 127),(R Z6863 u68 68),(R u127 Z2437 127),(R u127 Z2437 127)⟩,(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u127 (R Z3263 u125 125) 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,(R (R Z4986 u32 32) u96 96),Z859,Z859⟩,⟨Z1757,(R (R Z5621 u32 32) u96 96),Z1757,Z1757⟩,⟨Z2498,Z6898,Z2498,Z2498⟩⟩,⟨⟨(R u7 Z304 7),Z3524,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,Z5261,Z1079,Z1079⟩,⟨Z1973,Z5769,Z1973,Z1973⟩,⟨(R Z2661 u116 116),Z7606,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u76 Z477 76),Z3739,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1242 57),(R (R Z5390 u90 90) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),(R Z6005 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u127 Z2853 127)⟩,⟨⟨Z689,(R (R Z4318 u32 32) u96 96),Z689,Z689⟩,⟨(R Z1499 u125 125),Z5497,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u100 Z2282 100),Z6578,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z909,(R Z5032 u109 109),Z909,Z909⟩,⟨Z1805,(R (R Z5640 u32 32) u96 96),Z1805,Z1805⟩,⟨(R u121 Z2542 121),(R Z7014 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3589,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1107,Z5304,Z1107,Z1107⟩,⟨(R u71 Z2010 71),(R Z5793 u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2735,(R Z7676 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u76 Z529 76),Z3784,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u28 Z1300 28),(R Z5410 u90 90),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2186,Z6058,Z2186,Z2186⟩,Z2885⟩,⟨⟨(R u7 Z713 7),(R (R Z4462 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1575 u32 32) u63 63),(R (R Z5519 u32 32) u96 96),(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩,⟨(R u62 Z2356 62),(R Z6666 u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3412,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,(R Z5199 u90 90),Z969,Z969⟩,⟨Z1894,Z5718,Z1894,Z1894⟩,⟨Z2581,Z7259,Z2581,Z2581⟩⟩,⟨⟨(R u71 Z362 71),Z3644,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),(R Z5335 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2053 u36 36),(R Z5821 u109 109),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u62 Z2774 62)⟩,⟨⟨Z599,Z3828,Z599,Z599⟩,⟨Z1384,(R (R Z5440 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2222,Z6314,Z2222,Z2222⟩,(R Z2926 u116 116)⟩,⟨⟨(R u71 Z749 71),(R Z4941 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),Z5568,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2402,(R Z6773 u68 68),Z2402,Z2402⟩,(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨⟨Z270,Z3469,Z270,Z270⟩,⟨Z1049,Z5229,Z1049,Z1049⟩,⟨Z1937,Z5741,Z1937,Z1937⟩,⟨Z2620,Z7455,Z2620,Z2620⟩⟩,⟨⟨(R u65 Z424 65),Z3691,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),(R Z5367 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2074 100),Z5858,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u126 Z2813 126)⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z3866,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨Z1458,Z5474,Z1458,Z1458⟩,⟨Z2242,Z6446,Z2242,Z2242⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z808 u96 96),Z4960,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1734 u36 36),(R (R Z5603 u32 32) u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2454,(R (R Z6872 u68 68) u116 116),Z2454,Z2454⟩,(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z3301 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,Z5002,Z882,Z882⟩,⟨Z1779,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1779,Z1779⟩,⟨Z2503,Z6926,Z2503,Z2503⟩⟩,⟨⟨(R u7 Z309 7),Z3534,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1086,Z5266,Z1086,Z1086⟩,⟨Z1977,Z5774,Z1977,Z1977⟩,⟨Z2665,Z7620,Z2665,Z2665⟩⟩,⟨⟨(R Z491 u90 90),Z3756,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1274 121),(R (R Z5394 u90 90) u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2145,(R Z6014 u68 68),Z2145,Z2145⟩,Z2858⟩,⟨⟨Z693,(R (R Z4370 u32 32) u96 96),Z693,Z693⟩,⟨(R u62 Z1510 62),Z5503,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u76 Z2287 76),Z6606,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3359,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z938 u20 20),Z5038,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1849 100),(R (R Z5645 u32 32) u96 96),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2550 121),Z7062,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3596,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1118,Z5310,Z1118,Z1118⟩,⟨(R u71 Z2018 71),Z5800,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2743,Z7782,Z2743,Z2743⟩⟩,⟨⟨Z538,Z3801,Z538,Z538⟩,⟨Z1341,(R (R Z5418 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2194,Z6082,Z2194,Z2194⟩,Z2897⟩,⟨⟨(R u7 Z720 7),Z4581,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1591,Z5542,Z1591,Z1591⟩,⟨(R u62 Z2364 62),Z6686,(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u121 Z3059 121)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3427,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R Z5204 u90 90),(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z1903,(R Z5725 u109 109),Z1903,Z1903⟩,⟨Z2586,Z7301,Z2586,Z2586⟩⟩,⟨⟨(R u71 Z369 71),Z3651,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5342 u32 32) u90 90) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2058,(R Z5826 u109 109),Z2058,Z2058⟩,(R u62 Z2783 62)⟩,⟨⟨Z615,Z3835,Z615,Z615⟩,⟨(R Z1388 u92 92),Z5457,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2228,Z6334,Z2228,Z2228⟩,(R Z2930 u116 116)⟩,⟨⟨Z762,(R Z4945 u90 90),Z762,Z762⟩,⟨(R u65 Z1698 65),Z5574,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2423,(R Z6795 u68 68),Z2423,Z2423⟩,(R u62 Z3182 62)⟩⟩,⟨⟨⟨Z288,Z3489,Z288,Z288⟩,⟨Z1056,(R (R Z5236 u32 32) u96 96),Z1056,Z1056⟩,⟨Z1950,Z5747,Z1950,Z1950⟩,⟨Z2632,Z7474,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z431 65),Z3708,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1205 u20 20),(R Z5371 u90 90),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2083,Z5866,Z2083,Z2083⟩,Z2821⟩,⟨⟨Z654,Z3875,Z654,Z654⟩,⟨Z1470,Z5479,Z1470,Z1470⟩,⟨Z2254,Z6471,Z2254,Z2254⟩,(R u121 Z2952 121)⟩,⟨⟨(R u1 Z823 1),Z4964,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1741 100),(R (R Z5608 u32 32) u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2465,Z6885,Z2465,Z2465⟩,(R u126 Z3209 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3254 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z4975,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1750 100),(R (R Z5613 u32 32) u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2480 u64 64),Z6890,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨Z293,Z3503,Z293,Z293⟩,⟨(R Z1070 u69 69),(R (R Z5241 u32 32) u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1963,Z5759,Z1963,Z1963⟩,⟨Z2652,(R Z7510 u116 116),Z2652,Z2652⟩⟩,⟨⟨Z460,Z3716,Z460,Z460⟩,⟨(R u84 Z1220 84),(R Z5377 u90 90),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2097 57),(R Z5947 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R Z2846 u63 63)⟩,⟨⟨Z666,Z3881,Z666,Z666⟩,⟨Z1485,Z5488,Z1485,Z1485⟩,⟨(R u100 Z2273 100),Z6510,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u121 Z2961 121)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3319,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z888 u20 20),Z5010,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1791,(R (R Z5632 u32 32) u96 96),Z1791,Z1791⟩,⟨(R u57 Z2509 57),Z6965,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z317 7),Z3563,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1098,(R Z5290 u109 109),Z1098,Z1098⟩,⟨(R u7 Z1990 7),Z5780,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2689 u20 20) u36 36),Z7639,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R Z518 u12 12),Z3763,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1282 u90 90),(R Z5401 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2160,Z6029,Z2160,Z2160⟩,(R u127 Z2865 127)⟩,⟨⟨Z701,(R (R Z4446 u32 32) u96 96),Z701,Z701⟩,⟨(R u126 Z1536 126),(R (R Z5512 u32 32) u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2316,Z6634,Z2316,Z2316⟩,(R u57 Z3032 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3380,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z944 84),Z5045,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),(R Z5709 u109 109),(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,⟨Z2563,Z7139,Z2563,Z2563⟩⟩,⟨⟨(R u7 Z338 7),Z3613,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1125,(R Z5321 u90 90),Z1125,Z1125⟩,⟨Z2024,Z5808,Z2024,Z2024⟩,⟨Z2764,(R Z7821 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u76 Z585 76),Z3818,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1349 28),(R (R Z5433 u32 32) u96 96),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2207,(R Z6095 u116 116),Z2207,Z2207⟩,Z2907⟩,⟨⟨(R u71 Z736 71),Z4922,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1598 127),Z5549,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2388 126),(R Z6710 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R u28 Z3091 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3445,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1025,Z5216,Z1025,Z1025⟩,⟨(R (R Z1922 u69 69) u109 109),Z5733,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R Z2608 u116 116),Z7364,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z3670,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2067 100),Z5845,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u62 Z2792 62)⟩,⟨⟨Z625,Z3854,Z625,Z625⟩,⟨Z1393,Z5462,Z1393,Z1393⟩,⟨Z2235,(R Z6394 u116 116),Z2235,Z2235⟩,(R u57 Z2939 57)⟩,⟨⟨(R u76 Z785 76),(R Z4950 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1706,Z5582,Z1706,Z1706⟩,⟨(R u127 Z2433 127),(R Z6824 u68 68),(R u127 Z2433 127),(R u127 Z2433 127)⟩,(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u127 (R Z3259 u125 125) 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4983 u32 32) u96 96) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1754 100),(R (R Z5618 u32 32) u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2488,Z6895,Z2488,Z2488⟩⟩,⟨⟨(R Z297 u69 69),Z3519,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1076,(R (R Z5245 u32 32) u96 96),Z1076,Z1076⟩,⟨Z1969,(R Z5764 u109 109),Z1969,Z1969⟩,⟨Z2658,(R Z7562 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u76 Z467 76),Z3735,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1232 u96 96),(R Z5383 u90 90),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2112 121),(R Z5994 u68 68),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z2850 u63 63)⟩,⟨⟨Z679,(R (R (R Z4262 u32 32) u90 90) u96 96),Z679,Z679⟩,⟨(R Z1496 u125 125),Z5494,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u76 Z2278 76),(R Z6526 u116 116),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z2965⟩⟩,⟨⟨⟨Z35,Z3335,Z35,Z35⟩,⟨(R u84 Z902 84),Z5018,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1796 100),(R (R Z5636 u32 32) u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u121 Z2535 121),Z6988,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3570,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1104,Z5300,Z1104,Z1104⟩,⟨(R u7 Z1996 7),Z5786,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2725,Z7667,Z2725,Z2725⟩⟩,⟨⟨(R u76 Z523 76),Z3780,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1293,(R Z5406 u90 90),Z1293,Z1293⟩,⟨Z2180,Z6046,Z2180,Z2180⟩,Z2874⟩,⟨⟨Z705,(R (R Z4457 u32 32) u96 96),Z705,Z705⟩,⟨Z1564,(R (R Z5516 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2348,Z6654,Z2348,Z2348⟩,(R u121 Z3046 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3386,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z950 84),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1879,Z5713,Z1879,Z1879⟩,⟨Z2572,Z7209,Z2572,Z2572⟩⟩,⟨⟨(R u7 Z342 7),Z3633,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1129,(R Z5330 u90 90),Z1129,Z1129⟩,⟨Z2044,Z5814,Z2044,Z2044⟩,⟨(R Z2770 u125 125),(R Z7851 u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R (R u76 (R Z596 u68 68) 76) u92 92),Z3824,(R (R u76 (R Z596 u68 68) 76) u92 92),(R (R u76 (R Z596 u68 68) 76) u92 92)⟩,⟨Z1378,(R (R Z5437 u32 32) u96 96),Z1378,Z1378⟩,⟨Z2213,Z6222,Z2213,Z2213⟩,Z2920⟩,⟨⟨(R u71 Z745 71),Z4933,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),(R Z5559 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2394 126),(R (R Z6729 u68 68) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R Z3120 u92 92)⟩⟩,⟨⟨⟨Z267,Z3454,Z267,Z267⟩,⟨Z1046,Z5220,Z1046,Z1046⟩,⟨Z1928,Z5738,Z1928,Z1928⟩,⟨Z2613,Z7385,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z418 65),Z3675,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),(R Z5363 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2071,Z5854,Z2071,Z2071⟩,(R u126 Z2807 126)⟩,⟨⟨Z637,Z3861,Z637,Z637⟩,⟨Z1447,Z5468,Z1447,Z1447⟩,⟨Z2239,Z6427,Z2239,Z2239⟩,(R u57 Z2944 57)⟩,⟨⟨(R u76 Z797 76),Z4957,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1729,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1729,Z1729⟩,⟨(R u127 Z2444 127),(R Z6869 u68 68),(R u127 Z2444 127),(R u127 Z2444 127)⟩,(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R u126 Z3291 126) 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R (R Z4987 u32 32) u96 96),Z864,Z864⟩,⟨Z1763,(R (R Z5622 u32 32) u96 96),Z1763,Z1763⟩,⟨Z2500,(R Z6899 u116 116),Z2500,Z2500⟩⟩,⟨⟨(R u7 Z305 7),Z3527,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1081,Z5262,Z1081,Z1081⟩,⟨Z1974,Z5770,Z1974,Z1974⟩,⟨(R Z2662 u116 116),Z7612,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u76 Z479 76),Z3741,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1245 57),(R (R Z5391 u90 90) u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2125 121),(R Z6006 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2854⟩,⟨⟨Z690,(R (R Z4319 u32 32) u96 96),Z690,Z690⟩,⟨Z1500,Z5499,Z1500,Z1500⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6579,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3353,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z915 u90 90),(R Z5034 u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1817,(R (R Z5641 u32 32) u96 96),Z1817,Z1817⟩,⟨(R u121 Z2544 121),(R Z7025 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3593,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,Z5305,Z1108,Z1108⟩,⟨(R u71 Z2012 71),(R Z5794 u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2738,Z7677,Z2738,Z2738⟩⟩,⟨⟨Z531,Z3786,Z531,Z531⟩,⟨(R u28 Z1302 28),(R Z5412 u90 90),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2187,Z6066,Z2187,Z2187⟩,Z2888⟩,⟨⟨(R u7 Z714 7),(R (R Z4463 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1576 u32 32) u63 63),(R Z5534 u109 109),(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨(R u62 Z2358 62),Z6675,(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3413,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z997 84),(R (R Z5200 u90 90) u109 109),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1897,Z5721,Z1897,Z1897⟩,⟨Z2582,Z7278,Z2582,Z2582⟩⟩,⟨⟨(R u71 Z363 71),Z3645,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),(R Z5336 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2055 u36 36),(R Z5823 u109 109),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u62 Z2777 62)⟩,⟨⟨Z602,Z3829,Z602,Z602⟩,⟨Z1385,(R (R Z5441 u32 32) u96 96),Z1385,Z1385⟩,⟨Z2223,Z6322,Z2223,Z2223⟩,(R Z2927 u116 116)⟩,⟨⟨(R u71 Z751 71),(R Z4942 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),Z5570,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2403,(R Z6775 u68 68),Z2403,Z2403⟩,(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨⟨Z284,Z3470,Z284,Z284⟩,⟨Z1051,Z5230,Z1051,Z1051⟩,⟨Z1945,Z5743,Z1945,Z1945⟩,⟨Z2622,Z7456,Z2622,Z2622⟩⟩,⟨⟨(R u65 Z427 65),Z3694,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),(R Z5368 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2075 100),Z5860,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u126 Z2815 126)⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z3868,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨Z1461,Z5475,Z1461,Z1461⟩,⟨Z2243,Z6450,Z2243,Z2243⟩,(R u57 Z2948 57)⟩,⟨⟨Z811,Z4961,Z811,Z811⟩,⟨(R Z1735 u36 36),(R (R Z5604 u32 32) u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2459,(R Z6873 u68 68),Z2459,Z2459⟩,(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z3302 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,(R Z5004 u109 109),Z883,Z883⟩,⟨(R Z1787 u36 36),(R (R (R Z5627 u32 32) u96 96) u109 109),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2504,Z6928,Z2504,Z2504⟩⟩,⟨⟨(R u7 Z312 7),Z3545,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1087,Z5273,Z1087,Z1087⟩,⟨(R u7 Z1981 7),Z5775,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2667,(R Z7621 u116 116),Z2667,Z2667⟩⟩,⟨⟨Z493,Z3758,Z493,Z493⟩,⟨(R u121 Z1276 121),(R (R Z5395 u90 90) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,(R Z6015 u68 68),Z2151,Z2151⟩,(R u127 Z2859 127)⟩,⟨⟨Z695,(R (R Z4426 u32 32) u96 96),Z695,Z695⟩,⟨(R u62 Z1518 62),Z5504,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6614,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3018⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3372,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z940 u20 20),Z5039,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1855 100),(R (R Z5647 u32 32) u96 96),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2551 121),Z7076,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z334,Z3606,Z334,Z334⟩,⟨Z1119,(R (R (R Z5314 u32 32) u90 90) u96 96),Z1119,Z1119⟩,⟨(R u71 Z2019 71),Z5802,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2744,Z7783,Z2744,Z2744⟩⟩,⟨⟨Z545,Z3803,Z545,Z545⟩,⟨(R u28 Z1343 28),(R Z5423 u109 109),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2196,Z6086,Z2196,Z2196⟩,(R Z2899 u64 64)⟩,⟨⟨(R u7 Z722 7),Z4582,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1592 127),Z5544,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u62 Z2365 62),Z6690,(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R u121 Z3060 121)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3428,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R Z5205 u90 90),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116)⟩,⟨Z1909,(R Z5726 u109 109),Z1909,Z1909⟩,⟨Z2592,Z7314,Z2592,Z2592⟩⟩,⟨⟨(R u71 Z370 71),Z3661,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5343 u32 32) u90 90) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2059,(R Z5828 u109 109),Z2059,Z2059⟩,(R u62 Z2786 62)⟩,⟨⟨Z620,Z3837,Z620,Z620⟩,⟨(R Z1389 u92 92),Z5458,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2230,Z6338,Z2230,Z2230⟩,(R u57 Z2933 57)⟩,⟨⟨Z773,(R Z4946 u90 90),Z773,Z773⟩,⟨(R u65 Z1700 65),Z5575,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2425 u63 63),(R Z6800 u68 68),(R Z2425 u63 63),(R Z2425 u63 63)⟩,(R u62 Z3183 62)⟩⟩,⟨⟨⟨Z289,Z3491,Z289,Z289⟩,⟨Z1058,(R (R Z5237 u32 32) u96 96),Z1058,Z1058⟩,⟨Z1951,Z5748,Z1951,Z1951⟩,⟨Z2634,Z7478,Z2634,Z2634⟩⟩,⟨⟨Z436,Z3710,Z436,Z436⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5373 u90 90),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u57 Z2086 57),Z5869,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2825⟩,⟨⟨Z655,Z3876,Z655,Z655⟩,⟨Z1472,(R Z5481 u109 109),Z1472,Z1472⟩,⟨Z2269,Z6475,Z2269,Z2269⟩,(R u121 Z2953 121)⟩,⟨⟨(R u1 Z825 1),(R (R Z4966 u32 32) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1743,(R (R (R Z5609 u32 32) u96 96) u109 109),Z1743,Z1743⟩,⟨Z2472,Z6886,Z2472,Z2472⟩,(R u126 (R Z3210 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3255 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R (R Z4980 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1751 100),(R (R Z5614 u32 32) u96 96),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2482,Z6892,Z2482,Z2482⟩⟩,⟨⟨(R Z294 u69 69),Z3505,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1072 u69 69),(R (R Z5242 u32 32) u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1965,(R Z5761 u109 109),Z1965,Z1965⟩,⟨Z2655,Z7518,Z2655,Z2655⟩⟩,⟨⟨(R Z461 u12 12),Z3719,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1221 84),(R Z5378 u90 90),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2099 57),Z5951,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R Z2847 u63 63)⟩,⟨⟨Z675,(R (R Z4070 u32 32) u96 96),Z675,Z675⟩,⟨Z1487,Z5489,Z1487,Z1487⟩,⟨(R u76 Z2275 76),Z6514,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u121 Z2962 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3321,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z891 84),Z5014,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1792 100),(R (R Z5633 u32 32) u96 96),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u57 Z2512 57),Z6976,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z319 71),Z3566,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1101,Z5294,Z1101,Z1101⟩,⟨(R u7 Z1992 7),Z5781,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7641 u116 116),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z519,Z3775,Z519,Z519⟩,⟨(R u28 Z1289 28),(R Z5403 u90 90),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2161,Z6030,Z2161,Z2161⟩,(R u127 Z2866 127)⟩,⟨⟨Z702,(R (R Z4450 u32 32) u96 96),Z702,Z702⟩,⟨(R u126 Z1546 126),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2318,Z6642,Z2318,Z2318⟩,(R u57 Z3033 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3382,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z945 84),Z5054,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R u100 (R Z1869 u68 68) 100) u116 116),Z5710,(R (R u100 (R Z1869 u68 68) 100) u116 116),(R (R u100 (R Z1869 u68 68) 100) u116 116)⟩,⟨Z2564,Z7158,Z2564,Z2564⟩⟩,⟨⟨(R u7 Z339 7),Z3620,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1126,(R Z5322 u90 90),Z1126,Z1126⟩,⟨Z2030,Z5809,Z2030,Z2030⟩,⟨(R Z2766 u125 125),Z7822,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u92 92),Z3821,(R (R u76 (R Z593 u68 68) 76) u92 92),(R (R u76 (R Z593 u68 68) 76) u92 92)⟩,⟨Z1352,(R (R Z5434 u32 32) u96 96),Z1352,Z1352⟩,⟨Z2209,Z6146,Z2209,Z2209⟩,Z2908⟩,⟨⟨(R u71 Z739 71),(R (R Z4924 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1600 u96 96),Z5553,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u126 Z2390 126),(R Z6713 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R Z3092 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3446,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1030,Z5217,Z1030,Z1030⟩,⟨(R (R Z1923 u69 69) u109 109),Z5734,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨(R Z2610 u116 116),Z7366,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z3671,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),(R (R (R Z5348 u32 32) u90 90) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2068 100),Z5848,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u126 Z2800 126)⟩,⟨⟨Z626,Z3858,Z626,Z626⟩,⟨(R u28 Z1398 28),Z5464,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2236,Z6422,Z2236,Z2236⟩,(R u57 Z2940 57)⟩,⟨⟨Z788,(R (R Z4953 u32 32) u96 96),Z788,Z788⟩,⟨Z1712,Z5584,Z1712,Z1712⟩,⟨Z2434,(R Z6850 u68 68),Z2434,Z2434⟩,(R (R u62 Z3194 62) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 (R Z3260 u125 125) 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R (R Z4984 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1755,(R (R Z5619 u32 32) u96 96),Z1755,Z1755⟩,⟨Z2489,Z6896,Z2489,Z2489⟩⟩,⟨⟨(R Z298 u69 69),Z3521,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1077,Z5258,Z1077,Z1077⟩,⟨Z1971,(R Z5766 u109 109),Z1971,Z1971⟩,⟨Z2659,Z7572,Z2659,Z2659⟩⟩,⟨⟨(R u76 Z470 76),Z3737,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1235,(R Z5384 u90 90),Z1235,Z1235⟩,⟨(R u121 Z2117 121),(R Z5998 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z2851 u63 63)⟩,⟨⟨Z680,(R (R (R Z4263 u32 32) u90 90) u96 96),Z680,Z680⟩,⟨(R Z1497 u125 125),Z5495,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u100 Z2279 100),Z6530,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3337,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z903 84),Z5027,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1797 100),(R (R Z5638 u32 32) u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 Z2538 121),(R Z6990 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3582,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1105,Z5301,Z1105,Z1105⟩,⟨(R u7 Z1997 7),(R Z5790 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2726,Z7673,Z2726,Z2726⟩⟩,⟨⟨(R u76 Z525 76),Z3782,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1294,(R Z5408 u90 90),Z1294,Z1294⟩,⟨Z2183,Z6047,Z2183,Z2183⟩,Z2878⟩,⟨⟨(R u7 Z707 7),(R (R Z4458 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1565,(R (R Z5517 u32 32) u96 96),Z1565,Z1565⟩,⟨(R u62 Z2351 62),Z6659,(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u121 Z3047 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3388,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z952 84),(R Z5197 u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1885,Z5714,Z1885,Z1885⟩,⟨Z2576,Z7221,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z343 7),Z3635,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),(R (R Z5332 u90 90) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2050,(R Z5817 u109 109),Z2050,Z2050⟩,(R Z2771 u125 125)⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u92 92),Z3825,(R (R u76 (R Z597 u68 68) 76) u92 92),(R (R u76 (R Z597 u68 68) 76) u92 92)⟩,⟨Z1379,(R (R Z5438 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2217,Z6270,Z2217,Z2217⟩,Z2924⟩,⟨⟨(R u71 Z746 71),Z4935,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),(R Z5562 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2396 u109 109),(R Z6742 u68 68),(R Z2396 u109 109),(R Z2396 u109 109)⟩,(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨⟨Z268,Z3456,Z268,Z268⟩,⟨Z1047,(R (R Z5222 u32 32) u96 96),Z1047,Z1047⟩,⟨Z1930,Z5739,Z1930,Z1930⟩,⟨Z2616,Z7417,Z2616,Z2616⟩⟩,⟨⟨(R u65 Z421 65),Z3677,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),(R (R Z5365 u90 90) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2072,Z5855,Z2072,Z2072⟩,(R u126 Z2809 126)⟩,⟨⟨(R Z646 u69 69),Z3862,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1450,Z5470,Z1450,Z1450⟩,⟨Z2240,Z6431,Z2240,Z2240⟩,(R u57 Z2945 57)⟩,⟨⟨Z799,(R Z4958 u109 109),Z799,Z799⟩,⟨Z1730,(R (R Z5601 u32 32) u96 96),Z1730,Z1730⟩,⟨(R u127 Z2446 127),(R Z6870 u68 68),(R u127 Z2446 127),(R u127 Z2446 127)⟩,(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R u126 Z3292 126) 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z871,(R (R Z4988 u32 32) u96 96),Z871,Z871⟩,⟨Z1765,(R (R Z5623 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2501,Z6900,Z2501,Z2501⟩⟩,⟨⟨(R u7 Z306 7),Z3530,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1082,Z5264,Z1082,Z1082⟩,⟨Z1975,Z5771,Z1975,Z1975⟩,⟨(R Z2663 u116 116),Z7618,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u76 Z481 76),Z3750,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1248 57),(R (R Z5392 u90 90) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2131 u109 109),(R Z6007 u68 68),(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z2855⟩,⟨⟨Z691,Z4361,Z691,Z691⟩,⟨(R u62 Z1507 62),Z5500,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u100 Z2285 100),Z6582,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3355,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,Z5036,Z917,Z917⟩,⟨(R u100 Z1845 100),(R (R Z5643 u32 32) u96 96),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2547 121),(R Z7032 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3594,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,Z5307,Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z5797,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2740,(R Z7683 u116 116),Z2740,Z2740⟩⟩,⟨⟨Z532,Z3789,Z532,Z532⟩,⟨Z1305,(R Z5413 u90 90),Z1305,Z1305⟩,⟨Z2188,Z6070,Z2188,Z2188⟩,Z2890⟩,⟨⟨(R u7 Z716 7),Z4554,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1577 u32 32) u63 63),Z5535,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u62 Z2360 62),Z6678,(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3422,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),(R Z5202 u90 90),(R (R u84 (R Z1017 u68 68) 84) u92 92),(R (R u84 (R Z1017 u68 68) 84) u92 92)⟩,⟨Z1898,Z5722,Z1898,Z1898⟩,⟨Z2584,(R Z7281 u116 116),Z2584,Z2584⟩⟩,⟨⟨(R u71 Z364 71),Z3647,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),(R Z5338 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2056 u36 36),(R Z5824 u109 109),(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u62 Z2780 62)⟩,⟨⟨Z609,Z3830,Z609,Z609⟩,⟨Z1386,Z5454,Z1386,Z1386⟩,⟨Z2224,Z6326,Z2224,Z2224⟩,Z2928⟩,⟨⟨Z754,(R Z4943 u90 90),Z754,Z754⟩,⟨(R u65 Z1694 65),Z5572,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2405,(R Z6787 u68 68),Z2405,Z2405⟩,(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨⟨Z286,Z3471,Z286,Z286⟩,⟨Z1053,Z5231,Z1053,Z1053⟩,⟨Z1948,Z5744,Z1948,Z1948⟩,⟨Z2623,Z7462,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z428 65),Z3696,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,(R Z5369 u90 90),Z1182,Z1182⟩,⟨Z2076,Z5863,Z2076,Z2076⟩,(R u126 Z2816 126)⟩,⟨⟨Z652,Z3873,Z652,Z652⟩,⟨Z1464,Z5476,Z1464,Z1464⟩,⟨Z2245,Z6469,Z2245,Z2245⟩,(R u121 Z2949 121)⟩,⟨⟨(R u1 Z814 1),Z4962,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1739 100),(R (R Z5605 u32 32) u96 96),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2461,(R (R Z6879 u68 68) u116 116),Z2461,Z2461⟩,(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 Z3304 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z5005,Z884,Z884⟩,⟨(R Z1788 u36 36),(R (R (R Z5628 u32 32) u96 96) u109 109),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2505,Z6940,Z2505,Z2505⟩⟩,⟨⟨(R u7 Z314 7),Z3546,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,Z5275,Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z5776,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2668,Z7622,Z2668,Z2668⟩⟩,⟨⟨(R Z514 u12 12),Z3759,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1277 121),(R Z5397 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2154,(R Z6018 u68 68),Z2154,Z2154⟩,(R u127 Z2860 127)⟩,⟨⟨Z696,(R (R Z4430 u32 32) u96 96),Z696,Z696⟩,⟨(R u62 Z1519 62),Z5506,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2304,Z6618,Z2304,Z2304⟩,(R u57 Z3020 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3373,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z941 u20 20),Z5040,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R u100 Z1865 100) u116 116),(R (R Z5648 u32 32) u96 96),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2556,Z7089,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z335 7),Z3609,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1121,(R Z5316 u90 90),Z1121,Z1121⟩,⟨(R u71 Z2021 71),Z5803,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2757,Z7784,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z573 76),Z3805,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1344 28),Z5427,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2198,Z6087,Z2198,Z2198⟩,(R Z2900 u64 64)⟩,⟨⟨(R u7 Z723 7),Z4583,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1594 127),Z5546,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u62 Z2367 62),(R Z6694 u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3071⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3430,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),(R Z5206 u90 90),(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116)⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z5728 u109 109),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2593,Z7326,Z2593,Z2593⟩⟩,⟨⟨(R Z386 u68 68),Z3663,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5344 u32 32) u90 90) u96 96) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2061 100),(R Z5833 u109 109),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u62 Z2787 62)⟩,⟨⟨Z621,Z3839,Z621,Z621⟩,⟨(R Z1390 u92 92),Z5459,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2232,Z6354,Z2232,Z2232⟩,(R u57 Z2935 57)⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z4947 u90 90),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u65 Z1701 65),Z5577,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2426 u63 63),(R Z6812 u68 68),(R Z2426 u63 63),(R Z2426 u63 63)⟩,(R u62 Z3190 62)⟩⟩,⟨⟨⟨Z290,Z3498,Z290,Z290⟩,⟨Z1060,(R (R Z5238 u32 32) u96 96),Z1060,Z1060⟩,⟨Z1954,Z5750,Z1954,Z1954⟩,⟨Z2635,Z7495,Z2635,Z2635⟩⟩,⟨⟨Z440,Z3712,Z440,Z440⟩,⟨(R u84 Z1209 84),(R (R Z5374 u90 90) u109 109),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2089 57),Z5899,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2826⟩,⟨⟨Z657,Z3877,Z657,Z657⟩,⟨Z1475,(R Z5482 u109 109),Z1475,Z1475⟩,⟨(R u100 Z2270 100),(R Z6486 u116 116),(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z827 1),(R Z4971 u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1744,(R (R Z5610 u32 32) u96 96),Z1744,Z1744⟩,⟨(R Z2475 u64 64),Z6887,(R Z2475 u64 64),(R Z2475 u64 64)⟩,(R u127 Z3244 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40950 ok40950)
