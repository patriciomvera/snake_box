import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s33468 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490125) (lf 155653) (lf 155653)) (node (lf 102266125508770) (lf 131953475846196) (lf 102266125508770) (lf 102266125508770)) (node (lf 1663175) (lf 119860458373196) (lf 1663175) (lf 1663175)) (node (lf 109412288176133265261609034) (lf 1103496271203270726) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 5435957261) (lf 3506553) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 136354743648356) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 123159932829786) (lf 118211661586583) (lf 118211661586583)) (node (lf 8892402629997261095088) (lf 6051198665889813790732) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 117659959222418) (lf 9150566928849641881624) (lf 117659959222418) (lf 117659959222418)) (node (lf 17248542897) (lf 126455380754476) (lf 17248542897) (lf 17248542897)) (node (lf 6241755165) (lf 1130522262853320712) (lf 6241755165) (lf 6241755165)) (node (lf 1153058410315284696) (lf 8781505945485701529622) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1843353) (lf 9150422815860589019164) (lf 1843353) (lf 1843353)) (node (lf 15637995657) (lf 112162400469046) (lf 15637995657) (lf 15637995657)) (node (lf 128108474425541) (lf 1130534358689366042) (lf 128108474425541) (lf 128108474425541)) (lf 3227927))) (node (node (node (lf 1409359877) (lf 3440987) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292645) (lf 117660227125306) (lf 97318390292645) (lf 97318390292645)) (node (lf 1843409) (lf 9150666036628746534988) (lf 1843409) (lf 1843409)) (node (lf 7584194637) (lf 1103500669920936016) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161240211) (lf 98966247473176) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 8486313016404165951532) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769429) (lf 136354475212896) (lf 66526963769429) (lf 66526963769429)) (node (lf 111830139851395718072385586) (lf 7010438364923710062604) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563877013) (lf 98966515908636) (lf 14563877013) (lf 14563877013)) (node (lf 8338874188302428700867) (lf 8633913994989921583156) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12913153249393756520478) (lf 1130496974353940492) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 2105595) (lf 8191237164420267802660) (lf 2105595) (lf 2105595))) (node (node (lf 12013854883) (lf 8855392004271011168284) (lf 12013854883) (lf 12013854883)) (node (lf 1044953874766004360) (lf 119858981978166) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 61029808365639) (lf 1130496976098770982) (lf 61029808365639) (lf 61029808365639)) (lf 3162407))) (node (node (node (lf 13221666949) (lf 3211625) (lf 13221666949) (lf 13221666949)) (node (lf 7449485359) (lf 1671244) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 123159530176596) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 6051162634893771505672) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657349) (lf 7822194189957278826520) (lf 86321931657349) (lf 86321931657349)) (node (lf 171527438237720) (lf 9150422824656682041388) (lf 171527438237720) (lf 171527438237720)) (node (lf 16711950553) (lf 137999045009434) (lf 16711950553) (lf 16711950553)) (node (lf 9224480056518695862450) (lf 7969669061156398088212) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120409073868947) (lf 7822194192156302082076) (lf 120409073868947) (lf 120409073868947)) (node (lf 14295867589) (lf 8634040095779488186420) (lf 14295867589) (lf 14295867589)) (node (lf 15101321433) (lf 1130507970007253012) (lf 15101321433) (lf 15101321433)) (lf 3162371)) (node (node (lf 125906229502117) (lf 9150611967044938924060) (lf 125906229502117) (lf 125906229502117)) (node (lf 15772246211) (lf 116560715481146) (lf 15772246211) (lf 15772246211)) (node (lf 9076870068535266394310) (lf 1130522265135022122) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391797))) (node (node (node (lf 9887797121270329483268) (lf 3408241) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16107577516) (lf 136353804124246) (lf 16107577516) (lf 16107577516)) (node (lf 9002984002601856041108) (lf 9150593984532266614870) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856716849) (lf 7453160220494521352200) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 100065759117336) (lf 1237015) (lf 1237015)) (node (lf 1126004372998013082) (lf 8265105209906579554348) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 120410684874907) (lf 1103473177297993736) (lf 120410684874907) (lf 120410684874907)) (node (lf 7986667575) (lf 8191327227616722354196) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361549) (lf 9150395794262824747036) (lf 10537361549) (lf 10537361549)) (node (lf 1468229559387742274) (lf 9150666023434607001652) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 15504007363) (lf 1130531059885998102) (lf 15504007363) (lf 15504007363)) (lf 3260681)) (node (node (lf 12215181474) (lf 123156845821996) (lf 12215181474) (lf 12215181474)) (node (lf 121510062301387) (lf 136351925076026) (lf 121510062301387) (lf 121510062301387)) (node (lf 136904835916005) (lf 1103512762401538096) (lf 136904835916005) (lf 136904835916005)) (lf 3227973)))) (node (node (node (node (lf 548883) (lf 3342673) (lf 548883) (lf 548883)) (node (lf 128655344099490) (lf 112162400469046) (lf 128655344099490) (lf 128655344099490)) (node (lf 1958087) (lf 9150593979034708475980) (lf 1958087) (lf 1958087)) (node (lf 131407411962027) (lf 1103509465343000646) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 3557072917) (lf 136354877866086) (lf 3557072917) (lf 3557072917)) (node (lf 8191327264458147414166) (lf 126458467762266) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974965) (lf 7010429357724455305228) (lf 974965) (lf 974965))) (node (node (lf 1677910025) (lf 9150593950447406153752) (lf 1677910025) (lf 1677910025)) (node (lf 1597507) (lf 9150666019036560490540) (lf 1597507) (lf 1597507)) (node (lf 14832853149) (lf 1130531058946473992) (lf 14832853149) (lf 14832853149)) (node (lf 1007723) (lf 8191291199919214952470) (lf 1007723) (lf 1007723))) (node (node (lf 2885984291) (lf 8265060165114212745244) (lf 2885984291) (lf 2885984291)) (node (lf 15638143173) (lf 8412670160794827784246) (lf 15638143173) (lf 15638143173)) (node (lf 130307497435301) (lf 1130507971080994852) (lf 130307497435301) (lf 130307497435301)) (lf 3162395))) (node (node (node (lf 4630618117) (lf 3277151) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 126456320278586) (lf 130303739125925) (lf 130303739125925)) (node (lf 132506252353741) (lf 8855401042256591503444) (lf 132506252353741) (lf 132506252353741)) (node (lf 7315497005) (lf 1103512764549021776) (lf 7315497005) (lf 7315497005))) (node (node (lf 46732801122323) (lf 116558433779736) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802505322647) (lf 6863008545114027376684) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691900407449987498008) (lf 128658162139236) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2007251) (lf 7969669056758351577100) (lf 2007251) (lf 2007251))) (node (node (lf 50029725442067) (lf 116558702215196) (lf 50029725442067) (lf 50029725442067)) (node (lf 55531042086981) (lf 7822338320538517733428) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025195735) (lf 1130514566540247052) (lf 123710025195735) (lf 123710025195735)) (node (lf 2105581) (lf 7674638261661448142890) (lf 2105581) (lf 2105581))) (node (node (lf 8338730055520019054755) (lf 9150548916650155622428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 8634112154473037873206) (lf 58829979623499) (lf 58829979623499)) (node (lf 65427854647335) (lf 1130512369261789222) (lf 65427854647335) (lf 65427854647335)) (lf 3309863))) (node (node (node (lf 1188963496839159812) (lf 3359083) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 4228243495) (lf 125358553464916) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 8855473099850629562452) (lf 1744981) (lf 1744981)) (node (lf 1648379043718676526) (lf 7453115184498247565320) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 117108257235077) (lf 9150359763266782461976) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638710399003) (lf 8265060173910305767468) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794139) (lf 138002266234954) (lf 1794139) (lf 1794139)) (node (lf 958549) (lf 8781343814799604269076) (lf 958549) (lf 958549))) (node (node (lf 981886983818403986) (lf 8855211860285916020764) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14295801989) (lf 9150566944242804670516) (lf 14295801989) (lf 14295801989)) (node (lf 9445746397716005191888) (lf 1130525562193559572) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3227907)) (node (node (lf 1026919682631049378) (lf 9150638988642703196188) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1679437) (lf 8634058113476532584506) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 1130507971886301232) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522869))) (node (node (node (lf 112711552966797) (lf 3506545) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959873587) (lf 128657491050586) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 8855464093750886432854) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577312605488510992464) (lf 6272631650169745866760) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10256777031044749778962) (lf 7896161310237346398232) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 4094124061) (lf 8855419034664868462636) (lf 4094124061) (lf 4094124061)) (node (lf 9224362949183415074970) (lf 1103478674856214536) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16577781975) (lf 8781388851895389683734) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312397) (lf 7822239228152575868956) (lf 10537312397) (lf 10537312397)) (node (lf 1761479) (lf 7896044233139708969014) (lf 1761479) (lf 1761479)) (node (lf 8634112179769926238370) (lf 1130496975293464602) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195149)) (node (node (lf 1400875) (lf 131952938975276) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 8634031101774372962380) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712016103) (lf 1103492972131467326) (lf 16712016103) (lf 16712016103)) (lf 3260743)))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 125356540198966) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 9150611993433217990732) (lf 62128917192781) (lf 62128917192781)) (node (lf 9224435015574619766954) (lf 1103496271471706186) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 10134659219) (lf 3506557) (lf 10134659219) (lf 10134659219)) (node (lf 1098977826827436180) (lf 136355548954736) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798001593970114710) (lf 131956025983066) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974947) (lf 7674512144379207122956) (lf 974947) (lf 974947))) (node (node (lf 5972893717) (lf 9150620972045170425880) (lf 5972893717) (lf 5972893717)) (node (lf 6644359235) (lf 8043600170231632674868) (lf 6644359235) (lf 6644359235)) (node (lf 14832804045) (lf 1103463281961631756) (lf 14832804045) (lf 14832804045)) (node (lf 2056411) (lf 7231889378995314442276) (lf 2056411) (lf 2056411))) (node (node (lf 3422904355) (lf 9150503880653881835548) (lf 3422904355) (lf 3422904355)) (node (lf 14564335753) (lf 8043744286519220420662) (lf 14564335753) (lf 14564335753)) (node (lf 9003074083391570215076) (lf 1130514568150859812) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293467))) (node (node (node (lf 9463472261) (lf 3490145) (lf 9463472261) (lf 9463472261)) (node (lf 792728653582860428) (lf 116561923440716) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 8412697198885266473044) (lf 6107603027) (lf 6107603027)) (node (lf 15906726061) (lf 1044953869060997208) (lf 15906726061) (lf 15906726061))) (node (node (lf 46731190509573) (lf 125354526933016) (lf 46731190509573) (lf 46731190509573)) (node (lf 1107989974220161174) (lf 8412535047308448284716) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272279) (lf 128658296356966) (lf 15101272279) (lf 15101272279)) (node (lf 2023635) (lf 7969732107153134878732) (lf 2023635) (lf 2023635))) (node (node (lf 50031738707987) (lf 125354795368476) (lf 50031738707987) (lf 50031738707987)) (node (lf 11953940561512599404548) (lf 8633995059783214399540) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1843297) (lf 1103509461450686476) (lf 1843297) (lf 1843297)) (node (lf 1941725) (lf 8781650085962545086532) (lf 1941725) (lf 1941725))) (node (node (lf 55528894275589) (lf 119857237147676) (lf 55528894275589) (lf 55528894275589)) (node (lf 1486246157188948034) (lf 131953610063926) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 131407277777095) (lf 1130531060959739942) (lf 131407277777095) (lf 131407277777095)) (lf 3244331))) (node (node (node (lf 145137145610249) (lf 3506539) (lf 145137145610249) (lf 145137145610249)) (node (lf 62125695688749) (lf 136353669906516) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974726248130400632852) (lf 9150666041026793046100) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194343) (lf 6272559592575707807752) (lf 16175194343) (lf 16175194343))) (node (node (lf 117110136348821) (lf 98966247473176) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576050203) (lf 9150503889449974857772) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 1130480481410842632) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007253) (lf 7674584206371291693076) (lf 2007253) (lf 2007253))) (node (node (lf 33537051025429) (lf 7527082315773431414812) (lf 33537051025429) (lf 33537051025429)) (node (lf 125907840311429) (lf 8486529193584326639668) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181492323) (lf 1130494776001740822) (lf 7181492323) (lf 7181492323)) (lf 3293443)) (node (node (lf 1026919682631049348) (lf 136349911810076) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 42336231399437) (lf 123157785346106) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500755045) (lf 1130512369932877872) (lf 66527500755045) (lf 66527500755045)) (lf 3391803))) (node (node (node (lf 112161730035853) (lf 3473779) (lf 112161730035853) (lf 112161730035853)) (node (lf 12550840499) (lf 126458870415456) (lf 12550840499) (lf 12550840499)) (node (lf 65427317907527) (lf 8855473100950141190230) (lf 65427317907527) (lf 65427317907527)) (node (lf 132507192074417) (lf 8781505937789120135176) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 100615582834835) (lf 116558433779736) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564735) (lf 8634085127377715462188) (lf 1564735) (lf 1564735)) (node (lf 6241869909) (lf 1103489669972656136) (lf 6241869909) (lf 6241869909)) (node (lf 2039929) (lf 6494019608349008805910) (lf 2039929) (lf 2039929))) (node (node (lf 4228112411) (lf 8633895967397272535068) (lf 4228112411) (lf 4228112411)) (node (lf 15503909063) (lf 9150422830154240180278) (lf 15503909063) (lf 15503909063)) (node (lf 59930430971973) (lf 1103490770692259866) (lf 59930430971973) (lf 59930430971973)) (lf 3244303)) (node (node (lf 10994520702001000833058) (lf 112162266251316) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 8707800064226900869260) (lf 8043744298613848326220) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712081641) (lf 1130525565012131902) (lf 16712081641) (lf 16712081641)) (lf 3195211)))) (node (node (node (node (lf 1597603) (lf 3424599) (lf 1597603) (lf 1597603)) (node (lf 33538124849165) (lf 136351656640566) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396716473473078755344) (lf 126457528238156) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7315742821) (lf 1130525565817438282) (lf 7315742821) (lf 7315742821))) (node (node (lf 10403111059) (lf 8633778871607937433624) (lf 10403111059) (lf 10403111059)) (node (lf 4228309015) (lf 7527082324569524437036) (lf 4228309015) (lf 4228309015)) (node (lf 48934106603545) (lf 125359358771296) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007667) (lf 8781316788803793485836) (lf 1007667) (lf 1007667))) (node (node (lf 10268893321) (lf 9150666008041444212760) (lf 10268893321) (lf 10268893321)) (node (lf 15235326147) (lf 100067638165556) (lf 15235326147) (lf 15235326147)) (node (lf 1826911) (lf 1130488178260787212) (lf 1826911) (lf 1826911)) (node (lf 893021) (lf 7231916400593078714404) (lf 893021) (lf 893021))) (node (node (lf 11476967587) (lf 8265096193911231774748) (lf 11476967587) (lf 11476967587)) (node (lf 972891882010476680) (lf 8265123229802647207990) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 61029942616135) (lf 1130525563267301412) (lf 61029942616135) (lf 61029942616135)) (lf 3424547))) (node (node (node (lf 10000375941) (lf 3424613) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693858444) (lf 125358016593996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916739) (lf 8486511196778003169364) (lf 14295916739) (lf 14295916739)) (node (lf 15906676941) (lf 1071978764957499486) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108257235091) (lf 136349643374616) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421721) (lf 7822257251347178405932) (lf 3691421721) (lf 3691421721)) (node (lf 136904298930389) (lf 131957099724906) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056371) (lf 8560081960708442816524) (lf 2056371) (lf 2056371))) (node (node (lf 10404369013426501148690) (lf 1277980) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 15369543875) (lf 8634031088580233429044) (lf 15369543875) (lf 15369543875)) (node (lf 1585320401457348696) (lf 1130493676355878932) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2105593) (lf 8781650096957661364312) (lf 2105593) (lf 2105593))) (node (node (lf 99517413499043) (lf 8855446047466539712540) (lf 99517413499043) (lf 99517413499043)) (node (lf 120410282221763) (lf 7896161328929044070458) (lf 120410282221763) (lf 120410282221763)) (node (lf 127008828350631) (lf 1130511270018580522) (lf 127008828350631) (lf 127008828350631)) (lf 3178801))) (node (node (node (lf 42333143932933) (lf 3260783) (lf 42333143932933) (lf 42333143932933)) (node (lf 11216124826914795126800) (lf 125358687682646) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510599237781) (lf 119861129461846) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856946257) (lf 7969660047360073564168) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7822230220957885309074) (lf 7896026202248525037592) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 94905178124558541550600218) (lf 8412670155297269645356) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584816600607743361050) (lf 1103466580228128776) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121147479) (lf 8781415872393642328084) (lf 8121147479) (lf 8121147479))) (node (node (lf 10478164998020038606860) (lf 8412526031313100505116) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 179226167271490) (lf 9150620987438333214772) (lf 179226167271490) (lf 179226167271490)) (node (lf 15772459235) (lf 1130512368188047382) (lf 15772459235) (lf 15772459235)) (lf 3514795)) (node (node (lf 1324114369164140578) (lf 112161729380396) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 100344827939109294114947140) (lf 8855491099955487916090) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1621361843598311524) (lf 1130517867491098672) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3309887))) (node (node (node (lf 385055) (lf 3408249) (lf 385055) (lf 385055)) (node (lf 12282388643) (lf 1835104) (lf 12282388643) (lf 12282388643)) (node (lf 119311441748119) (lf 136353804124246) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303419314353) (lf 8191327221019652587528) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 100065759912082) (lf 9150548914451132366872) (lf 100065759912082) (lf 100065759912082)) (node (lf 11732412989545260630046) (lf 9150611975841031946284) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510321741) (lf 1130514566271811592) (lf 6510321741) (lf 6510321741)) (node (lf 13872496543863466164312) (lf 7305766419586253045782) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6375858207) (lf 8264979100320919928860) (lf 6375858207) (lf 6375858207)) (node (lf 15638077639) (lf 8043699250522946633782) (lf 15638077639) (lf 15638077639)) (node (lf 107598678076773038304280612) (lf 1130517866014703642) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178773)) (node (node (lf 102815948431523) (lf 123157382692916) (lf 102815948431523) (lf 102815948431523)) (node (lf 1712331) (lf 8412697194487219961932) (lf 1712331) (lf 1712331)) (node (lf 59930564976683) (lf 1130525565414785092) (lf 59930564976683) (lf 59930564976683)) (lf 3342667))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 286725) (lf 286725)) (node (lf 128654404575394) (lf 136351522422836) (lf 128654404575394) (lf 128654404575394)) (node (lf 1827019) (lf 8412724216084984234060) (lf 1827019) (lf 1827019)) (node (lf 109412288176133265261609002) (lf 1130517868967493702) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 3288473609) (lf 3187075) (lf 3288473609) (lf 3288473609)) (node (lf 3557187605) (lf 1867876) (lf 3557187605) (lf 3557187605)) (node (lf 122609976533143) (lf 125358956118106) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445818464107209818288) (lf 6124985642184786214924) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1253401) (lf 119856968712216) (lf 1253401) (lf 1253401)) (node (lf 2105535) (lf 8855491092258906521644) (lf 2105535) (lf 2105535)) (node (lf 15101305051) (lf 1103503963624030216) (lf 15101305051) (lf 15101305051)) (node (lf 1121531563521933528) (lf 7453367393773962166294) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15033663640) (lf 102265050841116) (lf 15033663640) (lf 15033663640)) (node (lf 14564335813) (lf 7896161326730020814902) (lf 14564335813) (lf 14564335813)) (node (lf 130307497681061) (lf 1130494776941264932) (lf 130307497681061) (lf 130307497681061)) (lf 3277079))) (node (node (node (lf 2483101701) (lf 3473755) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 119859250413626) (lf 97318390292621) (lf 97318390292621)) (node (lf 1974481) (lf 136353133035596) (lf 1974481) (lf 1974481)) (node (lf 7584194605) (lf 1130525566220091472) (lf 7584194605) (lf 7584194605))) (node (node (lf 7748434236364146507923) (lf 100065759117336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 8633886968994110799916) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332377) (lf 9150621013826612281444) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023669) (lf 7231799293808627335180) (lf 2023669) (lf 2023669))) (node (node (lf 14563877001) (lf 100066027552796) (lf 14563877001) (lf 14563877001)) (node (lf 1613893) (lf 8855274923874838855732) (lf 1613893) (lf 1613893)) (node (lf 1576312652513886238) (lf 1130500272888872972) (lf 1576312652513886238) (lf 1576312652513886238)) (node (lf 2056429) (lf 7305766428382346068006) (lf 2056429) (lf 2056429))) (node (node (lf 15235080355) (lf 9150539909450900865052) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 8634085132875273601078) (lf 1663051) (lf 1663051)) (node (lf 56631493189671) (lf 1130500274633703462) (lf 56631493189671) (lf 56631493189671)) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3228009) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 117661971955796) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 8486529211176512684116) (lf 14698569923) (lf 14698569923)) (node (lf 62129856929895) (lf 6272523563778688778248) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 99516339658901) (lf 7895981166252251250712) (lf 99516339658901) (lf 99516339658901)) (node (lf 171531867439128) (lf 102266124582956) (lf 171531867439128) (lf 171531867439128)) (node (lf 15101272217) (lf 137999850315814) (lf 15101272217) (lf 15101272217)) (node (lf 2007157) (lf 8781325800401094754324) (lf 2007157) (lf 2007157))) (node (node (lf 102265051635858) (lf 8412490002516081475612) (lf 102265051635858) (lf 102265051635858)) (node (lf 15369609413) (lf 9150548929844295155764) (lf 15369609413) (lf 15369609413)) (node (lf 15101321425) (lf 1130512368053829652) (lf 15101321425) (lf 15101321425)) (lf 3187075)) (node (node (lf 125905692565637) (lf 125354795368476) (lf 125905692565637) (lf 125905692565637)) (node (lf 15772377291) (lf 8265105217603160948794) (lf 15772377291) (lf 15772377291)) (node (lf 9076870068535266394278) (lf 1130525563669954602) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424565))) (node (node (node (lf 9887797121271134814221) (lf 3441009) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 1466419) (lf 1753174) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 123159664394326) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129722695761) (lf 7674521149379438624776) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47830836387863) (lf 8633995044390051610648) (lf 47830836387863) (lf 47830836387863)) (node (lf 1126002723126591642) (lf 9150548925446248644652) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956933029675210) (lf 1130494775062216712) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130791) (lf 6272631657866327261206) (lf 16712130791) (lf 16712130791))) (node (node (lf 14832345243) (lf 98966515908636) (lf 14832345243) (lf 14832345243)) (node (lf 1630403) (lf 131953475846196) (lf 1630403) (lf 1630403)) (node (lf 15504007331) (lf 1130534358420930582) (lf 15504007331) (lf 15504007331)) (lf 3293449)) (node (node (lf 15436406946) (lf 125355869110316) (lf 15436406946) (lf 15436406946)) (node (lf 114912724082829) (lf 8043735291414593568844) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257893) (lf 1130534360165761072) (lf 15638257893) (lf 15638257893)) (lf 3162439)))) (node (node (node (node (lf 548899) (lf 3375445) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 116560447045686) (lf 1417261) (lf 1417261)) (node (lf 1958111) (lf 123158993305676) (lf 1958111) (lf 1958111)) (node (lf 129207851638955) (lf 1130531063107223622) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 1884262) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571222) (lf 8855491117547673960538) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 958563) (lf 7231790286609372577804) (lf 958563) (lf 958563))) (node (node (lf 48929945346057) (lf 123155503644696) (lf 48929945346057) (lf 48929945346057)) (node (lf 4765294659) (lf 131952938975276) (lf 4765294659) (lf 4765294659)) (node (lf 15101305045) (lf 1103512759717183496) (lf 15101305045) (lf 15101305045)) (node (lf 1007707) (lf 8191327228716233981974) (lf 1007707) (lf 1007707))) (node (node (lf 2886000675) (lf 8412634117704157593628) (lf 2886000675) (lf 2886000675)) (node (lf 14564237449) (lf 8634031089679745056822) (lf 14564237449) (lf 14564237449)) (node (lf 9003074085041039229124) (lf 1103489671851704356) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195163))) (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (node (lf 97318390243469) (lf 128655343566906) (lf 97318390243469) (lf 97318390243469)) (node (lf 16175079633) (lf 9150548947436481200212) (lf 16175079633) (lf 16175079633)) (node (lf 16175177963) (lf 1130534362313244752) (lf 16175177963) (lf 16175177963))) (node (node (lf 29139004497941) (lf 117657945423896) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968320663) (lf 7527091331768779194412) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 131956697071716) (lf 14564384981) (lf 14564384981)) (node (lf 2007219) (lf 7453178237092054122508) (lf 2007219) (lf 2007219))) (node (node (lf 50031738724379) (lf 117658213859356) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412128261) (lf 8043699249423435006004) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101321435) (lf 1130517865075179532) (lf 15101321435) (lf 15101321435)) (node (lf 2105565) (lf 8560081977201117233194) (lf 2105565) (lf 2105565))) (node (node (lf 1351717) (lf 117658213859356) (lf 1351717) (lf 1351717)) (node (lf 58829979607107) (lf 9150620988537844842550) (lf 58829979607107) (lf 58829979607107)) (node (lf 108203214782563847118798918) (lf 1130514568285077542) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3326247))) (node (node (node (lf 1188963496839159812) (lf 3391851) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 7449468967) (lf 126458065109076) (lf 7449468967) (lf 7449468967)) (node (lf 46734814781461) (lf 126458065109076) (lf 46734814781461) (lf 46734814781461)) (node (lf 1648378493627318318) (lf 7674476113383164837896) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 117110136316053) (lf 94568200896536) (lf 117110136316053) (lf 117110136316053)) (node (lf 33539064422427) (lf 8412634126500250615852) (lf 33539064422427) (lf 33539064422427)) (node (lf 52233044189211) (lf 134704134053968) (lf 52233044189211) (lf 52233044189211)) (node (lf 958517) (lf 6272631656766815633428) (lf 958517) (lf 958517))) (node (node (lf 119859250946194) (lf 9150359765465805717532) (lf 119859250946194) (lf 119859250946194)) (node (lf 15369543813) (lf 119858847760436) (lf 15369543813) (lf 15369543813)) (node (lf 1859683) (lf 1130534358286712852) (lf 1859683) (lf 1859683)) (lf 3252619)) (node (node (lf 1026915284114751620) (lf 128653330300956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 119859250413626) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870067985174806694) (lf 1103489672657010736) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178809))) (node (node (node (lf 94568470126724) (lf 3359091) (lf 94568470126724) (lf 94568470126724)) (node (lf 3691405347) (lf 131956025983066) (lf 3691405347) (lf 3691405347)) (node (lf 52232775720983) (lf 9150611998930776129622) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312605488510992432) (lf 6493992579054663139336) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10256777044238889312274) (lf 8265096191712208519192) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 4094074925) (lf 9150566939844758159404) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956382669815962) (lf 1130500272620437512) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577781943) (lf 7010510428015306260502) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832345237) (lf 7896026204447548293148) (lf 14832345237) (lf 14832345237)) (node (lf 1892551) (lf 8043618185729653817398) (lf 1892551) (lf 1892551)) (node (lf 1876069) (lf 1130500273828397082) (lf 1876069) (lf 1876069)) (lf 3244301)) (node (node (lf 58827026571307) (lf 1409068) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912724033677) (lf 8855392030659290234956) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803301) (lf 1130514569895690302) (lf 136905372803301) (lf 136905372803301)) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (node (lf 33538124898341) (lf 126456051843126) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192721) (lf 125358016593996) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224444022773874507946) (lf 1130517869235929162) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 10403094675) (lf 3539325) (lf 10403094675) (lf 10403094675)) (node (lf 134152566636692) (lf 1966192) (lf 134152566636692) (lf 134152566636692)) (node (lf 1777753) (lf 136354072559706) (lf 1777753) (lf 1777753)) (node (lf 974931) (lf 7969660049559096819724) (lf 974931) (lf 974931))) (node (node (lf 5972893705) (lf 8855491081263790243864) (lf 5972893705) (lf 5972893705)) (node (lf 13356277955) (lf 8486322028001467220020) (lf 13356277955) (lf 13356277955)) (node (lf 14832803997) (lf 666609718919331852) (lf 14832803997) (lf 14832803997)) (node (lf 2056379) (lf 7453250307880231714852) (lf 2056379) (lf 2056379))) (node (node (lf 6644129827) (lf 112160655638556) (lf 6644129827) (lf 6644129827)) (node (lf 15638077577) (lf 8486466144289054965814) (lf 15638077577) (lf 15638077577)) (node (lf 9003074085041038983332) (lf 1103496268921569316) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3440925))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 1062946280693907620) (lf 117661435084876) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107619411) (lf 8634058127770183745620) (lf 6107619411) (lf 6107619411)) (node (lf 16175177957) (lf 1071975466422616152) (lf 16175177957) (lf 16175177957))) (node (node (lf 46732801187861) (lf 126454038577176) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107986125593821334) (lf 8633895976193365557292) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711885015) (lf 131956831289446) (lf 16711885015) (lf 16711885015)) (node (lf 2023603) (lf 8191093036038052151308) (lf 2023603) (lf 2023603))) (node (node (lf 10404224882845128286226) (lf 126454307012636) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11953940565910645915652) (lf 9150503893848021368884) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 53332690051153) (lf 1130534357749841932) (lf 53332690051153) (lf 53332690051153)) (node (lf 1153058959936815324) (lf 7969930299621600002122) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 10773132750418740527108) (lf 8412724189696705167388) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13758980291) (lf 136351656640566) (lf 13758980291) (lf 13758980291)) (node (lf 131407277777063) (lf 1130534359494672422) (lf 131407277777063) (lf 131407277777063)) (lf 3309867))) (node (node (node (lf 10268778629) (lf 3539307) (lf 10268778629) (lf 10268778629)) (node (lf 62125695672337) (lf 1736788) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762974726246480931749908) (lf 131955623329876) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16040943847) (lf 6493920521460625080328) (lf 16040943847) (lf 16040943847))) (node (node (lf 117110136283269) (lf 6863008534118911098904) (lf 117110136283269) (lf 117110136283269)) (node (lf 32439015923739) (lf 112161729380396) (lf 32439015923739) (lf 32439015923739)) (node (lf 50033349713947) (lf 1130484879457419272) (lf 50033349713947) (lf 50033349713947)) (node (lf 2007221) (lf 8191093040436098662420) (lf 2007221) (lf 2007221))) (node (node (lf 33537051025421) (lf 7822230220953321111580) (lf 33537051025421) (lf 33537051025421)) (node (lf 125908377182341) (lf 8634103146174271488052) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181459523) (lf 1130496975025029142) (lf 7181459523) (lf 7181459523)) (lf 3318163)) (node (node (lf 1368103) (lf 98967589650476) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 8634112156672061128762) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642343) (lf 1103492971191943216) (lf 66528037642343) (lf 66528037642343)) (lf 3473723))) (node (node (node (lf 918828892453707908) (lf 3506547) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12148170915) (lf 128657893703776) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 126458199326806) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507057856721) (lf 7453367386077380771848) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118207768879251) (lf 8265105198911463276568) (lf 118207768879251) (lf 118207768879251)) (node (lf 11732412989545260630046) (lf 123156845821996) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241869901) (lf 1103490769484300296) (lf 6241869901) (lf 6241869901)) (node (lf 8121147497) (lf 7969759134248457289750) (lf 8121147497) (lf 8121147497))) (node (node (lf 6375596059) (lf 9150404801462079504412) (lf 6375596059) (lf 6375596059)) (node (lf 14564253893) (lf 102266795671606) (lf 14564253893) (lf 14564253893)) (node (lf 57731139018789) (lf 1130512368456482842) (lf 57731139018789) (lf 57731139018789)) (lf 3260687)) (node (node (lf 10994736874783114616866) (lf 116560312827956) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 8707854109071898132620) (lf 8634040108973627719756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1117024664621465828) (lf 1130531062570352702) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3244363)))) (node (node (node (node (lf 106663500726404) (lf 3277145) (lf 106663500726404) (lf 106663500726404)) (node (lf 90673421238059478307651620) (lf 1490998) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1513271053890756624) (lf 8855491109851092566092) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7315742797) (lf 1130531063375659082) (lf 7315742797) (lf 7315742797))) (node (node (lf 12013723795) (lf 9150287705672744402968) (lf 12013723795) (lf 12013723795)) (node (lf 3691307031) (lf 7822230229749414133804) (lf 3691307031) (lf 3691307031)) (node (lf 66526963769431) (lf 126458870415456) (lf 66526963769431) (lf 66526963769431)) (node (lf 811091) (lf 6051207673089068548108) (lf 811091) (lf 811091))) (node (node (lf 14563877015) (lf 131951596797976) (lf 14563877015) (lf 14563877015)) (node (lf 14161600707) (lf 7896044232040197341236) (lf 14161600707) (lf 14161600707)) (node (lf 53332690034775) (lf 738667312957390860) (lf 53332690034775) (lf 53332690034775)) (node (lf 892989) (lf 7453277329477995986980) (lf 892989) (lf 892989))) (node (node (lf 12013838499) (lf 8412670146501176623132) (lf 12013838499) (lf 12013838499)) (node (lf 1044949476048404616) (lf 8486484158687564480566) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 61029942616103) (lf 1103509463061299236) (lf 61029942616103) (lf 61029942616103)) (lf 3195173))) (node (node (node (lf 11074117765) (lf 3457381) (lf 11074117765) (lf 11074117765)) (node (lf 3288719403) (lf 128656551526476) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 8634085149367948017748) (lf 14295916691) (lf 14295916691)) (node (lf 15906676909) (lf 1130534363252768862) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516339626131) (lf 1245208) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120623157) (lf 8486340038001930223660) (lf 8120623157) (lf 8120623157)) (node (lf 16711885013) (lf 136355146301546) (lf 16711885013) (lf 16711885013)) (node (lf 1859795) (lf 6493929535256949604372) (lf 1859795) (lf 1859795))) (node (node (lf 102814874558611) (lf 6641602571436743295004) (lf 102814874558611) (lf 102814874558611)) (node (lf 117111747289283) (lf 9150539922645040398388) (lf 117111747289283) (lf 117111747289283)) (node (lf 1585320401457348688) (lf 1130494775867523092) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17248952545) (lf 8781695132953935151192) (lf 17248952545) (lf 17248952545))) (node (node (lf 125905692565667) (lf 9150593952646429409308) (lf 125905692565667) (lf 125905692565667)) (node (lf 129206375243971) (lf 8265096210403906191418) (lf 129206375243971) (lf 129206375243971)) (node (lf 135805726941351) (lf 1130512369530224682) (lf 135805726941351) (lf 135805726941351)) (lf 3211569))) (node (node (node (lf 42334217805837) (lf 3285391) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369155862660497424) (lf 126458199326806) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 119311307415701) (lf 8412724221582542372950) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856946225) (lf 8781316786604770230280) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7822230218758660702340) (lf 8043600154838469885976) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015911211163) (lf 8634031084182186917932) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350171) (lf 1130488177992351752) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121147447) (lf 7453367392674450538516) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663780156267462668) (lf 8486313007608072929308) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 179227241013314) (lf 126455917625396) (lf 179227241013314) (lf 179227241013314)) (node (lf 15369789635) (lf 1130514567211335702) (lf 15369789635) (lf 15369789635)) (lf 3178761)) (node (node (lf 1324114369164197927) (lf 116559775957036) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 100344827939109294114947084) (lf 128655343566906) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1621361844068098150) (lf 1103500667773452336) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3350935))) (node (node (node (lf 148437157003280) (lf 3424633) (lf 148437157003280) (lf 148437157003280)) (node (lf 12282388627) (lf 126459138850916) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881943) (lf 8412724223781565628506) (lf 122610110881943) (lf 122610110881943)) (node (lf 132506789224625) (lf 8781650052977196253192) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 117657945956498) (lf 117657945423896) (lf 117657945956498) (lf 117657945956498)) (node (lf 12819325111) (lf 125355869110316) (lf 12819325111) (lf 12819325111)) (node (lf 6510321693) (lf 1103496267042521096) (lf 6510321693) (lf 6510321693)) (node (lf 141303956185305) (lf 7674701301061115166742) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1286297) (lf 8486340029205837201436) (lf 1286297) (lf 1286297)) (node (lf 14027382921) (lf 8412634131997808754742) (lf 14027382921) (lf 14027382921)) (node (lf 107598678058756990325784612) (lf 1130522264061280282) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3277077)) (node (node (lf 129204227498147) (lf 125356405981236) (lf 129204227498147) (lf 129204227498147)) (node (lf 1712327) (lf 8634058123372137234508) (lf 1712327) (lf 1712327)) (node (lf 61030076801067) (lf 1103509465208782916) (lf 61030076801067) (lf 61030076801067)) (lf 3375437))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 548869) (lf 548869)) (node (lf 128655344107691) (lf 1474612) (lf 128655344107691) (lf 128655344107691)) (node (lf 1958091) (lf 8634085144969901506636) (lf 1958091) (lf 1958091)) (node (lf 109412288176133265261412394) (lf 1103500669249847366) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5435957257) (lf 3219847) (lf 5435957257) (lf 5435957257)) (node (lf 4094074917) (lf 128658296356966) (lf 4094074917) (lf 4094074917)) (node (lf 135804116066455) (lf 8634112174264247173210) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445818464106941382832) (lf 6272559594774731063308) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 13745439023113) (lf 8412724187497681911832) (lf 13745439023113) (lf 13745439023113)) (node (lf 2105521) (lf 9150638997438796218412) (lf 2105521) (lf 2105521)) (node (lf 14832853205) (lf 1130525561388253192) (lf 14832853205) (lf 14832853205)) (node (lf 1153058410180968664) (lf 7674728322658879438870) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1335331) (lf 7822338307344378200092) (lf 1335331) (lf 1335331)) (node (lf 15638077637) (lf 8043735279319965663286) (lf 15638077637) (lf 15638077637)) (node (lf 130307766132901) (lf 1130496975964553252) (lf 130307766132901) (lf 130307766132901)) (lf 3293463))) (node (node (node (lf 4630585349) (lf 3490139) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577771) (lf 123157785346106) (lf 130304007577771) (lf 130304007577771)) (node (lf 15101206733) (lf 8265105231896812109908) (lf 15101206733) (lf 15101206733)) (node (lf 7315693645) (lf 1103509466014089296) (lf 7315693645) (lf 7315693645))) (node (node (lf 1220629) (lf 102264782405656) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 9150395803058917769260) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865689) (lf 126459138850916) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056437) (lf 7453160222693544607756) (lf 2056437) (lf 2056437))) (node (node (lf 972861642219094152) (lf 102265050841116) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 46734412128323) (lf 9150422829054728552500) (lf 46734412128323) (lf 46734412128323)) (node (lf 1576312652513853470) (lf 1130507969470382092) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 2056413) (lf 8191210143922015158310) (lf 2056413) (lf 2056413))) (node (node (lf 12013887651) (lf 116558702215196) (lf 12013887651) (lf 12013887651)) (node (lf 50032947060803) (lf 123157516910646) (lf 50032947060803) (lf 50032947060803)) (node (lf 65428391780423) (lf 1130507971215212582) (lf 65428391780423) (lf 65428391780423)) (lf 3227943))) (node (node (node (lf 7231862348606289805445) (lf 3309929) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4228243499) (lf 119860995244116) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 125358553464916) (lf 14698569875) (lf 14698569875)) (node (lf 1648379043718709350) (lf 6493884492663606050824) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 117108525703317) (lf 8633850929201975492632) (lf 117108525703317) (lf 117108525703317)) (node (lf 1531963) (lf 7822338316140471222316) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 138000118751274) (lf 16711884953) (lf 16711884953)) (node (lf 991349) (lf 6051225691885624573972) (lf 991349) (lf 991349))) (node (node (lf 119857237680274) (lf 8486276978811053899804) (lf 119857237680274) (lf 119857237680274)) (node (lf 13758931077) (lf 117659824472116) (lf 13758931077) (lf 13758931077)) (node (lf 15101305049) (lf 1130514567077117972) (lf 15101305049) (lf 15101305049)) (lf 3195139)) (node (node (lf 125906229436549) (lf 8855473069064303984668) (lf 125906229436549) (lf 125906229436549)) (node (lf 129207314768067) (lf 9150548933142830039098) (lf 129207314768067) (lf 129207314768067)) (node (lf 8781695141208057757862) (lf 1130531061228175402) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473717))) (node (node (node (lf 112710479093893) (lf 3457393) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691421747) (lf 123159932829786) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834291348) (lf 8486529212276024311894) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129722695729) (lf 7969669054559328321544) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 47832447000599) (lf 9150503878454858579992) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124085) (lf 117659287601196) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029675162) (lf 1103475376321282056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712130775) (lf 6493992586751244533782) (lf 16712130775) (lf 16712130775))) (node (node (lf 86322065875085) (lf 6863008536317934354460) (lf 86322065875085) (lf 86322065875085)) (node (lf 14430036163) (lf 136351522422836) (lf 14430036163) (lf 14430036163)) (node (lf 15772442819) (lf 1130493676758532122) (lf 15772442819) (lf 15772442819)) (lf 3326217)) (node (node (lf 15436529831) (lf 126455380754476) (lf 15436529831) (lf 15436529831)) (node (lf 121509793849541) (lf 8265096220299510841420) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905372803303) (lf 1103490773108179006) (lf 136905372803303) (lf 136905372803303)) (lf 3211591)))) (node (node (node (node (lf 1161964990027153412) (lf 3391829) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 26941055131685) (lf 117659958689846) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071978771065159878) (lf 8634103159368411021388) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9224444023324234498250) (lf 1103512763877933126) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1812111379) (lf 3441021) (lf 1812111379) (lf 1812111379)) (node (lf 134152566751396) (lf 131957099724906) (lf 134152566751396) (lf 134152566751396)) (node (lf 9076770979996205891734) (lf 9150639022727563657306) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958547) (lf 7305577262904345001996) (lf 958547) (lf 958547))) (node (node (lf 5972893719) (lf 9150611964845915668504) (lf 5972893719) (lf 5972893719)) (node (lf 5033730115) (lf 136350985551916) (lf 5033730115) (lf 5033730115)) (node (lf 15101305037) (lf 1130534357481406472) (lf 15101305037) (lf 15101305037)) (node (lf 1007675) (lf 8191327230915257237530) (lf 1007675) (lf 1007675))) (node (node (lf 3422871587) (lf 8633995046589074866204) (lf 3422871587) (lf 3422871587)) (node (lf 15637979273) (lf 9150539923744552026166) (lf 15637979273) (lf 15637979273)) (node (lf 9003074085041039229092) (lf 1103490771363348516) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244315))) (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577765) (lf 131953878499386) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 117661971955796) (lf 1728595) (lf 1728595)) (node (lf 15906726117) (lf 1130525566756962392) (lf 15906726117) (lf 15906726117))) (node (node (lf 46731190542357) (lf 119856968712216) (lf 46731190542357) (lf 46731190542357)) (node (lf 855784546461073558) (lf 7822239236948668891180) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136903762043093) (lf 136354743648356) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056439) (lf 7453223273088327909388) (lf 2056439) (lf 2056439))) (node (node (lf 50029859659795) (lf 119857237147676) (lf 50029859659795) (lf 50029859659795)) (node (lf 55531042021381) (lf 8265060178308352278580) (lf 55531042021381) (lf 55531042021381)) (node (lf 14967070935) (lf 1103500665357533196) (lf 14967070935) (lf 14967070935)) (node (lf 2007277) (lf 8560262121186212380714) (lf 2007277) (lf 2007277))) (node (node (lf 29140078338083) (lf 8265123215508996046876) (lf 29140078338083) (lf 29140078338083)) (node (lf 1486237360156401730) (lf 126456051843126) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 108203214782563847118798886) (lf 1130517866820010022) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162411))) (node (node (node (lf 145136608681988) (lf 3441003) (lf 145136608681988) (lf 145136608681988)) (node (lf 7449600047) (lf 128657088397396) (lf 7449600047) (lf 7449600047)) (node (lf 51132995510293) (lf 8855491114249139077204) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192090855) (lf 5534689829625983565832) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 99516339626117) (lf 8633886957998994522136) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638576115755) (lf 8633995055385167888428) (lf 34638576115755) (lf 34638576115755)) (node (lf 51133398212635) (lf 138003608412254) (lf 51133398212635) (lf 51133398212635)) (node (lf 2040053) (lf 6493992585651732906004) (lf 2040053) (lf 2040053))) (node (node (lf 1286173) (lf 94568469331996) (lf 1286173) (lf 1286173)) (node (lf 125908377247941) (lf 9150593965840568942644) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040483) (lf 1130488178931875862) (lf 6913040483) (lf 6913040483)) (lf 3260675)) (node (node (lf 1026919682161262724) (lf 9150666010240467468316) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928820162635) (lf 8412724206189379584058) (lf 59928820162635) (lf 59928820162635)) (node (lf 1908841) (lf 1130511270421233712) (lf 1908841) (lf 1908841)) (lf 3277113))) (node (node (node (lf 112160656171140) (lf 3391859) (lf 112160656171140) (lf 112160656171140)) (node (lf 3691405331) (lf 1785946) (lf 3691405331) (lf 3691405331)) (node (lf 48934106488855) (lf 125358687682646) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312604388730732592) (lf 7010510420318724866056) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10256777044239291973655) (lf 8634031073187070640152) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 4094074909) (lf 119858310889516) (lf 4094074909) (lf 4094074909)) (node (lf 1810525) (lf 1103486371437723656) (lf 1810525) (lf 1810525)) (node (lf 16577650871) (lf 8191102048734865047574) (lf 16577650871) (lf 16577650871))) (node (node (lf 990878240020267148) (lf 8264961085922410414108) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503909063) (lf 8486340043499488362550) (lf 15503909063) (lf 15503909063)) (node (lf 59930430972003) (lf 1130507970409906202) (lf 59930430972003) (lf 59930430972003)) (lf 3162383)) (node (node (lf 58826892337187) (lf 100067638165556) (lf 58826892337187) (lf 58826892337187)) (node (lf 8707854109071898132676) (lf 9150539935839179931724) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175145189) (lf 1130517868430622782) (lf 16175145189) (lf 16175145189)) (lf 3342663)))) (node (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 128655075131446) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513262256791060496) (lf 8634112166567665778764) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1941613) (lf 1103500669518282826) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 2031736) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 8486529217773582450784) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007715) (lf 8191020978444014092300) (lf 1007715) (lf 1007715))) (node (node (lf 10268893333) (lf 9150638986443679940632) (lf 10268893333) (lf 10268893333)) (node (lf 13624713411) (lf 8633895980591412068404) (lf 13624713411) (lf 13624713411)) (node (lf 14832738461) (lf 1130484879725854732) (lf 14832738461) (lf 14832738461)) (node (lf 1007725) (lf 7674611236765148987428) (lf 1007725) (lf 1007725))) (node (node (lf 87650737709102135901454371) (lf 7896161312436369653788) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15638143113) (lf 9150548930943806783542) (lf 15638143113) (lf 15638143113)) (node (lf 1892455) (lf 1103500666968145956) (lf 1892455) (lf 1892455)) (lf 3490077))) (node (node (node (lf 11074084997) (lf 3375461) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693907596) (lf 119860458373196) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430150867) (lf 119860995244116) (lf 14430150867) (lf 14430150867)) (node (lf 16175177933) (lf 1103512765085892696) (lf 16175177933) (lf 16175177933))) (node (node (lf 83417800140907063963435012) (lf 128653061865496) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107989974220062870) (lf 9150404810258172526636) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564384921) (lf 136354877866086) (lf 14564384921) (lf 14564384921)) (node (lf 2056419) (lf 8560027917512914272268) (lf 2056419) (lf 2056419))) (node (node (lf 10404368998033204142098) (lf 131951865233436) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 13758931139) (lf 112162266251316) (lf 13758931139) (lf 13758931139)) (node (lf 53332690018385) (lf 1130485979774369812) (lf 53332690018385) (lf 53332690018385)) (node (lf 17249018097) (lf 8191327260602071187536) (lf 17249018097) (lf 17249018097))) (node (node (lf 10773348923200854310916) (lf 8486511165991677591580) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698520779) (lf 9150503897146556252218) (lf 14698520779) (lf 14698520779)) (node (lf 128108608413863) (lf 1130500274902138922) (lf 128108608413863) (lf 128108608413863)) (lf 3457325))) (node (node (node (lf 10201669764) (lf 3162479) (lf 10201669764) (lf 10201669764)) (node (lf 1369121227842879504) (lf 119861129461846) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 102762974726248130400518164) (lf 136353669906516) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 131957436268774) (lf 7010429355525432049672) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 6641530511650192507012) (lf 7527091320773662916632) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 94905178124558541550665770) (lf 7896161321232462676012) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357961290) (lf 1103464381204840456) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2023543) (lf 6494019607249497178132) (lf 2023543) (lf 2023543))) (node (node (lf 33537050976269) (lf 7896017197248293535772) (lf 33537050976269) (lf 33537050976269)) (node (lf 8412670172895966150788) (lf 9150611980239078457396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181459491) (lf 1130500273559961622) (lf 7181459491) (lf 7181459491)) (lf 3350935)) (node (node (lf 1324087980348203042) (lf 100067101294636) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 44535388872717) (lf 8855473085556978401338) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642341) (lf 1130514568956166192) (lf 66528037642341) (lf 66528037642341)) (lf 3211583))) (node (node (node (lf 253969) (lf 3252619) (lf 253969) (lf 253969)) (node (lf 12148170899) (lf 131956428636256) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 128657222615126) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507057856689) (lf 7674728314962298044424) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118209782161559) (lf 8412679151501408124952) (lf 118209782161559) (lf 118209782161559)) (node (lf 1432179320012783646) (lf 8634103141776224976940) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 6241869853) (lf 1130512367248523272) (lf 6241869853) (lf 6241869853)) (node (lf 8121147481) (lf 7969786155846221561878) (lf 8121147481) (lf 8121147481))) (node (node (lf 4228112407) (lf 100066027552796) (lf 4228112407) (lf 4228112407)) (node (lf 15637995717) (lf 7822338321638029361206) (lf 15637995717) (lf 15637995717)) (node (lf 59930162274341) (lf 1103492969715548186) (lf 59930162274341) (lf 59930162274341)) (lf 3293455)) (node (node (lf 10994736881380318609451) (lf 117659824472116) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 8707854107422429315212) (lf 117661435084876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1925227) (lf 1130534361105285182) (lf 1925227) (lf 1925227)) (lf 3260747)))) (node (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (node (lf 90673421238057828838834188) (lf 112162668904506) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712333) (lf 9150639015030982262860) (lf 1712333) (lf 1712333)) (node (lf 7315742765) (lf 1103512764146368586) (lf 7315742765) (lf 7315742765))) (node (node (lf 14161207443) (lf 85772107743256) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 8264952087519248678956) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348761) (lf 128657893703776) (lf 53332287348761) (lf 53332287348761)) (node (lf 811059) (lf 6272568601973985820684) (lf 811059) (lf 811059))) (node (node (lf 119307280507017) (lf 136349643374616) (lf 119307280507017) (lf 119307280507017)) (node (lf 14161633475) (lf 8264979113515059462196) (lf 14161633475) (lf 14161633475)) (node (lf 53332690034719) (lf 1130493675819008012) (lf 53332690034719) (lf 53332690034719)) (node (lf 761917) (lf 7674638258362913259556) (lf 761917) (lf 761917))) (node (node (lf 15235063971) (lf 8486457122796149047324) (lf 15235063971) (lf 15235063971)) (node (lf 1044953874094915720) (lf 8634058111277509328950) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 65427989127239) (lf 1044925281758674980) (lf 65427989127239) (lf 65427989127239)) (lf 3227941))) (node (node (node (lf 13221601413) (lf 3506533) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 131955086458956) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 8855446078252865290324) (lf 14698602707) (lf 14698602707)) (node (lf 15906480301) (lf 1130534363923857512) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108525670547) (lf 6715389545532692463640) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120623129) (lf 8633913990591875072044) (lf 8120623129) (lf 8120623129)) (node (lf 14564368537) (lf 136355548954736) (lf 14564368537) (lf 14564368537)) (node (lf 1859763) (lf 7010438369321756573716) (lf 1859763) (lf 1859763))) (node (node (lf 120407060603027) (lf 6715389547731715719196) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840311491) (lf 116560312827956) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401323098192) (lf 1130496974890811412) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 2105585)) (node (node (lf 125906229436579) (lf 123155772080156) (lf 125906229436579) (lf 125906229436579)) (node (lf 129207314784459) (lf 8634031091878768312378) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407143297191) (lf 1130514568553513002) (lf 131407143297191) (lf 131407143297191)) (lf 3244337))) (node (node (node (lf 9887652997286160605188) (lf 3309935) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1369155862660481040) (lf 128657222615126) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 9003002018649834406084) (lf 8634085150467459645526) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856913489) (lf 6272568599774962565128) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7822230220957683957892) (lf 8264961083723387158552) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1126004372998078634) (lf 8855392013067104190508) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 121510733373595) (lf 1103472077786349576) (lf 121510733373595) (lf 121510733373595)) (node (lf 7986798679) (lf 7674728321559367811092) (lf 7986798679) (lf 7986798679))) (node (node (lf 10478164998020038557708) (lf 8633886960198017777692) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1468229559387742274) (lf 8855491096656953032756) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 15369789603) (lf 1130517865746268182) (lf 15369789603) (lf 15369789603)) (lf 3211529)) (node (node (lf 10847144912193109418018) (lf 117659287601196) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 100344827939107644646129676) (lf 9150666026733141884986) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1621361844068098148) (lf 1130522265537675312) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3547567))) (node (node (node (lf 1140957193) (lf 3449251) (lf 1140957193) (lf 1140957193)) (node (lf 12550824099) (lf 128658162139236) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 8634085152666482901082) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445818464107210014928) (lf 5534689831825006821388) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 963870386017198226) (lf 8634058094784834912280) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819316918) (lf 8634112148975479734316) (lf 12819316918) (lf 12819316918)) (node (lf 6241820749) (lf 1130517864806744072) (lf 6241820749) (lf 6241820749)) (node (lf 9445854497302812360920) (lf 8191210135125922136086) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 15100780697) (lf 8633913981795782049820) (lf 15100780697) (lf 15100780697)) (node (lf 15638143175) (lf 8486421108292781178934) (lf 15638143175) (lf 15638143175)) (node (lf 107598678076771388835266596) (lf 1130525562596212762) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162391)) (node (node (lf 129205167038635) (lf 126455917625396) (lf 129205167038635) (lf 129205167038635)) (node (lf 1827025) (lf 8855419052257054507084) (lf 1827025) (lf 1827025)) (node (lf 61030076604459) (lf 1130534361507938372) (lf 61030076604459) (lf 61030076604459)) (lf 3391821))))) (node (node (node (node (node (lf 286739) (lf 3244369) (lf 286739) (lf 286739)) (node (lf 1053944578930204834) (lf 102266795671606) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1827015) (lf 8855446073854818779212) (lf 1827015) (lf 1827015)) (node (lf 109412288167125515646877738) (lf 1130525565549002822) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 5436219409) (lf 3375485) (lf 5436219409) (lf 5436219409)) (node (lf 4094074901) (lf 131956831289446) (lf 4094074901) (lf 4094074901)) (node (lf 9076798002144061571270) (lf 8855473103149164445786) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445818463007429755056) (lf 6493920523659648335884) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1677910037) (lf 8634085116382599184408) (lf 1677910037) (lf 1677910037)) (node (lf 17181425840) (lf 128654404042796) (lf 17181425840) (lf 17181425840)) (node (lf 14832853197) (lf 1103509461182251016) (lf 14832853197) (lf 14832853197)) (node (lf 2056315) (lf 7674755344256643710998) (lf 2056315) (lf 2056315))) (node (node (lf 2617548835) (lf 8043699236229295472668) (lf 2617548835) (lf 2617548835)) (node (lf 14027366537) (lf 8265096208204882935862) (lf 14027366537) (lf 14027366537)) (node (lf 128108474179749) (lf 1130500274499485732) (lf 128108474179749) (lf 128108474179749)) (lf 3326231))) (node (node (node (lf 2483134469) (lf 3211615) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 125356808634426) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948557) (lf 8634040113371674230868) (lf 16174948557) (lf 16174948557)) (node (lf 7315693613) (lf 1130531063778312272) (lf 7315693613) (lf 7315693613))) (node (node (lf 46731190509587) (lf 112160387203096) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802505322663) (lf 98967589650476) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769369) (lf 8855491123045232099428) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007267) (lf 7674521151578461880332) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 112160655638556) (lf 1269787) (lf 1269787)) (node (lf 55531042021443) (lf 102266661453876) (lf 55531042021443) (lf 55531042021443)) (node (lf 1576312102422495262) (lf 1130512367516958732) (lf 1576312102422495262) (lf 1576312102422495262)) (node (lf 2105589) (lf 7231916403891613597738) (lf 2105589) (lf 2105589))) (node (node (lf 15235113123) (lf 8265105201110486532124) (lf 15235113123) (lf 15235113123)) (node (lf 58829040083011) (lf 125356540198966) (lf 58829040083011) (lf 58829040083011)) (node (lf 61029808136231) (lf 1130511269750145062) (lf 61029808136231) (lf 61029808136231)) (lf 3260711))) (node (node (node (lf 1122313) (lf 3342697) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 123159530176596) (lf 7449468971) (lf 7449468971)) (node (lf 8043744303020015894674) (lf 8634112170965712289876) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1648379043718709294) (lf 7231754255613330292744) (lf 1648379043718709294) (lf 1648379043718709294))) (node (node (lf 99516071190661) (lf 8855211858086892765208) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638710399019) (lf 8043699245025388494892) (lf 34638710399019) (lf 34638710399019)) (node (lf 9150593986187843240088) (lf 138001460928574) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 958565) (lf 8191048004439824875540) (lf 958565) (lf 958565))) (node (node (lf 119859250954395) (lf 8633850931400998748188) (lf 119859250954395) (lf 119859250954395)) (node (lf 15369674949) (lf 8634058110177997701172) (lf 15369674949) (lf 15369674949)) (node (lf 15101272273) (lf 1130517865612050452) (lf 15101272273) (lf 15101272273)) (lf 3219847)) (node (node (lf 810742502000967812) (lf 126454307012636) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1053962173263995074) (lf 117660227125306) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 9076843046387410583718) (lf 1130534359763107882) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506485))) (node (node (node (lf 112711552835717) (lf 3482023) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959857203) (lf 125358956118106) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 8634103164865969160278) (lf 1761367) (lf 1761367)) (node (lf 62129454063665) (lf 8781325793804024987656) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10256632915856673923090) (lf 112160387203096) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 4094124077) (lf 8634058105779951190060) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029609626) (lf 1130496974085505032) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712130743) (lf 8191093041535610290198) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506572230805) (lf 7527091322972686172188) (lf 121506572230805) (lf 121506572230805)) (node (lf 15503777987) (lf 7527109351664846848054) (lf 15503777987) (lf 15503777987)) (node (lf 15772442787) (lf 1130494776270176282) (lf 15772442787) (lf 15772442787)) (lf 3178765)) (node (node (lf 126456052375714) (lf 128654404042796) (lf 126456052375714) (lf 126456052375714)) (node (lf 112713566560397) (lf 8412670172889455689804) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145191) (lf 1130512370872401982) (lf 16175145191) (lf 16175145191)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (node (lf 33538393350187) (lf 123157516910646) (lf 33538393350187) (lf 33538393350187)) (node (lf 1712209) (lf 8855464088253328293964) (lf 1712209) (lf 1712209)) (node (lf 9224444023324234498218) (lf 1130534361642156102) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1812127763) (lf 3473789) (lf 1812127763) (lf 1812127763)) (node (lf 134152566751380) (lf 1917034) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798002144061472918) (lf 128657491050586) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007735) (lf 7453151215494289850380) (lf 1007735) (lf 1007735))) (node (node (lf 1677893641) (lf 125354526933016) (lf 1677893641) (lf 1677893641)) (node (lf 5033746499) (lf 6863008549512073887796) (lf 5033746499) (lf 5033746499)) (node (lf 15101304989) (lf 666609718516678668) (lf 15101304989) (lf 15101304989)) (node (lf 2056427) (lf 8191102056431446442020) (lf 2056427) (lf 2056427))) (node (node (lf 6644097059) (lf 8855355975473992138780) (lf 6644097059) (lf 6644097059)) (node (lf 15638143185) (lf 116560447045686) (lf 15638143185) (lf 15638143185)) (node (lf 9003056068993060733092) (lf 1130512369127571492) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277083))) (node (node (node (lf 4630814725) (lf 3440993) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 1523770) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 8265123246295321624660) (lf 5839167571) (lf 5839167571)) (node (lf 15906726093) (lf 1103509466550960216) (lf 15906726093) (lf 15906726093))) (node (node (lf 46732801155093) (lf 123155503644696) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974220161190) (lf 8264961094718503436332) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 119311441764505) (lf 8855491124144743727206) (lf 119311441764505) (lf 119311441764505)) (node (lf 2023651) (lf 7674584201973245181964) (lf 2023651) (lf 2023651))) (node (node (lf 50031738740763) (lf 123155772080156) (lf 50031738740763) (lf 50031738740763)) (node (lf 11953868503918561476612) (lf 8412634130898297126964) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123160269373654) (lf 1130525561656688652) (lf 123160269373654) (lf 123160269373654)) (node (lf 2007261) (lf 8781650074967428808752) (lf 2007261) (lf 2007261))) (node (node (lf 55528894341157) (lf 9150566931048665137180) (lf 55528894341157) (lf 55528894341157)) (node (lf 1486246156249423938) (lf 128655075131446) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 128108608643239) (lf 1130525563401519142) (lf 128108608643239) (lf 128108608643239)) (lf 3195179))) (node (node (node (lf 145137145552900) (lf 3457387) (lf 145137145552900) (lf 145137145552900)) (node (lf 1450033) (lf 131955623329876) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632900) (lf 128657088397396) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194347) (lf 6051198663690790535176) (lf 16175194347) (lf 16175194347))) (node (node (lf 117108525670533) (lf 9150395792063801491480) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576115739) (lf 8855355984270085161004) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909905947) (lf 1103458883646619656) (lf 52232909905947) (lf 52232909905947)) (node (lf 2007269) (lf 7453223277486374420500) (lf 2007269) (lf 2007269))) (node (node (lf 15944730714125) (lf 6862999529118679597084) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289221) (lf 123157382692916) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181475939) (lf 1130493676490096662) (lf 7181475939) (lf 7181475939)) (lf 3285391)) (node (node (lf 8412526040113556504708) (lf 131951865233436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921869) (lf 9150593969139103825978) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454243941) (lf 1103490772168654896) (lf 62129454243941) (lf 62129454243941)) (lf 3359035))) (node (node (node (lf 112161729912964) (lf 3424627) (lf 112161729912964) (lf 112161729912964)) (node (lf 12282405043) (lf 125359358771296) (lf 12282405043) (lf 12282405043)) (node (lf 52232641470535) (lf 8634112172065223917654) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507192074449) (lf 6494019600652427411464) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10256777044239291965458) (lf 9150539907251877609496) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4094009373) (lf 8412724198492798189612) (lf 4094009373) (lf 4094009373)) (node (lf 6510321755) (lf 1130507969201946632) (lf 6510321755) (lf 6510321755)) (node (lf 1117028512710705334) (lf 8781397859094644441110) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 2080595991) (lf 8412535038512355262492) (lf 2080595991) (lf 2080595991)) (node (lf 127008023044291) (lf 8633913996089433210934) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731139264581) (lf 1130511268944838682) (lf 57731139264581) (lf 57731139264581)) (lf 3211535)) (node (node (lf 58827831877675) (lf 102266661453876) (lf 58827831877675) (lf 58827831877675)) (node (lf 8117504253868195217548) (lf 116561923440716) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16712016101) (lf 1130522266477199422) (lf 16712016101) (lf 16712016101)) (lf 3162443)))) (node (node (node (node (lf 1597587) (lf 3408215) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 131953610063926) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513271052884082704) (lf 8855473095452583051340) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 7584194667) (lf 1130522267282505802) (lf 7584194667) (lf 7584194667))) (node (node (lf 14161191059) (lf 85772107743256) (lf 14161191059) (lf 14161191059)) (node (lf 4228309031) (lf 6862999537914772619308) (lf 4228309031) (lf 4228309031)) (node (lf 66526426882133) (lf 8634103170363527299168) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007699) (lf 8559955859918876213260) (lf 1007699) (lf 1007699))) (node (node (lf 84122774184073) (lf 128653061865496) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161584323) (lf 9150404814656219037748) (lf 14161584323) (lf 14161584323)) (node (lf 8265136760400524181660) (lf 1130485979237498892) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1007709) (lf 8560054952304818077732) (lf 1007709) (lf 1007709))) (node (node (lf 11208532131) (lf 8043735265026314502172) (lf 11208532131) (lf 11208532131)) (node (lf 1044953874766020804) (lf 117659958689846) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 57731273482311) (lf 972867687720615972) (lf 57731273482311) (lf 57731273482311)) (lf 3522845))) (node (node (node (lf 13221568645) (lf 3391845) (lf 13221568645) (lf 13221568645)) (node (lf 1062944631225090188) (lf 123158993305676) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698586323) (lf 8412724220483030745172) (lf 14698586323) (lf 14698586323)) (node (lf 16175177901) (lf 1130531064717836382) (lf 16175177901) (lf 16175177901))) (node (node (lf 99516071190675) (lf 131951596797976) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 100067101294636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 9150666053121420951658) (lf 15101272277) (lf 15101272277)) (node (lf 2056403) (lf 8560054939110678544396) (lf 2056403) (lf 2056403))) (node (node (lf 10404369013426366930962) (lf 136349911810076) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 14295802051) (lf 8412670159695316156468) (lf 14295802051) (lf 14295802051)) (node (lf 12986944728738600517712) (lf 1130488178797658132) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249018081) (lf 8560289168072744091736) (lf 17249018081) (lf 17249018081))) (node (node (lf 10773348927598900822020) (lf 8634085118581622439964) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15772262603) (lf 112162668904506) (lf 15772262603) (lf 15772262603)) (node (lf 131407143526567) (lf 1130507971483648042) (lf 131407143526567) (lf 131407143526567)) (lf 3522861))) (node (node (node (lf 1155085) (lf 3211631) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795126800) (lf 123159664394326) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510330785989) (lf 8855419057754612645974) (lf 121510330785989) (lf 121510330785989)) (node (lf 1974385) (lf 7674512142180183867400) (lf 1974385) (lf 1974385))) (node (node (lf 7822122132367603810436) (lf 7822239225953552613400) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 94905178124558541550665754) (lf 8265096202707324796972) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 1130485978969063432) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147495) (lf 7674611227969055965204) (lf 8121147495) (lf 8121147495))) (node (node (lf 10478164998020038606868) (lf 8264952078723155656732) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1630279) (lf 125356405981236) (lf 1630279) (lf 1630279)) (node (lf 15504023779) (lf 1130507970141470742) (lf 15504023779) (lf 15504023779)) (lf 3482023)) (node (node (lf 1324114368627269666) (lf 102266124582956) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 51132458639373) (lf 126456320278586) (lf 51132458639373) (lf 51132458639373)) (node (lf 1621357445551800420) (lf 1103496269726875696) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3277119))) (node (node (node (lf 385041) (lf 3375481) (lf 385041) (lf 385041)) (node (lf 12550856883) (lf 136354475212896) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151126) (lf 131955757547606) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419314385) (lf 7674755336560062316552) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 118209782145171) (lf 8634040080386325397528) (lf 118209782145171) (lf 118209782145171)) (node (lf 1432179319744348190) (lf 8855464070661142249516) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 6510321749) (lf 1103492968507588616) (lf 6510321749) (lf 6510321749)) (node (lf 8121032793) (lf 7231979443291280621590) (lf 8121032793) (lf 8121032793))) (node (node (lf 6375596055) (lf 7822257242551085383708) (lf 6375596055) (lf 6375596055)) (node (lf 13356277897) (lf 7896125297933001785398) (lf 13356277897) (lf 13356277897)) (node (lf 107598678076773038304280644) (lf 1130514567479771162) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326223)) (node (node (lf 10994736881380318601250) (lf 119858847760436) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8707854109071898083468) (lf 8265123241897275113548) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 61030211084331) (lf 1103496271069052996) (lf 61030211084331) (lf 61030211084331)) (lf 3293515)))) (node (node (node (node (lf 872488965) (lf 3391835) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307602444) (lf 116560715481146) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16174948557) (lf 128656551526476) (lf 16174948557) (lf 16174948557)) (node (lf 7584194661) (lf 1130534361910591562) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013756563) (lf 94568200896536) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 8412526040109193527340) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882073) (lf 131956428636256) (lf 66526426882073) (lf 66526426882073)) (node (lf 679987) (lf 6493929530858903093260) (lf 679987) (lf 679987))) (node (node (lf 10268876937) (lf 94568469331996) (lf 10268876937) (lf 10268876937)) (node (lf 15235375299) (lf 8486340042399976734772) (lf 15235375299) (lf 15235375299)) (node (lf 53332690001951) (lf 1130494775330652172) (lf 53332690001951) (lf 53332690001951)) (node (lf 14020074998952721350716) (lf 8560081973902582349860) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 11476983971) (lf 8634031075386093895708) (lf 11476983971) (lf 11476983971)) (node (lf 1044953874766020744) (lf 9150566945342316298294) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 57731273252903) (lf 1130534359360454692) (lf 57731273252903) (lf 57731273252903)) (lf 3309861))) (node (node (node (lf 11074183301) (lf 3457383) (lf 11074183301) (lf 11074183301)) (node (lf 4228259887) (lf 136353133035596) (lf 4228259887) (lf 4228259887)) (node (lf 14430134467) (lf 9150593983432754987092) (lf 14430134467) (lf 14430134467)) (node (lf 8855504637150434525356) (lf 5460866824533992112136) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136283283) (lf 7527046284777389129752) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120606745) (lf 8855274919476792344620) (lf 8120606745) (lf 8120606745)) (node (lf 136903762026649) (lf 134700107522068) (lf 136903762026649) (lf 136903762026649)) (node (lf 1728691) (lf 7674521155976508391444) (lf 1728691) (lf 1728691))) (node (node (lf 120409073885339) (lf 7527046286976412385308) (lf 120409073885339) (lf 120409073885339)) (node (lf 125908377182403) (lf 8265105214304626065460) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321437) (lf 1130500273425743892) (lf 15101321437) (lf 15101321437)) (lf 2105569)) (node (node (lf 99517413499013) (lf 8486529180390187106332) (lf 99517413499013) (lf 99517413499013)) (node (lf 14698504387) (lf 9150539925943575281722) (lf 14698504387) (lf 14698504387)) (node (lf 135805189808295) (lf 1130517867088445482) (lf 135805189808295) (lf 135805189808295)) (lf 3309873))) (node (node (node (lf 9887797112474236461060) (lf 3342703) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16174686381) (lf 131955757547606) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834406036) (lf 8855446079352376918102) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856913457) (lf 7010438362724686807048) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822230220957885309060) (lf 9150404799263056248856) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1126004372998078618) (lf 116559775957036) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610245066907) (lf 1130493675550572552) (lf 122610245066907) (lf 122610245066907)) (node (lf 7986798647) (lf 7674755343157132083220) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537361557) (lf 8855247889082935050268) (lf 10537361557) (lf 10537361557)) (node (lf 179227241136199) (lf 128654940913716) (lf 179227241136199) (lf 179227241136199)) (node (lf 15772475619) (lf 1130525562327777302) (lf 15772475619) (lf 15772475619)) (lf 3227913)) (node (node (lf 127005875298467) (lf 119858310889516) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939109294114897932) (lf 131953878499386) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404901) (lf 1130525564072607792) (lf 132506789404901) (lf 132506789404901)) (lf 3195205))) (node (node (node (lf 3288473613) (lf 3473785) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 131956697071716) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631447) (lf 9150593986731289870426) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445818464107210014896) (lf 5682263784414951669772) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 117659959230615) (lf 8855419023669752184856) (lf 117659959230615) (lf 117659959230615)) (node (lf 1564849) (lf 8855473077860397006892) (lf 1564849) (lf 1564849)) (node (lf 6241820701) (lf 1103500665089097736) (lf 6241820701) (lf 6241820701)) (node (lf 1153058410315284712) (lf 8560145016600784257046) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1843357) (lf 8855274910680699322396) (lf 1843357) (lf 1843357)) (node (lf 14564253833) (lf 8633995060882726027318) (lf 14564253833) (lf 14564253833)) (node (lf 107598678076773038304034852) (lf 1130531060154433562) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3211543)) (node (node (lf 129205167022243) (lf 128654940913716) (lf 129205167022243) (lf 129205167022243)) (node (lf 1958097) (lf 9150566957436944203852) (lf 1958097) (lf 1958097)) (node (lf 58830516477995) (lf 1130514570432561222) (lf 58830516477995) (lf 58830516477995)) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p33468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x834812cd6b02de3552811cd6902de354a6a7cd4f02de35927fcc72304663f6435c86a5051a408c7fc901ea04735ac6c38d551a7e023c80b4fd982d23f6280bc289020e0b04073901d0f953fe61068d691aa6023c80b806b003a00e40188d3d1ff2339a80fc72304661ae435b8d871a9e35946c2808f203e01bc03583c902d2028c69c801b020e0c241d980e71b221dfc2fe90218e8e1fc41d7501f803a00e40188d3919be3fe60838ff8a03b220c3be4fdf809201ec7ef875aa03711cc077478f90b61e3a80cc0110e46378c11986b90d4a3f54152828d13d640547f78d851aa601ac80bc16902f634f41448107114140563878a8ea02306bc53e4fef8e2607bc5174de38e261c3c7e6408d8e461c4c387808d1fde378c17f82331f9b067c1044de39fde367c6d98187011a082c3898fcd00ea01e417f8de3200e0bf27e6cfcd05fe378a7e6cfef1b3e36cc0c3808d04161c8c389870f0d721adc356824f047a08cc10480151f9236047fd8087010638ac68683fd07220bf415983fb1f9a121c07d4ffb847a3f727e6c1030232358c7e6829b02de3fea804c16f01cd3fbe7f790131b023f5414a808d0456378c8048d0d0106089c6e3823b041640443a187a11fba3f9c0b78db3054a358a809c1611ffd4046041900f8f720952806c021021e0122804c71305fa3fbc01d90090d721ab4159900b82320152804cfef00761ae435a86ad0d4a065c02a81e3023e0dac14785c10bc60732803c295200b09547c481d4a007220c3d04fef811a0bfc09b4253910a1e2a09bc7230e261c3c11a823903320822046cff11b8e0bfc6f189eb042234cc1068d9f007601ac0b48d4b02c2360409b814d011904de01d8103021e0154686408d93d63fc46e382ff1bc60844699820d1b3e00ec03581691a9608ec0468253026e358c0b790031fcb039c3c08dfd8e9623fe3b8807a826f094c4f58ff11b8e0bfc6f182111a6608346cf803b00d601bc1e4823b0e4a1c8c09b83e31c3e134471d83fd1c560fb447f84671bfa120c7074dfd861e0d643f187430eb6200c20b866700a238f41c68d0c91ff1c440bf852e87c70f2420083e707c6383c6fe8e2b06161d3c2018e3a91fb220c3f1474f82e601ec3b687710e861d2c40187e7082a146c1ac41379bc6084469981691a96023411d81371c3e100c71d817311fd04de6f182111a6605a46a5808d079208ec388870f11fe3f9471d8fef0fea1d3c3c7813703de05ec47e4fef875a0c3c2038e0e91ff04d43c587470ede01ea129c2ff1bc627ac7f78e1f010e38ac1fe8e3b200a13446b187230e421c446f18253010e020c7158d0d0726046433f88fe9fdf0bfc6f183f91fdd401628c807513d63fc46e3870f0d6e1ab40708fcd2006039c3bf87470f1604cc09a81ef09a2387c2008e0f092211cc63a50038e26400614a82fc9fdb3fb43ba4fff8e261c440a34ffd812203e27fdc0e703aa1e0c42d87a69ff3020c7fbc0e700923fd63be88830eb53fce44a886a9fe31c4c38782049fdf021c7154fcd8112023c7e64fed83aa3fae3a987a89097222c4254fe38f5201ec3a9877483a31c4c3888fe28393072400881d09fd301e47f3c18b03a93f96389871102ee05cc6b18d811fc702640a54fe18f723f7e441876c9fbb09543dc8fdb8e861db403d4fd9807201aa7ebce0f0802387a7eac71305f93f4e0cb81e090cb065c0f147578eae21927e8c7230d6a1a9401a80370b213f3e0098019038d3f367e48d809f971c9435b86a5068e11727e4c7130e22052a7e3c6ed01ea09e41584fc58da20d04288845c9f8706840d186c09f8312ec3804fbf8d9a12ec2f486fc8eb31d644404fbd81ea0aca3e0c88b0f813eee0618fad8da609bc147453b8e3e14ec7d688889f7304947dbc38109193ea63738fa89f4b1b3439a8fa49f6b3dec00d4fb38a721b24217882f101e11427d8c0c30d9a09c41474faf8be219f27d6c88b10593df63688435095e144c062845e8f871c7c7be87c29f571b942598fa98e723e9e366870090df21bc350480f90fa203a405c80b103b225440e4fa58bca1bf27d1c6a1104221f44374fa19016205644a881485c31c4c16f82e104fa080a7cfc87d0f8515a600a80170ad13e760d382029f371b8424e80e508ed3e6635a86a71eb13e5e2888639069a0fb27cac62f0a0e0ef41f64f938d9e162c398845c8337066c0cc82e29f230b8c7c7c19904053e36369828c9f17045404880d49f131e8444187b885c71c4c1714f878fd23e1642d87829f0709c41464f818d8e15fc7bfc71f10723df643e888c9ef7066c0ce86c09ef3100c6824f778dca14ba7bac40b0cf93dce04b84468e0b1ce43824f718dc61c0a7b7c11903053db61fe8f609ed704547b4c09101ad3d9e28683f69ecb13043824f638d9a1c12247c0b70372006a244c48f0d6212227b0ccf909a2341229fc1830e7e14fc3994f5f887e110435f86a9051a3d760e281bd00353d6e35b86a91eb314543994f5789e61c2c1d4861b09aa3d5638f881d1ea722544434f51833e08027a7c879106f222c41b4f4d8e3e1ed4433888e9e9718f428687329e931c2c27983a909b13d1e27784d69e8b02840a24c5f8d761ac40f085c6985330a461e849718bd30a624d84a118513d0e21c843b00353d0630e8a8c9e7f13bc385851b0866135279ec62109f20f6237cc6c50df1) (ReplayFast.packedGroup 6 0x9346d250bd9b6609246fa42c18582386285dc07b21731db4441875b009942de3888dbd09a232227f1cfe303ad42d616882f490db222c43686a0a1670f3c50450b1a08e37c2857c023009142b623385310a5d42ae6e3908b1b3d42a6122823b1b91429e012804aa14b09346e350a3853237aa850c2991b6d3fde2ca81e29b0f361c41587a903aa001c0018ff69b0f1d8c3c28d8687d70fac0ed509f90b61f5a84ec67b04c1426e41587b2a13319c432a508b8332422a84bc47b01f5424e0b890928fc321d43f047ed8fb61fb284ac70f0e26088c102509385e604cc3ec882b0f21424681a807aa11f06640e3508d86723d72845c70f0e2608841035089807e065c0e3508780fa0174025875f0ed5421604780e6a1070b440f8508189de10cc28d84d6a0ff194435a86ad0e421c8c2e083fb0cf91f4644587d0a0fb08ac81d507b85fe35aa83cc71f10f2222c44450778922046c2435075861e0d62839c6410b951d663ac88129f930bfc35286b920ca3f24809828f002a003c09b81c6903f222c40f487b90fa21ea838c77500f541be6b681d11aad34d66a690651a692036445880ca0db1c8418341498e221c4c00f80211a4a35040498165029141ae6b485fd1aed3d867b08cdaa0d3000c026501b82ee406a833c30f001941960498fc8a0a71c3c32a865704b11eb644187aca09b414c8268d20a0c736f42008dba9fdf1c3c7fd8fef151d4186389870f040a082c7fd505f8316169c0ee505d9fce076c2d38dbaa0b701ec1f58fe6a0b321d43d250579aa634f46739055820a039a829c217042236123afc8750ebd41462fe8daaa09f01ec7fc80ee8f9f22543e74e0b8b36169c705500f85362ea23a1c1f30f5a1d0c807477f8f5e1dfc12b504d841a3472825c70f175d41260108048a08f1c4c35c86ad05660bf2822cdab0b4e37fa821c8850ed14106389871119222f7c0f7812f04b140fe14a8fe6a07b359c6bb85a7080235ca7a9c6a10e3e3d4c4354ff38d423fcc41a503b807601aa81cc18b204a07cc3d19037910a1eba1f5c3eb0f4940d63b688830ecd40ce01e806ea02f00c40354c878e262f5a3f1c725006200cc0b647cb803e1d4c02681d70eb6002c3a187e306b51d563f6807b0eaa1dda3a9c7a10f521d0c3a9875b0fd61f2a5ead01704821c4c3888d691b7636fc6738661190e2f54097874b80f61db43b887430e961d6c3f387cb8f960132818c8750fcd40be1138204a05b371437b8dc0a0571ea441587eaa053090438987110e1e40a43308caf190e2f540f782570f721d0c3b687a100f640940978d66a05336b470190250f521d4c3f5835b061e100c70950258316075a811c30f06b5353e08480e6918f0c3c23983608f77005410447479baa10046e842c18802381a03fc2c1026e3fc404687130d721a943a38db51a42090403f82fd052a0a946a98d4f118e408c7e48fff02be1eec0078015051e085c0e38d84918f377403d8ce70ee21d2c46390198f02039a6a7c089011e3f246b448c78206041c02a80331a791d1e3a3808d048e0b0409b87230e421c4c38782fd052a0a946a78d17118e083468e819720321a0c6958661151a07bc51650198e461ad435283fd1a5e05dc6ee8cd1006a0e4c1c3858b03953776041810900f61db43b887430e961d6c3c08d878092000407348c7848e231c6c38d2b0e1e279c2fe83f91a51361e043901884b3096403d48c78e461c840b781771a3234bc7ff815f07fa05ec68a86831a56041c33088c69a9f08444f54d3982f601523ddc6b90d4a3f247ff815f001e00540a6817b051e071c3dd8d39020e227a3ddc07f004e017412a87690eff22143dd4747811a091c16081370e261ae43528d2305fa0a541528d550efe377c4f582150e8e361c6b581971f923ffc0af800f1a9d1dfe6aa82470e220ff46ec80810efe35ac812808f00f61dc43a5878101de039c233810d0a5e15046ee477f9ffe057c0bd8d3f020e22ea3a3c177011e1dfc3c087470e96053c3b88d3f00f601f46759027823e00cc02a477f82ee03bc073847308d604246e88ddd06fe33aa3a3c77f0f021d1c3a5878b0ee204d403d84d10102375480fc3f91bb13fe63c083eb90ea1dc2160c3eb0076378c046871305fa0a948098ff904160b0280cc07b0cc209663ba82590f7f1d4c3df42c18e461c8438987110e1e0b0481190251b9a0ff42018683203205bc6ae8d5b0cc217f45ec812f191540663878d791aee3db633085fd151937365348d7d02ee3532534c16f02e6357a160c2950e221c3c7b68d6b1b6a355404782c10802101c6ea8a691bbd1f2e002835a8583065c35a86ad03c6170480f8ceb0212039c3be87430eb61f2c1608281039a161c6e68025009d3db60cb86b50d5a406404380831eda339c6df839307f617040f14f6d810e1c443878f6d08020fec2038e131af2388c534c5fd09a229a27b6c083032e1c4438786b50d5a078c2e0901f19b6405c1fc8f6d19f217f4534501f8d721a9402a811f0bc60a3c0e6501984823f7280bc087010633f27fcc19700761ae43528fd91a9f0a3c0e343eb9bc6023439187130d721a94119901905fa0a54152828d20263f647fc8d4f13a60a2435c86b7014634fc69a8d37048205bc0478fdd010e020c80b86b70d6a334c6a3803107f20fec037801b07d60c826a7cd4f203d3fe67fc8d4f2046)) (q (ReplayFast.packedGroup 6 0x3e2420086b50b961c4c6fe8bd707ce169c8004dfd82e6091c03d84cb099e0b4c16590011bfa0f9a800c2ff1b4937f63ba882b10ba1dc443a87a50fce091c38387130316169c7fd81dd2002331a662c2470e2636b46f6818b0b4e0bf414a81dc87cf0bfc6f342f9825a1ab47c484010d6a172c1f181730e260b4412282f917ae0fe4870808520b90be617c808521f90be66d9824500f61dcc42d87d705f10f8e09683e307ce378c81f8db687cf37f409683e31bea3e2482d83e7217a090412582ff1b450f9e388870f0e26082400c83c707920fe4102820b0d5a100435a85cb02e601ec3b688830ece440c85a83e7212a331282ecdad0b4e380a6fac08d1be937f61f18f89080204b40b98dc71b4236dc125905b1bfa1e94125871305fa0a5482e4cc58e4a1c84391870f0e260fdc3418069198a04ac5ed8bd70c862f7a662c70f21710f8e7c4812d20b60f8c6f190630996133c6f18173214a01ec3b9885b0fae331417acde3214a0bd2662cde302e6429403d8775105621743b9885b0fae1dc443a87e71b8e331438382cf05923fec86dc59503ca0a5417b4ffb8c963fec324505b810601f404290fb07f2376484a8d2a87c704b417890bd0d5a1c3c3888f8908021ad42e581730e421c8c389807b0eda220c3b383e320b60814104820b00320f1c1fc83c921b604ac5ed8bd70c862f7c3419095216a440e00f8060a1b70f24105807b0eda220c3b386ad0d6a172c39087230e1e018c85a909500d21a0c85cc9cf1396190c4e350b59a3e349c2d3874aa0b704b40b982f1217a01ec3ba882b10ba1dc443a87e70d5a1c3c7c484010d6a172c26584cf0e0e1c4c8318cc51b42169c6588bd70c920b3c1648ffb8c2e0d6c1af831121b50f8e388870f0e26371c1028209041600640cc83c71b3e0f241f1802300c234ca17cc29705f13e2609684d11c3e3fec6de824702e61c4c7c4807b0106375417f8deb05a228ba7c4c12d09a2387c7fd8dbd048e1c4c3b888750f4a3e246f582fd052a3f9c81f8daa9f131dcc42d87d71f113fee09684d11c3e05cc7fd808300fa375484a8d28a07f0bfc03f5033a07e0bf27fdc70f0e26378c1048dab0332092c8814f899c3e091c0b990b4825b10140964df9809a1d7c3d84a6982e242ea096c3ff02591d06041874a8263096c7c48fe6825b3fec70c8e23010a1c3c38984091c0e0c3c8198df105fa0a540968dc3026201e453482a51b5e0bfc6ef8fe70f421d4c44185950f72444c32a41319ff63864187808502621c3c82d835b0b2a195432b874100f61db43b78883110a200c3d78df8a0b702143f388750ee201ec3a0c23b221d04b638982fd052a388c042870f1bc608246d7818503323664011804d0eb6220c3a0800d025a416a819cffb0812381c187808502621c3c0b890b91b86091403d876d0ede1dc4441888510ea200c3d787e706b6165432a86571bf3105c1e483a907960f3c0fa8df91a5e082c81950b98e1e1c4c6f182091b5e066412490b91b314356041807d1a4542c603d876d1106419e40184169ff70ffc09890671ff613440b98409080a37fc88590d49ff713440b98ffaa0cf0ffc2029067048a441c2688173026243bc709808f010a01ec3b78771110a21d43c587af0fce04cc2048dff220a42c40f8510787fe04c48338245080a1344709808502e601ec3b888750fce1dbc44287af0f161db4441875b081237fc88281f1216204cc044800900020d640258467020603ea882c1850016062c1ad8ff71b5542c60a687250e46082c858806b00e200f41f650b18e4a1c8c38983f31a52016c5db506782e64412098c12f026244248838d5f0e26419c6f882fd052a42c417f8de31bbe44446e151138cae096a883c405220e1344884812f0e2643bc6f582fd052a411c17f8de31baa36f4888c23b1bb94426098812f0e2644248338df105fa0a946d783ff0e260bf414a8e23010a416e888905b1b854446830910f85fe377a833c70f0e260b446e18de3080a08246d78e19030a06641248d990046419c886c3ff1c45419e042807b0ede2214204874520ce381a884c3ff025e13448839109080a442e3898deb1c26021417e8295054a36ac82dc24320b53fb67f6807aa2130ffc7fdc4050e1e1c4c6de8deb1c26378c10280851b56082c7fd82ff1ba9441e168812f07fe441626884050e1e1c4c6de8e131bc602141048dab03320924881cd91217301ec01190b8a20338ec2398d62a1cb1adc356835709221c4487250ff87f2388a863c713218d43f61fc8e2aa18737c46f684d1218543ee6e18dbf09a20fe46de50f99ab236ec6f3808f05a204e287bc7110e2643d61688bca8eef1ddc03d50f385a243c63878713219943be6af84d11ab543b671d84d11fad43ae43a8748a1cf429487350e99bce37c420084d11bd5418e83184d11b85439e6db82471be943966a98dc321c711cc62c50e180f61dcc42d87d705e9437e1e48414a1bb041407450db88e23d4a86cc35b0b2a079414a82f2a1af00440f150d58d6e1464356835709221c443898bcb178e13442398d5aa1a740548358d80a1a317f41d850cf85923d4a852c245214943362fe8bdaa1970bbc7a950c9848a0b44004800b02720eac0fb50c788e62f1a862c473209d406643a9018a1870fe46f550c1a15208fc6db50bf83163f8a7f0c07b1fc2096a85ed0bd0496) (ReplayFast.packedGroup 6 0x37aa094c009025a102c6fa805d048e04bc03d877110ea1f9c3b6888310060b2c169871109a61334187902306b216842d284670a5e14c432c841a80bb04b4205800900ba04a46f1807f1b6d04a6096840b07fa1c84391805d0d0600246fa8407024e1ad435685cb17aa04a40978c870b4e33346d14129825209041258da297ab011c6da8da10b4e2f5202ec00900ba378c6c7405d801204b42058df50806101c1fe86b50d5a172c02e8f891986364400482ff1a49330e392872300ae0f3c1f98cc29f1341146434cc38e262eda02ec009025a04bc0958cc30cb601746c8d0951b1f0bfc6db405d801204b42058df50806348402e8d1e99870024096840b1bea100c6de8dab00bb092c02e465b803e0c3c1e7805f0ed61da443a88850fce201432d478b853a17f45b743e387fa101c7014009825a100c00443af87fa37621d2cd2b212a36fa0fbcdc7212a34ca004c009010a01f4041812d07fa34747098dd91a5642548798dbe801304b4201800883eb0a745b94009874a04b400481f521e6101c6ff41f580120644096419382e20f8a0c8c4070816383a004c3a5048a05c403d876f110a1ebc6c790f3032219043b888750fce0b4409683fd1c2644140f8820b001233346ea400982e201ec3b9885b0fae1dc443a87e70ede22143c5876d1106200c3ad90d9000a002402581330206053413086571fc2060a0c8cd8f06ae0e94122817100f61dbc44287f10f5e1e2c0c88dab208a42fa0c8c6410d5a0d5c35a85cb05a209140b887070e1e1c4c26984cd219217f41d781f717a607d431480070316064c0c885a50266330c8654d8f825a363c7c48d909fc314c420d4f89874a09140b8807b0ee221d43f3876f110a1ebc3c5876d1106200c168812d21923474811865b0b2a0f241d483cf21ae07d4105840b00de34ca6c7c12d1b1e36462058e1e9b1f0e94122817100f61dc443a87e70ede22143d7878b0eda220c40182d1025a432468e865b075207dc0c5840b1b6534761fe840b1c55196e3888359215a10521d2c12d0806196c1268171025a01ec3b8877310ea216c3f387d7074a378c6de8d9f049a436c81143a58cb609340b8812d1f1201741d2812d02e2093468e807a84ab081c10582549b07040c07c4d1d8e1e1c4c102820b080e1db444187b9049a09546e843a5849a05c4094c07b02521db4441875b0e1e1c4c1048199198a360a094c70f0e26169c10481851fc5017603d812d0e1e1c4c8459095040a0824105818500ba101c6ff876f110a1d143b688830ece363c69380230749017603d876f110a1d143b688830ece04a40118fc11b56347c187805c82531dbc44287450eda220c3b38d911a3a0c3c00f805d825201727c4c24d02e201ec3b888750fce36f46d087a11b3f101c6dd47a18b4e408a32dc12d0816371c6f182f1217a05c403d876d11061d6c3878713009a007c0118d33205e367a265c23f0492368a1f1c08f05f30a74827412d8d6a1ab4389812d05f238ec1f184011c0e132c7c4865b1be21e8409782ff00fe36bc2e585a714511e8671d87a1048e062c7e0c5a71fc5196e7c4817105a2196a7c4c08521fd333639087230e26103c330868317bd196e2008e3b048e01ec3b688830eb61dc443a87e70f4a196c3b9885b0fae0bd232dce3b048e381c6d7818b0b4e07741ad835f052a0a7400284671abe012c08180fe899704b417c8e3b07c610047038dc31bc636bc12585a7199a196c6f881710995333682d83e2899710043a58e0687c704b417c8e3b1c320f8c041807d1bbe34bc17f8df1212a132a5ebc5a717a50f8e09682f91c7638641f18df10cb6370c2fe90148f4340fc6d7465b8e1e1c4c6f18ff11b5e082417e820b0496061414a81d50f42220c3dc8255221d0f8e09682f91c760f8c6f184cba1e6370a1f1c12d05f238ec0b8824d00f61dbc44287af1b5e0f8c6e185fd05a2062c0fb43e385f236bc0968e3b02e2093403d84cd09a633341f18ddf0996198432d865f1c4638dc5eb83791c0d2f5e0b8824d00f61dc443a87a50fce1ad4356870706ae0c3c2d385cb1fc60d840ed8c87031a063c37090ce899709347f043e38ede22143a2876d11061d9c17c870f0e26425410282091a5e082c0c2801f074b440c02e83a5025304a400642f9825a0f8c17c8bd70996021481f90c289970f8c0968f8905f22f5c6fa824702e601ec3b687710eea220c43a882b10061f9c42e84cb00fe372487490c31bfb19846638646899704b40b983e31f122f5c6fa824700f61dc443a87e70eda220c40183f909963fbc38784010e262f6c1f38cc78e221c3c26786431f81133e388870f1bf9132e1fc8173048e132c26782d30596331c7f7c2ff1bd9331e20083e700f61db444188030ee221d43f387110e1e331c2d285a10cb23f0620d84170a360f241ac8309078d196635286ad0e0e1c8438786430cb23d4c36286c919763f046274cc780f61dc443a87e70eea20ac42e87071ff60bfc6634dfd86b60d7c184851b21be0f1a662c02300992f5e1688713145d0be67c482f917ae020c04290c305fe407a5ebc3e3025a0be46fa82471f1210040b9807b0ee221d43d28bd71bfa3fbc1fc8cc49fdf05cc6fa824700f61dc443a87a51fde169c8124fef8e421c8c20786831bea091c3878da30cc2410465c4dfd9b523fbc6e84bd7825a0f8c17c8df50d5a))) (q (q (ReplayFast.packedGroup 6 0x10048358d77211642541028d651a32082c03d8023079e40d40304cc1810a41743ebcd5b1a8a1f2e01081051fbd0b1e35c86ad00ba0b1c0e880630e221c4c0a5801505f30ac40f040638e261c3c388814b002a0824049808903a2405435c86ad056e018c20182f90ecf05d46b18d5b0bf717f46a942f9a14a021480a82f9099e01ec3b888750f0241442d38d631a9614ce14e905485f30d5c35686b50b96021482e8dab05ea356a031c1d10d721ab415b83570d6a172c389870f0e22052c00a8209214a022400b8fff029a02142078009202a42b420683c7079214cc17c90e500f61db444187671006105c71b81ef00c6416c32185f7a02634ca299c3570d5a1ad42e58e3b1b5e357c2d382f485f34294042901500f61db43b8888310ea200c3f38415198e146c6b182f91b65133e6e385a71b410e966d08d5305eb0a745d642c7810a002480a87071982360412683a51bc635a483585fb0bee100c8568d7d00f61db43b88773110621d442d88030fce1f5c4148cc705ea148c29382c7059a14cc238846f1ea50e960048d81049a0d5c04290150e221ad435685cb1ace169c267906b08060e9464444cf801242543e58d18874b00246c08d670b4e0d5c1268085081e42b42068d7d00f61db43b8888310ea200c3f384ce80bb0ffc1d5805d001241bc6b687110e26052c0498d41020a0524202840b081237ac6f88de7061e433a02ec3a507fe002438886ad0d6e102c20490d100ba35e47c481d11a563572868c009081642b420483ff07561c4438990c91ae609140e8814b00f6356404480930ee2350c43a81050f02039c86b829d1b510176004840b081210141d287110d5a1adc02e8d771c3207446ad8d2b8922438a02ec05d1bc6002420590ad07fe0eac38887131a5607440a580150112024c7138595204641743f4824510b6370c6a98d3d0f06430e23990dc9c4f1ae435682b103cd34ae02e8de30012102c85683ff07561c3c6b4824520ce41741e483cb079e16546b78d190caa00f4713405d8012102c856840507fe0eac388871300ba36ac6bb8e190492430a02ec009081642b4388870f0e2634ac0e8814b002a082402e82451ac309246d0405d861e0ffc1d5870f20ba01ec2ca87710caa21d433887e700ba0d62695c009081642b41ff83ab0e1e359c124905d0b2a167c32a86711afd0e961ff83ab074a00248378d6d0e221c4c0a580931a8204140a49015080a102c2048deb1be243446f343a587fe0e941d5c00900fa021469590131af10e96004840b215a102420283a5048a0ffc388871300f61dc443a87810756435c6b08d791f1207440a58d5d0112024c86cc47321ba351a86bc0090e221c4c6b981d10296356400a80890126350c08280e7216b0a540f04d6180121c4438990b51aee38640e8814b1ab60224049847321ba35121d5c3a5048a002420590ad00f61dbc4428745081210141ff83ab218a36b46b08e128757002480a87110e2635cc6d48dff0296062c1d58089012600340108d42a18b002420590ad080a1c4438990b51aee38646d590c383a2052c6ad8089053a43121d2c3ff074a430c6f190b9801235a40e88d530e221c4c0a580931a7a04140109015080a102c20490b91b864324868c3ab219f11cc0258359219723f43ad47bb80121c4438787131ada1eec6db50c3874a0024202840b0812430c86490b9215a09246b043a580fa02141d24d61801201ec3b888750fce42d46bc8f891ac207444638d5ca1930024388870f0e2635cc3dd8dbaa1870024388870f0e26359c3dd8da0a1730024388870f0e2635dc6de87bb8f76052a85ad0150752419a856c17502f2357c0e88d7ca0cf1c3c82e807b0b2a1db432a88830cae419a82ec755204532166d28df50e221ad4356870f0b96379c2d38c84a0b71c446445051a0a236ca103c20704160962820c2d1053a2daa7eec20b1fb940be330901ea053377c2398d54a03f1c4464850058e1e1c4c1048205030a082c8025001a0a607bc71b4ffb9bda0fec6f34fe19fc238ac1fd8e0e9fdf36fc1fd8dba9fc30ffc2048e029f13102c8864f6d861e434271bc7110e262f2a713c25f00dd367e6cf8dc29bab05c40b98df087d70fac03d4dd184863f9a6c8c3e31be1363e2808f529ac31c3c2ca859f0caa19c47134d1f8fca22143f84ccd80f61db4441875b009a000c7f14cc3807a01b2004c009190f1c445364bd5800a013232ccda1212a347a2d2c5a71911168669290951b6d134e08d80fa875f046c1cf412d8d721ab415780fe80bb01742cf8daf08e6354202ece3708e63582004c12d00120174041808507c60bfc1d744cd80f63fe407443e387fa37b2094c2a505f90176004812d0e421c8c1fe8407081637d402e83e30252374434183e78cc22a4a094c009025a101c1f3805d801204b42058df5080e0ff435a86ad00ba37b4094807f1b5a172c2d38a8a8253002409683fd1fde0176004812d081637d420183fd0e421c8c387805d02521a0c266807f1bd63db46e444cd825a102c1fe87210e4604a434180091bea01741238403080e049c35a86ad0e1e1c4c2e584d30bfa133403d812f17b5134e6ea9045205113363b888750fce1db444188030e220c3c81183590b4e119c6d1852f0cc23f82094c009025a100c2668129001204b42058df521e20172094c12d0806002409484cd85fe) (ReplayFast.packedGroup 6 0x37c40bb853280c70024023906f1ada1c44389814b012635040828089002a0174163901500c636946f18db7198217f46fa8ff902ee102c6f840638012011c8378d6d0e221c4c0a580931a8204147ff814d00ba0b1c0a490490eba22143b4806302ee37c41f190131a4a0f3c02f406380ba011c6e4800920de35b438887130296024c6a08105058e41243ad88830eda08f403d404780ba002402380631bc6330420282070e1e1c4420083a300121ab439087230e261adc1898fd70e8e35cc04181d10296005c1e383f908060f2403d8e030d060b04248876d0cc240bc4418c771006146c20c43138e1e1c4420086ad0e261adc1d583131ffe052c16380170112024c1e383f908060f2424883eb099614ce03d876d0ee2220c43a88030f0213346ae90d91c45133633084168997358c3e58d4a87d7053480a8ddf1aaa40a469f8db5218e008408281ef210e2b940348d228627002418943ab80120744189cd6b010601ec3b687710eea220c43a882b10061f9c42e80091b0235ac04187210e460fe42018d790d0635f46fe902e80c7011c0048063040f100c856406380ba132c388804708020e8c004871300c61d1c6b98da9010607440a580930755018e02e8047080a100435c86ad0d6e081c0e882b700c60fe42018d5d1b5a388c248829d04ab11cc5cb4207899610141d180091b0235ac6b3903d01063332023d015008e081c6f183a503a21d9c02382071bc60e9438887130296024c02e82c703a242943eb8047040e378c1d287110e26052c049805d058e0744852807b202a378c2fd876d11061d6c12a85fd0f7634f212ac76d11061d6c3dd8d4a840f1334023805d001242f410381d104aa05d485684071ab1095602e8047099a42f410387110e26052c04982c703a21d0402390bd00ba133410382551fe21c44389814b0126022416381d100f61dc443a87811fba355469f85331b45095638887130296024c04481d11abe1e0a103c0091b020e946b58d731ace081c20390ac840f020c00490150e1e1c4c03d876d0ee2220c43a875b0f721e9412a8d4d053a0fac0ea8643030a081a12ac0830e1e1c4c189801504a90c4e004865b215e01246b2801d004a066400d83131add196e08180f9052a17de83481d4899b011c02e90151a66378c1d281d1058e1d9c1d287110e26052c04981d1214a13343eb90a500f61db4441875b202a074438887130296024c7ff814d07fa331c695865b0bfa17da266c3a50e221c4c0a580930112074480a84cd00f61dc443a87810bf6350c2fe910121ba352a6a1cd3d2186370a2fdc5fb1ac513366ad8d451c32041423984cc9a67011c02e8009217a350c69990ad00c6331a699c05d008e42f46a187110e26052c0498089002a0744163870f0e2608246994d4386ae1ab435a85cb00121c843918d811ad6359c2d38d43215a0ff43418d790cc232ca6a1c5a7001235ac041829707d50eae6ac83ab1a851d066d58d5b1a8a0eae14e81051b0d0b1e80990d4808f017400487110e1e1c4c1ff840b08120eac85682c703a2052c00a8093041233040238d590f96350a023c05d0e261c3c38882c7029600541048cc101260744004840b215a0ffc0238e270b2a1d02660d0a9218236d23a0ccc10e823762695c3ab1a7a1eec6a940478e261c4402e82c70296024c0e88009081642b41ff83ab099601ec3b688830eb634ac0238d5b0f763512695c3ab1aba351c3ddc1052091011e187805d0996002420590ad07fe0eac389870f0e220b1c0a58015041207440448093008e01ec3b888750fce405466090c506b216548009028858f002420590ad07fe0eac2048d6b1aee35e46b9823f20ce41741e483cb079e16546b78d19007a01bc105905280bb002480a87110e2601741638d6d20de37d40a581490126350408287bb048e17f46f583f908060eac6f881771fbd1eee16387ba8f07358c6e38db302ea0a74695878310b61e9c7f34d5f8e221c4c0a580930112074480a85fd1b4234f46a98105053a039c3c1885b0ee601ec03e90131a410e9600490d2858f0b1c1d2805d1bc6357c17cc1d10e221c4c0a580150d721ab417c4d5f801240546bc8d8107f241aa1d2c009058e331c856805d202a1c443878713217a0e947f08d1d03a2052c00a8089012608247f785fd1abe10041fc8e029abf34cc1d583fb1bfd34766bc83fb1ae5331e00490150e221c3c38983fd1a3a100c6bc8e13029617f400a82091b7d0e96356805d0d6a0d5c2e582c700121adc1d283f91c5635e46d68e230b4e07446ae849108e631ca1d2c009215a017485e90150e221ae4356870f0e26331c0e8814b056e00540448093041234cc03e83a50bee17f48098d28874b1ab435a83570b96133c1d24cc78012405438787131b02359c8359095041234640c2807d1f810b1e02e80090e221c4c04282c71f1242b46af8de3214a331c0e8814b002a02240498e271fca10046ac8d43020a3fe603d81e10ee20a5480c4fe5881e0dac2064d5f80120b1c7c490ad00ba42f46af4f89a02a06442038403219217f46ff4d5f810a1c443878713198e07440a580150112024c1048d33080236a46ac8d43053a04147f24d33a02a011c03d877110ea1e0469585fd1b56356c2998d449a57358c6a585331b65011e0238da11aa60a7403d8ff920ad331e0428009202a1c3c3898d731b02)) (q (ReplayFast.packedGroup 6 0x169202ec713008e1c3c104909500121c9435c86ad0e461adc1ff83f30816102402e8d7d1ae635b46bb8cdb1ace35e468c807f079e0adc6a68491053a11cc5bb405d808e102420587230e4a42541ff83f30e261c3c10481e900121c4435686b700ba33bc6f58ded0b4237c46f3807f079e13446ab849108e62fc202ec05d07fe1c3c0238713040a082c10490952116102c097807f03ea36ac6ad8dff1c2634a470c8249053a023c2398081209d07d620586ad0d720adc3918725212a0ffc1f987130e1e08240c28011040a082c84581e90e221ad4098808f03ea134412f865500aa171c103811f071a0a740b68d3b1b4e19646d6814f07aa261a103c711174107d67118e071b3234bc0c8c30f004e0f3c0408061001a43ac3b541318e461c941f9871121de357468b83cf180104be004807519f101fe00a86b90d5a1adc15780f90202047424340758012338c67e8cdf19a2092401383cf0102424403040478d6a1ab43878713008e017486981711baa37ac6d28db71bea101c2fe85cb1bce32142d3812f17a5017602e8d6d081642b202ec40b1ba9011e35c86ad008e0adc02e90d300ea01fc0988deb1b4a37d46ab85fd05360d5c388870f173a101c87441318d721ab415b871305a204c46d581f51ab504c635c86ad056e0d5c098829704a9052626890ef053a36ba098c2d10e221c3c3898b6b16de13442fe81911c7501fe03a805d0d721ab402382b70d6a1c3c2e5807f1bd636946f38df51aae169c2fe900e80ff1ab402e86b50b9601d486986b9008e0adc38982d100fe36ac6ad8e1f208a0a745b6407f80ea017486986b90d5a011c15b807f07fa0b4409887110e26081c0a48b6a840f1ab435a85cb040e095614c8d50840f1c3c389829d1ab2358c2fd8bd682931ab435a85cb0e4a1c8c387871316de2db42fe83a91b66383c5b3859f07da0e3471e413180121c3c3898ce319ae1e2c686407580ba434c35c86ad008e0adc6db8da11aa60a7403a8357080e1c448318ba080eb1ad43568dbb0b96133c5d6405d8d721ab402382b700ba35b42048d671a9a0a7435686b7081635cc24882551af90176023805d08121ae435682b70e221adc205849100ea04c46f58da51bce37c46ab847309a20a6c5c841318d6e1ab4205849107fe1c4c1688e3721de04c46d58dff1c320a742398b6882631adc35684910e4a1c8c387871321de13446d78e07053a2dbc5b483a908da2d9c716838b07d901d635c86ad056e0024388871319c6335c6778f612081017635c86ad056e36dc6de8da11aa60a742048d530e221ab435b840b1b7612446e1847309a22e42023c05d008e434c03a81190d721ab4098407f85a21c3c38990cd00fe38ea03ac0090e221ad4356870f0e26338c6778cf91a1a0b442fe8bc91ec2101c2e58bd719e9011e00486b90d5a011c0a48cda808f102c02e804700121a9435c86ad0e26081c03a8df11b5e34141688119055e03e414b80890122234c8498d49051e02ac587420780121ae43568cf902930464098c2af025b03e4007900a80eb01742688131110a209c03a812d08ce14842988f6f0fc6402a096c119025904c6268840907fe1fc403a811900fe37b46f3830f075a0f3c0318d2480ff134487b407589a20024388871321ea33ba02ecd6900ba002467381191b7a011c03f807b02620ff403a8dbe8263002467381191b8604c41b4812c82631ad43568dbb0b96133c85b407f8012339c08c87710ee621d442d87e7105201fc268852708ce04b2082c11700a901fe6cf830f099e0d6a02ec00919ce04641ff8dbf0012339c023840b0812017403d807581023484031c03100a901766de8dbb061e35a46e184d10012339c3b788850fe20eb41e58db9006e0152023c047048a090c6d240479ac236da004c04705fe01740048105008d017602380091bc601d402e9013026e018c4f58fc92099018e004804700ba01fc38982fd08160a940318d5502ee377a03ac04700121c4c17e82a51bc6018c6e6840b07490026023820700ba018c03a8079008e00243898d671ad604c46b482fd052a4012098c0091ace04c42008d730746018c03a8079008e1014046903d0ea64092098c149026107ae42d877a82630174031807500f2011c004870f0e26359c6b581311fe2082410582fd030a401a098c0091aee018c03a8079008e1c3c38983a51ad20bf414a81311fd2195c3d48655105610242ca87eb204635ca082c40500fd018e023806305820bfc1634063808e018c38982fd054a378c388831307563ffc832814d00ba01fc809817b07c607ac11d8d3d2172041445641eba02a34fc6da8d23004204140f5908687c7355411d8d528757011c0048d69047641ea189c0630e261c44189814b011201ec023871305fa0a543b68771110621d43ad87811a9e011c38982fd054a00248068d348627011c031871305fa0a9414a80091a9a01746ee8d6a80c7011c35c86ad00c60b040e882b31fa90b060418047001241ea031c0470d721ab4389806305fa0b040e882b28583011c0048d67047a41ea103c1d1208d018e031814983a2411c023406380ba00246b58d670012011c389807b20c21dc46b488750f4a40ca02ec2ff008f0024388870f0e2601740238d6d1b9241bc0e8814b058e005400b80890126018c6f58401078e379c20283f908060f2410490e71bea) (q (ReplayFast.packedGroup 6 0x1836387860c851f1b4c14742938da60a4a37fc6cd0dfd1c0e366870285bb1c4c16e44eb8e2213aa380c3a3029d1a963718fa48cb31b4c7c145fb801234322d2c0091a0916860048d008a67002467c4521801233d2267c00919d5132e0048ce68833002467143eb8012337a1f1c00919ad0eae0048cd0874b002467743138012342217cc23b0e850bd608a8ffc858f159400d42c190ce1ed212ac06d00d609540c1428d89661b9437e412d823204b212ac73f1e9507d62a0818283a320ac3ec41938e560c1a0c8c29b1b0d053e17f802682931f6c3fc4105806a0152019c033020904c60818054825f109c1f6402b91061e22013c02b05f2009a03fc01706a900ae01387110e26052c00a802b0e1e1c4c104402b8e221c4c013814b001e3ffc0e886b90d5a0adc004802b1a7233ba015c7110e26052c0078fff02be404c80a81d11a72002439287110e46338c67c8cd719a6339c14e85fd02f6041c68688db07fe0ea41f988d4804f41b401580271bc6434c0048cdb0d4a1ae43568721025e35fc0a481931aca00c402a8123023e35ec380828d1a6e1bdc1448a02805700ac013906d001233bc0a48d890e46378c09882370062015408f8d4105121ae4356900b05620794352828d024637bc6ab86b706d6379c246846d13e900ae83680271bc601fc87381710056053c098820b0d721ab40a48723046e00c480582b103c2061484187af110a1f54168819105e6428c6ad4191804e01fc6f181710056053c35c86ad02921c8c09882370062402c02a82b103c206140f2817b00da0f241b581f4826309840c880110262078a0a7c00919f243cc686402b804e378c00486a50e221ae4356871319ce05246c2814f0062402c02a8d530206047c04790a1210a0a341588d3d0efa00ac1448883161e2c443bc812b0169053e0138de31a4200246738dbd0e4a1a9435c87230292361411b828d04c2064401987e3006e34f46dc83f5029e0a241e8895083231ae4356900b05620794098c5e720fd01fe0138de300121a9435c86ad0e421c4c097807f1c3633e46de819305a200c480580551ab6048c70b870121460ac437b8b7080ff009c20486b90d5a01fc09881930062402c02a819105620f240f0818503eb1ab435b8123091a0b441228171004e378c388818102f614bc80b820b21061ebc3d9888510561f543c887f705e607d487c81f7861e0eb20fac29921dd064e1ff87250e460fcc0978de30e46052411b82610322004483f81e283231ad4352812f0e4605242c6840907fe1c9435c86ad0d6e402c02a82b10246047c0f0845f072e00641aa41498d721ab401a8fd320160ac2098c2d100121c44389840b1ec2288a097c70f0b66426203fc3ff004e378c00487250e46339c6df807f002200cc01a80310fc63f4401b81e31a7a36141f98d211b7216cc1e7814f1b8a15cc4c5407f8012378c67384091b761a9435c86ad0e421adc80580551aa6048c8508dc10e021234158846d03ca2e542d9902c80f703c40514075832e072a02ec36d0919011e3b9807a804f41b400487250e46011c84a805d004e35dc66d8d671b02346403a835707f60e041b58d1d07e635fc1e7859b183101d6013805d1b02359c6b686b90d6a1ab42e58d730b4e01d415b82f51a9901d6356805d0d6a172c0138d811ace35dc6b68047212a1c9435c872300fe0ff415783f3052e0c4a013c05d00121c84391807519de37d40138357080e0fec1c090e91ff619f46f9865d203d009e02381e900ea16848458d89004e369402e8df51bd642f4389870f041206146f3830f0b4e04bc6ab808f02de00343a288850ede1f9403d88c701023642097c6ad001233bc02387130e1e082400a86b9058101d602e8713008e1c3c102820b212a422c0f486b90d5a1c84391817100ea0d5c20383fb025e064415b836b070219f40988e1b1b56387c709865d0b3632ca098c7210e4619f439283f30262064c0fa8149053a407c6d6865d1b6107d60fa904b0c862ec20c9cdb3053a1c4471581f721da0f3c5bc4191808e1c4c3878209002a1ae435682c080eb05c402e90bd0e26011c38790950e4a1c4435c86b50d5a1c8c2e582c7056e01d428c83fd07e606446648dab1ab6387c8228e131a520a745cd8ba916da2df404082c9032610cc7ab41918e461c9484a83f30e1e1c4c102820b04121ab435a85cb030a07a40c8831304aa1c8c39283f3053a357468b8d59079e169c60c4313a12a07a40fa83130cb242cc6d641f58e221c3c0fa8b9a8627169c70190b31a4d07d65d483a916f906466b18e2b03ee42ac707808f032101d635c86ad02e20b1c15b805d0d6a172c03a8dab1ab6387c82282f480eb1c4c023870f0412422c84a8205041601740b880750d5a1ad42e5840d07261adc16384910d720adc00887250d4a1c44383872103ea052402a8387023e108420e839108ba05b471b86fd059e0b246478c8918b232046008c93136230d436b855109f6186c362842f1ea507d635686b50b961c440fa8db31b5236bc6d884d10b322e6a0fac6b70d5a124438881f517362e4470591011c1d07d62688e3b1c162eb203ac00919f201d41fe81f4858f1ab438980470e1e082400a82050416425484586b900fe0ff409782c1855e081e08c80f880ff017438980470e1e082403f81f58d5a1ad42e580090e22338c6868cf51ec2) (ReplayFast.packedGroup 6 0x3a8a6e6c3cf07a23c126e4cefd05363c9229ccd670a71371e2598d229b8b13047d346a18d42370e3da844e9b8314541f94dbf897a117a6dec6bd1f1936ee3cf87c49b7302940b64db78dd201726dac71f0f2e056a6d9c503030536c62a785789b5f128c6d6c43108a136ae217849908a136a62a781ef0752181a6d3c76b0eae19a26d2c76b0f3e15da5b4cb690c051d663ac84509b4712842188b7196e21da26d0cd25089d367e36286f910f2366641b876f0d2a15e26c8c19f03c506960d281a70d813626393872104fa1b040d382e29b0f3cfc24d851b1b0b207c41685389b0308ec8384d7f861e169c1b04d7d849205e447f4d7b8106021478e45258a6a14926bcc221033208026bbc0171abe3d0c06b4d738c3e352a6b7c36500352df621e8b7c9adb153c2be4d6b879e0f2c745410b9d26042c73e488391060d7a18cc5fd063135a61d48eaa9acf1f2c3b84d659cce17f47304d638086006a6b0c189042a07c26afc5611abb1bac3604d5b8476062410681f29ab316641ad4d57813204026aac2fb04ee0b726a9ca01140617544fd4d51898a1c126a7c2ed1305353638e84951f65352e2a685789a9310bc24a84509a8f030c1474d4581960a3a6a1c50b08b9350639a86fe9a7f10f427240df8126050a06cc0df001e036269ec45d1a771aec2c54d39886e3f1269bc43708b934d639c87329a6718ac3994d2f8fb62132695c7350e6534a631986869a4f1af42c84d258f6a1dc2691c6e51f4d34863d283dc9a3b13bc29c4d198a0a10dc22f4d17877a2172686c34108c5342640688370aee1a6c2274d058bda162a680c271052133f6138828e99f30d342314cf58c3a18163b6879b0c0933be376849099d71bb41584ce7868e338e21a846099bf0d1c2324cdb8e7e152266bc80f089d334e3b587af0c0d33461378290999312dc22e4cc7869a1642660c2fb190b1bb407a82b097e31cfc5ebc6d30e652f4e2ac860c9753141c1de84e2973714245be4b91905a14da5bec13f09c92de61a38f9296ef20845b8c80f08a12dbe39e873296db033c2314b6b8aba156c00d4b698f361db25b3c6a30e652c463548732911713c44454b0f81a20a4246dc0c508bd235625b854891a707f430748c7a0f21be244ac27105b9224e0688292912321ec426488f8a9e181a446c73f0e65222e21884d89113003c0e347678a0e13a22d6c5ad0f521d9a443c30f110b0d6c441d0cb009921f623988c71f0e03ba43ac083009921ce2af860c90e300941ad90cb009500c6018806c840f0264103486f8c7a0fd2435c0430396072400c80d106a9219e14c80e690bf027c138814290bb10f4281852909c5216e049815f028521560e481cb04e60a3a030c08100520f5403045db8dee176a18cc20d03120c62427c24902e23fb2163c567058d08be7ec8169007208bc115806d104e144436888429093144c399484784de3e32415d003105521163b2878b0835210e1828732907f18bc308483b806a402a41cc00f00a920ce2ac858a906319c4130482b852e3742414c28f03990c061808732904f035c06f80951f19209625584351f89206e185835890330244080481380160d6a154c29503b50a8615482a10d812026315861080bf0f5402f46778a22117a339c6770ce61cca3d1cf7b03950cce0eb87a30f561dd43f6879106660d7424b85d88e9b066c0e341eb83d61d32401c66104b52006185835a8f6310ac343477f884e1a1a18cc23b0efe07ca18bd09b03e50be6106818905f1023e18c83170d8101260248ff5011d1e761818732836706cc3ce87b084ab00e40b48254856b040c02842ad855a1acc15a47ffa0560d6a161c6f705851ff684f82f28ff31d7c026448f818e123a3fbc08508291fc612190388fdf1b347b246058e121812303c7090c0d180e38486028c031c2430044d58e1613522bdc6c70af515f6363857c8fcf104479e428b8d960a2a22ac6c908a9114e364845288a31b2422842d58e1a0b5226cc70b09b1135e38584d68fc71c2c7a342d98e1a0b6216bc70d05ad113e364844e8aff1b1c2bf45778d8e15da2bcc6c70af10a36366828c8fbf21f4437419590fa06523eec87d10311f6e43e88388edf222c3b747d991161ff23a4c8750e911f5e43a88428f3b21d43ce47d5910621523e6c8830fdd1f263ee87c88f6f1f743db47978fba1e5a3e5c83310611eee41988248f6b20cc40947b3906620023cac8330f291ebe433884e8f53219c41f47a590ce1ffa3cfc86710751d4644a87508f37225442447998fb6217a3c8c7db108d1e2e3ed88088f1320ac42e4783905621123c0c82b0f3d1df642d88288ef7216c40d477990b61f323a2c8850e891dd644287de8ee722143cd471f91261c7a3b8c8910e3d1dbe444871e8edb221c38f476b911e1c7a3b4c88d0e3d1a8643986a08ecf21c4350475190d61a820cac799032900363a8800c8e9b1d3400647498e9200323a2c74500190bce1688171048a0bca047c08f20111d1e38590808e871b8c7df47418d9a3dc2382c6cd0e091636367858c85231b4c148460f8e1e183a16fc71305bd1bf636686fc88bf1b4422f44e58e221392308c70f0c21139e38884e689d31c4427444e38e22138a2c5c6cf0b15164e36785928b1f1b3c2c745918d9e1642232c6d108c91186368846088bb1b4422e44638da2118a309c70f0c25))))) (q (q (q (ReplayFast.packedGroup 6 0xaec50b511385762852888c8d1057a2c62887c3f907ed419600d80d520c92db6288834f16d9443636286c716a93436288910d01263432886c51106823f1423184bd01a92e4640f8b90a217387c5ad510980260732883c17b121d441621787dea207240415c8b9ea20310fc00d4fd5992a124c24b8c5b0dd2121c24485e70d7611047ea488f8c32223a87fc0f5205d43f6093888aa1f70e242a44b238e261b3c5b74b2196462c82372c6e5090d2e7615d8b9ca0af114c346c7b510791a2e82b868b0d1a181c71384d8a0af1db4669881d20ad43e62028faea1cf439c41050f78882006a87ac5d31c3d43ce1a18dd8a1e30ac4877c099028943b634f8450a1d7175433550e985da26f2873c80f050e1142872c5e10aae435a6d2c54d0b9e187c6d250e39a4a114a870c2ed138d437e42588610cd143762a88cd2a1b717846f550d98a361dca86bc6e30b81433e8678396a1ab0bb449c489d816602bc44e50d388821b02405c4311116202c22750c18a9e43042bb50d181220aca677c44101ee33ba867c39b098a0152695c6cd1a55432612f90c6a0ff1cf483f50c7883e10147f450c58942115245ac2bf116934d63668d34a187099436f50c19a5e181a85ec643189542e60cc8590a16f1be436c8b44a16741e45ab50ad80220822855c04307ed42a60e18590a14b109c2f683430735428e36286c9167542862ab85e30b19426612f8fe8a12b0d0c2c8497985ca0bb44bc509385762e8a669c70919a54246593908b85d2258a591c2e505da25f24afc95f05d22c8a843c8790df1353e1728d4ea10b0aec451c2bf11452cde59b8b3921071b1c83c5081857625ba83fc25f060d23a624d88e8a0f7268c15d896899af335c42650798e1218642a78cd29b6b1b2417680b31b691816384860496432c84174895ca0df1c245af4e3d810a38f2836c72304a941ae11f825a8fc30c343f04803810e200a441c085110521f60bb887ca0bb021482e50158c3240520ecc4f703b136be2788dae827305cc09c4e1b8da2386a02fc08100bd1ec639d87b08eff18d43bf505f848a420a293c1790a4d4156123905ea003007c8434cc98a1633227fdc50920a93f462828ffa9f07010c8004f798a2a3e0a6b6c6191ad937ce30b8df29ae7173c6b94d4989ee35225bec50916f900260048f788fdf1cdc3f74bd38c5a2f4a7cec5af1fa118263048f9ca0d318dc315863520ce01c4037905300260f1a833d06100dd419618a8462a0c7046c0c150618022080a82dc5a71d4d415e34d84d8a0ab04fc27350538e62414609f904d89ca412e35f82e2a0931cc439488d4a08b104429b41598e3e1e5c0ac50418d961c34172876a9ff704fc7fd503d84ee0aba81cc4ab08b940d622e86b10df940ce2e686fea05f12d4244502d802a003c0e650298ab218b42c650258d7e0aca1aec30b06b93a9e4428ea6a03f061c0ea468583161a1280cc03f01b92f1e4d582e9178d261e2788986a02b0ca46b65013a0264054310861f181940568098ca70c4a306a809c6170c3618646074c4d95b6188c626498789fe13f44c3500f85da0bbc552500d8a16117a804c6dd0db232d2726c1111c99401e37585570b81137e05084dea00b24fc4a183291281400611085871ffb06640e54ffb886e13927fac6c1011e3fbe2b1801a9fdb238446882bb12393fa639e86829fcf0c341e583ac9fcb0b8c17e4fe1833e080a7efc5b303c93f763178565077618327ebc91f126206bc4904db382c636cc0a24fd58b8a170415586e902013f4635786a70d6a1aec760cfc303c5088e111803d00d5396672c81091d813f2624c849d093e30fa7e0c6250aed39862d38e609f7f05840364d8189e210c42274d679ace14f20f8c1f121363602074c17708e603a21f9c50707e50ade37682b69f67162c35d84629cef1ba42484e4b84864092299c7010a651d4673b83d11c95063e2788dac831b063c0c6875090ef1d4443b4fa58a9e18642bc4fa18aae16327c9c6bb0d5e12322e4c73d1c4517162e486af0b8933e621a851119f13e261de860c9f0718f403483f69ee306bc313857e910b002c00188849ecb18cc2c54331804a012c19887750eb93d8630f85389e9718ec3994f478dca379a79ec42f089d21c618588708ee713dc3b94f258dce379a782c5090e65349e31d81c11a4e3e3277ec5570b8d1dce21781d91f423e6a0ecc0af1a9106de0c387e50fd61dcc7f58783036e076415d85d89d57015400881e0832304240c84ea78ea6075a751c20904ee0b7a733c1871cc3092c0eb4e3d882a1fe63fc88068fc30f2c1d6832f0fc21fca112c19f044a080c315826089bf137c0a54e3b9f86078209cc4d10271219e0ba808b020e219a71bc11501f51a1612181dc88b701041aa845b073d1a0634087290d09120604e8481020138b60f483a30c2538ae3b587af0c01389e3d788229c471c4c3994e1f8dae1be270dc4351c331bb43604e13873a0fec1d04e0f89763f12705c54f0aed023638786550119381e34d844b0af937662ab8dd89c071ecc41e4dff8ed61e941ef4dfd8dda121a6fac275017e0a426f9c6430aa218026f8c3390696006a03fc00f00fd37be01e80729bdb02941494deb8dc6379e39c86fe9bc71ce425f8fa69bbf06bc10d4dd98bc6162a36fc6df0aa23d4a6d4c61b1b5137562a686c71ea537366e68ea70796) (ReplayFast.packedGroup 6 0x17148038fd2927f35545c048538576355455b41b382aa047c89e87c701660bb41d18853127e250c395898b03662a0a4a1c93f0e120bb43e380b30e7a250c4c5c6c912b31c243e3871f0f92308c6098b51035e1b9c8199122927f0bb439e87c707462b4c57d81b38d9206ca429c6c90e120bb43e387710f6a1c7c3e480b307460aec49f872b09ba0b8c13b88530d3e2e9a429c7c70d92214a49fc6c90e120bb43e3871f0f9202cc15d87710f6a0e8c49f869f1aaa2dec4a1d04d00b6453234fc6c9035e448c145869f0dee114249fc6c905da1f1c15d873d1aaa214e5588aab03670ca40d947c78c3245ba0aac1550c0b10141fc8b230e56447a2f2c0190026457210dc61d0c362a620d9c54f0e121dc43b48e2b0f661f6c32083d9228e3f020d3c05b07b901665ab8b3502a61b2402c907882ab44f416283a3216605545ab4157885619f20aacb2f166a01640a9c2ef154d016619487090d921dc43b48e2b0f661f6c12383dd202a016c02c81890366358208fd13d074607a48b181a702a613b40aa8157023e0f5c10d899e87af458c83090670c09086e38c871d128226144cd81af111e213442987db0f6e35b41eb821c82af1c6438e814d0a02455c8a98ac516522f9c2a7888f035e213442987db0f6e15e410d85cd049e1ec20aac15309da1f1c38984fd09ee13fc2f28155131a055c60247c78d9a1cd471145e58e2626446048157827e1cec58884e482ab0e8c0f4913d20ce41848b181a702a613b427e84f709fe179444788530f6e055438c871d0de21cf40ab87c7127e093c6ef45e5931645a4601415592a245a45964153a27a458c0d3906120ce054c0aa811f0bca267c2848605827e05b40bd80da8bcb07a41d1873d02ae25044cd82eb2105047e89e9163034e4184833840112a6142409f83bf07f205b41aa80db023e04841cc415582a644f48b181a702aa313c3658fe103d210041d185e482ab0e8c89e81e922c6069c0a981548bcb1c24176908317ce2b6464a8cf5188619048a0415595360bbc59b4153a27a458c0d38fe103d210041d1873d02a6055c0aa89cb0e7a055c4ac8ca30d9217944479083109a0bac3ed893f1fae40522f2d1431286262c1758cd30c0a32542a586410bca26fa651c991138234bc4a54c658fb640524acd1430d92254449d89590652223c42688510fb61ecc80a83dd0432459a0aac73d02ae054c89e9163034e3f8420081551395055e284813f1c461aa4272415583d20e8c0aa815709ba142465f908121060bac304c2bb1279055e3648e230d521a8c35384e5027e450c0ab9083111e0bac42690050fb6382c2e685d10b8e25120abd1431286262c1758c950c0a41cc4df415583d22cbc0aa850919ae256486085cd0ba2256c2e286e90c12171a0aacb2f1c461aa435186a709ca04fc4ac90c10b9a17442e3895a82a744f48b181a720c2419c7f081e908021c4c0a680dd02ae054c0aa8c648f8b0bb45838af900b634843e24c65981a02cc17686c90e2632ec6548d3509ba32fc60f832908a62be65838af9175d05560f483a302a92d465698b8115f306bc54ec2650515055638480b305da1cf4364907922de1dc466986050f6a152c34d85510c82114424981550a062a742f28d2318c92a768a08ca282ab1c4c69a8e2315f2304402d8d1082a70e8c837916b0d9210041d18b51165e0e8c177900f153e2a6469a888f0652140c26e884d10a22a7440787b307ba0f640a981551d8e14d422a4b51a25244ac83c86410a962d442f28b5482af1cf40f48401074645b47ea8c0d01661b240ab84dd22630aec5d78cbf84ee0bec16f415785da388c3548cbf09ca1c7c093879702ad303660686270c4a2b32606caf50c5230327eac0b305da07a4384873d0d9241e48b7877119a618143da869b0aa219042288493094244c47ea516f8c3a186c565516da0de42cc8b5caa305de4582859c9d305de42ca8b4c13f02da05f406d5167a25244ac83c86410a9625645a88509027e172c35884e49a5f186c2a78329111e06bc697857ca2cb3d3410e51618d9245828b1c015040545865518b53166218a4194915f80b61dc43d983dc834f41840d3801922bb0c7c18a81c70b21069e00d81a70332456a0accaa3166218a402d8158a2b717b42c651599312455c4c284f91331455e27d850117c9262627e84f709fe26228aac03b00d9454e5f48501133d36ee6dd828aa2a3174470f514f87f21522597c61b0c322cba8a6c1271b69452e30d8619182145263209147881e45162e6867ca287186c30c898aa283179c2e2513f802e17b46f8858b0b260c7c0e1801aa27b1cf412f9138a277155c2ef858ca2730fe42028682a26f37c42c55135888a050427247c793221f1c86bc2bb12cd1f1e17d830688a71f1c3e487b50e3e1a5c2294b51965e2d4c64a8b508bcb179486b51338e6a43762f88f62992b186c86e4c65992a125463251318a0610ac2a44d259a4a115266bc95112b22554194888f085e125c66b50c192a2256419490c0a1671b24859512f8dd21702896c71304ee357a894d1290c0944ae66991298c36420c5975127872e00dc1cf5125892e269a62ec49718b9448e384854f0c323dfe7bf85789c571c242a786191c554486202911f8bda19f288ec6e30b95446e37485caa2333d0c22e845f062a445e05e801a912337cc44890f4a22b)) (q (ReplayFast.packedGroup 6 0x6ce08f815507f2057489e81b3155e0b860bf82e0955f101439d867d0b9a2abc5ccc4f109fa3002557c6c902fe270c7ea894c836705540ae817f12c5055608f81550366055408f90c9155d2c062188cf4955f0f1c00c913e82ab057408f913d02a926fe15d8aae8f6f0aec5cc41558e7a1b241d18b230f6e29b40aa8cad161a0bac7ea8faf1c56173432089be82ab10c4591873d0d9210041d18155209a2c044de8af31f3214541758fd50b9238ac2e685d10d4619042e08c9a9603153c30c873d0cae0b14250885705d6414c410882310f61ebc8a8860120662c02829c88b024e32fc828c2bb156d215e250861908621c243648e2b21061da43b6824710f6203c40e915108a2135444580a90a3a1924099825310ad413621887090d92270c57d8c9905d618742508769101e1144057910682ab2c8c39e86c907461f1c1fc84050cfa17345418fd515e62b4c25081549fab0bac7ea47b796461cf41d18963153e2d5c5a58b65169e153c21884a102aa2cd47cc85150b921aac3db8821104621ec3d791510c022d6c819c641165d1ede2508b4b08020e8c4458f3f024e2d1417181e91fc2223c202884d223621ec3db415586520554408844ea00b0bac6b64faf995a2c346b68c229b470bac4294bf789e213f427b8bf6964713c427b8c8082bb047c89e815d036717941e3841f080a06ca0aed13d02ba047c27f86c916be02cc1768b231c061f0a57cc01904051f0e6478ca9160e2be438587c296472d7c17680b309fe05343648c8f19522c8c5838cbb0e1610c41708627200a3272591c4ff0d92323c6548b5f183e1c2c21880b30c4a0ca487146a5956e2b9407288ca82bb281408f8faf21921cf46d1815d05da02cc38484ff0d921c4c1d190330c3a1da43b6880f0f36109c59186411c561804656869b0aa211443528ca496471cf433e85cd16462a0a819c73d0d920e8c57d8b0d1c5634d432083e1228a2c8a6d1c14d05c21cf40ae8da285c314342e490c70d560bfc17082dd22c605126d1c3a30d3f0bb4059870909fe1b246d1861d0ed21db47cf880f103a0aec34f8ba7190643f465f4da38e121b2457d8aed15e618646d1500589422dc2591c6c9224606bc5914fd5835e448a7d7c14d023e0f1c1fc8405002e051489e8fe905fe0b82763d083182632546524ddf815a2342621c4050cf918262868c4282bb1b3c2e483e12241047e0ae8c4f023e18dc31a8ddf02ba18244d24e0b85821e943d7821f07b61804127840f0c821a02304ce0b05da1c24365811f02ba18cc30a83a3188a3b1c0d786090c6a2fba304c50100b61dac715912305821e9432085cd0c113b1e31b8ade9c17057459e4d6d8e1235b21ecc1e9111d057608f86350c6e0e8c6ef815d139618d431986370c2a32a44288b07183e0bb405984ff07b1214627f906f22d505761d1870910a2382c1758ec709fa214c08f86330c6e18d46ef89c31d8e2144705811f0c2a016c05984fd05d61c2436487710f2a0572763c11f0c6e18d46ef8ec70c6a264a763c8511c16047c31a86330c6e1ca430a8959982602cc27f82eb0e121b244ac87710ed21ed47cf869e9c17047c31b89ea9c0709dc6aa82fb0dce3f841574851823e18dc31a8ddf0746382c7014219865213f442688510fb61ecc80a821907b9382e7638faf12c613f43848e0a9f5f18d459a4ec78c662d5a705c2ef10a513863758713197e35542709061034a44b400d4e03823e18dc5534ddf8e620f5c8294db58dce0aba6d0c709166a2d5c6b6c4fd10a525b627b896c953f186430e8a9e9ac30aec5c34d2f8d7a3e42690c6eb056533d63648da099af0aec4ba4cd39aaa0bec5bd411f876a047a3e1c6270f85328e876828a96472c8c5864c43885215225bdcfe120792d460f48d54966f08544474b2f884e2622591c4271f5d26fe213867c9313179c33e47b7a2a22d6a229c3dd1c0615f21ecc05b08a505562a7879f0f4a1ebc70583d92292180208fc11f0f8a26240aa87b712a613b43898d551a6a41ea4c4c155023e1edc8ab873b0a022ca4276898916462fb24c4cd55137d1ede3e284fd09fe25443e289890e7613fc27e84ed0f6e2644591c6cd1c451ede27f84fd1aaa435a0aac11f0f8a05544d28155189e055408f87b7167a0fe4202893f162331546aa8ad985762e3a3dbc155227a1eda558c7db0af217346f34a9b807601ca3dbc3a3167a1b2c3db460987b6087c2078608937f0aec5ba47b78e121f1c17687710f661c7c3db8bef15be311402d81af1c560f6c891821f0c82103c2e68609849e1a020aac11f0f8a055430489ca8d4b124c3524609a27a047c3e2815512c610044df83f9080a250c49f89d1080a0fe436787090d921cf46aa85c90cfa140c2e6860905d618743b78879138e26f42508e1e937f44f408f87c502aa1c244b183a3129a0bac4c988531385262e3598de690a70ca430d86c90ee21da483c87b30fb60f7410a90148f8b1424828415582aa10141fc81b38e7a447a0aad13d02aa06cc60680b305da0e8c5838c1f00b632a4229c6c9035e0ca422983dd05161e9434c876a8c0b02cc65483291aaa1f120d9c3a320de2a8c177860522c1055608f913d02aa06cc1fc8405127e1c244298c230c36262c586493f8e6a17ac33e485387f2101438488530c3a0aec49f898b80b636d4093911f0e5641324a1c5df2276) (q (ReplayFast.packedGroup 6 0xf84551910d20de0bbc3ca46998da214142e486371fa21a643c9c2ed05d6251a34ccc9d1fa2272c282843709ca049c27d86d10a0a172431986370c2a10dc1d18453983e1b2c5838ca900b606bc34c80a508c60c8c1ee84530f4a1a543b546998d96056c3c987971f3e1c7c34c828a9c1718dc71149738e2625ca596c2eb035e2cb2270c05909c21cd425d90dc9b8710dc70749ad835e2782372c4ad0dc9138602c84e1135a335e6e183c70032005c009831d19ad26b64d68e0b16c9401680284f309de3022802cc7f09f22ffa705c40507f225647054faf9f3e1a741454e0b89c23e644d680591c160f1c18e851300320b848a58203200a32b46aa8faf20930bac5864faf8a9e1b2c3848769201e2c340d7857c9c1713847cc89ad078e3ebc170914b074632b43658c23161a382c4e8503396f60b72807c2651765401664984ef19413fd637585630d813ebe7d78c7f09ea26ea7d7c4ef09f626ba4d6c9ad14093e666e1805882bb368c359815c9eb72d2c2778b4e9eb314445b6801b062a0fdc763c16508c5368e10182e2935b138402c8dc3078e006400b8013063a26b466bc50b02fe060483249ad9b860f1c00c83f9080a25641018d55062a0c744d6851308c603148424b379b4613bc27c8c00935b370c4d683f9080a25641e3801904060c7c00b8401028a32fc17186b302ba107c1fc840512b2370c3e383a303662cdc66b4dc38da218d428885c89b47302c2798c80932306bc4ef497384ee386a463c6c5118d138638480590da20e8c21b85051fa2139409385c90c2a18dc319863509c225cc886896116662a9480785010f2925ce2708059086e141436885c90c6a18cc31b86151fa21c241d186cb1b46252c4e082eb035e153c6e189910ed2420c2be81e904ca35544b94dc38da214146a0cd410b91368e27080590a0a1b442e486350c6618dc30a8fd11b452cb63b4857d9f3e1f6c1458b2d0af9368e282843707462c346118cad035e140402d854f08a60c8c22e84b7097a060a270ca0500b213847e8893889c3368c02c82ed0d8a10dc28284e50da2172431a86330c6e185409391350e120e8c6e18ec709c21b141d18f591b413b1e36885c90c6a18cc31b8615166f0bb43628ec703d2355459b8f59a0a2382e17687090ed6153c7ea805b035e17347054b378d8a306459b8ad29b87304c3ca8afa9b47016428286d10b92350402c85050da2172431a8fd1083d368615d8b809a8310ac8244bf980b210dc2828fd117f21392686c6330aae177c2c54c7d8dae30625ccc6e90d811e563b8805b0f2a1ecc5cc4bf98c6a0d04686842708c600e41fb4b9987ba056c596c323014a118a4c8cb2d132213e44dd4b2d8a0213ec60445e58dd63fd220fc41f181614044de441f89f213ec4c943e187c22cb4280895687c313e427d8950823f141421b8043007e118a02cc059023e313a170c6330bc9047e08f82e118fa18d45fc841f17f231f4170805917321c4c31a8d3507c213b420287350cfa17346a04bf997f231f6170811f080231f41e34d418d9631147ea8ade927f18cc49f4b118be235021f2c6cd0e2609dc37386c085c3016408f82e10d9e18cc2e489ad17f20f9459e8b11155b3d6c10149ad8c660f1c1fc840521321792170c059155a2e6462a840507f2047c31a873d17f20b8402c867d0b9a26b427685c90d46334c15d8b85970a13bc5c349ad9b420aec4d64da184ee355465f82fb04063f8400a8145155e1a8c1574bf98c6a43225ccc05916792ab602c811f078e0fe4202801912b2080c5568c54966f17447ea4aad9aaa2b6459e49ad8d962e247ea8aac92b318dc84c494d929a13bc27a8998929b30bc27d899690a3189c3b746059b8620f210cc4ff1359055627884fd17f101660aa811f0c6a016431b83c70032080c3198615074608644288f99183e2e64302485190a240ca10cc11f02aa185431b86350e521cc402c90690c660fe42a4849307462cdc5cc87090a92124c6d08709043210c44a6900512b205fc4c9494d95a60ca467a82ed02fe25326d0c6c915f6320c17584f108621dc43da87bb08a2222c05280b3024e05b44e14b37966a2d5c5538b4b09fa0ca4218844f10221e7c3d287af202a2cdc1ee4059823e055431a83c70802016463ec013062a0fe410948579702430c60c42138be2433a02cc11f02aa18d431986371eb2047c0aa86150c6e18cc31a865700b105760f085ca80b30e8c0ae83c70032080c02c8bf7058a3554109821918fa215c58682eb1f5d31f63848af31b46302a42bc8570d3f0bac82842198e122bb46d18c00842732b40d9c2bb174d05765fb8b65166a2d5c5a78aa716960ca42508da10862113c10c8811111e1e7c109901480b32fdc162805905da1a7c7d74155836605740aa8f9918f940ce0bf895c9f3305fc4e54c7d82aa057408f913d18fa1b3c2f283c70e7a2abc4e54f5b8aba42e263ec40107463d6439e8c7c8adf15bc7a94c7d98fa1b246478ca916be2c1c65d8c9d13961c2c21882eb0c4e12847ad8aaf0ee21a8c3da87bb08a23cfc0578c7520ee245a7accc0d18fa323c6548b5f160e32ec64e8c1f0e1610c417584a11eb131f627884f718f93d661948cf4883f17941e3841f080a24fa4d6c4f109ee26b2557c7131eb105560aa81b38e6a0fe487c4155823e05540d986cf227a17941e3850d0b91) (ReplayFast.packedGroup 6 0x14bc2898af506a60cfc29784350a263ddc256845f017a006c367871304fa15743604673897e3d8a1f0c4bb0bde40d20acc15907c21bec40c834d0ce5206640c861b0c3a2b4a40ccb070c52307a37dc9070c3a185c58543e194f20d1c40c86fb166e2a7464983e11206380c15c8ba087c3144c1f04a9d8d96144c54e849308ba119421a80c5019e2ab457482eb15ca12744654ae98926117421a86bb085a1c2c3b6881d19162ba463c8f491e86049c0cd85ef0b1d322e28d849d1eae239a556cc75093a245a54ec513153a2ab41758b07161a2c2c5698af508220ea466b8ae4955b2a7438586cb0a261dac3b887af0f962ab45ce8ae90752322c57a8c771be6436c6394c8b997a31e46f98f7d196a24744b882b917652e76385851b0a712ba66118af517e92ab665d8cb9183e2bd42088c750a3614da54ec70b0d96144c38986331b862a746118cbb0eda0ea440e8f3f18f2246e21a90388df720640ac82810a261c4c31c83f50df6246c54ec2eb1a6a2c3248dc4ef0e1618e428983f500ca1b2c389871f0ee21f243e58ec70a3634d463c8d2f155a33e46638bb3014a06ac54e46fb80ca0f9431c85130df6324a40cc34715d22e7440c8c8b166e246c1758b0b15da2b4c20883a919ae2b947be8e0f857e232a66bc51b17223cfa48dcb9d0e121b2c3b4887b1236324487a8c8912e236e248dcb9d0e12383c7cb83a919ae1b2c378891b1f3310446b34f9797ea3df415f88e69c1f1c24365876d103a146c3a384331eae049c15d8cbf1701322e31c8c8b05d62ab48284c8b8c72056428983f510323e5c57487090d960a043b4877110f61f2c7638e0f0a36322a707c0650c722e7437887131a5e2ab4663858b1236173487a88c70db6383a7cbc63909de322e5568db8973b144c249849b094e11742328435018a23ea574c3471cee22d23c9c7930c36187430b8ace95cf2b9c645861d15d12b9e30b862315cd2c265ce861d0c2e2c227accf590c3618745684f59960a18a460e4f099efa440a3a6c2b912011bee69786fb198e05943a64ec78a2618e47cb83f5081e14dc249845d08ca1aec35f81651f22331a73bc513018a12f42324e0b997e35540938fe10e8e40f437686eb18dd2fee573862917f519ce31985130d9e1c4c7cb83f50ce6162c2c986bb0d7a3b1c7c84dc38c6634aa6a0c2fb207934be28986bb0aba156c88b84629a37162c69785928df7119423186fb1a75335e65f8d55024e07a43454af5886a12b422e48198a261b3c31985c88dcb0d1c686415988060a040ac46a58c7243ca1f2c6cf0c722aba0acc1590a263f442008cd71a3635043728af5078e0fe400c8013063a0c7c18a911908c60f9425f881916162bb457286a515a6146c2088f089a83346c7e88b0d15f2414268dccd71fa2100454787090d9605641d182eb0c3a35043728af5080a439459b876b0eda1ebc40e8d1a95eb144c36787130c720d340ae87330b161bec1fc845d08ca0fdc0b28af49a832a3c66b8d410c3a0bac7e887090d960e8c705876b0e3e1db43d787c9103a39dc79f8dc29cef3f44200851302b20e8c48d8df31eb20f1c00b831d062a118c06280f91cee0ae47f64e77972e39dc5d64f598e2618e41a6815d0b2206ac707826505160aec0528cf918f1383e3678b97175a10d43748b6d194d246e5d88cbd18ee0af47be891a9c1713bc6e1cc931b730aec5d04d419fa22be268dcd1b1be6322479f8c729a37324479f8c7699af3f44289871319ae34d431c83c70032004c25d911899af3f4457c8ca119a70aec5d24ca79ef6071a46ec2bf11b92be66aa8ca715f20f1a0aec6bb02b9329e1a68639155b2ab46aa4c1b84ee40ca1f0c4bf07c12fe617d8b7b9aaa1bb45bd42c18e16323a10ec6cb0ed21dac7cf82c10516087402b8db8974717a46f54b018bd21d023e2c70b16010f6e208805b07b50f5e28487c5076a0f5a5a9c6cf0e2618e428a8b530e652e7665b86231609241e4838cb896a71ce465d4b0389ee13bc6194af58d761afc18e8f91078e18e42c84acd80b6346a4b8c6eb19a5257625d8cba8f271e4c60d86291605241e3118b06918b20843ee8f9a91330c541e347c385d62c1a3c9c6210c462b32372c4350dc91a663ee882089c3049c65f445388a6188c30f8af488a7329c3138b0282bb14441a684630c721af42ae8da301260fe47ac814482b301640ac8cd702b90b862f8839682bb05742708b5e82bb10141fc895902b9084e07c849082bb05647cc83c7062a004c1fc840109c205741098cba82bb3e642708159078e0b84606801904060c5418f831d002e10141fc840100b20e8c39e8d552126114c3e181451b4605743598b9d0f261b2c385876f0eda21e440e8f3f0d32124c2438c748d331a6405284630e6219f42e68e1f19611f0e22983c70032080c6aa82e1062a0c742898463014a031434c82eb118a0af455946998d961f0a229c4f909de2fea1f0c0c508c9056602c86d10a0a350402c8505086e13940938fd109c21b4438983a30d321cd45fc8e0b1c0634d430a86331b86114c4ae83e115462d4c83782ef02b1114e229897105722262229c90709f6141421b82ed08a5241e5d182b9120d370e25f913282b31b1c0ac4bf98d32370c02c4795960e189c654469980b2141421b84e5024e3f4427086d107462fe42e486150c6e18cc34c895d1662)))) (q (q (ReplayFast.packedGroup 6 0xb043b6881d0e720a34647874718e9215e1608857019e0a040c6873907ca2acc3458a790d96186c3b6881d051a29b41d48f3f14c5215e0678281031a1ce41f28ab30d161ce41f28c1f0e720f946f582c11e4a206442b82eb15a5215e5f78c010d9610c442b48698f9621a247bc643183123b6619803d02d9238e249828d098a238c476843108a202bc47b89130a364112476cb8b184e23b4563c4330a363e6a471cbe916fe2fcc86c88e295571e0c2ec4aa38e8e2fd46028c2c8f1b2fbc61a8c4b18a60ea46f9469f8696163a345c5ef064912b631987350bd62fec35986fe87af190c64d432b86860fb2192c18d16ca02a409f818d197e09ae0bd9110831b2ba406780a9031a02d428c826b194241240f586cb0f26315427b8cbd1846104429d426b819e02a409f80b50a3232fc574818d04d61a7c09f8cbf0d961e4c0678ad909ee128419287090a710c9609f913084d702a409f8cbf19a507ae3848cba831b04fc0d640b5827e14241eb84e6815302a45a580a9016a2d920b1c5571ab902d657480a9019e428c5a784ad15662d7c34584a1016a2cd41d48b630822335c5a2889116b60db437485570bc6171c8978fe1080a35541ff9111096a3cca05ac4a10862053436786330bda17240b189f107522c640d686db024e3134405882106460cac192880f031a0af4228826d04d607ac05a468b819e2cf228ec6331a0907b60578dae835b17b43198bfb1a3609f413f8df0831b346c2c581270a963e8c7a4416382c632fa054cae90152324c824818c832b0db41cf418d819e2acc67c818d03da32ec24984310d963d643b887bb194212546178127032a308c7ab900f0a3231e40d68bb2832b33e47ac87710f7630bc093827705c607a4611843107523d5c64a8519032a31e20f6c18d019e2acc3658cf91eb21dc43da843108a202bc05287c506461eec65d8ca1185e049c551826304ee308c1d48f571e7e146463c8bb3123a12d40d6c6df032b2d1c65a418d819e3152054cae9015206341758aec831b29940c68db9019e2acc0ca842f17f231620cacac709421b2c16087710f6a1144057817b120506360678a448153033c5748ab30d162fdc05482eb20a20bac2508431197e049c5838ad321ce3d22054cbf7019e2acc05441338aae163a054c4a108621c2c365814d058a330455587710eda1da415d87c51b421ed43dd832306560c9422880a5015e02a481a81271546098c4708ab7175e0ea47ab8f3f0a3214745cb8133096a1e345a38749105e06b42aa81ed031a065281ac4311e922eba660c4a11982206413b84310e161b2c3b887c50f6a1eec1918451014a2a8c093888b0796359a660c81904ee1284218870b0d961dc43e287b50f760c8c22880a5015e2a8c093874711ce33045fa4d5d86da44ba5fbcbf705d62bca5a3cb470bc60db437485c7090e3f848254bf799a6033c559870b0d962b243b887bb193a10c465f81271e92302a56dc6eb15b52f96319913a96a318cc2c94adb86da171a345c0cf15b2033c5628ab315be0bac65f812716a21a2a559cbf717c92aae15d8aab0c52186c5594aab96fe18745554ac5958a18a430d8ada958b2fa430e8ac495472d1c7c88da30b2200443988c328437086c81a8aa2989b222c59a83a916bd1f8e21887e2986701bc0b642b781ea0ada617c88b18460ea465d4c0588623d22345cc3317de30d462783a90d152f965f284f909de2f8a5f2cbe509e630ba5fdcb471f221632578c6cf0aae3572160c70905812b1e5fd861b0c3a2b1a564caf10c3618745644af1980a18a45784add989a185c30e8adc98671c2c3848c3290ef1b1436b855110ee43d26c4c623118d31fe200848695d331fc28a863900ca0d445744c7f9a7631fc1a18d889e6f310425388f09b1318e42c8908f038e09f416e4d3b8aba156c7cb4c7f86060f925c8c2bb14352d1e35e855d1b452cae27b84f118fd2c5636b8b5a96170ed41f64af989ee4312405c4f110152bd669782dc80b3016409748bd857622f2417c6db0dae2eb229bc2fb01f60ab2067c347019d0f8628d8cd70a6e0ea441787dd07c12a763a3851b17210f865a088cd162a0f84377c4331f3513662a886430c0512b63858709168d0f865a3851b1681033e2898a9d019e09c40acc0d1051d033e067851302b2124c22e86bb0bde0f84394858a82b3033c28981590b9a12ec1f0845d0e5234ea0acc1590a26033c57a8b4f087612b425d85ef1e6d10ee5a5851b1689033e289891b02b2033c0688a04819f144c23186bf051e033a0aecda302da004403740cf82b240e42898465019e2d3c5958493140227fc4fb89f1161627d2067c5130c7210ec067858b0b261af426c40cf87ca144c21d903d08ba1a9406880cf0c720e3c1f683f715f205740b286ef198e36240e3503d8c72144c35d86bf198e13667c8816515d110ee31c81590a2611942318493085a1aec35f843908761a94663858b1f2217341c7812707da0e8c7ae8b651eb6442c43c8b4b103e136281cc5130c6617b42c586bb0aba156c23180bd019e006a81ac62916612cae27c84ef165540ce69782de9f2f34bc00d8f778276368a763caeb0e8e2b8a697c27d04fe006a585c411161533e6385870919192c2e1d48cd695d3443c1fa4aad8eda20747a441598a26056454ec4371fa204fc483c40309d1237615d88dc895b) (ReplayFast.packedGroup 6 0x1b1c38487c68e871be47a78db08ddf129424b88f28dc718d4557468b8a3611da26bc1af13d511de23b84d6819f02a464c40b5816a02a464c80cf016a29ca339c70910a50c9e1b685c4819f3eac067854f0c321c2405a8e0316061b1c6408af3174a2d3c19382eb0ed214e43a182b9121514e65918c4087af00547bb4327974a318c3b98b4e819f033c136c52d16f90196284813f0772019469740cf8a1204fc2a786190e121b1c05a86cd01521ce4701868b1c46033c060863f085a1aec35f82e303d23f841da8ffb0816101c88e821d11162e946318b4f0e92213210ec3d7193d02d67d58b391c0602a405a8b03043a0b046368c8319522bec5ab8ba70866146c277861d0d9609943b786df102e32947cd86e3121e14e46f18c44843b02d45818b391c061ce436680a9027e142406080cf1c4610b435d86bf086e114c31f82e31fc20ed47fd840b080e44746548b57174e311465287090d96099427b86de819f04fc06086bf1b4610dc2848713019d07660d78265043902d605a86c71672380c39c86cd01521c4c13682c103b2144c71186150e8619cc4628b370ede1da440b86ef0fe61d0c36687390a26388c30a86c70a9e0c9c2198c8b17391bbe647854f0ddd19ce33984ef17420ae4481467385821b1c3b78673102e323c3f9cc75175e2b1c48b47438a262d02339c54f0d8e1ce43b7876b0ed2205c3cf86ef064e10cc28d87430e922adc4708fd50b9a19ca3a1cf9b156e2ec40d78d730e862eb2193cae5064e2e5a377caed17420c9e0d7826515621ac42be41d985821b1c7018713065a076446286ff0dde1b1c19687690eda20742a783270fbe2a8c21887f30a723d5c5fa47f38a3613445728d6d17e9076619682c10d8e114c0ec86ef991e31d4627851b0a710766363832d0ede205c3b4854f03b20c9c0bd86ee8a73125429c47df985a2e3c3b9c4330e911bbe40786ef086207b447d88e10e93099437087de8ddf30b45c786ef11e10cb627b84ef186907662a786c70ed2203c0ec83270a362b945988fd4864f31645d08c3504ca1b8488241d983b2146c47d81ed1859076662c8c3503b2240a136c0b505022ce40548713027e1424060842d0d621aec35f8437088a368c13680cf918a033a136c13f05c63f847c886cd0e72142471186150d8e380c31f83b51ff614642058407223a09b45838c75175e313c65881af04ca1b843b984f7092a15347a98917098a365a136ce0302023e4436387090a9e09b427b8c2d15be314c5c78c4b035e099437085cf0c8616b414d8ee884db1c2436687391c4618547d384930a7102d63638b391c062c0c8378b4516be2c6430c826d16963d6c219876f102e05ec05a426d968a1b845af854f0c3241bc36384c9027e030421686bf086e0b8c6d18b3d03d2061427b849519ea420c7a98329064e0cb413687490fe60eb25a3cafb05d62d5a59ccb0316712d066f186b1097d2ce64f582eb1409231628a88c4966317346a84b0384e21a2c0af828e819f05ec06747c38f862d7a429c3a910a52a76277849d1b0a3cfa229c4530c2e187430c8af6931732443a38c7692273d543a348cd89ee2e1225fc0c5097e117a462c6351a55222e2a786028183142409f890717350196060806502d9218e27b84ef1861215e1b183208d330d0473b44778d3211da411ce270c01202e00c84468f8f31943b443d987520ca46c0880b1022049c3d783d905c51e363638fd48dff1f1c60643e58d8e448a192c48b080e1232067c011002a215a05acb4511a22c6421d8f9a81530f9405480cf016a0c942848739027e100c27486b10bde1bfa1f2c0a9051b04fc34541ad8c7242520aec43f1eb902a653c815d0de202a45bf828d02ba1bc405480cf151e29b452986fb0c7243cc1a181ad094210c427786390a2a09c41f283ed081e2a2c2e9864311c6218c33443e589420e8c4488a8a835b10c42778271095a34ec0d6859110423e440de81271f2e1d1c4458c7707460f8621f836506410a36547815d0de202a413886cf051a17b43198bfb12261722146ca6d019e2acc0ae86f10152294c5498a4109420ea4208889119ae2d1c13886cf0e26298c4c58a8a835b1284471416784e2351a0aec16714e6059c5a981671976323c2f7815d051a06b45af428d8bde033c581815d07ca2cc459c8b5d08221ce47018d51051a23345a084a307c10f962f780cf160609c47d88c4f183e32e448b841109461ce41468f8d18ea3e440938a9c82cf29b453c816707ca1ce454a416782ce2a520c6c18d1b5d059e0ae80cf0bde1ce47018d51051a059c21d8b3d08622cd45a28b1911a20ea446241678e7213bc38982710dfe3e3414787050dc63e440528493024e059c6e18aa31042208c40787af1b5a1e325bfc5ed03592d1e13884ad1a7506b613884ad1a7618cc0d6851d0b1a04ec8464ae9887e1b024c5c6e91ebe1b02489c167051d238e407818d08a11a2e1388f910cb112b606681c505210636052828e82bb033c140818d0d161ce41f284ad027e14244c58da302ba004400a8d5101b5215e06d8c32895b12b417580cf0502063439c868b14f20a346a8885715bd23164628f3e90af3c945768ae5156e436446544ad819e0a040c6873907ca2acc3458a7910ae206448984ad05821b2c3b4880f0ede20b43b688150e720f947928c8f11c61c12489c1270d96)) (q (ReplayFast.packedGroup 6 0xa4a426cdfd0dda205e35f82ae8fe7240c28d88fa812b025404b86c08fbf145443747c78a12138a3e1c44509c91d3636b8c728e6f07f42ac86310de71844202860e8dc318c4387850f1119170e2e18497094a230a2e1cad5093e23022bec0f9091914de813839887b31b6463b43d78d663e9a146c54f0c0109fe218842f18ad09ae15d89f283670db4258839c82b31bac2e1413f835e2c32067c7371b8902a67f98d7280cb241424f8c5a80b3016406780a900b2019465440e1827e32fa032c05901520384032827704e206ca070c15905f62dec0ac8d551fc209ac1eb8d410d62144c070853682b30564054806500b206ca0acc15904d5030624d80c084d70164054826b09ee3112135c26b17f209fa135c0650d8a0164054826b04fe2a8c65f81270e122bec6368c83168e1874489427f80b202a403281b3015201640328d4704db2e9c15e890e84d702a402c8065027e32fc14681b383662d5a060c4a711e902d636c8c6c80cb02a402c80b5195901660608059016a0194650405980ca016413b8cd28183019402c8271169d019602c8065018209ac13b911284d7019405a8cba81c303146df40c180b201941388b5e80cb016413b82630d7e0194060826d04d609fc0708f7d109909fe135826d00ca016413b826320a2153c30c87090d8e0bac15d88cd1faa1bcc6dc8f5308622e3a136c26d0183019402c827704e2098c35f80c104d609fc3e480e18a26153c30c870901c213bc6dc427f84d6016435f80c100ca09dc13190510a9e186438486c705d636e42778fd50ed21bcc7a984310fbd09ae02c827104ee09ac032427d89362b92070c6c71659019613f827d01c2019402c827704c61afc05a8b0d0a26153c30c87090d8e06bc175857d0ed213bc784427f80b209c405a8b6484fb0384032852d1fa103862a7870900b209dc13186bf0d8e02d406080e1156a2b8c57586e10a3610cc43688171f3605ec46440e1816a1b1c02c826304e209dc384854f00ca1afc06080e10a26186413f827d035e0bac2be87690a2613bc8028b9f16da006c19d8463018a1d32070cb1716861b845a4851b086621b440b8f9b02f6233a02cc7c717f201643e38f7d0f86038446e83d88f8f1f0c1ec80e10f8e35547f083d702f614da3e3c17b11b91f0e0708aae8f771c242798aac8f6f1ba436084e18ac23fba097c635068204ba02cc0e1193a1f1c02c806507b203843dd87f30f6e13c427087c28f6f2fe43db47c780b20194070826d0f751f0e5fc89be80b31f0c30c806507b20a0407086c718822bcc29c80591fa91f0e03280e1027e32fc66983d88f77291c24b8c628e933fd400d468b894a22ba23bc49f12150f661ec80e1169e351c4858aa3057a2e921ecc0e1016a2d340ac806481c30f643a48477094e126c3e3868b09de03842708ae51efa232a270c6c70f8511de23b83d98f8e1a2c3a480a901c20f647be88b487b3144c36883d9160e13bc38586c705d60aec3b887bb18ea1d1c2708bae909b0afc45e44778f8e1d2423b80b501c221347be82bf17f23fb2426c17b0f8e1a2c3a48e0f0c321b1c1758a6309de2e723e3c17b07ae213423b91110e911f1615e88a08f871bdc7ea468b8d162fe43a484770d161f0c1368db88f8709b44fb468b81c21a2c3a487c3093631623e1c4770e92038434580a90da2144c1ec8b4b15da323c62c81af0db21d0c15d85d1174225c464447958936128456a474988ee02d4032874917f23df45d9891d05722d923a4c795016a23cc23b8749197e049c277870b0d8e31e45b287c716191d263ca80b508ee0f5c3e18b65024e31e427784c911e610cc3a447c389923e44171852f18f22d945868bb31fc2146c0d781011e1e0a6c7734795816a0194649868b886e030223bc15901c10f6630a85c908a50c9e30c874283db0af4454418d8bce0c9a070c0650d8a02a452984f7094207b40c6879505821b8c17d80e1191e1f0c3b7876d10f220748a88e0a81c31b8c65f81271aaa3f8417d84a109ee0f64576843117f20ab46a08ae501c21b5434543d98dc632fc0938d551fc20bec25084f70d8a01647ea8b4b08622fe41568d4108762d1407086d508ed016636285d5058229b45028a9308620f641758a410eda1f1428a881d064601623cac18d0f29214e15d8b5e8f9341445534795827e32fc03286e3972228120c6c0a903da294c032828d031907b630c8794831b2a8c6a3818d175e076615e8916831b2a8c6a384a103da076432c81ab1b621d0c41e86db0f6a063447041ed95461b4c25085d503da0f6452086e3152507b66a381d992060af45d040598c6a109c02c83ed0a320e8c26a4065816a02a465680b5194202d458688531606076405a88f304ee098c35f84f70d8e07ac5b28cbb03da0bac0d7813f0a1213a438f87730f92308c1458065015e3fb20ecc853160602d447981d903d92c6631a8b2e83db13dc36381eb16ca324c1758769101e07b40bd891c83b313dc47981eb027e142465f82e303d22d945d982eb03b12c161b6839695631bb47de4aaf816a3282551c2711a8e0f5c42648f38c4e18645824853816a3152426cd5505f63f8460d86ed0a6d1b8e39e86e28fe72fe46b041f1847607c23a4ccf90d8e1d242a78b05191a1f1e17589128e931d241758ec70f8e2ad23a4c7690ee21d243dd8747173d1f1e3a488208ee7) (q (ReplayFast.packedGroup 6 0x102c8778de305fe29a46768cfb19e633dc6858cd9049a05c483a87e5206240dc47f8081199e00f483e822300d63374672820b0312417a6f1c6cf0d4e1aac39386cd0e5a0c1c3418fe50be639646f14a698926269c088817b14de1aa43518d5f06d2121c29690ef0816100c08182ff14d1357e2498d5f134d379608889a714de124c08c8f7c95b31b343688a510da22b6436886d313e529be24986a30d520c924d3c11102f62cfc53789a7094226a2537c181022126b64d68a6e965b08ac0e441118222234646886cd123923463698b2d11a135d60fe8d5494d300840278a690eb535c6865804e94d323f46b890751c2238746f48d75010a09345344d719c0238346f28d71010a09340b88fda93531b343698b430d9a1b4461580b31351357e35186a91abd3f46393872d0cfa1a8c3548f750812121a7dec6cd0da21b4c59d88ef0156268a48cc9a3015e2582488c6cf0d9a244405789190b9e24327d8c0f9002a079a7bec6a30d520da424383fd073d37fe3128dfe96b33df42e686cf0da63ec405989fb16b217444fe4fb18b9a1b3c49885d116b224ca7d1c0af12312d6635186a706da17043548f6a92231b343698911015e2d627cdc3691ed53dde2e686cf0d4e1a8c36686a91eee2a227cbc40b0b812706486817b13813df62e686cf0d4e1a8c36686d10d52292452885d114963dde1b685c11ed7102c2434b3f8da2290a4d3c6d10da6269c59f80b318491fce3f9890a9ec318c42af860e9eb707f40ff81ca9eb30e8c43948498da221227abc6d105662ab470d80fa9a133424843429f8d82172c7e1829f03c13d5631d81c11f413d2631d858c9e6714441a6845c9227244c00d45e5919a179273bc0830cce39da791c4351e371bb407a848c9e271cc411a494d8abe2532787c6390b253c2617a8f6b037e211a776c51308c53ba632688729dcf0a5c12481da86bb076c815835c9d8f0ee419048178d62205a51fc4930b9a1bdc3828a3e9523144423247ff9d163a0c746818706161ffa544ca7b15022a442e78a88827f2a0409f8a0294f73b1c53f85d314f53b1e2e885d5150d329e01a8ca6834b06941004ead8b66078a751c4b720190be67438e8105f23a1273bc23b04b534de14d8d369ccb00d40e681c70c76162a72cc19f03c138de04c80fa9c4f072403a8e1984de00fc14747918b36399c3d587910bad06de2cf81b706b51d563aa835b00163f8a705cf9d10ca16426fac637046537ce1de87669bd7024407e452b8a56453c2714de38dd20db42e54d1d8a3634726e2c487092212d407c4dc391e6006c05b828e9b7f09bc5cdcb9b15c536f62ea861f1b3f1b1c6cf86910d1e3dfa6dcc0cb097a11826d8c0d11f59133e36984ce9b5f1c3c3178d349b5b1acc7c64da18a220fda6ccd1390c9e18326cbc3c509c5334e174876e8af3153c3cf87af19a615e26c3d0df0c0131fe2018c7e9aef35845468d6d8c4228ea6b0c6170c3628f26afc3fd07f6121a266c08709993576236881a9a7f0d1c31d8dd89a77061c3ff48db8a26236a16bc26705ca0b5a69bc2991e4534ae1a3851c9a370a6414b8eec9a0b13fc22a4cb1897a32c267cc6bd0d5e0aca3acc7590df1334e44581ab03d208ca663c6370e7a097c33f4cc1901a3cf265bc4c51f51234e31888d299630d1c6414ca9868e376264cc1a51d4516f62de81e2992b3eb40e64c8d8e5a41b25bfc4ef1b0d200e1208802929b18ac5bf47df80d21f7a146c619051912fe28984be91171864445412f8a2204ba10cc2191299322e31c8cc68757140c1d547c38a121f0a5e5c63b1795320e2828d3698ef024471b4c6d803235da36fc7090dbd0fc63638f6087df0fc439883ee98cb08fc83887bf20d51ffe2d387ff1cc1316e01a8fb490a31b1c4284c5786da12d41cf4c558d8e3662626c4f30ed1311613a828e9843308465b86211839308630b861b184130be1048236981b22a415f89f2981303dc1594913919a244a602c0f105652fee35886b301452fe62ad833f0b152fde35e86af05612fce2dd86c097db1bac2e348c986a623225e5c55d037616325d3c55d16b904ee00d813b20652e7e21f832095d31bb4574474da0121d324b8c1c512e12e760e38b9b832e2ac2267c26f1abd0eae2948d3e80bf133c02f83aa97231c343848bda971713bc66b4b858e161c345e54b7f8c9a183a5becb7d187e13e45f64b7d89ee13f46044b7b9d5a3c6c1088f1296bb18cc8ad48c39186310427e8c0a96af13dc5294b538e2223345a04b4789ee14f23e1c13d0f852d0621e8e1880bf3fc44f58211099500a6014805e9673396408781071cc9222600a8888862b0c5400d4b31965a2812597c25f04712cb615f88ba964720bc4634b178bfa07ca581c6bf051d2bae07d82b295ab1aec2c8415d8d9e2b54367891302b92b9636590a2888f111c04b828e95c7078c55849bf937e2c3256ac26f1c312ad61dc83ec955f18a452049719eba23cc4b845398dd62334360432d865a14e2556c2b31547027436049bf997607bc5f0497181760a3a489c6ed21a5243e6de858c920b163435e855b0aba0a4447ac0bb003523ce13982750035232619f88c8919b09e446648e188f21b0246ecaf315da146c57248cd84f6006a464c0d11bea0a44139801a918713dc27c8bee91831bb4220827b0d8122f60348dc0916b03d415640c38186) (ReplayFast.packedGroup 6 0x258a26ac43116ee135248ac3431e1d244627c8f98921b104429e490186522be2472c42f092e1142468c431015a1142433c3471235208e28584b719bd1dd6191891a8e9f0ea430d882309a91cbe10a82111d991cb63638e2a8e4f1acc35e85c087bf016c1ef46c3898a1b9c38146a98e7a34a22d8c5b10d471a8c720820d1c891a8e10882151cd51a0e74085731d1519966b28e5c8b63390c73482171cdd14b631c858a81e702e407984af02491246384861b0a021dba23dc0170886050c3b3444d934613dc4dd441389f613dc4cd43f3865e07e457a432f80360504819428d8c760d4c854425183fa088e036823682fb15740dd8c8a8223196467e803f1eb5020636786d3165900b630f90ea8053020436686d10da604442488029044605f414689a7005a2cec4678107021e02b44b082511c420e5467d42518d9a1b4c0bf8b4d082610441f986cd0da62ccc397872d0d520df41ca838919d233546798cf11ef20fdc23d830b154a0584681825119b213943a78b48805b0204248802902fa0a341978287134e1b3c36686d10d8605fc0168e2119960e541c48cfb1bee043c477890d1212113430f8d66805b1244146832f02fe04440408029044605f41448287134e173436786cd0da21b0c1f9837d072a0e2401685b111de2434484852d09ee448c1db89148b631b3436880af14a100b6248817d051a269c39786cd0e5a0fb4296810f19e233dc0168cf28a5b242420888e487e71a8c3548ddb0cc22342197c6cd1f7a02bc059889a851b05f424886cd0da225ac1468c51016605ec4e6428d844612d40408111044638846ed8661051a38d20bec49102fa25aa146c40b0812219a0bec4910d9a1b4452884910d9e1b3405780b3138214b405980af05121c9c088872d0d06190411180290b9a124439786cd0da21aa438c84f709fa13c4226857f106a1e6c2d8832f051a0e8c0be8b2b16fa26ec1f9816109d105f60be885d135d16c648488e51202345c42e891507460a32296c0af05120a1c39381110e5a1a0c01485cd09221b343619123065e193c48a432f81661c9c088872d0d061244366817b0c9e2722111c6cd09221b4c2968b428053124436686d10da600a461585b1168500a639381110e5a1a1c36786cd0052088c1978c5715110cbe11184910222020436786cd0da21b4c4d3832f1bae33a4010810f119e243447785cf1222220c1b68dce865f1b3436886d30cce19947108ccb19f612c408788cf11de242427b87748447124408880810e5e1b3c36686d10e5a1b4c1978e211996375c25a84b10716269c6fb865f0cca38a420283ed16fa1dd45aa822316751dd636686d10d860a1c6b38909015e30fa197c32f096a3dda197c491022202044d386670cba37846ed849102221cbc396837f0716373c20283ed1ba6372c016c6cd0da600b418583590fca1dd41e58b3311ca02bc19749a78d9a1b443698b611f463142014c491010238bc71284b50962269c1bf838b1c1237ec185835903061f940a690430052018c69849a78d9a341c08788b891a33e6c71a48678d461aa483b44918922234425a886691a312440bd8111010202944338b5911a238bc15d89a701ea2b640598922934f1a8c3548fb891a3376c71087270e5a1b4c468840b1c6a1a0c3308a0091a31a8c3548369090d1a9e7a78d7289231b4c598411181021b44369811110ce1a9c1438289092212d425888d1134e280c4d48c0c94071b3c45849a98d9e1c9c39686d3135222dc33e825f0ca222cc0e485d11b3526a66de84f7115d269e35388d10102044443384910d9a12d448e48d18d9a1b4405782bf14a112461448d951c5e1b3c3668fd11efa041408c849115111a9e433811101022342248c6a70d461aa41b685c108161242468c8d112d71b343698a0291a31b4c59886cf0d9a1b4c25a8e2f1fa2354a433c6d30a5a27d22d8c0af0b6114b659f852d016622ac0bd892a8b631b3447c817b1351044617f81110b62040c04086cf0da6219c08d811919fe23441448d95167e0724059820b0456400469648d18da627d2433c6d313ea1aac35182b10b621b343688a6105762e0c059817b12d516c6455852d967e1b4c05789f486e30df4248422386522cca088c0810d9e1a8c36686a905fe044433885f30b62088c25a8f6a84471a8c35586cd0d9e19c42f985b3055e16c42ca86d30d52102c2438491071203e481688670a5a364c6c68d8b021e088a088c2ff01021cbc36786ab0d9a1cb43698111190a0dc4468852d039204141158cff19f6333c1c48b3119e20fdc1ea8c2291a31b34369886785122cc45b2452d99ba0e546ca4371821e23420c4c10f05122282088c0810d461aa40888021021e0624710808500961d6c47e8369090e381420190751c2906260408111021e12d40c44223810a21c20c4c6cd0da63fb2088c2ff02220e5467681890446338414b837d19c2342c35386a30d9a1b4c67985cb0b4e2eac58984b52109088e17f86a30d561aa472c81e103ca0b7400a8371029614b46e2418999da1aac36982df19b2062472c8fd319ca3374168828913dd0626685824d0d4e1a8c670829703121e144338cd508fa33cc2e585a71759062614b81d11fd60bcc80f8ce51af23372088c6a30d5233fc0968fb681031a8c35484930222269c0bd8a6f023203d46f28d5f06d2121c1cc84030a5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e2c3ad87cd005623f4042840508163a3c74a830f204641d4234847308de16542ce859708ce3a4c73e8087082e0f3401740878b2a008c0db875b0f9a00ac331802f8236343c68980fb1f6238dc04482a51cfe04e4744817109a20b2416781351b1e0eb2003c0071d2e08c4746802f1d26048c0438e890dee04c40968e7d08da0a6450c8f47141904c60038e97005e3a4c37b82311d1a04c474883871d16048c0438e89052a076c34185db1cfa402c15580110e062a0409981e286230ff474a41db852a08c474680071d2e00bc7498123010e3a2401a81972016325473e856b02ea2c4c3c287831fee076a118c0071d2e08c4745802f07f6100474983ef07a228fa161c4071d2908c61c58e93000e3a5c1c383771d2204c474641db8dee1762091ce83000e3a5c1188e990246041402a8e81006e1a0c3c8865d0ffe0dec7484123800e3a5c2cd824b0206048c08c8e931cfa0a6c16181da84633a0c1188e8706220cce2048e8c85871e9c3bc82c28623001c74b802f1d2608f4098859f1d220e1c7458311023239f4236829b06b90c460038e97005e3a4c0988e91070e3a2c185859f047a0154082801d1d021a0c0c38332805f001c0178e968463001c74b8231005f0e44748837f005e3a32118ce8304620bfc20483108463001c7498e970e0a0bfc74482970dee2862003c3811d1a0e4c2ee8e991d12001c743838d10620e547458e9304623a0c14b8311025a39f42edc46d02ea2c4c3c387ed10350c4615681192016003c205884d01f508c633885b31fbe25ac7d4863b0be5001e1c68e8b04623a0c188877b1036001c3f58e7d1fd6176a2eec77b010e3a0c1c68e8b10361fac7f582ff1d0e08f40038e7d0bb704b408c8295020a407c7404087810e3a5c1c08e8d046211fe17f8e86810f176c02a81231d26402c73e85cd010e1bdc746846d02623a441fe838708fe3a5481787e902ee3e1458982951fa6079434181330e8231aa2edc01103c6176c74b85b50b663a341c98e988bb700440f082a51cfa0a540f18595006e3a2c0438e8d005e0c2c748835b07fa1fa41c88e951f0a3a4c0bb8b12810f0fec74884091d3219742038e9505fe3a1c0438b0d0dee14d420d88070fae17742ed859510ca0ddc3414b1388da04340764b0d86fe3a4a57cce7d15eb0a947444aa381362a8a56cc3731d25133623384730999081e0bb81731cfa39fc103823f1c7d2b4e73e810901d92aae2fa8208954b046c749483986b6432c02847a5848a23fa323c08f1ac5147e0818113212e3a4a188c23b047a09047428e831d32067c756423f9d0e021c011804d0eb623f4801823f1d0608f40c3831103aa3a6414a840b080a3a547478fdb20ea05dc0b984671cfa355c73f423f9d0e021c011804d0eca1e2c3b187bf0eb623f428f85950a4a3a6420584051d2a3a3c83a846708e611a473e8e9302363ec471b82a51cfe3a240b8823e8a4b3a1c04382410cc2364412b820d1d09147e04390231d1e101474c8661041f083c20d44cd820239f2244c2f71d1111fe40d83871d15001e1188e83072a0e347498e8b047a043414d8d5d0fd21fac7c28feb01d6001c0ea4231849e0e4c74c83570b6636440f18865072a3a140088e8104623a4c805820d1cfa11b44ee840b09110e4e320847f1cfa13341c98e86899b1dec1c68e8b10361fa47c284cd0206147c14c88028a3f03b40ba8802899b0e34745877b072a3a4c40d87e91f0a041474084cd1d560a5417f8e89021a05d407644cd86ae1ffa1c9c38d1d161dec1ca8e930726206c74890310cc2021c40387a5082d11fe3238e9902320e34745830b10721dec68a8d1106b21fa43f5877d1fd613347438395020a04b47498e81052a1bb417f8e89049a407c74182a31f3a1b0423f8e9502f21492266ce990ef60e34745830b06b240c4403840f0a3e198404384cd1d261e9620d83d10a6a1e923bdc4670ef620e473e477b88da1dea41cc119107203ea3bdc3951d2506de042804c805f04c4749838b1d160c2c09185cd020a3a04341802f036e3a0c755805519a200440f1859502660d6c4fd88b10fd60afc555413182620d5c24985cd081e0e5a098c03702620c3c7478405006e3a642cc877b06be11b48058e7c8ef719742cc877a826304c474c85991ab219743bdc7eb0f06176a254cfd3032e3252098c13106b211a42058e9482631fa43bd840b1d2a11a429a86f7026212a2401c2ff1d111ef604386670835147e3dc83951d2d083e1ad902306be083c747851f0f4b100c74a464787263a42303c6070f7a200a303c5a720624164005c35b00163982188c0870496416a107c2410cc2021c3bb90b10f161e6420d864709f20c3c1858311010e343c689861b07ba1fec3d2879b0ed6181c10782588f73200c2cc82410cc21ee43ea864894df1fac3b18bd51ab121160428661108a01424ddc709137529a67c68fad140700fc06b49cd8c4e189456949c9961a2bcc2508ade8d471a8c10a820d1d3d1a8e74d82111dc90be617c8ed51d0a085c76542f98e5e1a8c743808305f1121624286c093831bb424549bb8e161c345e449af9ad63b721e8c9af1dbe0f4474849af87aa0f2c747423f847e42ea3fcc0850ff2266a4d4c6cf0da6065c0e649a780860d52402d0211009268e02080dc93370f2c20b496b9b22219411b491b9a36372244ec89d1bbe) (ReplayFast.packedGroup 6 0xbfc005812717f600540f0827b056104d604f80a1048d04c6005829b1cf9026e04d800b1cfa04c404d829504a504c614d8e828137002c73e80790112101c20083fb08123a547478e911d3205dc1c38777209e1e2c2358e9306e60df47458e970cba266a04cc3751d2d011e43a800303a9002e04d800b1d0a026473f8079008e3a34203840108123a547478e9902e613447ed85fd0eee1d6c0a4814c808f0744741809b00163a140c580991cfe01e40448d0f1a2604c474c840b080a3a54747817309a20c3c02388ff0eee3f8c3c790310292168c2d48139026a41d41d883ad05960b4c23785f91b1d04c60c580991cfe01e473085a70f5642fc3f6817306b63a5418784031d1d026e04d8e89000e38fc041847e8017074474180991cfe01e400581731d2a102c20380071d323a3482d8e3e8017074474180991cfe01e4023907111fe1ddc3c78feb206205240988e9902e2100474685a7001505c604c8e7f00f2074474180470f1e1ddc0a481311d3223fc8188089002a3a3c1558209058a04e40b842ab9d1e3a6403c8777029223fc3af90310bea053426881719d2a101c3d08e8c829b0ec4187830d1d1a3a2c1bb83731c7e0f34028413181120054204840b080a3a3474a8e8f09a204e418781308137026473f809b00f2022400a82f102e2053412282c90f1e102420584050eee3a3474a8e8f0292134409c830f05a20aac1d842c9829a091404c8e7f02e201e40234245870e0ffc748414d813239fc0b882f103a23a0c04d80790112005474c8245070e3a441fd83fd07f23a3474a8e8f0b4e134416484691d26053442c87f50c963db4155c5f505563a120a6c3871d220ff474a83f91d1e13443c7877d026a148c0a6853120c50b266bf82c90a4d091674c80991cfe01e40b881d11d061ddc0a490710f120bcc74a82450b4e166c7468e9708020de474783751d2213447f38e8a848b01e432585f504890bce0e88e83013239fc03c817111fe40c48388feb080e3a342d3829703bb204c0ee4245813239fc17881d11d06026c00a82ab1d0a0a5c12242ab85be0822122c6850ffa1e9a0e8c0991cfe027404d80791a2a3444129829505560a943608e8902e2073c2ed855f1d3209147e68e8505a2167483881d105e516767e68e85070e3a441fc90cd1d1d091e2dc85bf0d8104c61d882c5155504a63df813080f301e474c81290ca616740e7c01503c501e6094859d002a190412682471d123a1403c81e103c621cc31882fb040101e62ce801503c204a41238e850c160904743824d1d1219040e78e8d0b3a01e403b8089002a0a5415282a71cfa078c2ca85c103b6042443880e71d163e147c18761215e3a0228fc1090091073e0e784011d1d073e094859d002a0e8c28f8e89039e102474c82471d0a0804318887303c5147e126848588123a620e7c1db039e0b3e1fd8e90839f01e428f859d054a39f414a80890212039c7c2876119fa0e8c00a81cf0b7a3a620e7c129001e0054320824717a63a140fe8485039e0b3a28fc59d04a700540f041298b3a00540f0859d02523a641238e851f9a093417d8e8881df147c07741298b3a022400a8409081610147468e951d1e04a40f3829504a639f4239901b0a3f3e1c83a4253802a167409481e71a2a344404c809d05560a947448c990a3d091613d8099054a0b7a094c4091d1a1014747830f08163a542ce8089002e003c68a8d110b2a0d6c3f2825302520b1469781390bb6028473f41298b2a1014747840b1d2a1024746859d011200541048e85048a3a2417e8129052a177643e8e7c8bb716dc5f9459d9d0608f4743824910050f360898e92870314d41c38113214e1d943c58401079904062008409080e3a3c74c8e950b3a3a0c0cf8e850bfa04041be838106ea3a4c71f8e8b1ad614d418688050fed04060cf8e85048e065c7408e95070e3a5c0038e3f004642ec0bb81791cfa0404744459d880e3a540c2859d1d2e1974096c59b0496075c3d58799025916761be838106ea3a4c71f8e8b1ad614d40128e3c8b2f17cc5448e968a3f09147424485870e012a240c18b070e0a5c4278dd11cfe41646be87a51d2a05d473e80990a3e014220bce851d1220ac3ad43cd870e103c1e8841487230e440bc880287230e1c1238fdb0eb60f3420b85a71d0621941c84417848e0e1c3a543cd870e16543a5439384c2100c0f98e8f20461fac3c483931d0a091c2fe864a8727100c74790230fda1d941c3822107233314740438b9d0a06141238b1683e70e1c2ca80071c7e0e2c74188651b22078c1308e811d0a102c20181850416008c74c8e8f048e17f46fc81f28717169c2058e9884b3083412c4387810a076a1bfc3791d190dee110909c86bb020c0ed4131848204c2185c5b503c50b3e0118e8081db3e1c07642c98efa1fa212dc1091cf908c6239835e83b7001c71f41a184420982098c65f04b504b612586488203005468a8d11034606840cb82a51d02040407c802308ce040c0918e8d09021212091c5991ae20d7a043c1231d12021c742807707f60ffc1fc8e8d1d323a3c2cc830f000e38fc72c82a51cfa042441c4123849a00ba043c247005f0ffc74c402b804606dc3b2878b0ec61e0c3ad87d511fa02140158e990cba16646ac841b082e175c811830b09f218941ee87fb0f3619143248247111d00ae01181b70eca)) (q (ReplayFast.packedGroup 6 0x19ec74883870ea622147308e8301123a040118883036e1d6c47e90231d1e100c0278e94811321947e985df1c4d01de001802b1d1a3a5c0038e3f1a2a344403b8e91011220c42028e8f20461fb43b281b700463a04116884281133a340038e3f005601dc74883870ea6221468a8d111d32398474180891d1e100c74a83911d0a089442140899d1a001c71f80771d223a640018e971a2a34441d1840d072619e433a873280ef000c0158e9707fe19ec1fe83f91d32098474a8e8f0416021c74180771d020dec74285fd0fe1021e18780071c7e013c1b087e50fd240dc7c2909f01120a54098808715a502260f08e590715021e09880e9054a0934744404f88e6013a03bc30f1a75013e0718e7c805700ac74180031d2e013c338867b1d323a442d38086809f09840158e8300063a5c0278e9100ee021e74682c306ea3a2c1be8e93000e0e0471f4077800600ac741804f1d220e1c1058595000e38fc00585a703e63a6474a80770b2e021c742840504423a3c7408023009a1d6c47e907508ce11cc2348e7d1d26131407d40879d2a0e1c121818b05fe3a240bc865520e217d418b40779d22082c0038e3f0ad601dc74082211d0a0bfc7448417090101de0c38023036e06d43c08762809f3a5c1ff8e990b4e0dfa015c59500063a5c4328d9103ca00ac748867b04c208dc31d8597071e3ea2015c59500063a5c6c88e8500563a6403b8e8d000e38fc7ce83911d2a07cc20188091d1e17f44328e8103ca211c12f89ff13ce17b4808402b8ce220c44b586310ca9000e0038e3f000616540278e8310ca3a0403b8e8d0b323a641ff802a80ef001c0b78e3e809f000c2cd859f06663a62001c0891d32000c04d8e828007000c0448e990b9a001c71f800b06d63a3439381731d220fe41fe80871d1e3a541878d590fda1d9403b8fd31d02008c0a6804f1b06027a03bc0071c7e0c3c6ac87e9213e0a54098874b00ee027a0b9c0071c7e002c68a8d11070e05347408fd3032e1bac3238e8b10020094096c7ed0eca06da001c0071c7e04b474188651d02000c0a68e8d02df0fec0918e908007001c71f800b1a2a344404f800302063ec407d81130dda3a4c23c8ec0829b001c71f8023110e3a3c1fc802b80563a42096c0891d32026e12580071c7e026c7538e8d07f6101c7488e950cba3334096817302f2062c73f8e891d0a0b6c6bc81871d01026e0038e3f0016027c04d80030fd6040c7f582a901f102260038e3f07fe3a441c38409080a102c7468e8f1d2a408c818814d110e008c740886501123a0a0a6c3ff1d22001c71f84051d1e102474690230fda1d94818840b1d2a0e1c0448e830b7601340038e3f001634546888001004a008c7458e811fa6065c323829505461772044cd7d100501467468e83047a0e1c00586071d3210142058e8f1d2a0c3c028875520e23f6c47f859f1fd61d6c8188e9706b21334234829501123a4a028c00b02ee39f400380e31c7e41d43f587ed1fd61d9432d80508293093c74c84051d1e102c74a830f030a0e1c0058d0f1a26074c0cb819f1d023a1411d820d0292096483888ff03e2199c84d90311ab60d641ad85ff099a11c423784730b5a39f41668af4829304c410341399d0e199c1ae840908023a6474781e3032e067c74083191d0904c60bb817915f1048e2038e95070e219474080230812100474c8e8f02023a5c32e804d0ff21d94745878b083614d456c410182020c2a085c8651d01011e11e835d00161d7c82c8051008e040c085829501f102663de809881d715642c840e9852a01de152848880070e1c748807707fe0fec1fe809b1d323a3474a87eb0b323fac3c180e301d23a4c37b81230bb2007400180230ad6075c74084a91d0503a608d88ba81c7002c2338469154a03ea04fc3871d220c4412d8e7d070e3a441fd8e8d01361fa43f68f850eca03a4000804e81370e1c74883ff1d320fec74683f91ab20c3c7474079813601e4742409b9b2223f42ca85b520463a3203cc7d50f5a17f423f8d5b1d0221942ca864a801704c474a814d01363a340058e8302623a5403c8007081638fc82d8e98811317dc1ca8e3e8017027c04d8e8d001639f40448015000e38fc0e7859506be1fa47c281e1052a0424075409f829204c474a809b1d1a002c73e8079002a027c07180071c7e100c7478ff720b9027e0ed809b1d1a002c73e846d1d26119c0a481311d2a053409c8e7f0142027c03c8089002e003c00a8d151a223fe40ba8e890a8214bc0a0813d09b60bf417f81f5054e08fc3ce8dc30d823a042c1902c829304c40a48e94829b0e1c0a4c3fd1d2104c600a81311d0642d40988e83001639f40bb809b1d1a11cc03c8089209e00547fb8148826304c404d8e8d029a3a642d3800b1cfa05dc239807901120524827414d829a3a1c0058e7d02ee026c746847300f20224122904f053a200a0a6c1db06ba002c73e807902ee064209cc1391d32091409c8e99001639f40b7809b1d1a01e4202840b0eee3a3c74a87ed061e11cc1ac413981363a3409c8e830b4e002c73e814d053605220a6c00b1cfa04e4741829b029905c68118e8e829b026c746800b1cfa05bc03c87770fda41c47f581391d06169c0ee414981363a340058e7d01120e1c74883fd07f23a5443e8e8e8273005409c8e8703c20a540058e7d02de01e46ee81da8273) (ReplayFast.packedGroup 6 0x87a154c55f0ac60822153c3430a390a8e61684a511f50a76288845c80af015c3518e9c84bb222480c425b9d820aca12cc3d71f190576137815c81d718b4075425781ea3f3c0ba88cd1739094e6df8846849b126c3a1424b892a021a124c2c71011091e35e827b04f237c47b24245938237f407b8d6e84870bbc1748ac084831b24692423f9cea0f3c73942179b9a3c0a02bc0570d463b8c10b8ef0847b004400a80d68477033405d84e0846f1c3466942258bda40a210ac2fb02320ab2107c40107f20e62106ce511ca6083472740ef83de03ba103c097220107f613784cf0e9103ce1b286ed086a1b441a4837706ea233418980f315623f0c00d41f5812605120f9c03900d9076e0ed81f3097612ac63c41f383b614440f984bb184507ce285850503e6076c0fa83a90976328425e8149123907d625d8c9283e725740edc1db0a0a142c0f98c9d191e12f448b81fd105a207c0fa82bd175e1d1c093812b197e2f6a0fec4931a3a07d62558c7483e707d428881fd08b212f447382bd057e07cc5c041fd8a0a0ea40fe84bd120507f61d4850508b207f20fac50b0a0a14440ed81f50c361b1422c8207190212ac25e8c63121610cc15f8b4f042a1eec095820e842b142c174820f99fa2f42103c505040e12ac25e890316fe23ea103c459040e0afc2558b45057a3eb45cb42078a0a2dfc0fec2bf16960af47d68ba083eb300460584ab16fe2fd20f9cfad1669076e4e581f31386153c28584bb13a214444c9850513620ea44de84ed0e561cc424984ab135610cc28d8cd70e9e103c208864103b6273c4c489c683e7142c25d89d10a22264c28289b1075226f42768731095632a44d589c70866146c2a881db0e9d07c622284431eb9017625a805c83cf18bc7c441dd803208020edc49b0db210cc79f851b104221ec3ee86f90b3211d20ebc4a1118d01de2b3807683ab005400781ca83a718c40fe823683a3104433441cf8e1e34ca0dbc73d0c6e097c34341b58b1e1af414841a186523f020c8c5570bc61a7a0c5ce19108d061e1378f8d19d606fc07b801a82f31a4c34784ff16e105d601f8035024905ce00d80b7192905c61378ab082df0db477e414d802e004c06a41299f9204a425284a71849052628d8a9c827304e410882151e320f5478e41398272085c79383d51e5104e678883d51e29007600e8eb91d6a083475b41318e520c1a094cfc902523182096c4251ecd04a67e484a31855048e0918ebf021e398a091c1070212395a089c113121223bc24a88f88227044c37788ea82271284474410d8d621afc158410b8d9a1b9c7928fa91b6a0ac47ce88e11c6d0406177862922bd03e6177862900b614048b240ef8c2e1362074c3411521038e1a384610d76147204fc63b0b21026e39e8bd681331abc3588b788113125c043c42f065213f422740798c6207f43084077877a20fa028c1bf01a60a42027c44d09fe13ec61f40478c7a22f2017c6bd0d5e0aba015cb39021a044c7264025807601bc83e851516de098200ec01d1e56085478f401d842e084478b400b88020fba003c655000b101430840038c5e21ca000c0071c7e002c00180051d1a00747488025080e102474a8e9902ee39f4015800109a63a4c29a8844800300940028e8d080e3a540bb80011cf900ae01280051d1a101c74a81771cfa001c71f800b0206044c07d847d1d25000600e8e91000a3a340008e8300060d740038e3f08fa120c7498e950a6a10040238e8f100e105404c8d6a804b000c0008e83047a0d7447f80071c7e000c0008e83003a3a443af80251d1600147468373008d009601281b6803b00141fd8e8c800b000474180051d220074001823d000e38fc1ae8ea6803b169c017400586ae000c028800180023a441fc8e8f003a0014746401d80020b3a002c0011d220c440008e9100060d740038e3f000a3a5c1ff8e99048200743a590bb0b2a008c085401d800e38fc005813102f205dc7448e7d00f203e43ad82b4800b000c1ae80071c7e0ffc74c812914dd0006001835d049e001c71f80051d2e199c00e81391d1a1ee474c8149081610140f38e951d1e0a5409880011cfa0a946328e88800311cc0779075000204b200ece97003a0dac746401d8b2a001c71f80030cce0d743dc8e99080a194c74790230fd61efc73b825d1d0a082c7f0400580060404746802b0b2a16cc74c82410cc2013c1ae80071c7e06dc00e8005004a008c1ad8e8b1d021fac2c381970f7e072c1058256809f19841ae875b0eca23f43c5820e805704047468003049e001c71f88651d02008c0db87630f7e14940a481e28007001c71f8e8700063a5c02780771d2200ac74185b5024500ae743802b010e3a040448e851c96400c3ad80771d223a1c0038e3f0902200a044c0771d223a1c02780031d2e001c71f81a11f06100432b8e8b1d1e00943fc408780ee3a44743804f0056021c3ad90031cce1212043c0071c7e008c0db40779d0e013c00183791d2d013e74680770056013c74182ff1d12092414b8ee70f4e1eac84f87ed010e3a640448e9107fa3a540bc82f68113001c71f838720b5021e2028170809f013c398896b00063a5c2d98e99009e097c105802b010e3a440448802810f0ff41fc8e95010e3a3a044c24d0056001c71f838707263a540bc874a809f000c0158e97000e38fc41882611d32))) (q (q (ReplayFast.packedGroup 6 0x1aec2b0847b08bd1ee654f8b5e8f5b1244351899688531cec2e6863508523dd41af467f8e621cac33f42a38546127e24b849f11e1129e328836b0b8911de23b8c63094e23ea23bc49b08ed1eae00a827915d51e9e1b686ed01ea12d487f8f931f2d1e9613b82fb21e232fa115ca830baa2a4a05ec0bd04551e8e314821e8f4302fc00d4799866e11ea3cac27b180913e627c84f717cd1e461b58bec8f1f0e4c575478b9182268a3c4c41309fe26ca3c3c26f1f5a1e162478f8c8f03081c5cc47518e6211722bcc09301ad15c617788508adf18642bc43d5878a18321e5c50d0add08fe2b88f90842f20d43cd888a82db085c084823f0ea20f2c1ea8e488297052c0b6453b8a3614ea3bec04310a91a4611e82908ae305140fa81d51a0115be31e8bd68adb10bc24b88e28153153436e80a8875b15bc2b685710759181631e8d3486bb13f4194835d0d221a4c3028fc08ef714546d741518a3635340a88d850fc51de6408879f1f491dde36d81d68ee700544054765814a33f23b1c4451b2e006a3b0c2c70d811a360d0868d010d1d7e43481d08eab18c4399475386760a723a7c0cd11e9055e39d815682b3077c0ac474d954603ea11fc23f1c8d1d2e06b828e8d1f1a3c34b87588e9310bc17b4747838218ec48747438c721d062868bf08e5f103c7f446b98d720a42394c0d1161e1afc77647278c6a026a364c6c905211c162a2888c8e0713047d446fd835637b2377c5170e651b2635f900c8d731afc23146a38e163132350c70910ed0d76312835c8adf15bc67a469f81a22c0c77646859a6e3be2341c50b11a919ee28585488cd3185c32186688b9f13d411b45778a9a173c2bb46798d8e369233ac4371e8919ce17382e91295199e35e86b30d721afc71d85c68cc335142fcc6bf0cc217e2331caa905de25922fcc30f1b860cdc2fc466184e6351232fc639069a14447d9465d8bde0d1c25d86fd0e521cac69e43d38c860f4c334465b8d5e1ac425d8b788c9712f407146498aba065c2c644738f2a2b8424b8ad68877102c201860c83df325c0f78bcc846326b44fc420b88762d3a030c20b00c103b60bb847301da08c2322c6ed091a3e4c35b86bf025111fe36c847e8c5f12dc28584648c233d0c231460b89fa0ca46ff412995d2244a089c1290225133e26788648bfb190c54745b786ce23ca267c1970b6e17f42678fd304de409c147460988f611822fec19703c600d40cb85e30bfa3f4a126c6d90499181e18e82aa8bff0ba41f245e58e2217922fccf431b7117963608445888a179202ec05d087e43da2f2c443003517862508a4e899f00d40e685571cc90c7618e84ce826b0d9c09a801a842f373410b8ea507aa3c1a2dbc105032e078c2ff83430bca0e347e985ff032e20ec375803506ee17e419c88cd0556071c2c485b713521784158865305fe08d465f82088c03125c2508a568bff00d47e981970bfb409c64a45f98dd6065c80385c1039a158415545f7832e20a22f0c3431f7e401c2f08405029e04da2f2c17b0061178619c8df1014214e22efc1170bbb024407d407980f2101446945db85d20b944b045d98e1a2f822dfc109020e3952087cebd021e397a26cc4d9131e13ec60345bd8bc6401a2ddcf151d5e084478e43d387a60f2c30045b589ae281201bc03706a916a62cd85a88b5b15941e286128b533b5476c86611dad168e1778ab88933168c24c88df092e236224cc499094a2e522d1c8d71706127c5c6459d886e111406b459b8e5e00022ccce0f154d165e1e184e709d2102c35d86128b0f0cd41c045838d820a3c04b864683ef07dc68f90748acf3ccc35d8c8a80f709ec03d40e9897a03a22a7c4bd1a71150630f8dd48a6b10c43ac452b882219b2293c64d16311496250818e8a470db420d451381ee028a26dcbcb226d02b6593898301662f02055c4db123202b40558b3a89b723bc44d80b3119d136627c8501137113564d284fb1881133635e827b226d12e651c84a98c3e28f2251ccb90c3232aa244c95f05ca0bb44bf448785da0ba458d448192f212044ab4485828613a2241c62b08121832240c97905d22c7223fc6db172d11ee05c80c9003511d607885e488e313c446841db8a26076a02ec6e900b911be27884d488db0ee423d446b8a0614aa234c62b1b310bce28582f2861f12f4187405f826e017a226c25f1be9106e2578f22882f12ac67344158de21d321edc637165d0f5e0b481f2879b18b441943b18c563ba21d6c6c90d410e4e13d8aac872313c4339438b8c4a1dca1c3c4fb07b50e062838ab486ff1c445a0437b84f23fd2115c03f1f690096115802486eb1ac481243618c6619441b589428657143431c842506550d7e39d860884b31ce412c435d89f20ca42508d08818b144c062835b897a337a1abc4f91219092e2a6824b0b9e1a340d043338c6e212218cc639069a2fe47b286bb0aba3bb45b69116862f00bc2c8431183c621942ae858c861f03241a4846085bb364416e41d18c420742186c5571f2d0c2e2f78f468353077c0d442f78d922dc2179c4b908bd0b6e19b845c85a70db43748435090d0b463678f4a823f1c4421b811f0f450b3e2f08f24859b02cc68242cb835e352a164cc910256273a162ccb5197a190c65d42c38a0e18e41dc833d07e90ad6374848c8557370c0638fac843f0bbc02d85011e9a) (ReplayFast.packedGroup 6 0x1fe663b82ac836b17342c781b50ab615743d047dd8c76136a3d5c3fb1401197e296865f0bbb1abc35e86b50d761b3c2ee825a8ddf22cc2e988b680171074005839a80930124345c03b0c932a4c1fdc5d315150dde3848a8e826b1b5c54540d59e8227a2031ccaf0c3a2bfa024c1190b9a155c0318049068e163c06a81050232018c02485cd068e094a06ac3470b9a1a2c25e83a0809304641fd834b01aa0154378811900c6091c06a84c70c020fec1a58339119a155c37586cf0b421e3c37581190aae1b3c1fd834b0672077c03182470de2035426386010b42006c04a8fad0232018c12386f101aa131c2e6839f0dd6155c36783fb06960ce446681df0bca18042d085390036027404a8135052a012206ac11900c6091c30083fb06960ce446683230d4a155c37586cf0b9a03541bb847d1dfa16348148f49108e077c30a87230036179429c80a115660b0421686ee86a72abc4f540d5823203542e682ab8dd6192206ac11907f60d2c19c85570dd61b3c0ef801b01e20d4c08c86eb0aae1b3c1fd834b067223340ef85e500c6091c297801b01e2040c2ca829506e60354155863b0dd604642ab86cf07f60d2c19c801b0a721a9446685e501e204343ce817b0a2d0aae08c83fb06960ce40ef87ab0556071a3d5c11907f60d2c19c801b0d9e155c14a8063048e1bac46685e50a5e040c2ca80f101aa14e4050842d0b9a1a9455983230b1a40a4423861505821bbe6d1882887f704641fd868b8b9a155c2c786eb099e19261b58efc87f71734031825386d60e6a123c5570dd617341b68efd03be087c6f8830d19dd087e3ee858e809314bc01587ab0fe63c347858e791e6a00840428048836f155c375864902b2102477e40638b9a04641fd83ff200d00ee2e6803b00c610ac0db4063848e046431985cd0076055c3d8824f03163eb442381ab037a02f404880bb012632fc1b08063054e193c5c886c5103229044f5821f1271091e01d821583022cc207bc5cd0856003c1a591270d160e6c261810480c718cc3ff403b8b9a0464319806317f2201c01d40bd8b9a0852031c6f10232204c01d863300c602f426380f6842b37c45b5858a81ef1cf42e686ee817b211c0c586330b9a0aac41083391ec9018e42381bd0316173412386330dda094c03180551eba37c42118365073500ee08c86330d9e173401d80f7042a0d1c6958bf90d761ad435780bd1dd9085610a817b007503de40986f1023203dc2e686330b260d1c2c6834b0e7a208426386ef884619f423cc4090f7d03de2e686330d16163407b87fe807700ec08c8347103500ee01d821590261bc408c86330b9a108c4028215098e1fe43df42158b9a108c1b487bf0dda18cc39e81b70cfa22247e78105080a085439084790ddd201621185cd0232091c31986cf0de2164c2c6868b06961aec35a86af00aa1c04263839f0ff31cf4204867c8e0303dc12d46ef8d9e17347bd8c5b1be20e6a345c6330b9a164c5d38df08a673cdc188c4a10d1508562e682470c661fe20a1c347097a201208ec4b5064900ee08c881b068e1bdc37881190076204c2e6881b069618cc4108b5d062208543fe888902861cf4367811d0d621ab4211867d1eea101427586ee823b204c2e6811910360d2c319882116ba0c4410a87fd038e0c8c123873d0de200ec36787f908461aa433e864f080a20ac7bd85330e02047470b482ba2b210b45c8881910530ebc67a8a52904317343ff80f116d5206e3fe873d0b9a18cc367858b16a21aec35a86af194e108c33e84090735204e1b0811890172ee424d8bba8e431c842998d2888fb0ddc2678efc8147028c29c43e381e20acc26783538b42025409243199592128456240eda24a266206ac3e30a4203b42d2403b854e156c35785cd122a1a94123863300763d74031cfad01221fe201dc03b054e1abc35a86bb0b9a0d0c21389150d4a091c367825b01aa0c641d0839700c6002a18cc353098d035631985cd0cbe0c6406a4353854e156c35786b50d761b3c07b847d18b6429201dc2a70ab61abc35a86bb0b9a0d0c21389150d9e00ec1d084cf0f2a316a01dc2a70b9a245435286330ffe0a9c2ae855b084e0d0c078811d0036429401d800a81ab024406a803f06a520268aa8234900f211c7d680bf1eb920162e68bf90b161aec2ae86088fff1af43ff43538b9a164c2c6835316d5200e05282409003078c15743118c660c423ffc6af0ff10aae0de82aa8ffb17343fdccc707fe06da3fcc31105651fde2ae847a81473ffc05147f5899e0e723ccc4bd1a321e6464142dd878a111427542b784ee0b7415b47eb8032004c0e547e99c6e0ab210ac2fb197e1cf42e6817b042a205c156811b21de108c1cf84070812100433e873109c51eae3f58ee08d0313f461b41198232170654185d11515046608c84230455046611585cd0232194417f8680875f1fa417582e513ad04662e6822b0f561944375836b0b822fdc08c83ae8fe310dc28287ed890a024c27447ab8456108c11585cd036e2cc437585cd108e062c0ea8e270396138456d87aa8fd71fcc15f820a8fd327bc17389d28fcb26444fb47e38a66017a3eec4cf073518063008a430936291a22dc45b07351f5e0098c6c8fab10ac3dfc39f224e01523d0c0d30f411ef6288834f08be117419d847a869f144421c8f4308f60d3c23247bb8ac6)) (q (ReplayFast.packedGroup 6 0xa2155c6ab0ccd04ae2e881c680b7016c0958d6883b7076c15d89fc83b700ac509415582aa2f9c2798c30838f22cc15e8a1281c71b5c3a840298052038c31985cd09aa055c2568905037a02f400b897082af1af41398275028737c428e40f789f21a0460140e38b9a038c014863302ae102407b873b085634a431981570812060420286cf0faa015439085451085038e15580291a561ad431980e303b6026c01482ab0c66050c598402980521702071c5cd0c6634ac5fc834701c615745a8803f0f42071a305c60b128a0ba455d460b85de0b9c4bd45839896128464d457d94e6128452642ab8a7e0aaa1c1c2ed05d6247a155c029055617041c184d485571cf42e68635084e1dfc33e85c1080a0aaa2b9c92305de27520a9c153124108fe32c8271047d14fe53c84a114a5136e1778ac2870718cc367873d0b9a243c0e281bd017a005c13a8dc3051e015404980970706026c28b84db0cfa102c20284ea89b70fe429f84ea87071ad438885a10a3a0f1c1c18720874f037c14742ab922a0d0c83e83ee805300a415583a701a21a7c147843d86920cdc47943a7805200ac0bd8704855700a40bf82aa842710f43e1821285571944461802902fe0aaa1c8c6bf04ea15f21c5cf8d0526033447942918e9e0a42155c36100520164155817b01130f7404482e7074d0aae014865109aa01640bd8b910dfe1b143b887b507ba00ac3e2880307222844155838a89ab00ac37144a791e61d3c14743e387c62e1c27d8968888f1b4c2e686671f1a0a3c0ea803f00ea13842e344299f1a0a3c0ea8a02882709cc348402984d600a401585cd08261b4c01585cd1f1a0a4c333836711e6031c1ee44139fa6129a1eec2bd11750e9e0158a06872300ac50442ab805606ac1498a091422283c052890084d700ac50d425d85de0ba454b41858cfe0ffc3434037897a320a014c59500521b943528d0d17ca0c8c1a58def04ba071c0c28037005609ac15583910576254a1c8c50105762ca2155c4ff09fa0aec4a8426b84d62dd4280896884d713fc27e896682df1ffc27f8790806f00ac3e4856b0cae00da080c6e902dd00de01585d7108200dc36282bb16be24844f8906f13e6016c0808001074e029c0588744806f248c4f68a0b09b62822014c0370051028e2098789186d00de051826b006e0aec490850113e109ae15d892109fe13ec4f984b713f100de2e68429006e056e22384d4814700ac2e6892309fe13ec2808803141e282425b8036805300a43dc80a305760222051c61d05761f12014c02901120aec4e940898056275201bc4270682028c09740298dee160c34588050b06194401484bd00e220140e486c505560aec5af892113e21c2402d871f0ee23ac43cb87b30ae60f741d183a913ee10dc282815b1a3100a601585cd04d6214c36287090ed20aec40789fb124227c419483910112016c305845513ee27d420780290e221ba41b684b5160a315c333808f006d160e32887c500561bdc2c187090d8a20143b4880f0fb607240158807100612f4038892313da284450481af00b63ac2403c02b100e3f5c4b7901512cd201e01589ed1422282419482cc900b0bac17789208ca31cf43288b18900700ac50547c5805628523a8c6d90db62e4a08cc8090465026604c811889d306f47a1415b89d20294093815a85930b245ef47058b061a2e15d87c48c931e841474583914627b22a3c93505de27a2296c1330646196414988030e1a1c245ec44db80b602cc000449185762812223c4ff09ee26f21f1c4ff12d90dce17482e7123d0dbe7c68293018e0c3636985cd0cce0dbc47942ab857627ea0f8c33d0a59035604a80d680c7018c2e980d480c707c4031409d813a174c6b08a8c84a71af412d409d813a32bc30d8c16848f0bb424841f18c2e188c57e411995420b9c1778b1f00b2256a04ec6170c42305204cc2eb05ca0bb455d8059128901263848cb8805704642e68049005602744118347096e33242c780990d7e384c26785df056502762858867023100ae345802b04de012408c85cd0dd6091c3918af1013a0aac0ef82530b1207c41868367088d0c362ab8421043d094e2ab86cf0b9a04cc0c88291011e17947b94247823200ac2e68fa10aae162c19c86eb08fa1a941378f55048e17347d081bd0d9e155c2c5870f0b05091e37581bd0d9e09bc2ab81c50bca25c46f783c70fc606f42ab86eb04de1b3c2c141b79b02113c27e8bfc814710041cb409d8842091a01dca4b0ba6293a015c03b0c920c3408c802b0ea2173408285890092027421083a0813b0464015830d0ea204142c480490b9a151c129402b8dee1bac18681191bb2010c3678339119a155c0db83e30bca37c42e6847d0d4a012401586b70e1e16841e38373004e05fc77e82a501b2028a015c1191bb20ce42ab86eb00921b3c29c8095013a1c1401588ba87c7155c2e68592836f0c3402484c30232376419c8043119a155c37586cf0b9a06dc26d86f707c506de6ec80430b9a06dc0e3430d8ea204642e6813306463e8431c87310e4618542ab8f4920521bac02486cf03220ce429c88cd085a164c2f28df102523dcc05088ed1b462014249842119b6101c1864805875e0b04606898719e91ffe518850112511e4627e89268ea30604024459383be1e4208bc11706e9163e2c785930d761d422f0c5e114e9) (q (ReplayFast.packedGroup 6 0x30626c80c1118d0f461e889af1db5185e30c861714fd18be1e083208bbb155c2ee461d857a282230dc55715e21c8c2c546119e860a72307c8f30c91175e28883f4800f001c30745d3858e183a2dccdad1bcd16ae07188c68b47005c00980d68b2b209c149457790f2203443d84550427084c3b4456d84423e3a2b0c3f90641151635e83208a5b15145f844ff9f1a0a3c01f8f6887a716e415942f789fe1c3417482f683ef22441e9864303ed0b46388850905a109fe38e852d04fe261227ac92f09ea29920bcc179118d155636c849b118d029e05384f709fe26da2a9c4bd068e164435d8460874f217c1d341018bc60402296c61b0f5914a62828866867b18e47c686bd04ea09cc2c8833d06a2006a044c08910c613c463d44258c72130c1a1832b084a04b42009017073113a60e08d271f1a0ce41a588f282fb05f41a78f3289b710041cc44d583ea0b8a014c62f005206e436444ad9be2027a248c5ed12290c5653e861f1519034618a80d088b30e8c448433f85ce075a18ac69f067e09aa023cf79062a011a068c89301a21df434f44478c8607421c8c6b307220d9447944138c76163435e84ad120907de0fb85aa848f1b2c123435d89420d72169c8c905a5058e2f1816287f717b434541598ac605621eec61f0aed0eb62f7865a83e3156c0f84387824205ac22c80d886e71c245b4417382e607320bcc68902f1075e27b81d683fb1b4c0fe436f84de29a21aac6171b0d047e368811e84a318c4128431b8c520e1a135c971071503b607684a109362652109c21305d2168a109c97705ce250207ecdeb188a03f20edc1db05de0b9c4be41e185d224f20edcabd05d2251a0dac85d0802084a020c08f00820d520a0c0291991029e61d84fb133d027664e84f7189d02264318c3680c7231c34986db1f1a0a3c0d580a51b7a0bdc5c4402986920cdc3d08f431d4500360158029014e0034031861d03b61eaa031c0a7001a17347aa84d4807728041728a2c801b13540068029005600ec4f582ef0f0a05ec0508029007600344f582ef0f0a05ec01585d314260af4377403b8056029c13180b10aae00342e6803b02f63e340ec828f037a3e4405b8df1003602740fa8367077e0c8201dc03b02fe003401d80590111012650382e713a900ee01580a704c602c400681d9007601240318da3036a05043a541b5801a076401580a704c602c401d804900c6368c0fa828e807700340ec802b014e098c05885cd0de200ec0318101098e368c0da81411be2006c1b38055073906d60158573057a06d20ecc37309b624920dac2a30e3a22ac45488ad112e0544457403b84c6155c2e68347195206d439881bd1e8618443d0836700760c82053c0a70d210306060897f05ce2522060c2e905de2afa006c00d04d500ee2ab83f9043e10142e2400d807600a4378831b001a19841ee406581820192006c1e103b20f740bd800c856b15841b3833508863b1a0f0c03b0d22175415e81811161076601d802914f500ee26a803b03b217341a3813304c606f47a18db907b900ee1bb803a80c706f4209403b8076076435288c3092200ac0ec826301621a442e9806300760ad46a3800c8203078408042b58d8a1dc43da87690aae1b3c15e88a9115e0a3c7c680a50ada06f429288ab115a1c443c041d987f61a42031c617150a1a94372403b89aa018c01d8049868e208c66481b5017e10e47ae403b807605ec1ee403b8d22174c01d8049151500ee01d870903b100ee01482b502de1a943c284ff00750ad6362876900560af437788a904c602c42b68f8d051e22ac0de80d7040e12c41b6809105690c6e15d8d5285a703443948eed038a13a2109c5290425028650b82bd116d02760508f5d00320c6c62f406380521734169809d00c6070448a42d38d4a3d543c940a389560b4a024c181001b135401585cd001a098c058804906de0402024c02b09aa003413180b100921a9401485cd1eaa1e4c2ab80a30d8a0a3c7c680a5016e06f47ae8df106ce317c19083a306ee1da43b8880f0f660c344728a52861b24ac5198a57070e2772058c6d30b9a02c2024c00d09aa1734131802b00920404186836f83c206f47c64263838a0642024c0291852135400686a50b9a3d543c980a30d8a01243b48a5f149e1a9401485cd1eaa1e4c369802b0a5a15b40e280b0801b0034053c5d51505003605184d50052098c38485e1014e24d4006836d0b9a00ac15586e90d8a1da43698a4f088e0dbc14788e3037e06e405b843109c21794535400d805230a413187090d561b6c2ca8a4f001a297a131c0291519029e01480a714fd02c62db8666814f00a430c8a8c801b1b143b4880f085e15b44728263014e02c47a983ad0aaa154c2eb878300191e1649a85d31265097612e893b05ce253a3a8c5070c7a2c2a3a3cf3d125509fe27a8be2814700a48ac874704fe1a942ea80a28e8f09fc2e987458e8a13dc27f89b48e8b30e427d899c89fb1d144cf84fd13191d1627f850117d11c861ff81628e3f02cc47241538706054a372c6171ad91aae0158a1683b744542e981da8d2300a4549427f84fe268427d8c3c84ff13dc27f89b8836f09fc0db468b868e2d42340c349007e119216dc4bd08be12f416d847a8cff063c4728c588ca3128424d8c268c3b17343a344f98c6e202422644f384e21e1467e40298ffa) (ReplayFast.packedGroup 6 0x12402d86cf0d8a094428b879d030609fc64284150df2021c131887b048d09460da80eb06960ce412886cf0ab22d4c814862d214217b410a915901d60c8c02d841504fe076434b425185f635540ff832e842b012410a413b93f227cc1d781d681870d2c19c813a8077098c01d82e504a1021e43c880d0186021c5238d8114c9098e50089f1010e27e2128ca25010e2872123c9e914d628f417586a283c30e1487d41d399223604629408790fe1d5c43c87d9010d06d650d82bb009228120d6c48712a9069e4f88a0116be111c4fe4195897a18220abc9f9125e28dc1238a72828314142e4413380922cc2095c70d145d038e1ff840b19b500f6128803d03a5037e52086a314d9030e5188d811469021e3f381d10746021a058c501034d021e3208bd2809313a404380c30cb2012405880d38bc604ca063c5e30e420652024c0b10eee211c04382d30de2031c0d680491f1a124c1c5817f00260e4408940c78d7a156c2ae8290809302c4075808705a6016c7c686b30f262e4445d80c701a606d44618b23057a0122069c6f10f262e440bf80e2818f05fc13485348163021c19c826a810f211c32c86f1067a014202dc5cd20520032028c051023e3e3414984b50d7e1acc139869f06ca0bd42464051952a3e34028805b010e0a4c05280c7018207640588a2f0e1a1e840c086010c1503060c09158816302c42e0408780a217e47c6405b80a23e3413a82730cc2098c6f8815701d60604060405180b6034c136805103c20a4c38680a501be05bc3628769101e04ac15e861d141612640438a0c825722a447288aa823f22ec15e8a1a81bf1894313874a81a7016c23f86c51f1a09cc35f814101be047c136841f03c20a4c4e6876f01a621e405886a10df1047e7c6805b01be1afc139814104da273420f81e10256047a0f0c05103c20ba4331411f8d4216aa06fcb91023e2e1202dcf8d04ea09cc35e86bf04c637c40ab80eb0b221cc423185950526004c01c885b01be0f1c02d44638d7a09d41398df10b221cc435f84630b7e060a2e2c64d129a0ec472c84010b89185e38787608907083c30684830c2d0c7605d826f0da606e43a78647063a1f7a337c1fb0de5185e3378398862b185c18a41fd888a07f23bbc5ed16a11d9e31985ed0f611ca62578ce28d4311dc45c8a61093a29da34fc0b7018e006a10bc2171f4912564ee88e513b510c65e78bbf092a2f121aaca2d143e289c51287291439038e071800d02261be443f87571186170c00681130b56012417389e10db60af4454833f113d09a64dd8ab30cae1e4c1aa800d04d229c44f28a4b14260b9c3bb42698afa27544f089db13be279c134843109421a822bec6d7001a1b14173876b118e1ebc077857c86ab00345158a29143a2894511855106a914d60bd80a0897314d425c8a7e875324c4497892906ba249a1aac643075210441aa4663857a225a0f0c66305ce078234dca4503ae299225cc6210971182e3628769118e203c34986d90db611445c145b78bc63d52155cc830f563462131c2630bc616dc15545c3945a28945158a29088e2872028ca07057a2292014c4b7005216fc00c827300a115de20e83ee80a301447c681b90c1d14d631284b8887b108c4ac411f84e61acc08f85050d3e10f20edc4931c25030614980a503b6132406041f798ba30ea0edc0e3001a08643e3876715ce14d456e40c18f8e45640718793001a1b1437c887910fe21ec406884b0f521d5c2e18577042616ac060875911ca182c0ed869b03ed170e00685c28ecf00340ec8b91118d170e38687090d1e2ef20a1c1bd028509fe3b389e90c5228f202dc79301c600344dd81d904fe016c2e1449f89de24b202dc49f14aa24ac52e8a3300b628823e4ca31149e188434bc6f9118e21e43868697101a113c50f47c78c0229dc530849514a1050e5b581428e4f141c39347c587f20e5a3dcc5cd079a00323afc75f06ad1d9e311862113b11d2e30e88be82cb11141dc87670f8e05941fe8dc081bf1fb420180df09c913f63a5801a84ff1b1446386f909fa261c43c887b04fd166e2cd8eca8f5b1be443c880d106e0c9c6a58c6f182a021c62342df8fd20b7a3a5c4450e951e864e687ac83bb0b1c0ee801a87ab0b1c1ea801a8d3f1a7c3d041a18e1a1a5c5db81a11781136e26d83ec892f202c24b84a117851eb6609862915f51ae631a8427068236820d0c32920ae068221ec43d0d711eae19b87a08b7f034c372414b80de052a087c5bf021d1e5e1d9840c8f233c040848e70843b262c64f409d8f0213dc10e809c8f131ac435783208a8b1afc2a247858e223c12120c76b048233d43cf8e0683bb0774333478387fe0e6a3c0cc53217a313a3becc41185a2e2c61a474b878a0c82394c5d506b91bbe27284eb0e620fe462146e98d1e05e2372cf4302811b262d8810900ad1aae3638f7e890b005c28283c509091a7e1e287f088db11b400d4691980e12845f542018402001a345c3fd07311a267548ef504223bca2d6c5ad08161d8a339c2c51e71199e1dd883e81ab3d0c06a465b8c8632922e3c90709c9023e1b3808f0fea171a324c6490c46188430f8aca8c93192457b8629181d19263128627159d122e6508c930a3631e21b8c6b30d7e0dc424544d9871606e40df84a6830b1cf40c242438ce6090c4c043d384de1b4c06a84ff07a5))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc436280f302762a242f98649062e107c15b82d314f2128424d81410f3e1dac26b8d9c856f211c502413b81e60b4400e86c5062e211c015841f02761e841698a790942126c0a0879f0ed61c1c52980c714c505060a0822513ba0b2c52d414194960b2c4ed413b883e00ac16686f5169e126c4fa813b05f60ada09dc02b02820b3424d802b027608944fa413b859204ea166c2c9162a0b3218bc0510dc50b3616988c70283050417a40f3859a014438240738e1610d41878073062e2bb464180f320a10c5e0d78acc862319d416d41418da21c2c386906f16962c9c3158140860b189430f869085eb2d3c59e835d16690b460c082d085a7135c6cf40318062330c1cc42d185760b364238b308593189c3128a988577060408f41a18d2a0682028c6f10cb20142148c437090909d61a6861084db1c5c34741a98ac606a212ec7110e4d096e0e0841284a71594333425188721d4a126c3ad0cb9091e1a6865e81e703cc20d40a98d8e02a211bc6190499087612f84f8842b0e3423e408184f21332012c081004907ce52f8ce3149d073e64e835d189d06de529835d14f106d631284a883230bec83f41578b9a1704006822b0c9a331a099c9bd046e2f42098c3db07ae0a4a077cc8f1396173c5ed40dd92b219042b740d383e630ba063c6d1086a1bb407a841b061e096c05cc365119900ee28586d1007501c65298a7906ba290202dc9e30ba2279201dc6ff0c9200be39e81ce803b04cc0bd803b036a01243788215005e0bec5c8801d0aae034c2f190a106460d1c7a4861522b200f4123849300b6031c089405b836a00ec10a801d01a60d1c8ac90a10c2a0c8c01782fb172201242ab85e31e9200f41238601006f03d40b1836d081640ba00ec049166200741fd8347036a00bc17d82150076012402d8225006e01c431d841517221b143c9803d04ba218443c86f9083e1db440e879b013e02e4639849b193502e62e189eb01de2a3a04fc2c9043901c61a385530b22032405c8b6a803b00bc17f8133036a00bc17d803b003a01c431d8191046501c600e81b5005e085404f803b02621954378915905f62e4402486cf0632081430086ed01ea01c406185910e4623040ab81e300220da406e902f07fa160c2f089c90b5215f4056415781ea1bb4092c3750239030e35d86b504a500760db81b5005e085404f84930de200ec17d804900b608143008def018600744e440c381ea1b3c1c6858100be1e2c092409f836a00bc09882fb042a00ec024805b018618ec11982090aba055c04f40c3a2b20bec0614157836a00bc10a915905f600ec024805b0646055c0dbc63b036d055e5c8879302ad04c6319873d0bda108c343402f842a06d401781310926060c1a3858f01a60944398835b08ba0454086425184a21642098c04902622cc212ecb910d8a107c13a4131805e0d1c06983fb042a00ec0da804900b612f401b858f0262093c043826d083e0972136c63b04a2027a098c19302622b5422e402f805e42842f185571e922f94136402f826608540da802f0c0209ce45a8fc703c5091e02d8246805f01240178b30834f16441c6858c805f069c017855717ca4284139826d84c204c20d3c1b5042a456401d804900b600bc2ab80d30bc642843758f49064638c430a8c1b02af00f4123402f842a06d413691590076012402d86c502ae093c0178b9104ba18ec0d384150df221e443f87571aee1dbc5908481091214ac47b866a84bb2e443628793007a09d4463886104b900be6aa8d91005e0ab4078826103f212b20abc215036a09b48ac803b0092016c362813102ae2e440d384150df221e413a82390232330c7e6831684eb1e4c01e876e834f03d47e38c8517ee09ec6f8859082af06d4098821504da456401d804900b609dc6aa8cbf190a364420a802f055a1be42c890ef10f221fc1a5833902ae1d5c1f98377034e35dc1c188c684d309a42c84273813e0e247a4426d96ba2e9c134c6bd0d5e20020c8c09f0aba0822063c0c703220152131c6d914c5097636b8c7d193614ac65942519c1600ba123c6c50ee2231c3da8693089e294a0d4c2790351089621a84af0dda03d419241ff85f60822061cb910f261b1401e88c70dae31f464d8911196500f61c1825c807703ac1a38049007a00ec10a817b0622303201ec2150c5a1c3c36780c3007a145c42140c381d618b406181b7998608e2061c03d036a085401d822501d618b4850834b067218043678559119a030c316870f0dda145c0038f51026b1e7415740c385f6021e6aa8cbf1b2243bc156403d836a085401d80eb0ab21b3c1a5833916a6180201dc087018618b40758559205217b4850803d026a1c3c1a581b506722334367866f02521cdc10a83230092016c01d4135860a0b42043c0c3007a1cdc075834b036a0ce446690290c5a42842f6821506461564387804900b61b3c11981fb1be204a409a803b882a230c37c88790076021c40681b70f9104d62848445027a171a01ec0c301d60d2c0da8339119a40a431690a10bda085419185590e1e012402d86cf007a088c0fd8129082a1be443c880d22b200ec13187c9059a1d1a061c1b501d6091c061862d214240a42f6821501d60c8c024805b026a0942061c2fb1aaa07fc0614251918609fc1d78696848f03ac1a581b506722334814862d214217b410a83230e1e) (ReplayFast.packedGroup 6 0xac2b5823702a2000c18a8b91038e0a14848415182a2180430f857507b21be443c880d03a505465c2815b0c0205440e3c263118d06a62f984bd01d20d047e286bf069e06a40cf81c6856b0904145c17b00a109062b586f10be609041458fad016e19847dd81ab005615ac24782b5028a0b0407781f78c3e128a077c21901da367c3638bc70db20c9c37c80ef10f103b624b80ed0bfe07da160c6531fb90a2e120856b0de217cc145817b056f15ac816863d03561bac0159019046e355413b8d41028a089c2fb841d0a0e42aa11bc15b0c0215ac15b8315046d0ade3008003056e187c1ec86f910f2207c04f42b7843218046cf815189022f1c6a78b3d12c605445a5428b827617cc25e80e906823f1423d86bf03be071e69085df083a071a120c17b0481018e0318d9e848315ac25c856b0de217cc0d5828b057606fc0dc86d30dd609bc7d680b709c21794120814505824564015807380e6367a031c2b700c50b0636986eb04de3eb405b915900561b1c182849701da0ba41f2876d0d5607dc3e7869d0e1e18c430b8607059221cc0f485b305aa0bc440b42bba2b206ac015856b097218046cf82f505da0ea2145c17b0ad6198437885f300da090425c813b205a12f40d5802b083e051416687310c620b0423283231f020a2c15d4145828a32fa036c71100d90b36330841f0ad61bc42f984b9035600ac16682370592083e33084bd033207340298043041e194c43942cd8ad61bc42f98661083e12f40d5802b059a077c2d984cf039a010c107887305150b362b586f1097a17cc37582cd00a6010c18786bb06d6071c1ff85ca859b15ac37885f30cc2107c0d5802b039a0664164828b951e0f9414584808593194c7b042c18cc2032423d88cd03be3e2c69042bb96420ade19386d9178d029e43c887f101a15bc5af8c75189e029c38f89ca846f367c2408b21046e121c4d542898a22094c19d83bb044e0fd2141c80d0c3e1c6438a871b056e1534141857505121152141c80d0f8220dc363857b19460a0c225886c856f31c44e2871f18910aa601586f910f220dc6a58c55064e256c1748b5f1aea2c7a145c49b178d09267a182da84830b046ba8b84847f102c30641ed83da282a006c00d02f6047a0fbc65103ed08ae80987ac83af14243e18762839f1da47d786aa838f17cc1b58398836f0e241c78f7882f3107458541578d5a2d9a09dc019221104c644087cb06ad018e0e78c1e805f0a2c60c400d80c617545498063001a00bc2b5873d0a4e170206ec6a71c3d018e371811f0302198429f86e3023e19840c0813b0cb233f40d5803f014a02dc03186db14a624e40ad826d0df20c9c43c8a8f0ae20b1c03c89ea80c71b8c09d8cfd014a19640d58271023e198401781810ad60f8c5d28b8f04da03745d8861f00c615cc279833501422e8409885250ef22eba06ec6e3023e19845c7802f03022e9467e80a50ad609745d081310a4a08fc5d780dd102104ee371811f0cc2060409d86db14a628bc49c8a7902b61c3417488c70df2185430c861f0c4e22045478a9313d61f2c0ab413b8dc6047c330818112ea2dcc1f18b8f05d21c3409d81b71762187c6de86fd02f104ee371811f0cc22e3c0c08ba5156e04ec31381d6836f0bf483f415784be193c3978b4680070ef4329800282771b6c50d40dd8c7a097c21380dc814310743a8405b89ea13ec24f402f8ad6290409d81570dc604ec02d85d10baa00342e6802f0892198405085c5038d016e006870d0b8208ac5178111129900be09d86f70dc60aec20f85d10baa189402881ab0d8a00bc52783290a8e0902017c05103aa00342e686d303561b14315802f0a2e0614124824f1af2253402d87a3126504ee371813b057606da124c27119fa044401f824909ba0b8a145cc9b06ba312a0f9c9eb14da2a3c6d48a2e831b1c2c53641418c4a1aac7c0854d0652292a09dc661023d04c667e811104e2135207cc64f12b101b6368843706f61e62028c051003a2a0a028c05100da435415b40f3a1d227e2039c3a905d20d52036ca4100da0b440988051108e107c079813b16620b340158555005606dc2918a6280db01b41688051108e107c0798a7900e627c44ec8a3d057e06bc453818d1b7901ce00e82d101e60144423841f026201b453c8b310056281407c82d30936124c49c81b700e6298a07cc02b06ba1554169849301f2277429189da81f31b143b887b30ede21843b487db1f3e15541ae81af0f1a3dc435583230a961a7414580a503e6074432080f90e5211941868a5d0e623d6207cc6c50752293418d8e2d01f101b602880f30e7a050412f844d07b641fc17d806d055211a4856414180a203cc09882d1108e107c0158a79028227c415f82d3114e0636250849b1462148c519414185a203cc02888470056107c53c813113d628140db878d05a62a3c24d855f129a193453189731ea20632098c0f3003a186431284b90c2a1e8451d825f076219341fc8fe880a300743718051026208ac16886e3023e290433081b6814302843308a4e81e70b4400e80f30282211c16482cb8972107c53c8b3105960b3638683771aea28ba165c02b0aaa29045318225036d0b2622683db0322108c03689590022193c104414181e6007437886e30cb204ec0988a89097204ac41781d7023e1984529413b85a229e2079c2d1003a)) (q (ReplayFast.packedGroup 6 0x3eb401f826f0da6002401586f100c600cc02984a70a2a01a419a886f00aa0c7c2008313073a2ba42634053805e060a019c0630c7a000c004802f108e06e40d58fad007e09bc369802b1b62183c05f8033104a014c0364063805601c400180090ff600bc42381b903563eb401f826f0da600ac6d8860f017e3d0c04d87ab00a6018c03640538dd61f5c0298aea80db105423b8327151d018e015870f1aea0b1c30b87d705220d8c36a83210f8a124c37c887911021f2c41b86c7083e06d40998d9f1a962f1c68e8c88806706e4144860e805f000c42381ab1f5a002406587fb00c600bc31e86310452355401940638f4e36fa019cfbb005615ac060901301da018a017c02b0012000c7d68847037201b43c387fb01963eec0d5802f066a01cc050856b03ee00ca039c33504a60eec1138576805f00ac00480031f5a211c0dc806d0ff602dc0658fbb035600fc2b5802f202600cc04b84150c021eb2019c02b03ea32fc077402f80063eec7d680cb018200ac0048847037201b43c387fb016e06ac01f826f0da615ac3878d75058e0e9c053872b006600bc375808f092606d4039402f9aea3eb40658fbb108e06ac0158601082a1be443c881f005e037404f40a7816e211c01f82c70e1e032c7dd8bd70a2e10ec16e40978e2207f2036c0b7007e09bc3698dbf02e2081c3db8053899e0c4a019c76308160f52001c003166100b62208512800706040bd802d00121e9c01680090ff600cc029800300a1014e019802d00121fec15b82ba806700b400484bd00660144074851104a2032423d80a707fe0562019c02d097a00242b5813b00a600cc04b8725097a1b4417f836b00da3dbc1ce834908ae11d2036c175021a2fdc29c4053897a144404b403380da40b40a284bd012e45543988f130332083c104402d8ad600b425a805302f603d437680510c7a09cc17f8233023a36441ba402d82f60484019860100121fec015815b00a2105437c8879101a03cc12781170056105430086f910fe1d5c43c883700121fec30f80f9005a19b4207812f07ba190c1918a8f1aea3e540a8412f882a180437c8879101a056c09740f38056048420a80330c021be443c880d00121fec0ad80f3022f314c49a8a010e3e297a079c15b0056105430086f910f2203400487fb00a218f4097883701f20f74191813701e60bec0bc808681e7187c08b80f2826f00ac283819305f60542097c93314b627f438f8a4a824305ec01584150066180437c8879106e00243fd81ab01f22a1c6a5841518a60a0c5b140f98056037407c4117850a2812079c02b0256071a019c225001203cc08b828b097a1b4431e80e90a223f141a086b71c260c04019810c822f12f40bd80510c7a14441a087bd0466384c0cf804681e700243fd856b0356105408b84b901e608846aa817b083e0b2c2408d4f0552126c0d640f3801215ac08b87fb02f60b2c079848905f6355465f819303320c42079c0090ad6045c3fd817b0596107c25c8415035600ac07980dd21c20aa208bc4bd0a220d043de8e13032e011a079c56b00121fec16580f30936298a07cc7451b7a43845ad40a7868209241d081df008d025e3dd813b0d02164c0b94047853a045c23240438e1e1d52004c0090086011c42381bf0372025c0bf80a702fe211c0dc81bf0dca028a04bc047108e002402181b9037e1bc42b5809702fe029e37286eb1f5a09bc36984ff06de348415885b30b5e40fc04a40978e7e211c0dc81bf1f5a1b4c2f988650c6e097c83f842b012e1b9478482fb01f2082482382550469025e137850f0176055c57540479662010e0c08009801218dc02186d304de3eb47c681b9008e025c12f907f0bce026c051816b02d204dc3ce40a38dda09bc7c684ff10ca0aca04dc4ab086a09bc7c6803f0c1e1eac122836500aa1a2a04bc04700863eb437880090c6e025c08984c7204e168404d816b0305025e0218db10306011e02187871f5a00240238427066a2564813812100bb10241cc4043966200242b58043008e179c07a84b5084e014c2268959081636441b88ab080a703d409d8175119a2e6a021c0090bce010c0238601001218dc015842704be25640bd84150df2190432780a6808f00240c8817b00a208740cc82090c9e10f2021c4bd0012010c0748341084e04bc200853680870024023804300a1011e25e8046808712f40048043008f236c35b873d0665010e0048047097a18dc008805300860c3c35d84830322082410e40478ad607340cc821c801315ac37885f300ba025c0d48fad108e06fc0dc80a3040e074c00481b70176011c1fe8244801318f442381b9037e3eb4103826f0da60db4375836f0b4613fc67781871b6e348428c840b07120e541c785af053e002439283ec83a7211c0dc81bf1f5a08dc051c36d0956028c05f83fd00aa0e6419b801a812f025c42381a8812f01742b586f10be61bac0d4826f1f5a074c08984c7012e02ec57584cf0b420c7411bc02b00e1025e13786d30dd613fc1b78d21012e16bc26785a10d81074e0d4805d1b62060a0d4cb3100bb15ac37885f303520db425a80f51e36110421f837503be074c145805d083a014c1a2839883a705d400d41a98482211c2b586f104820ad40d485f302f6000e31e86eb000609dc6aa8cbf05f607e4158841d01e243bc2c3801b068a1d42001c15b0c02) (q (ReplayFast.packedGroup 6 0x1244153877f0d761ad43578025194e002a06ac6330bda34ac3258bf90fed027e04f8a94819b32ec4df80cd196903465238a570e3e24ba067c12b118d03362a88372814f02ac06c80a68153102c6774075877201d202dcb3700b627dc34c82bf115902862f786c2810f021c629409f9e4a17bc047c0031505022e634865b18cd021e3c08bef03a23102042c6d304de1b040c580d51f5901d622183810a0e0ff427140098dd60022025cfad04761bac05d8db1108e09bc36984c702262bac02584cf09b21684047406f8c620f1411f81d680d72f8417489d080d318ac327867c804317646ba81ea800b0bec04386eb0f49000e00280031529001637380cf004200142768045065a1c4430288c2804332dc00280691f5a211c0dc826f0dce1ce47928dc70bd20082034c045000a01ac5a786e7162201ac7d484930e72371c0348ba31e4a2cf45ad8b4516c62c9c217824b0c3e2cd40db889d05ee258a035c7391b8e01a45d186e71622294c5458a63145e2a4c36e842f0e1a0b94133854080d31c4c04f405790ca2baa025c26f108e3eb406680bb00ea2baa011c23d0043078c8688aea800b3ea426287390dce15ac002826f108e07547138dc715d5001679285f11f5212cc0c18045000a380c13082051e4a3ea42f4837d07120e3c1ca856b1c062e4439c81c90b9a1b9c3668295075e008c1f580a1004214243c2863f076a0fbc0b085c7085a28bc5458a63140a2a4c13380a880430fac32a856b172214bc206804b1a6a18fc1f480211175012e27685150095008e32a856b0392124c03480570e221e14050863f076a0fbc64681610246008c0358665020e08344f5406b96be06bc4f340238caa008c0c48109010a03741f38eba80af15ac11887e509de015c1f88a9280af135c105404589763ea2010c6c913d5001679285f10e1e027c1d78ba304c21ce40c1877b1f523c9425d88c307120e546e3838f0e1e027c2fa84930b9a1b9c3668307000a01ac0d2802119f20acc00383930e62015c13c804502c2171c5c2804b82822902022c8c300ae15ac0e48045014a057c0d085c70a5e290402581390d921fcc7594045808a052c2d6801a80af15ac1188a4100ae06bc502405793ba27944ed824b13d1012e2b5864901a2276a010c56b0c920a8407d8c771c6e152c0078c3300de14245c286ab039227ac07182f8800b1ce40c183070ef63ea479284bb07120e546e3838f0e1e027c37386cd052a36440f182a5002200540d18fc3000a01bc06d87730e6213242cb83c309be03bc076856b0392037c46585b100ae16ec5bd80211af6022c025875b203a1f340738fe702ee3c82077c06901db05b4520406980d2227a071c1890b61037e2b581c9119601a42cd40dd9d923b0c28f8e5a81a31d244ee40c984f63022053c48b1dc1028e6dd8d728143134c2b4874c813f09dc17d810b197d026e11a8239033207fa04bcbcf17ba1d7c5da409187820cdc42b406d8caa19ca017c06d005d01c61b183bb064101b66f9813d058d01ae37386cd0d761afc3c740638bb62c941768980808301ac2eb403b828e01ea017cba90816079a001c0030ad600bc03180410c2a189c2cc826f1f5a05fc2148fd900760d04096404180c600bc001802b0d8e15ac020826f1f5a211c0c58105035607547fe8e271aaa01c4249817f08523f64036809115d61ac46a18fc5064615fc3ed81d901bd0246423818b0396067413786ed086a386c63f87e280db05fc2ce806c80e3000c2b5804104de018c01780710ad6000c0178063008201dc423818b039606747fe8d551c4e06ac39f810504de00ac28584b70b423d5c3588d431f8a0c8c210857f0d06038c41a84030f36184c0f98a4080ef211c0c581cb033a389c13786d30e220dfc3c786b100da12dc038c17f085101b639f846a80d306bc4504063800601a402088470ad6000c0c581cb033a3ff46aa87eb035600bc031826f0da600ac299847701a220945a98e1b03b2107c5c287250eea3e02031c041108e15ac001818b1ffa35540d580030056018c6d88a7914a628bc4f582e709ee367a031c1d914f224e427d8d9e80832cc4017c181000615ac01788471c4e05c40c58ffd0fd605cc0ce8fad014a198403180410c32189c4e6847311ba2bb45838adf08de0e8c41f4063805e000c2b5884703163ff43f581730082273412e807708a501060178fbb000615ac4238e2703163ff46aa817103561984015860103b2056c6cf402f8302000c034802f0a7e05ec017815b008100be00180690ad6000c112817b0392014404884930f7a0054038805b00da00ac0a980e9014a05140178b85035e018a048c17b00e2016c020c0030056054c02040718ad6000c0bd81c90a9e0142036c27d15e501a631389ea80c71b1c0e740538e3a1a6c27784f1148d01061698a0480672d5c53c402f969e2d14593870d0aa90026690809115d5001600285d2800700bc0018847001200ac02980330c7a1d0408283128067014c019802f0006211c7d6826f0da60024015856b020a0c4c03186ed008205fc0d980a280c700ac423810506263eb401f826f0da615ac03186eb008205fc1e984210735018e3fd82a30056211c0828313035615ac20a822b108e041436986310dc20dbc03f852d1c25014e0c0802e806700bc001884703723eb401f86e4805f000c01788470372) (ReplayFast.packedGroup 6 0x107c016404385f6078c08a82ac800b06f400e8559000a00e410040118032008404785ed10ca1fe421182ff0d5100160e280b716d606f400e801109fa0014100403d80362a5201cc26f05f6078c16f40378032001c010808f038a06f4052801b003a18e41a18037007200f405b84250d3e050c0158075000a07743008b850432105436286f910f221ec406867f15ba084a01ec639038a06f400e826f004617742bc86ad054e10540158741197e044c1008b9102b600b201cc037011e0d0c31c8019000e00840e281bd0036007401c80b7084a1a7c0a1804f00ea14bc245800503ba090c32a8b09058a38e406d4039838a09bc01185dd0af21ab41538639037a00743a08cbf098e044c027806b0402195458482c51c66033201bc08f068618e400c8007004207140de801d019609d41238511071e40ec1fb402d8df221ec36281d90df61da2010c847000d00760e088468037023c00380190dce093413780a1004500667d680068027019437c4007800e06040614011880210245e9400b80b637c2003c00702f6030a003c00b011e001c2f687fa800f002c047863b002200840088007011e00dc04780110aae001c01c800b0c761b3c06c90a11bb2070c19c801a802300e400980070dda002c047863b0d9e0c2c0168011003215740dd827916a6007411181a70a2e19bc1628d910caa17ec09a402d800e1bb40f1802d01ea0492016c007011e0c2c0234013800e00e404786cf00161a941a18091002600b407a84b515c602e4322402d86861a94048801300761b3c06c801b07660f8200dc8cd003604a47ff802c80771b3c35d86b50ab601a2009c1c300ce0bec04c40078016023c31d8007002600860dd90a08027004c01c808f000e0b3c2ab86eb001618ec36785e32142376404087dd042a070c2f280050a5e145c02281470042025418985a50056122a010c0f1007a01ea009c08f0d4a001e005808f0c76001c00c802103c6156c19c8013002e030c01c86cf0076018c18181ff00860d8c27e851680c7002c003808f067218ec00c802103c6030c2ad803b00da205c031820880db00146a083bf06c61e22031c3630c5d00ee03682ad102e046c7b783630ac20e62010c3c90016023c31d80070672156c2c880170032004c05e80390612030c0508103000601cc0f1803b03fe088411382ad03260b0c08d8f6f07ee14bc010840f082a180404d403b811e002c31d80070032005c00983390ab6164403986551aaa11b4297841d06c61e5a010c655058a122c7978f311cf6020c1984007812e002c04780c3000e00e4050815b004200ec17d82f10c761b3c181806d03d207fc2ac83cd01d610ec02185cd0386145c46684450bca0f0c36a84eb17a6049c32080630c021be443c8a6314a61f4440688e5015a0b6416b908a812f002c0478039018602840ad8007004200ec6f8809f03fe07a431d81e30f2a1b5435680f106ea33e419182fb05e21b3c3ce843b0a2e0f0c2758bd3024e190404b802b1529025e0ad80630c021be443c8a631982294a031c063014e0b642188096814f1f4c3ab8ca1197a0744611409f8c7601b617f811880430284572863b002206ec5e58091003a088c2e6802103f207ec6618063058a308411c876f049e21843358cbc8077078c15680f1003637c40e18098800f00e4061808f0142002c31d83430122027c17d81e300ce006c0788cf90b1616440538007060617343ca815701e20dd417d803b0daa02941c387c70a5e056c03686f910f2203433f8a52800f10740038227076e0fba053c50702f1027e005808f0686024406180990386006c07888650559026e0ad806d0df221e443f8881101a1d5c3e5853d14e203445af866914e901b6245806c8133024431d826880cf18ec00881c306a2019c04c40458226131c2978b31014d00e6005808f008a34fc21a86cf095614a420b83471f9600140488039018e05340344039812218ec0e18039013303ac61740698dda2334380801a80b7078c0204045811e0114658800b011e34fc0058005008a023c02d834700d2024631d855d03761642034c069068e05f431d809108c20f5c06988650ff20bfc04d40918d760a347a14069868e1564075828d03763d0c048819480b712f4022c045008f2cc454a40418dda0322012c70b0a75002e0128181001500965988024807b1adc3ce810c805b09ec0164025952a1c0c005c00b013e023c59884b5008e095c00e400b813e030c01e805b006629e404f80c3007a016c300802b0006010485b887910962a0c0058361082a0094034906f04362d7c32088c70132154430181e91aaa0eba020c09f018600f402d8003019e0104541800b06a5016e0bd84bd01aa07240288635084e0d0435c8511202e136a01eca79007a13bc04780c30066027c658805a807b027c01e8601011e030c01580c504fe1a9420a86f910f220344f5862302f6045a062c09f007a030c062817b02a5033e17589ea818b2814020c6010056298c52986d90aaa033c136818d0166038449c403d813e023c061802b196201040628005170a09fc01e855514c5030e598809e808f0d0c35286390d9e1bb407a84b50186095c2c84041897a03141a386390ace03a428886812112010402383f909b5036e00280cc80d318cc2f6873d084619f2012c5ed0e7a108c034400b8c6617b4367873d0686)))) (q (q (ReplayFast.packedGroup 6 0x3c01a890e802b19640218894801f003c00a4039800e2a0a01bc2291ff900b6262802480531304012c7391ec617c402280250e723e9c3568f631a462a4c01682590bde06ac01b803902fe06041e58029150605bc6b9883d0f6a298c45d8dab14a500e60168259006e06e40d587391ec617bc5498045004a348c7d48a831436298c53c8d73106a20f440a87b5007a198415588bb158e29b201bcfa9143600dc01687391f4e1acc1478259007e3d8c2f78ffd03562a4c02280251a46098463b8fd9007219845418d73107a1ed401eca6314f235245294039917627ac5318a7901ca1274344403795260114016825903561ce47b185ef03022a0c6b9883d0f663e9c358817f0d6610a47e286ad0a162fc431f8d4303c20c8c147803f1ffa1abc2058613074624e44f58039148100ce19a8070805b28140169133152500b601683230cae011401287391ec617347d386af0d62348c2f78a631506187c1ee883d0f3e20dc3d987b510c200cc0c08a791a92294c1a084bf083e290449c9041082200dc0e88a2f13d601e40184033807a3ea450d402d9f52286c15c88bb02f61ce47b185ef15061ce47b185ef1f4e1ac40258531006609943658281008a00942e686d50d5e348c86a8a63014600b40d88041151e01e40958541085e10cc5298c8314d9012e15c88bb008f060453c403389da1174019404596022a2a012c739004a348c5314025808a294c39c8fa70d66029414786b105e6117c33b8d1909da29e45028a4114da1b2c1439133152610443108024808b011405780b3117605ec49c40458e723e9c35980a5051e2812021cd79022215b200cc09310b6057c00c40418c861c2430f86df0cf21cb46d3842f08661f8201ec2b9117500de2808036807700140f640398c5202c201bc62907bd00d60e28142806317f4549402f82621be2000c5ed0002130c01040018c661cec00085431ee90006319842b0e76000433e402d8b6a2a0a015c0051435008601180210fde2472011c005023d0086002811f0fde00840028bb280431fbc15e8a94803b007415e8936803b0014491401b8bd6379c35782a6802b005c00a8dc28033036406b803f0cb1004e274826080230014371400d8e72055c6f3400b800a281415c8a1a80030034000873b0a92143c33d835f00161d9c0088f8d051e00fc0c080d700fe0172008c73b00160004138826f05fa0c1a006c00d03020412006c001204e0a4a005c671030211e2000c18106be1cec33d85490a1e002c006877701b201443208409080a193c1708031072e0f6c05585cd0ce20f44000813f18222b4460e8ecd0422085a006c00b0e761524281850f0cf60d7c661840508120f6c66180d900a21efc2f685f100fe02ac09f8db300023b447698ecf1d8a0f3c2688bfe8017002c3388181020a10241cf400b8e76152428787310cf60d7c3b3813b0392269c08c8199039a00d402e400983820122003c00d000b001c001c003000a0024423808f037a1c8c1b681631bb202a46f84009800a000c003808f0aae05744234005800e000c0478005108e06f413786ed003a1c4c38782050d6a3eb4233829510ca409c0058041055e1064265851d1eba023418483650a420d648159054800b001c0478003108e062c0de803b02b9000e003818b000a3eb400180b709c2211c375808f037a178c6f88f5d06ce3bf42de83ff043d000e002800704de3eb400481df108e133c00880bb0e9e0d9c00185e31be21e0c2de4003800a1bac003826f1f5a00240ef86d30316004411d85e5174636c400d8847099e0294001817f098e012c04485a10b9a1b042168cad149211443da8881016a004a008c005000e09bc7d6800903be211c267818b0dd61b4c04785b70bba178c35285e5010a2a6c35b870f0c36017c44c814e800b004400380051f76211c1378fad0176015c00c802b0dce1b5435786ad0d62029401f8db100360084135801d037a00e4011802d02fe230c3c98b910df221fc3ab8879101a231c2e182e7092900b63168200804702ec6f886f910f22034052851503e218e43a1807102ca131c5c8805509b6103c1bc832107461df40c78ae700a619fa010c019000e00147dd884704de3eb405d80570daa00ac6d886e700361be443c880d0d5e029401f8003149217cc01084d9037205fc263802300de195479d809d11ca022a011c0890cfd00860018007003200147dd8db11492211c1378fad0176015c373801b00561b5405280210046055403b80f68043001c00288471f5a00fc7fe8d55014a00647dd826f0176015c36a802b1b621b9c00d86f910f220340018a49031e17cc3588021004613dc0bf84c715de07bc79640238df221e440688e514b100860178a66803705fc0894019800e00147dd8fad108e09bc05d80570dce2a52002c019000e008404781c504de0014319873d0bda050c43280bf016e1fe4011815705fe0612002c007007a00ac01b80190042023c0de801d008a001431685850b12080c0b78d551722105481381db005900160228007003600f420a802b006e0064010808f037a029400e8047016e03046f880050302010c3e3879303b21be443f8757118e09b40434047882a00ac0de801d0bba00e41008b9102de0a8c0164045807a00ac01b8019000e008404781c5037a007406586e5068e00e4022862d0009011620a8b9108ee) (ReplayFast.packedGroup 5 0x1ce401b816b0035001e0008025072a0102001c001001200a47d580110806001c1d18003004a131445d8a0f02922832004c00100523eac17880110806001c01284c5000603fc5d181e50045001e0008c870e72009426282f1060e12ec00a801d000e185400480270d7e1acc00b8de7003217342f78293035608b44188013001a1dec018802f150500c60008ba3151500be00080250976124c7d580291a9620f43e58a930a9a29041ab8c410d1a318a013c001002a0024643873905e20c1c0188260801b00045d18fab004a131400180ff03ca0a5c14c802f1ddd00260008c870022100400688c5162217c421186b30012010422d828e802b00040148025098a060a009c003143500460008025098a00a40c180010e720bc45d180031f56009426280ff03ca00a40098015004e101c1be8de70d660a3c42d816b002200ae011802a804f0004009873905e2009c183803304c2231458885f108461acc2dc8041073621ac147403380020bc4013802509b200c435985450712379a018c0010e720bc41838f8d051e08b40b58d348027000439c82f1060e00340094021800237c42f780208047008c48d402f80622a2a014c0290001008e531851b14f100861e6825b00b100760038044802f1394536401189ce29b2007c4eb14d900261df8a6c800f14245364001952a008c023800709f614c400e8011007201240de8005000211fc00489eb0046298c1778661001e00f45298df1152610bc3dc8d890eb21d940954007802200e402481bd038a0014000847f00121bc4003801706721ee401a8a9313d6008c49c86230cc2059c529812b067e28ba00ec001002211dc3308600800f129c6e1801d117500060038a83000200440028049038a06f40808021151e2a2c0118661001e00f46e18a531be22dac5498365173e128422c40218042040c01140218ab218b40028011009206f4080882f1ebe071400088bb0cc2003c01e8dc3017a2a4c0198a4114a612840174001807229e40088f5f0e7e12c4000850d065618e40ab8c7e80030044000817f009206f40e280090dca1bc4362816f04fe00840ec812b0ed2060440783a7007622ec1d5801d094a010a010c0110002002413f800502fe01240de81c50dca05bc3788cfd014a060401d88bb0042007415e84a50b9a15cc37440098022002401c401b8036388a022c01b0e65010e2388a6c8037006c3668a9480371b4c008400d801a006c205893e80370ff4006c5eb1aa21cd42f58633049a002c2dc8b11038a00d400686b10d66005c147826b0af21bbc00d400b801622ea00dc001049a006c28b40418b7200b40824015802a0c1a01ec5ed0c66)) (q (ReplayFast.packedGroup 2 0x424736400f8002009425d802d000622ec003810f00323eac0148401080e0df40158de70d62003a006c00100063eac01680fd11760024003879117462a2c0f28a1b14c61a1407285a71dd5002617e8001005a00a40c18001005a33f401284bb003233f405d82710cb200a4171819b0042000432c8cfd007e) (q (ReplayFast.packedGroup 1 0x24183800715160e94087822f001e003400880131df2397c750859f003e01f40268eff0eba0e241c7883120863bdc0308efa80270a6c50d40119dd6) (ReplayFast.packedGroup 0 0x4001802d0015000e002800100061ce40128fab1746079401680fd1176)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33468 : (runProg 6 (evenMask 217) (s33468,get4 s33468 0) p33468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h80 h84 h94 h96 h100 h103 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have good : Claims4 f s33468 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R Z5085 u20 20) u84 84),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u103 (R u71 Z2016 71) 103),(R (R Z5731 u63 63) u127 127),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨Z2740,Z6634,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z338 7),Z3863,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1288,(R (R Z5181 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2230,(R (R Z5822 u63 63) u127 127),Z2230,Z2230⟩,⟨Z2927,Z6887,Z2927,Z2927⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4881,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u96 Z1641 96),(R (R Z5306 u63 63) u127 127),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u62 Z2368 62),Z6016,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R Z3120 u92 92),Z7264,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u96 (R u80 Z803 80) 96),Z4977,(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨(R u100 Z1854 100),(R (R Z5463 u63 63) u127 127),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2589,Z6292,Z2589,Z2589⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1103,(R (R Z5106 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u103 (R u100 Z2061 100) 103),Z5750,(R u103 (R u100 Z2061 100) 103),(R u103 (R u100 Z2061 100) 103)⟩,⟨(R u62 Z2786 62),Z6674,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4752 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,Z5203,Z1379,Z1379⟩,⟨Z2254,(R (R Z5852 u63 63) u127 127),Z2254,Z2254⟩,⟨(R u57 Z2948 57),Z6908,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 Z585 80),(R (R Z4905 u20 20) u84 84),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1706,Z5336,Z1706,Z1706⟩,⟨(R Z2423 u39 39),Z6056,(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨(R u126 Z3195 126),Z7543,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z851 65),Z5018,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1870 100),(R (R Z5487 u63 63) u127 127),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2625,Z6404,Z2625,Z2625⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2125 121),(R (R Z5773 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2825,Z6717,Z2825,Z2825⟩⟩,⟨⟨Z477,Z4774,Z477,Z477⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z5233,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨(R u100 Z2285 100),Z5890,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u121 Z2964 121),Z7049,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z644,Z4927,Z644,Z644⟩,⟨(R u100 Z1749 100),Z5386,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u80 Z2487 80),Z6136,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3317⟩,⟨⟨Z908,Z5045,Z908,Z908⟩,⟨(R u103 Z1909 103),(R (R Z5550 u63 63) u127 127),(R u103 Z1909 103),(R u103 Z1909 103)⟩,⟨Z2660,Z6480,Z2660,Z2660⟩,Z3564⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3827,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R Z5163 u20 20) u84 84),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨Z2186,Z5800,Z2186,Z2186⟩,⟨Z2888,Z6758,Z2888,Z2888⟩⟩,⟨⟨Z493,(R (R Z4812 u63 63) u127 127),Z493,Z493⟩,⟨(R Z1497 u94 94),Z5278,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2339,Z5978,Z2339,Z2339⟩,⟨(R u57 Z3034 57),Z7167,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u80 Z680 80),Z4950,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R Z1791 u3 3) u39 39),Z5415,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u121 Z2547 121),Z6228,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3355⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5066 u20 20) u84 84),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1952,(R (R Z5586 u63 63) u127 127),Z1952,Z1952⟩,⟨Z2694,Z6530,Z2694,Z2694⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R Z5091 u20 20) u84 84),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z5736,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨Z2758,Z6646,Z2758,Z2758⟩⟩,⟨⟨Z387,Z3874,Z387,Z387⟩,⟨(R u28 Z1302 28),(R (R Z5185 u20 20) u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2237,(R (R Z5831 u63 63) u127 127),Z2237,Z2237⟩,⟨(R u57 Z2933 57),Z6892,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u28 Z554 28),Z4887,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1659,Z5310,Z1659,Z1659⟩,⟨(R u126 Z2384 126),Z6024,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7284,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z817 1),Z5005,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1858 100),Z5467,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2605,Z6368,Z2605,Z2605⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3754,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1109,(R (R Z5110 u20 20) u84 84),Z1109,Z1109⟩,⟨Z2070,Z5758,Z2070,Z2070⟩,⟨(R u62 Z2792 62),Z6686,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z450,(R (R Z4758 u20 20) u84 84),Z450,Z450⟩,⟨Z1386,Z5208,Z1386,Z1386⟩,⟨(R Z2267 u36 36),(R (R Z5859 u63 63) u127 127),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u121 Z2952 121),Z6913,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z606,(R (R Z4911 u20 20) u84 84),Z606,Z606⟩,⟨Z1729,Z5363,Z1729,Z1729⟩,⟨Z2428,Z6080,Z2428,Z2428⟩,⟨(R u126 Z3201 126),Z7638,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z859,Z5027,Z859,Z859⟩,⟨Z1879,Z5499,Z1879,Z1879⟩,⟨Z2633,Z6424,Z2633,Z2633⟩,Z3505⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3801,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R u7 Z1146 7),(R (R Z5151 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,Z5780,Z2136,Z2136⟩,⟨(R (R Z2850 u39 39) u63 63),Z6725,(R (R Z2850 u39 39) u63 63),(R (R Z2850 u39 39) u63 63)⟩⟩,⟨⟨Z481,Z4782,Z481,Z481⟩,⟨Z1450,Z5261,Z1450,Z1450⟩,⟨Z2295,Z5930,Z2295,Z2295⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7067,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z650 u69 69),Z4934,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u100 Z1753 100),Z5395,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2501,Z6160,Z2501,Z2501⟩,Z3321⟩,⟨⟨(R Z912 u84 84),Z5052,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1924,Z5562,Z1924,Z1924⟩,⟨Z2664,Z6500,Z2664,Z2664⟩,Z3570⟩⟩,⟨⟨⟨Z293,Z3831,Z293,Z293⟩,⟨(R u57 Z1248 57),(R (R Z5168 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,Z5804,Z2194,Z2194⟩,⟨(R Z2899 u64 64),Z6794,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R Z515 u3 3),Z4859,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u62 Z1510 62),Z5289,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2346,Z5986,Z2346,Z2346⟩,⟨(R u121 Z3058 121),Z7214,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u80 Z689 80),Z4956,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u103 (R u100 Z1796 100) 103),Z5422,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨Z2556,Z6248,Z2556,Z2556⟩,Z3373⟩,⟨⟨Z1023,(R (R Z5070 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1960,Z5713,Z1960,Z1960⟩,⟨(R u100 Z2700 100),Z6578,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R (R Z5096 u20 20) u84 84),Z1079,Z1079⟩,⟨Z2044,Z5741,Z2044,Z2044⟩,⟨Z2770,Z6654,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z415 65),Z3878,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1339 u94 94),(R (R Z5190 u20 20) u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2241,(R (R Z5836 u63 63) u127 127),Z2241,Z2241⟩,⟨(R u57 Z2939 57),Z6896,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u28 Z562 28),Z4896,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u1 Z1675 1),Z5319,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2391 126),Z6030,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7504,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z828 1),Z5010,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1862 100),Z5473,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2611,Z6380,Z2611,Z2611⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1123 u94 94),(R (R Z5138 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2089 57),Z5762,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2807 126),Z6695,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z458,(R (R Z4762 u20 20) u84 84),Z458,Z458⟩,⟨(R Z1390 u92 92),Z5216,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u100 Z2273 100),(R (R Z5865 u63 63) u127 127),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u121 Z2956 121),Z6955,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z618,(R (R Z4915 u20 20) u84 84),Z618,Z618⟩,⟨(R Z1735 u36 36),Z5369,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2454,Z6094,Z2454,Z2454⟩,⟨(R u126 Z3207 126),Z7816,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z884,(R (R Z5035 u63 63) u127 127),Z884,Z884⟩,⟨(R (R Z1897 u5 5) u39 39),(R (R Z5507 u63 63) u127 127),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨Z2645,Z6444,Z2645,Z2645⟩,Z3521⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),Z3808,(R (R (R Z166 u3 3) u20 20) u36 36),(R (R (R Z166 u3 3) u20 20) u36 36)⟩,⟨Z1186,(R (R Z5155 u20 20) u84 84),Z1186,Z1186⟩,⟨Z2159,Z5786,Z2159,Z2159⟩,⟨(R u103 Z2857 103),Z6736,(R u103 Z2857 103),(R u103 Z2857 103)⟩⟩,⟨⟨Z485,(R (R Z4798 u63 63) u127 127),Z485,Z485⟩,⟨Z1461,Z5266,Z1461,Z1461⟩,⟨Z2310,Z5956,Z2310,Z2310⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7090,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z658,Z4941,Z658,Z658⟩,⟨Z1757,Z5403,Z1757,Z1757⟩,⟨(R u57 Z2518 57),Z6184,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3325⟩,⟨⟨(R Z916 u84 84),(R (R Z5056 u63 63) u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1931,(R (R Z5571 u63 63) u127 127),Z1931,Z1931⟩,⟨Z2668,Z6508,Z2668,Z2668⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3839,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u121 Z1268 121),(R (R Z5173 u20 20) u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2206,Z5808,Z2206,Z2206⟩,⟨Z2911,Z6855,Z2911,Z2911⟩⟩,⟨⟨Z522,(R (R Z4867 u63 63) u127 127),Z522,Z522⟩,⟨Z1553,Z5294,Z1553,Z1553⟩,⟨(R u62 Z2354 62),Z5998,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3071,Z7227,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z719 7),Z4962,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u103 Z1808 103),Z5429,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2572,Z6266,Z2572,Z2572⟩,Z3385⟩,⟨⟨(R Z1044 u5 5),(R (R Z5077 u20 20) u84 84),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1973,Z5717,Z1973,Z1973⟩,⟨(R u100 Z2709 100),Z6592,(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3719,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1093,(R (R Z5100 u20 20) u84 84),Z1093,Z1093⟩,⟨(R Z2054 u39 39),(R (R Z5746 u63 63) u127 127),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u62 Z2777 62),Z6664,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4747,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1347 28),Z5197,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2246,(R (R Z5842 u63 63) u127 127),Z2246,Z2246⟩,⟨(R u57 Z2944 57),Z6900,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u80 Z577 80),Z4901,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u65 Z1695 65),(R (R Z5326 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2401,Z6040,Z2401,Z2401⟩,⟨(R u62 Z3191 62),Z7514,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z843 65),Z5014,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1866 100),Z5481,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2619,Z6392,Z2619,Z2619⟩,Z3481⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1128 u94 94),(R (R Z5142 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2117 121),Z5769,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z2815 126),Z6705,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z470,(R (R Z4766 u20 20) u84 84),Z470,Z470⟩,⟨(R u28 Z1397 28),Z5225,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2280,(R (R Z5870 u63 63) u127 127),Z2280,Z2280⟩,⟨(R u121 Z2960 121),Z6990,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z625 u5 5),(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u100 Z1741 100),Z5378,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6116,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7850,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z895,Z5039,Z895,Z895⟩,⟨Z1902,Z5542,Z1902,Z1902⟩,⟨Z2655,Z6464,Z2655,Z2655⟩,Z3545⟩⟩,⟨⟨⟨Z265,Z3822,Z265,Z265⟩,⟨(R Z1206 u32 32),(R (R Z5159 u20 20) u84 84),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2175,(R (R Z5795 u63 63) u127 127),Z2175,Z2175⟩,⟨Z2881,Z6744,Z2881,Z2881⟩⟩,⟨⟨Z489,Z4804,Z489,Z489⟩,⟨Z1471,Z5271,Z1471,Z1471⟩,⟨Z2320,Z5966,Z2320,Z2320⟩,⟨(R u57 Z3021 57),Z7117,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z676 u16 16),Z4946,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R (R (R Z1787 u3 3) u36 36) u39 39),Z5410,(R (R (R Z1787 u3 3) u36 36) u39 39),(R (R (R Z1787 u3 3) u36 36) u39 39)⟩,⟨(R u121 Z2538 121),Z6208,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3337⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R (R Z5062 u20 20) u84 84),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1945,Z5581,Z1945,Z1945⟩,⟨(R (R Z2690 u20 20) u36 36),Z6516,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3611⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3859,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1276 121),(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2219,(R (R Z5816 u63 63) u127 127),Z2219,Z2219⟩,⟨Z2922,Z6878,Z2922,Z2922⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z4874,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R Z1579 u63 63),Z5301,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2362 62),Z6008,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R Z3092 u64 64),Z7258,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4972,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1850 100),Z5456,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2582,Z6276,Z2582,Z2582⟩,Z3412⟩,⟨⟨Z1054,(R (R Z5081 u20 20) u84 84),Z1054,Z1054⟩,⟨(R u103 (R u71 Z2007 71) 103),Z5726,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨Z2729,Z6620,Z2729,Z2729⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R Z5086 u20 20) u84 84),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u103 (R u71 Z2018 71) 103),Z5732,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨Z2741,Z6636,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z340 7),Z3866,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1291 28),(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2233,(R (R Z5827 u63 63) u127 127),Z2233,Z2233⟩,⟨Z2928,Z6888,Z2928,Z2928⟩⟩,⟨⟨Z546,(R (R Z4882 u63 63) u127 127),Z546,Z546⟩,⟨(R u96 (R u80 Z1642 80) 96),Z5307,(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u126 Z2377 126),Z6018,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R Z3121 u92 92),Z7266,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u80 (R (R Z806 u72 72) u79 79) 80),(R (R Z4978 u63 63) u127 127),(R u80 (R (R Z806 u72 72) u79 79) 80),(R u80 (R (R Z806 u72 72) u79 79) 80)⟩,⟨(R u100 Z1855 100),Z5464,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2593,Z6352,Z2593,Z2593⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,(R (R Z5107 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u103 (R u100 Z2062 100) 103),(R (R Z5752 u63 63) u127 127),(R u103 (R u100 Z2062 100) 103),(R u103 (R u100 Z2062 100) 103)⟩,⟨(R u62 Z2787 62),Z6680,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z436,(R (R Z4753 u20 20) u84 84),Z436,Z436⟩,⟨Z1381,Z5204,Z1381,Z1381⟩,⟨Z2255,Z5855,Z2255,Z2255⟩,⟨(R u121 Z2949 121),Z6909,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 Z590 80),(R (R Z4906 u20 20) u84 84),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1712,Z5337,Z1712,Z1712⟩,⟨(R (R Z2425 u39 39) u63 63),Z6060,(R (R Z2425 u39 39) u63 63),(R (R Z2425 u39 39) u63 63)⟩,⟨(R u126 Z3197 126),Z7598,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z853 65),Z5019,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z5490,Z1871,Z1871⟩,⟨Z2629,Z6408,Z2629,Z2629⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3795,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),(R (R Z5148 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z5774,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2826,Z6719,Z2826,Z2826⟩⟩,⟨⟨Z478,Z4775,Z478,Z478⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R Z5234 u63 63) u127 127),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R u100 Z2286 100),Z5902,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z2965,Z7052,Z2965,Z2965⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4931,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u100 Z1750 100),Z5388,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u80 Z2489 80),Z6144,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3318⟩,⟨⟨Z909,(R (R Z5046 u63 63) u127 127),Z909,Z909⟩,⟨(R u103 Z1911 103),Z5552,(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨Z2661,Z6484,Z2661,Z2661⟩,Z3566⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3828,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1235,(R (R (R (R Z5164 u20 20) u63 63) u84 84) u127 127),Z1235,Z1235⟩,⟨Z2187,(R (R Z5801 u63 63) u127 127),Z2187,Z2187⟩,⟨Z2890,Z6759,Z2890,Z2890⟩⟩,⟨⟨Z500,Z4855,Z500,Z500⟩,⟨(R Z1498 u94 94),Z5283,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2342,Z5980,Z2342,Z2342⟩,⟨(R u121 Z3046 121),Z7203,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4951 u63 63) u127 127),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u103 (R u100 Z1792 100) 103),(R (R Z5416 u63 63) u127 127),(R u103 (R u100 Z1792 100) 103),(R u103 (R u100 Z1792 100) 103)⟩,⟨(R u121 Z2548 121),Z6232,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3357⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5067 u20 20) u84 84),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1954,Z5709,Z1954,Z1954⟩,⟨(R u100 Z2695 100),Z6532,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3707,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1076,(R (R Z5092 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u103 (R u71 Z2023 71) 103),(R (R Z5737 u63 63) u127 127),(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨Z2764,Z6648,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z389 1),Z3875,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1313,(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127),Z1313,Z1313⟩,⟨Z2238,Z5832,Z2238,Z2238⟩,⟨(R u57 Z2935 57),Z6893,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z555,(R (R Z4888 u63 63) u127 127),Z555,Z555⟩,⟨(R u1 Z1663 1),(R (R Z5311 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2386 126),Z6026,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7287,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z823 1),Z5006,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1859 100),Z5469,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2607,Z6370,Z2607,Z2607⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1114,(R (R Z5111 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u100 Z2073 100),Z5759,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u126 Z2800 126),Z6688,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z452,(R (R Z4759 u20 20) u84 84),Z452,Z452⟩,⟨Z1387,Z5211,Z1387,Z1387⟩,⟨(R u100 Z2270 100),(R (R Z5861 u63 63) u127 127),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u121 Z2953 121),Z6926,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z609,(R (R Z4912 u20 20) u84 84),Z609,Z609⟩,⟨Z1730,Z5365,Z1730,Z1730⟩,⟨(R u103 Z2429 103),Z6084,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u126 Z3202 126),Z7641,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z864,(R (R Z5028 u63 63) u127 127),Z864,Z864⟩,⟨Z1888,Z5501,Z1888,Z1888⟩,⟨Z2634,Z6428,Z2634,Z2634⟩,Z3506⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3803,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨(R u7 Z1148 7),(R (R Z5152 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2145,(R (R Z5782 u63 63) u127 127),Z2145,Z2145⟩,⟨(R (R Z2851 u39 39) u63 63),Z6726,(R (R Z2851 u39 39) u63 63),(R (R Z2851 u39 39) u63 63)⟩⟩,⟨⟨Z482,(R (R Z4783 u63 63) u127 127),Z482,Z482⟩,⟨Z1455,Z5262,Z1455,Z1455⟩,⟨Z2299,Z5935,Z2299,Z2299⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7083,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4935,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u100 Z1754 100),(R (R Z5396 u63 63) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2507,Z6168,Z2507,Z2507⟩,Z3322⟩,⟨⟨(R Z913 u84 84),(R (R Z5053 u63 63) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1925,(R (R Z5565 u63 63) u127 127),Z1925,Z1925⟩,⟨Z2665,Z6502,Z2665,Z2665⟩,Z3581⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3833,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u57 Z1250 57),(R (R Z5169 u20 20) u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2196,Z5805,Z2196,Z2196⟩,⟨(R Z2900 u64 64),Z6795,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R Z517 u3 3),Z4861,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R u62 Z1518 62),Z5290,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2347,Z5988,Z2347,Z2347⟩,⟨(R u121 Z3059 121),Z7218,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 Z691 80),Z4957,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u103 (R u100 Z1797 100) 103),Z5423,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨Z2560,Z6252,Z2560,Z2560⟩,Z3375⟩,⟨⟨Z1027,(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127),Z1027,Z1027⟩,⟨Z1963,Z5714,Z1963,Z1963⟩,⟨Z2703,Z6580,Z2703,Z2703⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1081,(R (R Z5097 u20 20) u84 84),Z1081,Z1081⟩,⟨Z2050,(R (R Z5742 u63 63) u127 127),Z2050,Z2050⟩,⟨Z2771,Z6656,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z418 65),Z3879,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R (R (R Z5191 u20 20) u63 63) u84 84) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2242,(R (R Z5837 u63 63) u127 127),Z2242,Z2242⟩,⟨(R u57 Z2940 57),Z6897,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u28 Z566 28),Z4898,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u65 Z1689 65),Z5322,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2393 126),Z6031,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7506,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5011 u63 63) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u100 Z1863 100),Z5476,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2612,Z6382,Z2612,Z2612⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1124 u94 94),(R (R Z5139 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2095 57),Z5764,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z2809 126),Z6697,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z459,(R (R Z4763 u20 20) u84 84),Z459,Z459⟩,⟨(R Z1391 u92 92),Z5218,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u100 Z2276 100),(R (R Z5867 u63 63) u127 127),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u121 Z2957 121),Z6956,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z620 u5 5),(R (R Z4916 u20 20) u84 84),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R Z1736 u36 36),Z5371,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2456,Z6100,Z2456,Z2456⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7833,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R Z885 u20 20),Z5036,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u103 Z1898 103),(R (R Z5508 u63 63) u127 127),(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨Z2646,Z6448,Z2646,Z2646⟩,Z3524⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3809,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1198,(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127),Z1198,Z1198⟩,⟨Z2161,(R (R Z5787 u63 63) u127 127),Z2161,Z2161⟩,⟨(R u103 Z2863 103),Z6737,(R u103 Z2863 103),(R u103 Z2863 103)⟩⟩,⟨⟨Z486,Z4799,Z486,Z486⟩,⟨Z1464,(R (R Z5267 u63 63) u127 127),Z1464,Z1464⟩,⟨Z2313,Z5960,Z2313,Z2313⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7092,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z660,Z4942,Z660,Z660⟩,⟨Z1758,Z5404,Z1758,Z1758⟩,⟨(R u57 Z2524 57),Z6188,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3326⟩,⟨⟨Z917,(R (R Z5057 u20 20) u84 84),Z917,Z917⟩,⟨Z1936,Z5577,Z1936,Z1936⟩,⟨Z2671,Z6510,Z2671,Z2671⟩,Z3594⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3840,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 Z1270 121),(R (R Z5174 u20 20) u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,(R (R Z5810 u63 63) u127 127),Z2207,Z2207⟩,⟨Z2916,Z6857,Z2916,Z2916⟩⟩,⟨⟨Z523,Z4869,Z523,Z523⟩,⟨(R Z1574 u32 32),(R (R Z5297 u63 63) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u62 Z2356 62),Z6002,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u28 Z3080 28),Z7234,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u7 Z720 7),Z4964,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1846 100),(R (R Z5430 u63 63) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2576,Z6268,Z2576,Z2576⟩,Z3386⟩,⟨⟨(R Z1046 u5 5),(R (R Z5078 u20 20) u84 84),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1974,Z5721,Z1974,Z1974⟩,⟨(R Z2714 u84 84),Z6596,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3729,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1098,(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127),Z1098,Z1098⟩,⟨(R (R Z2055 u36 36) u39 39),Z5747,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨(R u62 Z2780 62),Z6668,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4749,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1349 28),Z5198,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2248,(R (R Z5846 u63 63) u127 127),Z2248,Z2248⟩,⟨(R u57 Z2945 57),Z6903,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u80 Z579 80),(R (R Z4902 u63 63) u127 127),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u65 Z1700 65),Z5331,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2402,Z6047,Z2402,Z2402⟩,⟨(R u62 Z3192 62),Z7516,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z845 65),Z5015,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1867 100),Z5483,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2620,Z6394,Z2620,Z2620⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),(R (R Z5144 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z5770,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z2816 126),Z6708,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z472,(R (R (R (R Z4767 u20 20) u63 63) u84 84) u127 127),Z472,Z472⟩,⟨(R u28 Z1398 28),Z5230,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u100 Z2282 100),(R (R Z5871 u63 63) u127 127),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u121 Z2961 121),Z7042,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z631,Z4921,Z631,Z631⟩,⟨Z1743,Z5380,Z1743,Z1743⟩,⟨(R (R Z2478 u16 16) u64 64),Z6120,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨(R u126 Z3304 126),Z7851,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z897,Z5040,Z897,Z897⟩,⟨Z1903,Z5544,Z1903,Z1903⟩,⟨Z2657,Z6468,Z2657,Z2657⟩,Z3546⟩⟩,⟨⟨⟨Z267,Z3823,Z267,Z267⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5160 u20 20) u84 84),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2177,Z5796,Z2177,Z2177⟩,⟨Z2882,Z6747,Z2882,Z2882⟩⟩,⟨⟨Z490,Z4805,Z490,Z490⟩,⟨Z1487,Z5273,Z1487,Z1487⟩,⟨Z2325,Z5968,Z2325,Z2325⟩,⟨(R u57 Z3022 57),Z7146,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z677,Z4947,Z677,Z677⟩,⟨(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R Z5411 u63 63) u127 127),(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R (R Z1788 u3 3) u36 36) u39 39)⟩,⟨(R u121 Z2541 121),Z6212,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3351⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R (R Z5063 u20 20) u84 84),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1948,(R (R Z5583 u63 63) u127 127),Z1948,Z1948⟩,⟨(R (R Z2691 u20 20) u36 36),Z6518,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3613⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3860,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u121 Z1277 121),(R (R Z5178 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2222,Z5817,Z2222,Z2222⟩,⟨Z2923,Z6882,Z2923,Z2923⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z4875 u63 63) u127 127),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u96 Z1580 96),(R (R Z5302 u63 63) u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u62 Z2364 62),Z6010,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3114,Z7260,Z3114,Z3114⟩⟩,⟨⟨(R u96 (R u80 Z796 80) 96),Z4974,(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨(R u100 Z1851 100),Z5458,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2584,Z6280,Z2584,Z2584⟩,Z3417⟩,⟨⟨Z1056,(R (R Z5082 u20 20) u84 84),Z1056,Z1056⟩,⟨(R u103 (R u71 Z2010 71) 103),Z5728,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨Z2732,Z6622,Z2732,Z2732⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1073 u69 69) u87 87),(R (R (R (R Z5087 u20 20) u63 63) u84 84) u127 127),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u103 (R u71 Z2019 71) 103),Z5734,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨Z2743,Z6638,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z341 7),Z3868,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1299 28),(R (R Z5183 u20 20) u84 84),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2235,Z5828,Z2235,Z2235⟩,⟨Z2929,Z6889,Z2929,Z2929⟩⟩,⟨⟨Z548,Z4883,Z548,Z548⟩,⟨(R u96 (R u80 Z1652 80) 96),Z5308,(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨(R u126 Z2380 126),Z6020,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R Z3123 u92 92),Z7267,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z811,Z5002,Z811,Z811⟩,⟨(R u100 Z1856 100),Z5465,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2599,Z6356,Z2599,Z2599⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1106,(R (R Z5108 u20 20) u84 84),Z1106,Z1106⟩,⟨(R u100 Z2067 100),Z5754,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u62 Z2789 62),Z6682,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z440,(R (R Z4754 u20 20) u84 84),Z440,Z440⟩,⟨Z1384,Z5206,Z1384,Z1384⟩,⟨Z2258,(R (R Z5856 u63 63) u127 127),Z2258,Z2258⟩,⟨(R u121 Z2950 121),Z6911,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4907 u20 20) u84 84),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1717,Z5338,Z1717,Z1717⟩,⟨(R (R Z2426 u39 39) u63 63),Z6068,(R (R Z2426 u39 39) u63 63),(R (R Z2426 u39 39) u63 63)⟩,⟨(R u126 Z3198 126),Z7602,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5020 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1876,(R (R Z5493 u63 63) u127 127),Z1876,Z1876⟩,⟨Z2630,Z6416,Z2630,Z2630⟩,Z3501⟩⟩,⟨⟨⟨Z87,Z3799,Z87,Z87⟩,⟨(R u7 Z1143 7),(R (R Z5149 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),(R (R Z5778 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2846 u39 39) u63 63),Z6720,(R (R Z2846 u39 39) u63 63),(R (R Z2846 u39 39) u63 63)⟩⟩,⟨⟨Z479,Z4780,Z479,Z479⟩,⟨Z1447,Z5258,Z1447,Z1447⟩,⟨(R u100 Z2288 100),Z5906,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7054,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4932,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u100 Z1751 100),(R (R Z5389 u63 63) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u80 Z2493 80),Z6148,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3319⟩,⟨⟨Z910,Z5048,Z910,Z910⟩,⟨Z1914,Z5557,Z1914,Z1914⟩,⟨Z2662,Z6488,Z2662,Z2662⟩,Z3568⟩⟩,⟨⟨⟨Z291,Z3829,Z291,Z291⟩,⟨(R u57 Z1239 57),(R (R Z5165 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2188,Z5802,Z2188,Z2188⟩,⟨Z2891,Z6760,Z2891,Z2891⟩⟩,⟨⟨Z503,Z4857,Z503,Z503⟩,⟨(R u62 Z1507 62),(R (R Z5284 u63 63) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2344,Z5982,Z2344,Z2344⟩,⟨(R u121 Z3047 121),Z7204,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z683,Z4952,Z683,Z683⟩,⟨(R u100 Z1793 100),(R (R Z5417 u63 63) u127 127),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u121 Z2550 121),Z6240,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3359⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5068 u20 20) u84 84),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1955,Z5710,Z1955,Z1955⟩,⟨Z2697,Z6574,Z2697,Z2697⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3708,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1077,(R (R Z5093 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u103 Z2024 103),Z5739,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2766,Z6650,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z392 1),Z3876,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5187 u20 20) u84 84),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2239,Z5833,Z2239,Z2239⟩,⟨(R u57 Z2936 57),Z6894,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u28 Z556 28),Z4892,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u1 Z1666 1),(R (R Z5312 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2388 126),Z6028,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7392,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z825 1),Z5008,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1860 100),Z5471,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2608,Z6374,Z2608,Z2608⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1115,(R (R Z5112 u20 20) u84 84),Z1115,Z1115⟩,⟨Z2083,(R (R Z5760 u63 63) u127 127),Z2083,Z2083⟩,⟨(R u126 Z2803 126),Z6692,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z453,(R (R Z4760 u20 20) u84 84),Z453,Z453⟩,⟨(R Z1388 u92 92),Z5212,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2271,(R (R Z5862 u63 63) u127 127),Z2271,Z2271⟩,⟨(R u121 Z2954 121),Z6953,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z612,(R (R Z4913 u20 20) u84 84),Z612,Z612⟩,⟨Z1732,Z5366,Z1732,Z1732⟩,⟨(R u103 Z2438 103),Z6086,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u126 Z3204 126),Z7683,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z869,Z5029,Z869,Z869⟩,⟨(R (R Z1893 u5 5) u39 39),(R (R Z5502 u63 63) u127 127),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨Z2635,Z6432,Z2635,Z2635⟩,Z3517⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z3805,(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R u7 Z1149 7),(R (R Z5153 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2154,Z5783,Z2154,Z2154⟩,⟨Z2852,Z6731,Z2852,Z2852⟩⟩,⟨⟨Z483,Z4795,Z483,Z483⟩,⟨Z1458,Z5264,Z1458,Z1458⟩,⟨Z2304,Z5942,Z2304,Z2304⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7084,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z652,(R (R Z4936 u63 63) u127 127),Z652,Z652⟩,⟨Z1755,Z5401,Z1755,Z1755⟩,⟨(R u57 Z2509 57),Z6172,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3323⟩,⟨⟨(R Z914 u84 84),Z5054,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1927,Z5566,Z1927,Z1927⟩,⟨Z2666,Z6504,Z2666,Z2666⟩,Z3585⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z3835,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u57 Z1251 57),(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2198,(R (R Z5806 u63 63) u127 127),Z2198,Z2198⟩,⟨(R Z2904 u64 64),Z6809,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R Z518 u3 3),Z4864,(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u62 Z1519 62),(R (R Z5291 u63 63) u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2348,Z5994,Z2348,Z2348⟩,⟨(R u121 Z3060 121),Z7224,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z703 u94 94),Z4959,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1799 100),Z5426,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2561,Z6260,Z2561,Z2561⟩,Z3382⟩,⟨⟨Z1030,(R (R Z5073 u20 20) u84 84),Z1030,Z1030⟩,⟨Z1971,Z5715,Z1971,Z1971⟩,⟨(R u100 Z2704 100),Z6584,(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,(R (R Z5098 u20 20) u84 84),Z1082,Z1082⟩,⟨(R (R Z2052 u36 36) u39 39),Z5743,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨Z2772,Z6658,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z421 65),Z3881,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127),Z1341,Z1341⟩,⟨Z2243,Z5838,Z2243,Z2243⟩,⟨(R u57 Z2942 57),Z6898,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u80 Z573 80),Z4899,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u65 Z1692 65),Z5323,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2394 126),Z6032,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u62 Z3181 62),Z7507,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z833,Z5012,Z833,Z833⟩,⟨(R u100 Z1864 100),Z5479,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2613,Z6386,Z2613,Z2613⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3775,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1126 u94 94),(R (R Z5140 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2112 121),(R (R Z5767 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z2812 126),Z6698,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z461,(R (R Z4764 u20 20) u84 84),Z461,Z461⟩,⟨(R Z1392 u92 92),Z5220,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u100 Z2277 100),(R (R Z5868 u63 63) u127 127),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u121 Z2958 121),Z6957,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z621 u5 5),(R (R Z4918 u20 20) u84 84),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u100 Z1739 100),(R (R Z5372 u63 63) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2459,Z6104,Z2459,Z2459⟩,⟨(R u126 Z3301 126),Z7843,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z887 u20 20),Z5037,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u103 Z1899 103),Z5540,(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨Z2649,Z6452,Z2649,Z2649⟩,Z3531⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),Z3818,(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5157 u20 20) u84 84),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2162,(R (R Z5788 u63 63) u127 127),Z2162,Z2162⟩,⟨(R (R Z2873 u87 87) u127 127),Z6739,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨Z487,Z4802,Z487,Z487⟩,⟨Z1469,Z5268,Z1469,Z1469⟩,⟨Z2316,Z5962,Z2316,Z2316⟩,⟨Z3018,Z7107,Z3018,Z3018⟩⟩,⟨⟨Z669,Z4943,Z669,Z669⟩,⟨Z1763,Z5406,Z1763,Z1763⟩,⟨(R u57 Z2525 57),Z6192,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3328⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R (R Z5058 u20 20) u84 84),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1937,Z5578,Z1937,Z1937⟩,⟨Z2677,Z6512,Z2677,Z2677⟩,Z3608⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3854,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1271 121),(R (R Z5175 u20 20) u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,(R (R Z5813 u63 63) u127 127),Z2210,Z2210⟩,⟨Z2917,Z6858,Z2917,Z2917⟩⟩,⟨⟨Z529,Z4870,Z529,Z529⟩,⟨(R (R Z1577 u32 32) u63 63),Z5299,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u62 Z2358 62),Z6004,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u28 Z3081 28),Z7244,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4965 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1847 100),Z5454,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2579,Z6270,Z2579,Z2579⟩,Z3388⟩,⟨⟨(R Z1047 u5 5),(R (R Z5079 u20 20) u84 84),(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z1975,(R (R Z5724 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2719,Z6600,Z2719,Z2719⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨Z35,Z3733,Z35,Z35⟩,⟨Z1101,(R (R Z5104 u20 20) u84 84),Z1101,Z1101⟩,⟨(R u103 (R u100 Z2057 100) 103),Z5748,(R u103 (R u100 Z2057 100) 103),(R u103 (R u100 Z2057 100) 103)⟩,⟨(R u62 Z2781 62),Z6670,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4750 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,Z5201,Z1358,Z1358⟩,⟨Z2249,(R (R Z5849 u63 63) u127 127),Z2249,Z2249⟩,⟨(R u57 Z2946 57),Z6905,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z581,(R (R Z4903 u63 63) u127 127),Z581,Z581⟩,⟨(R u65 Z1703 65),Z5333,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2405,Z6048,Z2405,Z2405⟩,⟨(R u62 Z3193 62),Z7517,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u65 Z847 65),Z5016,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1868 100),Z5484,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2621,Z6395,Z2621,Z2621⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3782,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),(R (R Z5145 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2121 121),Z5771,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z2818 126),Z6712,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z473,Z4769,Z473,Z473⟩,⟨(R u28 Z1404 28),Z5231,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u100 Z2283 100),(R (R Z5872 u63 63) u127 127),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u121 Z2962 121),Z7044,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z632,Z4922,Z632,Z632⟩,⟨Z1744,(R (R Z5381 u63 63) u127 127),Z1744,Z1744⟩,⟨(R (R Z2480 u16 16) u64 64),Z6124,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨Z899,(R (R Z5041 u63 63) u127 127),Z899,Z899⟩,⟨Z1905,Z5547,Z1905,Z1905⟩,⟨Z2658,Z6472,Z2658,Z2658⟩,Z3547⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3824,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z5161 u20 20) u84 84),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2183,Z5798,Z2183,Z2183⟩,⟨Z2884,Z6752,Z2884,Z2884⟩⟩,⟨⟨Z491,Z4806,Z491,Z491⟩,⟨(R Z1495 u94 94),Z5274,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2330,Z5974,Z2330,Z2330⟩,⟨(R u57 Z3032 57),Z7147,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z678 u16 16),Z4948,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R (R Z1789 u3 3) u36 36),Z5412,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨(R u121 Z2542 121),Z6216,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3352⟩,⟨⟨(R Z943 u3 3),(R (R Z5064 u20 20) u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1949,Z5584,Z1949,Z1949⟩,⟨(R (R Z2692 u20 20) u36 36),Z6520,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z3620⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3861,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),(R (R Z5179 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z5819,Z2224,Z2224⟩,⟨Z2925,Z6884,Z2925,Z2925⟩⟩,⟨⟨(R Z543 u67 67),Z4879,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z5303,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R u62 Z2365 62),Z6012,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3118,Z7262,Z3118,Z3118⟩⟩,⟨⟨(R u80 Z797 80),Z4975,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u100 Z1852 100),Z5459,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2585,Z6284,Z2585,Z2585⟩,Z3422⟩,⟨⟨Z1058,(R (R Z5083 u20 20) u84 84),Z1058,Z1058⟩,⟨(R u103 (R u71 Z2012 71) 103),Z5729,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨Z2735,Z6628,Z2735,Z2735⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3691,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1074 u69 69),(R (R Z5088 u20 20) u84 84),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u103 (R u71 Z2021 71) 103),Z5735,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨Z2744,Z6644,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z344 7),Z3873,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1300 28),(R (R Z5184 u20 20) u84 84),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2236,Z5829,Z2236,Z2236⟩,⟨Z2930,Z6890,Z2930,Z2930⟩⟩,⟨⟨(R u28 Z549 28),Z4885,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R (R Z5309 u63 63) u127 127),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u126 Z2382 126),Z6022,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3124,Z7278,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z814 1),Z5004,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1857 100),Z5466,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2602,Z6360,Z2602,Z2602⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3752,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,(R (R Z5109 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u100 Z2068 100),Z5757,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u62 Z2790 62),Z6684,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z447,(R (R Z4757 u20 20) u84 84),Z447,Z447⟩,⟨Z1385,(R (R Z5207 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2261,Z5857,Z2261,Z2261⟩,⟨(R u121 Z2951 121),Z6912,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z599,(R (R Z4910 u20 20) u84 84),Z599,Z599⟩,⟨Z1720,(R (R Z5339 u63 63) u127 127),Z1720,Z1720⟩,⟨(R (R Z2427 u39 39) u63 63),Z6076,(R (R Z2427 u39 39) u63 63),(R (R Z2427 u39 39) u63 63)⟩,⟨(R u126 Z3200 126),Z7635,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z856 65),Z5022,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1877,(R (R Z5498 u63 63) u127 127),Z1877,Z1877⟩,⟨Z2632,Z6420,Z2632,Z2632⟩,Z3503⟩⟩,⟨⟨⟨Z141,Z3800,Z141,Z141⟩,⟨(R u7 Z1145 7),(R (R Z5150 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2131,Z5779,Z2131,Z2131⟩,⟨(R (R Z2849 u39 39) u63 63),Z6723,(R (R Z2849 u39 39) u63 63),(R (R Z2849 u39 39) u63 63)⟩⟩,⟨⟨Z480,Z4781,Z480,Z480⟩,⟨Z1449,Z5260,Z1449,Z1449⟩,⟨Z2291,Z5918,Z2291,Z2291⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7065,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4933,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u100 Z1752 100),Z5393,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u80 Z2498 80),Z6152,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3320⟩,⟨⟨(R Z911 u84 84),(R (R Z5050 u63 63) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1922 u69 69),(R (R Z5558 u63 63) u127 127),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2663,Z6492,Z2663,Z2663⟩,Z3569⟩⟩,⟨⟨⟨Z292,Z3830,Z292,Z292⟩,⟨(R u57 Z1242 57),(R (R Z5166 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z5803,Z2189,Z2189⟩,⟨Z2897,Z6763,Z2897,Z2897⟩⟩,⟨⟨(R Z514 u3 3),(R (R Z4858 u63 63) u127 127),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u62 Z1509 62),Z5288,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2345,Z5984,Z2345,Z2345⟩,⟨(R u121 Z3048 121),Z7212,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z685,Z4955,Z685,Z685⟩,⟨(R u100 Z1794 100),Z5420,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 Z2551 121),Z6244,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3372⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5069 u20 20) u84 84),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1957,Z5711,Z1957,Z1957⟩,⟨(R u100 Z2698 100),Z6576,(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1078,(R (R Z5095 u20 20) u84 84),Z1078,Z1078⟩,⟨Z2030,Z5740,Z2030,Z2030⟩,⟨Z2767,Z6652,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z398 1),Z3877,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R (R (R Z5189 u20 20) u63 63) u84 84) u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2240,(R (R Z5834 u63 63) u127 127),Z2240,Z2240⟩,⟨(R u57 Z2938 57),Z6895,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4893 u63 63) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u1 Z1672 1),Z5313,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2390 126),Z6029,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7498,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z827 1),Z5009,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1861 100),(R (R Z5472 u63 63) u127 127),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2610,Z6376,Z2610,Z2610⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1118,(R (R (R (R Z5114 u20 20) u63 63) u84 84) u127 127),Z1118,Z1118⟩,⟨(R u57 Z2086 57),Z5761,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2806 126),Z6694,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z456,(R (R Z4761 u20 20) u84 84),Z456,Z456⟩,⟨(R Z1389 u92 92),Z5215,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2272,Z5863,Z2272,Z2272⟩,⟨(R u121 Z2955 121),Z6954,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z615,(R (R Z4914 u20 20) u84 84),Z615,Z615⟩,⟨(R Z1734 u36 36),Z5367,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6092,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨(R u126 Z3205 126),Z7731,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z882,Z5034,Z882,Z882⟩,⟨(R (R Z1894 u5 5) u39 39),(R (R Z5505 u63 63) u127 127),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨Z2643,Z6440,Z2643,Z2643⟩,Z3519⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),Z3806,(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨Z1182,(R (R Z5154 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2157,(R (R Z5785 u63 63) u127 127),Z2157,Z2157⟩,⟨(R u103 Z2854 103),Z6734,(R u103 Z2854 103),(R u103 Z2854 103)⟩⟩,⟨⟨Z484,Z4797,Z484,Z484⟩,⟨Z1459,Z5265,Z1459,Z1459⟩,⟨Z2308,Z5954,Z2308,Z2308⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7089,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z657,Z4938,Z657,Z657⟩,⟨Z1756,(R (R Z5402 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u57 Z2512 57),Z6180,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3324⟩,⟨⟨Z915,(R (R Z5055 u63 63) u127 127),Z915,Z915⟩,⟨Z1928,Z5570,Z1928,Z1928⟩,⟨Z2667,Z6506,Z2667,Z2667⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z3837,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 Z1265 121),(R (R Z5172 u20 20) u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2200,Z5807,Z2200,Z2200⟩,⟨Z2910,Z6818,Z2910,Z2910⟩⟩,⟨⟨(R Z519 u3 3),Z4866,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u62 Z1520 62),Z5292,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2351 62),Z5996,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R Z3069 u127 127),Z7226,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4960,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1805,Z5427,Z1805,Z1805⟩,⟨Z2563,Z6264,Z2563,Z2563⟩,Z3384⟩,⟨⟨Z1032,(R (R Z5074 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1972,(R (R Z5716 u63 63) u127 127),Z1972,Z1972⟩,⟨(R u100 Z2706 100),Z6588,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3718,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,(R (R Z5099 u20 20) u84 84),Z1088,Z1088⟩,⟨(R (R Z2053 u36 36) u39 39),Z5744,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨(R u62 Z2774 62),Z6660,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4733 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1346 28),Z5194,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2245,Z5839,Z2245,Z2245⟩,⟨(R u57 Z2943 57),Z6899,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z574,(R (R Z4900 u63 63) u127 127),Z574,Z574⟩,⟨(R u65 Z1694 65),Z5325,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2396,Z6036,Z2396,Z2396⟩,⟨(R u62 Z3182 62),Z7510,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z840 65),Z5013,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1865 100),(R (R Z5480 u63 63) u127 127),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2616,Z6387,Z2616,Z2616⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1127 u94 94),(R (R Z5141 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2115 121),Z5768,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z2813 126),Z6704,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z469,(R (R Z4765 u20 20) u84 84),Z469,Z469⟩,⟨Z1393,(R (R Z5221 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u100 Z2279 100),Z5869,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u121 Z2959 121),Z6980,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z624 u5 5),(R (R Z4919 u20 20) u84 84),(R Z624 u5 5),(R Z624 u5 5)⟩,⟨(R u100 Z1740 100),Z5376,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2475 u64 64),Z6108,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R u126 Z3302 126),Z7849,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z888 u20 20),Z5038,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u103 Z1900 103),(R (R Z5541 u63 63) u127 127),(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨Z2652,Z6460,Z2652,Z2652⟩,Z3534⟩⟩,⟨⟨⟨Z247,Z3820,Z247,Z247⟩,⟨(R Z1205 u20 20),(R (R Z5158 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2167,Z5793,Z2167,Z2167⟩,⟨Z2878,Z6743,Z2878,Z2878⟩⟩,⟨⟨Z488,Z4803,Z488,Z488⟩,⟨Z1470,Z5270,Z1470,Z1470⟩,⟨Z2318,Z5964,Z2318,Z2318⟩,⟨(R u57 Z3020 57),Z7113,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z675 u16 16),Z4945,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1765,(R (R Z5407 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u121 Z2535 121),Z6200,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3335⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R (R Z5059 u20 20) u84 84),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1942,(R (R Z5580 u63 63) u127 127),Z1942,Z1942⟩,⟨(R (R Z2689 u20 20) u36 36),Z6514,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3610⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3858,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1274 121),(R (R Z5176 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2212,(R (R Z5815 u63 63) u127 127),Z2212,Z2212⟩,⟨Z2921,Z6869,Z2921,Z2921⟩⟩,⟨⟨Z535,Z4872,Z535,Z535⟩,⟨(R (R Z1578 u32 32) u63 63),Z5300,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u62 Z2360 62),Z6006,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u28 Z3091 28),Z7257,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u7 Z723 7),Z4969,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1848 100),Z5455,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2581,Z6272,Z2581,Z2581⟩,Z3390⟩,⟨⟨(R Z1049 u5 5),(R (R Z5080 u20 20) u84 84),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z1976,Z5725,Z1976,Z1976⟩,⟨Z2723,Z6610,Z2723,Z2723⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3735,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1102,(R (R Z5105 u20 20) u84 84),Z1102,Z1102⟩,⟨(R u103 Z2059 103),(R (R Z5749 u63 63) u127 127),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u62 Z2783 62),Z6672,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4751 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1378,Z5202,Z1378,Z1378⟩,⟨Z2252,(R (R Z5851 u63 63) u127 127),Z2252,Z2252⟩,⟨(R u57 Z2947 57),Z6906,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 Z583 80),(R (R Z4904 u20 20) u84 84),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u65 Z1704 65),Z5335,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2408,Z6052,Z2408,Z2408⟩,⟨(R (R u62 Z3194 62) u64 64),Z7520,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z5017,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1869 100),Z5486,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2623,Z6400,Z2623,Z2623⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),(R (R Z5146 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2123 121),Z5772,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2821,Z6713,Z2821,Z2821⟩⟩,⟨⟨Z476,Z4773,Z476,Z476⟩,⟨(R u28 Z1410 28),Z5232,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2284,Z5883,Z2284,Z2284⟩,⟨(R u121 Z2963 121),Z7048,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z635,Z4926,Z635,Z635⟩,⟨Z1746,Z5383,Z1746,Z1746⟩,⟨(R u80 Z2484 80),Z6128,(R u80 Z2484 80),(R u80 Z2484 80)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z907,Z5042,Z907,Z907⟩,⟨(R u103 Z1908 103),Z5549,(R u103 Z1908 103),(R u103 Z1908 103)⟩,⟨Z2659,Z6476,Z2659,Z2659⟩,Z3550⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3825,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u96 Z1223 96),(R (R Z5162 u20 20) u84 84),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2185,Z5799,Z2185,Z2185⟩,⟨Z2885,Z6755,Z2885,Z2885⟩⟩,⟨⟨Z492,Z4811,Z492,Z492⟩,⟨(R Z1496 u94 94),(R (R Z5276 u63 63) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2334,Z5976,Z2334,Z2334⟩,⟨(R u57 Z3033 57),Z7158,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 Z679 80),Z4949,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R (R Z1790 u3 3) u36 36) u39 39),(R (R Z5414 u63 63) u127 127),(R (R (R Z1790 u3 3) u36 36) u39 39),(R (R (R Z1790 u3 3) u36 36) u39 39)⟩,⟨(R u121 Z2544 121),Z6224,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3353⟩,⟨⟨Z958,(R (R Z5065 u20 20) u84 84),Z958,Z958⟩,⟨Z1950,(R (R Z5585 u63 63) u127 127),Z1950,Z1950⟩,⟨Z2693,Z6524,Z2693,Z2693⟩,Z3633⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3862,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),(R (R Z5180 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2228,Z5821,Z2228,Z2228⟩,⟨Z2926,Z6885,Z2926,Z2926⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z4880,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5304,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u62 Z2367 62),Z6014,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R Z3119 u92 92),Z7263,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u96 (R u80 Z800 80) 96),Z4976,(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨(R u100 Z1853 100),Z5460,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2586,Z6288,Z2586,Z2586⟩,Z3424⟩,⟨⟨Z1067,(R (R Z5084 u20 20) u84 84),Z1067,Z1067⟩,⟨(R u103 (R u71 Z2013 71) 103),Z5730,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨Z2738,Z6632,Z2738,Z2738⟩,Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33468 ok33468)
