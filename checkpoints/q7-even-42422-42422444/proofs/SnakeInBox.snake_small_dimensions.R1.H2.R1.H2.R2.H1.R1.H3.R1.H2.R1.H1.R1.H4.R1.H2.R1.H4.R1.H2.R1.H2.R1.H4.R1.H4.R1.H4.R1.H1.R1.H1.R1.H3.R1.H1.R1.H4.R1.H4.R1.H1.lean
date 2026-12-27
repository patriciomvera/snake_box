import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s39070 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178801) (lf 7453223273088327909388) (lf 90117)) (node (lf 2214846491) (lf 119860995645524) (lf 909828290939273254) (lf 2214846491)) (node (lf 102816351084699) (lf 981890283426283564) (lf 102816351084699) (lf 102816351084699)) (node (lf 135254830104774) (lf 1117012568046501964) (lf 135254830104774) (lf 135254830104774))) (node (node (lf 10268844169) (lf 3309935) (lf 6493992585651732906004) (lf 10268844169)) (node (lf 1351717) (lf 6641530511643681980440) (lf 1071967774337515594) (lf 1351717)) (node (lf 15235326147) (lf 8412580087702768582708) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 9150666049822886068324) (lf 15504007363) (lf 15504007363))) (node (node (lf 11879456909) (lf 139648446816284) (lf 6494019608349008805910) (lf 11879456909)) (node (lf 8633913991695816810634) (lf 1144030863785885720) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 48933703852041) (lf 1144039661892304950) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507192090831) (lf 5682227753418909384712) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1253401) (lf 109963646165064) (lf 7674755346455666966554) (lf 1253401)) (node (lf 12148170899) (lf 981894680399118364) (lf 12148170899) (lf 12148170899)) (node (lf 16040714439) (lf 981901279884902464) (lf 16040714439) (lf 16040714439)) (node (lf 3260675) (lf 828759097586614280) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335431) (lf 3309887) (lf 882806691430170636) (lf 1335431)) (node (lf 14966579355) (lf 125358956404836) (lf 7305703380186586021930) (lf 14966579355)) (node (lf 11732417495893667069982) (lf 9150503889449974857772) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610245066955) (lf 1117012568583372884) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 7453250299084138692628) (lf 80999653353768227677749252)) (node (lf 12148056197) (lf 981879286967664664) (lf 7674737355146901635140) (lf 12148056197)) (node (lf 55530505150469) (lf 8855355988668131672116) (lf 55530505150469) (lf 55530505150469)) (node (lf 196819964190758) (lf 90169349013516) (lf 196819964190758) (lf 196819964190758))) (node (node (lf 14161191059) (lf 1008900880973791243) (lf 7453367393773962166294) (lf 14161191059)) (node (lf 11611234445) (lf 1080992563630833688) (lf 11611234445) (lf 11611234445)) (node (lf 120410416455883) (lf 1117002671233892424) (lf 120410416455883) (lf 120410416455883)) (node (lf 9372026984762097385646) (lf 7305577260705321746440) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 101715094462601) (lf 136351925198968) (lf 909828290536620064) (lf 101715094462601)) (node (lf 101716973625493) (lf 9150539909450900865052) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085573325) (lf 9150593972437638709312) (lf 123709085573325) (lf 123709085573325)) (node (lf 3244301) (lf 855758701897170952) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3408201) (lf 8191264172823892541452) (lf 4630618117)) (node (lf 123705863954589) (lf 1080987063388209163) (lf 999892582073565226) (lf 123705863954589)) (node (lf 140200551833759) (lf 139652607868972) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114603743) (lf 1144046260975435860) (lf 17114603743) (lf 17114603743))) (node (node (lf 647185) (lf 102264783036440) (lf 7305793440084505690132) (lf 647185)) (node (lf 12416508069) (lf 8855247886883911794712) (lf 12416508069) (lf 12416508069)) (node (lf 125908377182341) (lf 8412724202890844700724) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 93468823470106) (lf 1892581) (lf 1892581))) (node (node (lf 99516071190675) (lf 900818890580885556) (lf 7453205266386399789082) (lf 99516071190675)) (node (lf 11879702699) (lf 837768497206820892) (lf 11879702699) (lf 11879702699)) (node (lf 1495239061920104516) (lf 139652205330516) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1859763) (lf 828747002958528520) (lf 1859763) (lf 1859763))) (node (node (lf 120407194837147) (lf 1035933474257109003) (lf 828753601907441700) (lf 120407194837147)) (node (lf 100617327796375) (lf 1144039660147474460) (lf 100617327796375) (lf 100617327796375)) (node (lf 8855378520966094717072) (lf 1053958874459701320) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3162395) (lf 5534689831825006821388) (lf 3162395) (lf 3162395)))) (node (node (node (lf 73735) (lf 3342687) (lf 828747003763834900) (lf 73735)) (node (lf 8265006124671624773776) (lf 1080990363466727526) (lf 909823887658270768) (lf 8265006124671624773776)) (node (lf 106115691389105) (lf 8412535051706494795828) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457315920) (lf 1117024663613931632) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1695903) (lf 810733698323546123) (lf 7305604289999667413014) (lf 1695903)) (node (lf 1450121) (lf 1144019868669444120) (lf 1450121) (lf 1450121)) (node (lf 13893181639) (lf 1144050656874528820) (lf 13893181639) (lf 13893181639)) (node (lf 131407411962027) (lf 12349423658) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7822230218758660702340) (lf 128654941184052) (lf 765696604954247194) (lf 7822230218758660702340)) (node (lf 11216124835161333678096) (lf 954865386053599260) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6376005711) (lf 131957100331120) (lf 6376005711) (lf 6376005711)) (node (lf 25233924184) (lf 7231862342004387381256) (lf 25233924184) (lf 25233924184))) (node (node (lf 1279039888305635348) (lf 1080973870792310856) (lf 7305766427282834440228) (lf 1279039888305635348)) (node (lf 12953526453) (lf 7822239236948668891180) (lf 12953526453) (lf 12953526453)) (node (lf 186922882998292) (lf 1144039663100264520) (lf 186922882998292) (lf 186922882998292)) (node (lf 3162407) (lf 6125012663782550487052) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3309873) (lf 7453232280287582666764) (lf 155659)) (node (lf 2080595991) (lf 1026937272601968724) (lf 7305793449980110340134) (lf 2080595991)) (node (lf 1532077) (lf 8855301941074556616748) (lf 1532077) (lf 1532077)) (node (lf 135254830006422) (lf 1144037464345411660) (lf 135254830006422) (lf 135254830006422))) (node (node (lf 1138699) (lf 3457393) (lf 7453223277486374420500) (lf 1138699)) (node (lf 55528894341157) (lf 8264843990133075312664) (lf 7305793463174249873470) (lf 55528894341157)) (node (lf 14161633475) (lf 7527172400960118521908) (lf 14161633475) (lf 14161633475)) (node (lf 8634112179769926238370) (lf 139654084771952) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14026940553) (lf 102266125213740) (lf 7305703369191469744150) (lf 14026940553)) (node (lf 26941055131685) (lf 1080983767537811480) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512069) (lf 119859653853248) (lf 13490512069) (lf 13490512069)) (node (lf 140203907735727) (lf 6493884492663606050824) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 18143619768329) (lf 14631256071) (lf 828752502127362080) (lf 18143619768329)) (node (lf 12550824099) (lf 1144024266984456220) (lf 12550824099) (lf 12550824099)) (node (lf 53331750412365) (lf 1053958873922830400) (lf 53331750412365) (lf 53331750412365)) (node (lf 3350935) (lf 7453277314084833198088) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3473729) (lf 101164465717260) (lf 1597579)) (node (lf 1318945) (lf 131956025982987) (lf 101166478983210) (lf 1318945)) (node (lf 140200686117051) (lf 8412670155297269645356) (lf 140200686117051) (lf 140200686117051)) (node (lf 122060489244826) (lf 1053965472334872660) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 112709673787525) (lf 83571943604235) (lf 7453277320681902964756) (lf 112709673787525)) (node (lf 8412526040113556504708) (lf 9150359763266782461976) (lf 999906875724726340) (lf 8412526040113556504708)) (node (lf 117111747289283) (lf 8265096207105371308084) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007367) (lf 104463000387596) (lf 15504007367) (lf 15504007367))) (node (node (lf 12013756563) (lf 1035922479140667403) (lf 8191246163922941165590) (lf 12013756563)) (node (lf 11611185293) (lf 6641602571436743295004) (lf 11611185293) (lf 11611185293)) (node (lf 129207314784459) (lf 1008918479200059468) (lf 129207314784459) (lf 129207314784459)) (node (lf 202317723713616) (lf 6051207670890045292552) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 101715631349897) (lf 17047175303) (lf 855771896036704288) (lf 101715631349897)) (node (lf 34638307581975) (lf 128657491460124) (lf 34638307581975) (lf 34638307581975)) (node (lf 132506252353743) (lf 9150611986836148224064) (lf 132506252353743) (lf 132506252353743)) (node (lf 3211535) (lf 882780299661443080) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9463472261) (lf 3244363) (lf 1071933684510818316) (lf 9463472261)) (node (lf 88521223381137) (lf 1035953265466703883) (lf 936849889374634032) (lf 88521223381137)) (node (lf 9371810785588751483038) (lf 1053967668673806380) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 14967070927) (lf 1080987070501879904) (lf 14967070927) (lf 14967070927))) (node (node (lf 1187979) (lf 119856969080856) (lf 7453376399873705295892) (lf 1187979)) (node (lf 1450151) (lf 954865385785163800) (lf 1450151) (lf 1450151)) (node (lf 8412670170696942895236) (lf 1144037462734798900) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892553) (lf 12349341728) (lf 1892553) (lf 1892553))) (node (node (lf 86321931657349) (lf 954862086109429812) (lf 7453223280784909303834) (lf 86321931657349)) (node (lf 12819226795) (lf 981883685282676764) (lf 12819226795) (lf 12819226795)) (node (lf 114912724082885) (lf 131956026589296) (lf 114912724082885) (lf 114912724082885)) (node (lf 2040055) (lf 693629115311538184) (lf 2040055) (lf 2040055))) (node (node (lf 120409073868947) (lf 139650862735424) (lf 828755800930730020) (lf 120409073868947)) (node (lf 9076653869361651925158) (lf 9150666010240467468316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1745107) (lf 1008926176720977992) (lf 1745107) (lf 1745107)) (node (lf 3293467) (lf 828743704692031500) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1122439) (lf 3514795) (lf 693635712381304852) (lf 1122439)) (node (lf 2617548835) (lf 139653412601867) (lf 104465953390654) (lf 2617548835)) (node (lf 12953526433) (lf 954865387664212020) (lf 12953526433) (lf 12953526433)) (node (lf 1585320401054597152) (lf 8855464099248444571744) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1140957193) (lf 900805696441352220) (lf 828750302432985110) (lf 1140957193)) (node (lf 10994466657705893576714) (lf 8412616101106624823320) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15503843527) (lf 8412580088802280210486) (lf 15503843527) (lf 15503843527)) (node (lf 130857656139946) (lf 114361021104176) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 30238650343447) (lf 1116991672695062580) (lf 792718202718519322) (lf 30238650343447)) (node (lf 16174686383) (lf 1080966175620202524) (lf 16174686383) (lf 16174686383)) (node (lf 7449731147) (lf 139654084378736) (lf 7449731147) (lf 7449731147)) (node (lf 140204310257855) (lf 6272640657369000624136) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 88521223397525) (lf 139651399606344) (lf 7453376408669798318116) (lf 88521223397525)) (node (lf 16711688377) (lf 9150404810258172526636) (lf 16711688377) (lf 16711688377)) (node (lf 117112149942421) (lf 1144046260170129480) (lf 117112149942421) (lf 117112149942421)) (node (lf 3309863) (lf 7305604284502109274124) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548899) (lf 3506485) (lf 7305676342096147333132) (lf 548899)) (node (lf 6375596055) (lf 1080980466318344203) (lf 891803991590617126) (lf 6375596055)) (node (lf 1581213) (lf 981894681472860204) (lf 1581213) (lf 1581213)) (node (lf 53332287332377) (lf 139653681872972) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 614411) (lf 3252619) (lf 828753600833699860) (lf 614411)) (node (lf 10773348923200854310916) (lf 9150287705672744402968) (lf 7674737351848366751806) (lf 10773348923200854310916)) (node (lf 42336097181763) (lf 8412616116499787612212) (lf 42336097181763) (lf 42336097181763)) (node (lf 195719848296484) (lf 104462731952136) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 7674638256168252833928) (lf 918828887084204043) (lf 909828289865531414) (lf 7674638256168252833928)) (node (lf 11068262641749675245580) (lf 8486511163792654336024) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912455598217) (lf 139650863153216) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773485263) (lf 7453115184498247565320) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 48930482233365) (lf 125356808921188) (lf 7453232291282698944544) (lf 48930482233365)) (node (lf 20669964324) (lf 1053954473460334620) (lf 20669964324) (lf 20669964324)) (node (lf 53331750395977) (lf 1008926176184107072) (lf 53331750395977) (lf 53331750395977)) (node (lf 3178761) (lf 891813890416492552) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3391811) (lf 7305793435686459179020) (lf 7158066364012550996100)) (node (lf 53328528777241) (lf 136354072715384) (lf 7305793452179133595690) (lf 53328528777241)) (node (lf 140200686117039) (lf 9150539918246993887276) (lf 140200686117039) (lf 140200686117039)) (node (lf 1826911) (lf 1053967671358160980) (lf 1826911) (lf 1826911))) (node (node (lf 6346382602072256233604) (lf 126452897726475) (lf 882806691967041556) (lf 6346382602072256233604)) (node (lf 10847144907794593103878) (lf 7379508360984463310872) (lf 999907975236354118) (lf 10847144907794593103878)) (node (lf 125907840344261) (lf 9150539922645040398388) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781959) (lf 9395961868) (lf 16577781959) (lf 16577781959))) (node (node (lf 15944596496403) (lf 1080958477897957420) (lf 936831191771381782) (lf 15944596496403)) (node (lf 3288719399) (lf 7822194192156302082076) (lf 3288719399) (lf 3288719399)) (node (lf 8634004080183119200394) (lf 1117004870257147980) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194289) (lf 7231799291609604079624) (lf 16175194289) (lf 16175194289))) (node (node (lf 828746454143238280) (lf 954868679756480519) (lf 7453376406470775062560) (lf 828746454143238280)) (node (lf 105015777091763) (lf 8412724189696705167388) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085556881) (lf 139653681774656) (lf 123709085556881) (lf 123709085556881)) (node (lf 3326223) (lf 891787498916200456) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10000375941) (lf 3490125) (lf 828744804740546580) (lf 10000375941)) (node (lf 123708011454621) (lf 1080989262411497483) (lf 855780692129726512) (lf 123708011454621)) (node (lf 35738356162593) (lf 1117021361992040492) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699612319) (lf 128658163056740) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1695889) (lf 1035911486239457304) (lf 7674755343157132083220) (lf 1695889)) (node (lf 12416589989) (lf 128655343943704) (lf 12416589989) (lf 12416589989)) (node (lf 43435608825923) (lf 9150611980239078457396) (lf 43435608825923) (lf 43435608825923)) (node (lf 2040037) (lf 10738139168) (lf 2040037) (lf 2040037))) (node (node (lf 117108257235077) (lf 119858847449099) (lf 7453232287984164061210) (lf 117108257235077)) (node (lf 16040583343) (lf 8855247889082935050268) (lf 16040583343) (lf 16040583343)) (node (lf 114362968260804) (lf 128657894359136) (lf 114362968260804) (lf 114362968260804)) (node (lf 17114783927) (lf 7231844327605877866504) (lf 17114783927) (lf 17114783927))) (node (node (lf 8043618171440365453450) (lf 119860189790215) (lf 7305703376888051138596) (lf 8043618171440365453450)) (node (lf 9076653868811560468630) (lf 7527082324569524437036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794259) (lf 1117012567778066504) (lf 1794259) (lf 1794259)) (node (lf 3490077) (lf 666609716570521612) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3457381) (lf 828750302298767380) (lf 1122313)) (node (lf 12013838499) (lf 136355146301451) (lf 107764488273988) (lf 12013838499)) (node (lf 1597507) (lf 128655344173108) (lf 1597507) (lf 1597507)) (node (lf 123709957996704) (lf 139653682036832) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 2214731785) (lf 1026906483658555399) (lf 6493992586751244533782) (lf 2214731785)) (node (lf 129204361732267) (lf 9150503878454858579992) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933166964805) (lf 8486457137089800208438) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 1507416) (lf 1957999) (lf 1957999))) (node (node (lf 10256632915856606773254) (lf 139650056749067) (lf 7453340374375221149722) (lf 10256632915856606773254)) (node (lf 12953460881) (lf 981890282352541724) (lf 12953460881) (lf 12953460881)) (node (lf 14027448523) (lf 8265042170506912530496) (lf 14027448523) (lf 14027448523)) (node (lf 140204243140798) (lf 7305658325498614562824) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10537361557) (lf 1026932874287022156) (lf 909817290588504100) (lf 10537361557)) (node (lf 12819325107) (lf 119859251085356) (lf 12819325107) (lf 12819325107)) (node (lf 117112082825364) (lf 8412670172889455689804) (lf 117112082825364) (lf 117112082825364)) (node (lf 3244331) (lf 828750301761896460) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 7305703363693911605260) (lf 1204357)) (node (lf 12819112095) (lf 139652204912724) (lf 8191264187117543702566) (lf 12819112095)) (node (lf 864793395117523100) (lf 7822338316140471222316) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 66526963769417) (lf 1008926177526284372) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 1663115) (lf 3449251) (lf 8781397857995132813332) (lf 1663115)) (node (lf 12148056227) (lf 7084324427007554584600) (lf 8191264200311683235902) (lf 12148056227)) (node (lf 46734412161093) (lf 7822338320538517733428) (lf 46734412161093) (lf 46734412161093)) (node (lf 125909249589412) (lf 9127526408) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1812127763) (lf 119858310512647) (lf 7453340372176197894166) (lf 1812127763)) (node (lf 1351106279510409228) (lf 1144037460855750680) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1663051) (lf 1008916280176803912) (lf 1663051) (lf 1663051)) (node (lf 9372026984762366017742) (lf 5903624711100845686792) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 84122774184073) (lf 15704997899) (lf 7305703374689027883040) (lf 84122774184073)) (node (lf 101716973740181) (lf 981901277468983324) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750363153) (lf 1117012567241195584) (lf 53331750363153) (lf 53331750363153)) (node (lf 3293449) (lf 1071957875511640072) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 891789697939456012) (lf 2483101701)) (node (lf 87045020344130017658339344) (lf 1026943869403299936) (lf 891806190613872682) (lf 87045020344130017658339344)) (node (lf 140200551866551) (lf 1035947772606201900) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025195727) (lf 1080992567657365588) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 7527046286980775231620) (lf 810731499300257799) (lf 101165002588180) (lf 7527046286980775231620)) (node (lf 12282355879) (lf 8264952076524132401176) (lf 1071971067906162768) (lf 12282355879)) (node (lf 125907571875973) (lf 128657491656756) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870067985174806694) (lf 12349243412) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 46731190542357) (lf 139649520558124) (lf 6272613645666841002010) (lf 46731190542357)) (node (lf 4228243499) (lf 1053936881274028060) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921925) (lf 1026937275756085332) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 675614716802023432) (lf 2023651) (lf 2023651))) (node (node (lf 10404098780955983101962) (lf 119859653435456) (lf 909815091565248544) (lf 10404098780955983101962)) (node (lf 105015777091735) (lf 8486529180390187106332) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178546321) (lf 1144026468960534600) (lf 132505178546321) (lf 132505178546321)) (node (lf 3227927) (lf 8781559980984648679432) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221666949) (lf 3539285) (lf 8781325800401094754324) (lf 13221666949)) (node (lf 123708011454609) (lf 1117018061242564708) (lf 7453376415266868084784) (lf 123708011454609)) (node (lf 1441187619047604256) (lf 1144050656337657900) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1843297) (lf 139653413552230) (lf 1843297) (lf 1843297))) (node (node (lf 1302663) (lf 139648178380824) (lf 936830092259754004) (lf 1302663)) (node (lf 1515685) (lf 981890282084106264) (lf 1515685) (lf 1515685)) (node (lf 12027628456416746422278) (lf 1117021362528911412) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1974473) (lf 114360215797796) (lf 1974473) (lf 1974473))) (node (node (lf 117110136283269) (lf 1035926877187244043) (lf 7231889373497756303386) (lf 117110136283269)) (node (lf 62126769446957) (lf 981884784794320924) (lf 62126769446957) (lf 62126769446957)) (node (lf 114362968211596) (lf 128658162794596) (lf 114362968211596) (lf 114362968211596)) (node (lf 2039929) (lf 720650713075810312) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236557) (lf 1008916276754251848) (lf 891813892295540772) (lf 18143888236557)) (node (lf 106115288719513) (lf 8412526040109193527340) (lf 106115288719513) (lf 106115288719513)) (node (lf 14698569875) (lf 8855446071655795523656) (lf 14698569875) (lf 14698569875)) (node (lf 3277089) (lf 6493929530858903093260) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9740205143286557491204) (lf 3408231) (lf 720657310145576980) (lf 9740205143286557491204)) (node (lf 15235080355) (lf 139654083772427) (lf 999907981276201030) (lf 15235080355)) (node (lf 1450199766641705027) (lf 7527136372163099492404) (lf 1450199766641705027) (lf 1450199766641705027)) (node (lf 15772459235) (lf 1144040764490956900) (lf 15772459235) (lf 15772459235))) (node (node (lf 5436088337) (lf 128653329661963) (lf 738672808166719510) (lf 5436088337)) (node (lf 129205167055019) (lf 8486457120597125791768) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933166964745) (lf 1117012566570106934) (lf 48933166964745) (lf 48933166964745)) (node (lf 1648379043718479918) (lf 114362765934666) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 12282175639) (lf 1116992772206690358) (lf 882790195266093082) (lf 12282175639)) (node (lf 8855301943827497320592) (lf 9150449837458353291292) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 13893198023) (lf 7822338327135587500096) (lf 13893198023) (lf 13893198023)) (node (lf 3187075) (lf 828755799051681800) (lf 3187075) (lf 3187075))) (node (node (lf 10805813389) (lf 1117004865827602443) (lf 765703202024013862) (lf 10805813389)) (node (lf 12550758555) (lf 1116994973712973868) (lf 12550758555) (lf 12550758555)) (node (lf 14161600663) (lf 1144030867275546700) (lf 14161600663) (lf 14161600663)) (node (lf 3440941) (lf 7674566187574735667212) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 738667310608580620) (lf 155653)) (node (lf 2214846487) (lf 1008922873824018516) (lf 101166210547750) (lf 2214846487)) (node (lf 855786745484361882) (lf 8265006130714777223212) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122059885166742) (lf 139652608131148) (lf 122059885166742) (lf 122059885166742))) (node (node (lf 13490069641) (lf 3342703) (lf 828752501322055700) (lf 13490069641)) (node (lf 29140078338083) (lf 837755302798655512) (lf 114361558040656) (lf 29140078338083)) (node (lf 13624729795) (lf 1053947878001082420) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 1144046262049177700) (lf 15504007331) (lf 15504007331))) (node (node (lf 14026940557) (lf 810742499986800684) (lf 7305676347593705472022) (lf 14026940557)) (node (lf 8633913990596238000266) (lf 1008926173499752472) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12101460473106039095364) (lf 900825491073204288) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 132507192090799) (lf 5903588682303826657288) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 18143619768341) (lf 116560715898964) (lf 909811793030365210) (lf 18143619768341)) (node (lf 12550856883) (lf 8412616103305648078876) (lf 12550856883) (lf 12550856883)) (node (lf 16040845519) (lf 8265096213702441074752) (lf 16040845519) (lf 16040845519)) (node (lf 3293443) (lf 7010555456314998652936) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597575) (lf 3350935) (lf 891813890684928012) (lf 1597575)) (node (lf 12819095703) (lf 125358956118027) (lf 7453277332776530870314) (lf 12819095703)) (node (lf 1432179870104141854) (lf 1144026467081486380) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 122610245066907) (lf 139652608196692) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 765693306419363860) (lf 81000833945388945089052676)) (node (lf 15369412773) (lf 8264916047727113371672) (lf 891820484265033796) (lf 15369412773)) (node (lf 97926090784102505085681668) (lf 9150503893848021368884) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1612349146650951718) (lf 93467883945996) (lf 1612349146650951718) (lf 1612349146650951718))) (node (node (lf 10403111059) (lf 1026915282100977708) (lf 882787996242837526) (lf 10403111059)) (node (lf 11879686309) (lf 1117021360649863192) (lf 11879686309) (lf 11879686309)) (node (lf 129206509478091) (lf 139651400024136) (lf 129206509478091) (lf 129206509478091)) (node (lf 9372022478413690945710) (lf 7453151213295266594824) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 88520954912905) (lf 136351925075979) (lf 936849888300892192) (lf 88520954912905)) (node (lf 12148056213) (lf 1144030864054321180) (lf 12148056213) (lf 12148056213)) (node (lf 132505178595533) (lf 1144037463540105280) (lf 132505178595533) (lf 132505178595533)) (node (lf 3260685) (lf 7305793433487435923464) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483200005) (lf 3457353) (lf 8781559983183671934988) (lf 2483200005)) (node (lf 106113677910169) (lf 1117015861950873696) (lf 882806693846089776) (lf 106113677910169)) (node (lf 7084410014100092207262) (lf 1053965469650518060) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321375) (lf 1144050659022012500) (lf 15101321375) (lf 15101321375))) (node (node (lf 253963) (lf 900803497418096664) (lf 7453367392674450538516) (lf 253963)) (node (lf 1368229) (lf 9150395792063801491480) (lf 1368229) (lf 1368229)) (node (lf 8412670172896167502018) (lf 1053965470187388980) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16712081639) (lf 108861986488346) (lf 16712081639) (lf 16712081639))) (node (node (lf 117108257235091) (lf 900818886352863243) (lf 720660608680460314) (lf 117108257235091)) (node (lf 12819243183) (lf 7084360458003596869660) (lf 12819243183) (lf 12819243183)) (node (lf 1495239061920104460) (lf 123159933567072) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1728691) (lf 7231817306008113594376) (lf 1728691) (lf 1728691))) (node (node (lf 120407060603027) (lf 128655745875979) (lf 7305658340891777351716) (lf 120407060603027)) (node (lf 105015642742935) (lf 1080992563899269148) (lf 105015642742935) (lf 105015642742935)) (node (lf 8855446076609906966672) (lf 8855392028460266979400) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3195163) (lf 5903624713299868942348) (lf 3195163) (lf 3195163)))) (node (node (node (lf 188423) (lf 3408225) (lf 7231817312605183361044) (lf 188423)) (node (lf 8265006124671624741008) (lf 1080990361923141643) (lf 936845485422542896) (lf 8265006124671624741008)) (node (lf 106115691389089) (lf 864793395116638260) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457315872) (lf 139654084640880) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1695919) (lf 102265051471900) (lf 7453178242589612261398) (lf 1695919)) (node (lf 1515657) (lf 7822320290746845429784) (lf 1515657) (lf 1515657)) (node (lf 15503794375) (lf 1026922981836488758) (lf 15503794375) (lf 15503794375)) (node (lf 131407411765419) (lf 111062083518506) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7822230220957683957892) (lf 1080962875676033076) (lf 8191120065332397817882) (lf 7822230220957683957892)) (node (lf 11879702701) (lf 119859250954268) (lf 11879702701) (lf 11879702701)) (node (lf 7449747535) (lf 136355146842232) (lf 7449747535) (lf 7449747535)) (node (lf 16712122552) (lf 7305649318299359805448) (lf 16712122552) (lf 16712122552))) (node (node (lf 1279039888305635340) (lf 1117002667811340360) (lf 7453340379872779288612) (lf 1279039888305635340)) (node (lf 12416622745) (lf 981884785868062764) (lf 12416622745) (lf 12416622745)) (node (lf 1531272257522401300) (lf 1117021363871088712) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211559) (lf 6272586616372495335436) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286731) (lf 3391797) (lf 7674593209172499939340) (lf 286731)) (node (lf 4228112411) (lf 1035944471588290644) (lf 882796792335859750) (lf 4228112411)) (node (lf 1532061) (lf 9150449846254446313516) (lf 1532061) (lf 1532061)) (node (lf 1108007568218308758) (lf 9150611993433217990732) (lf 1108007568218308758) (lf 1108007568218308758))) (node (node (lf 106507) (lf 3482023) (lf 738671708655091732) (lf 106507)) (node (lf 55528894275589) (lf 8412417942723020161048) (lf 7453367415764194721854) (lf 55528894275589)) (node (lf 15235375299) (lf 7822320306140008218676) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 139654621642872) (lf 1876069) (lf 1876069))) (node (node (lf 11879587985) (lf 102266124468235) (lf 7453277321781414592534) (lf 11879587985)) (node (lf 26941055131661) (lf 1117012564556840984) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399367) (lf 1026926280639807552) (lf 14027399367) (lf 14027399367)) (node (lf 140203773485287) (lf 828739306377019400) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 48930482233367) (lf 14631256075) (lf 7453223284083444187168) (lf 48930482233367)) (node (lf 12550824083) (lf 7822338307344378200092) (lf 12550824083) (lf 12550824083)) (node (lf 53331750412361) (lf 8855392024062220468288) (lf 53331750412361) (lf 53331750412361)) (node (lf 3449251) (lf 792708307113869320) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 3506497) (lf 7305766414088694906892) (lf 1335443)) (node (lf 35736342749213) (lf 131956026204272) (lf 7305766430581369323562) (lf 35736342749213)) (node (lf 106115691372719) (lf 8486457131592242069548) (lf 106115691372719) (lf 106115691372719)) (node (lf 122060489179290) (lf 8855446078252865290324) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 112710479126669) (lf 94567060045835) (lf 792714904183635988) (lf 112710479126669)) (node (lf 1368103) (lf 1144008873553002520) (lf 1071964470836396100) (lf 1368103)) (node (lf 125907840311491) (lf 8412670159695316156468) (lf 125907840311491) (lf 125907840311491)) (node (lf 16577847527) (lf 108861046964236) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161240211) (lf 128654403534855) (lf 7674755344256643710998) (lf 14161240211)) (node (lf 792728653582860428) (lf 837764099160244252) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 129207314800843) (lf 1026932877709574220) (lf 129207314800843) (lf 129207314800843)) (node (lf 202317723713584) (lf 6124994647185017716744) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 6789122479188201341064) (lf 17047175179) (lf 7305793446681575456800) (lf 6789122479188201341064)) (node (lf 170428463505446) (lf 1080983767806246940) (lf 170428463505446) (lf 170428463505446)) (node (lf 123709085556937) (lf 1144039662563393600) (lf 123709085556937) (lf 123709085556937)) (node (lf 3244303) (lf 8781532959386884407304) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000343173) (lf 3293515) (lf 5903633724897170210836) (lf 10000343173)) (node (lf 106113677893785) (lf 1035953267949748324) (lf 101166881636400) (lf 106113677893785)) (node (lf 9371810785588483047582) (lf 9150611975841031946284) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114587355) (lf 1117015867520909408) (lf 17114587355) (lf 17114587355))) (node (node (lf 1187975) (lf 1008889888475185176) (lf 7674737328758622568468) (lf 1187975)) (node (lf 12416508041) (lf 119859250921496) (lf 12416508041) (lf 12416508041)) (node (lf 8412670172895966150788) (lf 8486529193584326639668) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712081637) (lf 108862389141536) (lf 16712081637) (lf 16712081637))) (node (node (lf 99516339658901) (lf 954862082686615563) (lf 738675007189975066) (lf 99516339658901)) (node (lf 16040452267) (lf 8264952078723155656732) (lf 16040452267) (lf 16040452267)) (node (lf 114912724082829) (lf 136354073100408) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130743) (lf 6051252706886319079432) (lf 16712130743) (lf 16712130743))) (node (node (lf 6862900449933387776138) (lf 918844284206678088) (lf 7305676355290286866468) (lf 6862900449933387776138)) (node (lf 9076653869361651925142) (lf 1144046257217339420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698586323) (lf 1026940575230492744) (lf 14698586323) (lf 14698586323)) (node (lf 3391773) (lf 7231790286609372577804) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1237127) (lf 3539297) (lf 8781343814799604269076) (lf 1237127)) (node (lf 2885984291) (lf 131957099913328) (lf 891820490707484740) (lf 2885984291)) (node (lf 12953460897) (lf 119859251150900) (lf 12953460897) (lf 12953460897)) (node (lf 123710025113761) (lf 9150612004428334268512) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 2214731789) (lf 918820090991050763) (lf 7453205264187376533526) (lf 2214731789)) (node (lf 10994466657705893576714) (lf 1053952274168610840) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8486430125394151096454) (lf 981894682143948854) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130857655943338) (lf 11811881008) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 84022336846697872777953286) (lf 1116991671687872523) (lf 909828290133966874) (lf 84022336846697872777953286)) (node (lf 132504104607919) (lf 1116994972639232028) (lf 132504104607919) (lf 132504104607919)) (node (lf 6375989319) (lf 139654621249656) (lf 6375989319) (lf 6375989319)) (node (lf 140203773386943) (lf 6494001586253917896712) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88521223397517) (lf 139651399090187) (lf 7674737337554715590692) (lf 88521223397517)) (node (lf 136902151184537) (lf 900822191598796844) (lf 136902151184537) (lf 136902151184537)) (node (lf 14295908548) (lf 1144050658216706120) (lf 14295908548) (lf 14295908548)) (node (lf 3326247) (lf 7453178237092054122508) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 7453250294686092181516) (lf 77978150488493595035746308)) (node (lf 6375858207) (lf 1117009264881107028) (lf 8781541983078813581350) (lf 6375858207)) (node (lf 1482925) (lf 8265042159511796252716) (lf 1482925) (lf 1482925)) (node (lf 66526426865737) (lf 9150666036628746534988) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 1155211) (lf 3375481) (lf 7231871355800711905300) (lf 1155211)) (node (lf 10773348927598900822020) (lf 1144000077459849240) (lf 891817185730150462) (lf 10773348927598900822020)) (node (lf 55530236715075) (lf 1053952276047659060) (lf 55530236715075) (lf 55530236715075)) (node (lf 195719848296484) (lf 108860778528776) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1204243) (lf 954857688062918700) (lf 936849887629803542) (lf 1204243)) (node (lf 1351106279510458404) (lf 1053965468308340760) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13490495625) (lf 918844287629230152) (lf 13490495625) (lf 13490495625)) (node (lf 140203773485231) (lf 630578720528236552) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 48929945329673) (lf 125356808634379) (lf 747685504979615776) (lf 48929945329673)) (node (lf 20669964308) (lf 8855355975473992138780) (lf 20669964308) (lf 20669964308)) (node (lf 62127843418185) (lf 1026940574693621824) (lf 62127843418185) (lf 62127843418185)) (node (lf 3211529) (lf 909828288926007304) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3178821) (lf 7453367388276404027404) (lf 1089541)) (node (lf 35736342732817) (lf 17047437319) (lf 7453367404769078444074) (lf 35736342732817)) (node (lf 140200686117023) (lf 1144030865128063020) (lf 140200686117023) (lf 140200686117023)) (node (lf 1576312652513787934) (lf 8855464092651374805076) (lf 1576312652513787934) (lf 1576312652513787934))) (node (node (lf 7526974222789667537028) (lf 702645113813434392) (lf 891813891221798932) (lf 7526974222789667537028)) (node (lf 11745419427) (lf 7527082313574408159256) (lf 1071965570348023878) (lf 11745419427)) (node (lf 112713432342661) (lf 1144030865664933940) (lf 112713432342661) (lf 112713432342661)) (node (lf 15503777959) (lf 130851279847436) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004465171) (lf 1116987274648551468) (lf 999881586957287446) (lf 29139004465171)) (node (lf 4228259887) (lf 981879287236100124) (lf 4228259887) (lf 4228259887)) (node (lf 8634058124478226456714) (lf 139651668459596) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507191877809) (lf 7305586267904576503816) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 828750302635278472) (lf 954868683179196480) (lf 7674737335355692335136) (lf 828750302635278472)) (node (lf 101717107957927) (lf 1053965468576776220) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178579089) (lf 1144050657679835200) (lf 132505178579089) (lf 132505178579089)) (node (lf 3195157) (lf 7674755336560062316552) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074117765) (lf 3244369) (lf 7305586274501646270484) (lf 11074117765)) (node (lf 106113677861009) (lf 1080989264223535204) (lf 7305793455477668479024) (lf 106113677861009)) (node (lf 175926223028272) (lf 139653681610796) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114587343) (lf 1080989269525135460) (lf 17114587343) (lf 17114587343))) (node (node (lf 1302667) (lf 1080947482513244184) (lf 909808494495481876) (lf 1302667)) (node (lf 11879620745) (lf 1116994972370796568) (lf 11879620745) (lf 11879620745)) (node (lf 56629748359235) (lf 1144039661758087220) (lf 56629748359235) (lf 56629748359235)) (node (lf 1876169) (lf 12349374500) (lf 1876169) (lf 1876169))) (node (node (lf 117110136316053) (lf 119858848161844) (lf 747682206444732442) (lf 117110136316053)) (node (lf 8781505959783715651750) (lf 9150395794262824747036) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 936861435992506508) (lf 1117015865373425760) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023655) (lf 7305631303900850290696) (lf 2023655) (lf 2023655))) (node (node (lf 8043618172539877081226) (lf 119860190306376) (lf 7453277329477995986980) (lf 8043618172539877081226)) (node (lf 12416639157) (lf 7822230229749414133804) (lf 12416639157) (lf 12416639157)) (node (lf 1728707) (lf 139652608098376) (lf 1728707) (lf 1728707)) (node (lf 3178785) (lf 8781316788803793485836) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9739988966106397196292) (lf 3506533) (lf 7231844334202947633172) (lf 9739988966106397196292)) (node (lf 15235063971) (lf 136355146457208) (lf 909835988728627270) (lf 15235063971)) (node (lf 4765294659) (lf 1080966177230815284) (lf 4765294659) (lf 4765294659)) (node (lf 123709957996704) (lf 9150666047623862812768) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 3288473609) (lf 1026906486007955484) (lf 828752501456273430) (lf 3288473609)) (node (lf 129204227498147) (lf 981901277200547864) (lf 129204227498147) (lf 129204227498147)) (node (lf 40136939708425) (lf 1008926175513018422) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856897103) (lf 111063425695806) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 100615582834835) (lf 139650057461812) (lf 855768597501820954) (lf 100615582834835)) (node (lf 16174817457) (lf 8412580074508629049372) (lf 16174817457) (lf 16174817457)) (node (lf 14027448519) (lf 1053952276852965440) (lf 14027448519) (lf 14027448519)) (node (lf 140203706269886) (lf 7453232278088559411208) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10537361549) (lf 1026932871938015243) (lf 936838888352776228) (lf 10537361549)) (node (lf 12819325099) (lf 1008908582655885356) (lf 12819325099) (lf 12819325099)) (node (lf 14295793812) (lf 1053958874728136780) (lf 14295793812) (lf 14295793812)) (node (lf 3260715) (lf 7231844329804901122060) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335429) (lf 3211583) (lf 7453277316283856453644) (lf 1335429)) (node (lf 14966595743) (lf 123159932829703) (lf 936839987864404006) (lf 14966595743)) (node (lf 1564735) (lf 981896880496148524) (lf 1564735) (lf 1564735)) (node (lf 53332287234073) (lf 1026940576035799124) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 1155085) (lf 3473785) (lf 6494019607249497178132) (lf 1155085)) (node (lf 15369281699) (lf 7379472332187444281368) (lf 936853182003937342) (lf 15369281699)) (node (lf 55530505183301) (lf 981896881033019444) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 81373255860236) (lf 1892455) (lf 1892455))) (node (node (lf 10134659219) (lf 119858310512651) (lf 855766398478565398) (lf 10134659219)) (node (lf 11879686315) (lf 8855464059666025971736) (lf 11879686315) (lf 11879686315)) (node (lf 12175202411205714526218) (lf 1026930678686318664) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 9372026984762366017710) (lf 6051198663690790535176) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 101715094462613) (lf 15704998027) (lf 7453277327278972731424) (lf 101715094462613)) (node (lf 12148170917) (lf 8412670146501176623132) (lf 12148170917) (lf 12148170917)) (node (lf 62127843385361) (lf 139652608032832) (lf 62127843385361) (lf 62127843385361)) (node (lf 3326217) (lf 7231979435594699227144) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3260743) (lf 8191246158425383026700) (lf 4630585349)) (node (lf 87046200935750735069642768) (lf 1035951068658057312) (lf 7674755355251759988778) (lf 87046200935750735069642768)) (node (lf 140200551866543) (lf 128657491591212) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862875) (lf 1117021364676395092) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 139275) (lf 810731504870522904) (lf 1071957876316946452) (lf 139275)) (node (lf 15503646887) (lf 8412526029114077249560) (lf 1071978764487606360) (lf 15503646887)) (node (lf 125908377247941) (lf 1080983769416859700) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175128805) (lf 108861583835156) (lf 16175128805) (lf 16175128805))) (node (node (lf 46732801155093) (lf 139649519812619) (lf 828750302701420570) (lf 46732801155093)) (node (lf 4228243495) (lf 8855211860285916020764) (lf 4228243495) (lf 4228243495)) (node (lf 44535388921869) (lf 128657089052756) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 5903651732698609958920) (lf 2023635) (lf 2023635))) (node (node (lf 10404098780955983101962) (lf 1008911876090232843) (lf 8191264183819008819232) (lf 10404098780955983101962)) (node (lf 101717107859607) (lf 1053967667600064540) (lf 101717107859607) (lf 101717107859607)) (node (lf 132506252353681) (lf 981901280421773384) (lf 132506252353681) (lf 132506252353681)) (node (lf 3277079) (lf 936823495189987336) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221798021) (lf 3244383) (lf 6125012668180596998164) (lf 13221798021)) (node (lf 7084274890716363292816) (lf 139653278367751) (lf 7674737344151785357360) (lf 7084274890716363292816)) (node (lf 175926222913568) (lf 7084369478396991160372) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690018337) (lf 131957100593264) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1433735) (lf 774704906874748956) (lf 999880487445659668) (lf 1433735)) (node (lf 1351817) (lf 8412580072309605793816) (lf 1351817) (lf 1351817)) (node (lf 98531217785703672605851654) (lf 139653681676340) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2040009) (lf 12349390886) (lf 2040009) (lf 2040009))) (node (node (lf 6641530511650192507012) (lf 128654940471303) (lf 7305676349792728727578) (lf 6641530511650192507012)) (node (lf 62126769446929) (lf 8412535038512355262492) (lf 62126769446929) (lf 62126769446929)) (node (lf 1695823) (lf 1080989267377651812) (lf 1695823) (lf 1695823)) (node (lf 25233924184) (lf 6272631650169745866760) (lf 25233924184) (lf 25233924184))) (node (node (lf 15944730714125) (lf 1026930675263766600) (lf 909828290805055524) (lf 15944730714125)) (node (lf 12416639129) (lf 8855247897879028072492) (lf 12416639129) (lf 12416639129)) (node (lf 1744981) (lf 9150593976835685220424) (lf 1744981) (lf 1744981)) (node (lf 3178789) (lf 7305586270103599759372) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205143287027277830) (lf 3457383) (lf 8781370836397368541204) (lf 9740205143287027277830)) (node (lf 12013887651) (lf 139654620831864) (lf 936859785516154954) (lf 12013887651)) (node (lf 13356277955) (lf 7822284277342989189172) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 1080992568731107428) (lf 15369789635) (lf 15369789635))) (node (node (lf 5436219409) (lf 1080949679992307723) (lf 7305658333195195957270) (lf 5436219409)) (node (lf 129205167022243) (lf 1053958871238475800) (lf 129205167022243) (lf 129205167022243)) (node (lf 48933703852101) (lf 139652607950902) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503521126143398363182) (lf 13959364688) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12282159251) (lf 105565599621184) (lf 7453376403172240179226) (lf 12282159251)) (node (lf 12282405043) (lf 1144019868937879580) (lf 12282405043) (lf 12282405043)) (node (lf 14966972619) (lf 8412634137495366893632) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 7305676339897124077576) (lf 3195139) (lf 3195139))) (node (node (lf 10537312397) (lf 139651668041804) (lf 7305703377987562766374) (lf 10537312397)) (node (lf 105015911276715) (lf 139650460385324) (lf 105015911276715) (lf 105015911276715)) (node (lf 16577716423) (lf 1008926176989413452) (lf 16577716423) (lf 16577716423)) (node (lf 3457325) (lf 720652912099065868) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 286725) (lf 3244337) (lf 6272640659568023879692) (lf 286725)) (node (lf 4228128799) (lf 1026937272333533268) (lf 7453340380972290916390) (lf 4228128799)) (node (lf 1581243) (lf 8412580083304722071596) (lf 1581243) (lf 1581243)) (node (lf 135254830104726) (lf 1053965471798001740) (lf 135254830104726) (lf 135254830104726))) (node (node (lf 13490135177) (lf 3408241) (lf 7231862348601457147924) (lf 13490135177)) (node (lf 55528894275619) (lf 7822122132363240767512) (lf 122058139484248) (lf 55528894275619)) (node (lf 14161600707) (lf 9150449850652492824628) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 1144050660095754340) (lf 15772442819) (lf 15772442819))) (node (node (lf 10805715081) (lf 810742494416699403) (lf 7453250300183650320406) (lf 10805715081)) (node (lf 8633913991695749628042) (lf 1026940572009267224) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12101460473106039078920) (lf 918839889582719040) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 140203907735783) (lf 6051162634893771505672) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13745439023113) (lf 116560715481099) (lf 8191264180520473935898) (lf 13745439023113)) (node (lf 12282388643) (lf 1053952274437046300) (lf 12282388643) (lf 12282388643)) (node (lf 1712209) (lf 8412670166292385923136) (lf 1712209) (lf 1712209)) (node (lf 3318163) (lf 7231916385199915925512) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 3408193) (lf 909828289194442764) (lf 1204363)) (node (lf 14966579351) (lf 125358956437604) (lf 792726998811541546) (lf 14966579351)) (node (lf 1432179319744348190) (lf 981901278542725164) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 122610245001371) (lf 8412724220483030745172) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 828759098391920660) (lf 81000834017446539126980612)) (node (lf 15369281669) (lf 1053936881005592600) (lf 8191246189211708604484) (lf 15369281669)) (node (lf 117111478853827) (lf 1144026467618357300) (lf 117111478853827) (lf 117111478853827)) (node (lf 196819494158374) (lf 96766418878476) (lf 196819494158374) (lf 196819494158374))) (node (node (lf 12013723795) (lf 1026915279751708683) (lf 7674737329858134196246) (lf 12013723795)) (node (lf 97318390243469) (lf 139653681446936) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410282221763) (lf 954875283671515212) (lf 120410282221763) (lf 120410282221763)) (node (lf 1974385) (lf 666607517547266056) (lf 1974385) (lf 1974385))) (node (node (lf 101715631349909) (lf 136351925231736) (lf 101165807894560) (lf 101715631349909)) (node (lf 828761849185206420) (lf 1008926173768187932) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709085573321) (lf 1053967670015983680) (lf 123709085573321) (lf 123709085573321)) (node (lf 3293453) (lf 7453367386077380771848) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630683653) (lf 3490121) (lf 936825694213242892) (lf 4630683653)) (node (lf 123705863954585) (lf 1117015860944044043) (lf 891813893100847152) (lf 123705863954585)) (node (lf 9371810785588751548590) (lf 9150593961442522431532) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 140202833862863) (lf 1026943874973335648) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 647199) (lf 918817895927611416) (lf 882786896731209748) (lf 647199)) (node (lf 12416589991) (lf 1144013271599579160) (lf 12416589991) (lf 12416589991)) (node (lf 7822338331541218279556) (lf 8855446060660679245876) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1974503) (lf 111061009776666) (lf 1974503) (lf 1974503))) (node (node (lf 117108525670547) (lf 918833285130780683) (lf 6493992588950267789338) (lf 117108525670547)) (node (lf 16040468655) (lf 7527082315773431414812) (lf 16040468655) (lf 16040468655)) (node (lf 1495237412451287052) (lf 125358956822628) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 135255098540210) (lf 7305604282303086018568) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 120409073885339) (lf 1116998269764829248) (lf 7453232293481722200100) (lf 120409073885339)) (node (lf 135802505322647) (lf 1117021360918298652) (lf 135802505322647) (lf 135802505322647)) (node (lf 8855446076609906933904) (lf 9150539933640156676168) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3244315) (lf 6124985642184786214924) (lf 3244315) (lf 3244315)))) (node (node (node (lf 319495) (lf 3440993) (lf 7305604288900155785236) (lf 319495)) (node (lf 8265006124671490523280) (lf 1117019160485757030) (lf 999895880608448560) (lf 8265006124671490523280)) (node (lf 106115691323553) (lf 900822192135667764) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457250336) (lf 139654621511800) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 7600842271574581133446) (lf 102265050595339) (lf 693636811892932630) (lf 7600842271574581133446)) (node (lf 828759099600830600) (lf 981894680130682904) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13893165251) (lf 7822284278442500816950) (lf 13893165251) (lf 13893165251)) (node (lf 129207851638955) (lf 12349472816) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7822230220957885309060) (lf 1080962874132037643) (lf 7305703371390492999706) (lf 7822230220957885309060)) (node (lf 106114751783085) (lf 1026922980091658268) (lf 106114751783085) (lf 106114751783085)) (node (lf 5302214727) (lf 17047568570) (lf 5302214727) (lf 5302214727)) (node (lf 140204310388959) (lf 7453223270889304653832) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1279038238836817932) (lf 1117002666804314123) (lf 855774095059959844) (lf 1279038238836817932)) (node (lf 16711622837) (lf 8264961094718503436332) (lf 16711622837) (lf 16711622837)) (node (lf 186922681532436) (lf 139653681840200) (lf 186922681532436) (lf 186922681532436)) (node (lf 3227943) (lf 828747003226963980) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286739) (lf 3424565) (lf 747674509863337996) (lf 286739)) (node (lf 6375596059) (lf 128657088217099) (lf 7453376409769309945894) (lf 6375596059)) (node (lf 1581237) (lf 1144019870011621420) (lf 1581237) (lf 1581237)) (node (lf 53332287332425) (lf 1144039663368699980) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 221195) (lf 3506545) (lf 6272640663966070390804) (lf 221195)) (node (lf 10773132750418740527108) (lf 1053928084912439320) (lf 882809986475393086) (lf 10773132750418740527108)) (node (lf 8338874188302428700867) (lf 981894682009731124) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 23891583044) (lf 1144050660901060720) (lf 23891583044) (lf 23891583044))) (node (node (lf 14027071633) (lf 864785690750451723) (lf 792716003695263766) (lf 14027071633)) (node (lf 24741897609229) (lf 139652607705112) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614601) (lf 128655746875456) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411994831) (lf 7231754255613330292744) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 48929945346057) (lf 14631256203) (lf 738678305724858400) (lf 48929945346057)) (node (lf 6863008549520194945170) (lf 8265060165114212745244) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843434569) (lf 9150539929242110165056) (lf 62127843434569) (lf 62127843434569)) (node (lf 3482023) (lf 855785093397463048) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 3522881) (lf 7453340366678639755276) (lf 1597587)) (node (lf 53330676293663) (lf 136354072682616) (lf 7453340383171314171946) (lf 53330676293663)) (node (lf 106115691372703) (lf 1053958872580653100) (lf 106115691372703) (lf 106115691372703)) (node (lf 120410617757850) (lf 9150593983432754987092) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 112710479093893) (lf 100064618266635) (lf 8781442893991406600212) (lf 112710479093893)) (node (lf 30239724199971) (lf 837768496938385432) (lf 909835982286176326) (lf 30239724199971)) (node (lf 125908377182403) (lf 1053958873117524020) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911047) (lf 111060070252556) (lf 16040911047) (lf 16040911047))) (node (node (lf 7748434236364146507923) (lf 128654404280364) (lf 909809594007109654) (lf 7748434236364146507923)) (node (lf 1433647) (lf 7084324429206577840156) (lf 1433647) (lf 1433647)) (node (lf 129207314768067) (lf 128656552181836) (lf 129207314768067) (lf 129207314768067)) (node (lf 202317723467824) (lf 6493929528659879837704) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 720660063086346376) (lf 17047175307) (lf 7453367399271520305184) (lf 720660063086346376)) (node (lf 170428463505430) (lf 1117012564825276444) (lf 170428463505430) (lf 170428463505430)) (node (lf 132505178579145) (lf 1080992566315188288) (lf 132505178579145) (lf 132505178579145)) (node (lf 3260687) (lf 7453376393276635529224) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074084997) (lf 3391821) (lf 6051207677487115059220) (lf 11074084997)) (node (lf 123705863938201) (lf 128658162089995) (lf 7305766433879904206896) (lf 123705863938201)) (node (lf 9371806279240076607646) (lf 1144039661221216300) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967070879) (lf 139653010899040) (lf 14967070879) (lf 14967070879))) (node (node (lf 1302673) (lf 1026904286984699928) (lf 891794095985967124) (lf 1302673)) (node (lf 1515687) (lf 1008908581313708056) (lf 1515687) (lf 1515687)) (node (lf 8412670172896167501956) (lf 1053967669210677300) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16175112393) (lf 111061412429856) (lf 16175112393) (lf 16175112393))) (node (node (lf 117108525703317) (lf 954862086377865268) (lf 6272640667264605274138) (lf 117108525703317)) (node (lf 12819226791) (lf 8412526031313100505116) (lf 12819226791) (lf 12819226791)) (node (lf 112713566560397) (lf 17047437498) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114783975) (lf 6493974564656153624584) (lf 17114783975) (lf 17114783975))) (node (node (lf 8043492070650799079562) (lf 918844284475113544) (lf 7453250307880231714852) (lf 8043492070650799079562)) (node (lf 9076626847213796245654) (lf 1144050655263916060) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295916739) (lf 128657491820616) (lf 14295916739) (lf 14295916739)) (node (lf 3440925) (lf 7305577262904345001996) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1368199) (lf 3391845) (lf 6125039689778361270292) (lf 1368199)) (node (lf 2886000675) (lf 131957099724811) (lf 909834889216999492) (lf 2886000675)) (node (lf 106115288670369) (lf 1008908583192756276) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101313232) (lf 1144039664710877280) (lf 15101313232) (lf 15101313232))) (node (node (lf 3288473613) (lf 954848891969896476) (lf 720658409657204758) (lf 3288473613)) (node (lf 1342097980676988938) (lf 9150485864056349065240) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1646665) (lf 8412634131997808754742) (lf 1646665) (lf 1646665)) (node (lf 129207784521898) (lf 13557497930) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10256524826167014998022) (lf 1116991672963498036) (lf 936849887898239002) (lf 10256524826167014998022)) (node (lf 12953460909) (lf 139650460254236) (lf 12953460909) (lf 12953460909)) (node (lf 7449731143) (lf 7822320312737077985344) (lf 7449731143) (lf 7449731143)) (node (lf 140204243271902) (lf 828753600028393480) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10805813403) (lf 139651399639112) (lf 891802892078989348) (lf 10805813403)) (node (lf 16711622809) (lf 918836590108311596) (lf 16711622809) (lf 16711622809)) (node (lf 14295908500) (lf 981901280690208844) (lf 14295908500) (lf 14295908500)) (node (lf 3162411) (lf 693631314334793740) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 765688908372852748) (lf 1106053)) (node (lf 10805829787) (lf 1117009263874179083) (lf 7674755353052736733222) (lf 10805829787)) (node (lf 1482909) (lf 9150485875051465343020) (lf 1482909) (lf 1482909)) (node (lf 48933972287513) (lf 1144046260438564940) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 1269899) (lf 3408249) (lf 7453232284685629177876) (lf 1269899)) (node (lf 10773348927599370608644) (lf 6641602569237720039448) (lf 7674755366246876266558) (lf 10773348927599370608644)) (node (lf 55530505150531) (lf 9150485879449511854132) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369789637) (lf 111059801817096) (lf 15369789637) (lf 15369789637))) (node (node (lf 1543675923) (lf 954857684640038923) (lf 101165136805910) (lf 1543675923)) (node (lf 1351106279510458380) (lf 8855446045267516456984) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027399305) (lf 954873084648259656) (lf 14027399305) (lf 14027399305)) (node (lf 140203773452495) (lf 5534689829625983565832) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 48930482233353) (lf 125356808953956) (lf 7453250305681208459296) (lf 48930482233353)) (node (lf 169328347742228) (lf 9150503880653881835548) (lf 169328347742228) (lf 169328347742228)) (node (lf 62128917192781) (lf 128657491755072) (lf 62128917192781) (lf 62128917192781)) (node (lf 3227913) (lf 936849886690279432) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3162439) (lf 7453376395475658784780) (lf 872488965)) (node (lf 53330676293661) (lf 17047437451) (lf 882798991359115306) (lf 53330676293661)) (node (lf 105015911309487) (lf 1008926174841929772) (lf 105015911309487) (lf 105015911309487)) (node (lf 1576312652513787934) (lf 9150611997831264501844) (lf 1576312652513787934) (lf 1576312652513787934))) (node (node (lf 7527046280383705464964) (lf 774702707851493400) (lf 909828289731313684) (lf 7527046280383705464964)) (node (lf 12282290339) (lf 7822230218754297856024) (lf 999910174259609674) (lf 12282290339)) (node (lf 125908377215173) (lf 1008926175378800692) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526599) (lf 87970862596116) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 46732801122323) (lf 1116987273641295883) (lf 1071939182068957206) (lf 46732801122323)) (node (lf 7449485359) (lf 8264916049926136627228) (lf 7449485359) (lf 7449485359)) (node (lf 8634058124478159274122) (lf 119860996030548) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16174948529) (lf 7453160220494521352200) (lf 16174948529) (lf 16174948529))) (node (node (lf 828750302635262088) (lf 954868679756480523) (lf 891800693055733792) (lf 828750302635262088)) (node (lf 101717107957911) (lf 9150593952646429409308) (lf 101717107957911) (lf 101717107957911)) (node (lf 132506252353737) (lf 981896882375196744) (lf 132506252353737) (lf 132506252353737)) (node (lf 3162391) (lf 909801897425715208) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 7453160227091591118868) (lf 13221601413)) (node (lf 123705863905425) (lf 1117018060974129252) (lf 7453367408067613327408) (lf 123705863905425)) (node (lf 175926223028256) (lf 9150666019036560490540) (lf 175926223028256) (lf 175926223028256)) (node (lf 17114587295) (lf 1117018066544164964) (lf 17114587295) (lf 17114587295))) (node (node (lf 1433739) (lf 1116976279532273688) (lf 8191264177221939052564) (lf 1433739)) (node (lf 1450149) (lf 139650460221464) (lf 1450149) (lf 1450149)) (node (lf 56630151028807) (lf 1053968768722321460) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712081609) (lf 108862657576996) (lf 16712081609) (lf 16712081609))) (node (node (lf 117108525670533) (lf 1026919680147488820) (lf 6494019610548032061466) (lf 117108525670533)) (node (lf 1450033) (lf 1144013271868014620) (lf 1450033) (lf 1450033)) (node (lf 114362968260748) (lf 139653010636896) (lf 114362968260748) (lf 114362968260748)) (node (lf 16577781943) (lf 7453205256490795139080) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 119860189790219) (lf 792723700276658212) (lf 1286173)) (node (lf 101717107974297) (lf 981883686356418604) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728659) (lf 8412724213885960978504) (lf 1728659) (lf 1728659)) (node (lf 3211553) (lf 6051207673089068548108) (lf 3211553) (lf 3211553)))) (node (node (node (lf 79791760533807327459983364) (lf 3539301) (lf 7305631310497920057364) (lf 79791760533807327459983364)) (node (lf 11476983971) (lf 1117024658043895920) (lf 936857586492899398) (lf 11476983971)) (node (lf 5033730115) (lf 1116994974249844788) (lf 5033730115) (lf 5033730115)) (node (lf 15101198496) (lf 1144046261780742240) (lf 15101198496) (lf 15101198496))) (node (node (lf 5435957257) (lf 1026906483658555403) (lf 7305649325995941199894) (lf 5435957257)) (node (lf 129205167038635) (lf 8265096191712208519192) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933703852103) (lf 1026940574022533174) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129856897071) (lf 114362363281476) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10268893331) (lf 1008906381149601846) (lf 8191210137324945391642) (lf 10268893331)) (node (lf 16174686353) (lf 1053947876390469660) (lf 16174686353) (lf 16174686353)) (node (lf 14966989007) (lf 9150485886046581620800) (lf 14966989007) (lf 14966989007)) (node (lf 1148553160883421374) (lf 747672310840082440) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 88521223348365) (lf 1080976069815566412) (lf 999889283538681892) (lf 88521223348365)) (node (lf 12819325083) (lf 1026922981165400108) (lf 12819325083) (lf 12819325083)) (node (lf 14967005383) (lf 8855392030659290234956) (lf 14967005383) (lf 14967005383)) (node (lf 3309867) (lf 7305631306099873546252) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3244351) (lf 7674638245168773726220) (lf 1597573)) (node (lf 10671579287) (lf 123159933149280) (lf 999890383050309670) (lf 10671579287)) (node (lf 35738356211759) (lf 8265060173910305767468) (lf 35738356211759) (lf 35738356211759)) (node (lf 66526963769369) (lf 128657491918932) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 42333143965709) (lf 3506553) (lf 828755799856988180) (lf 42333143965709)) (node (lf 125905692565667) (lf 7527046284777389129752) (lf 999903577189843006) (lf 125905692565667)) (node (lf 55531042054213) (lf 8265060178308352278580) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 84671790792716) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10403094675) (lf 119858311290924) (lf 8191210135125922136086) (lf 10403094675)) (node (lf 11611234469) (lf 9150611964845915668504) (lf 11611234469) (lf 11611234469)) (node (lf 1486229663507824650) (lf 128656283746376) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 8855513644349823500462) (lf 6124985639985762959368) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 88520954929289) (lf 131953878687856) (lf 792721501253402656) (lf 88520954929289)) (node (lf 12148170901) (lf 1053958871506911260) (lf 12148170901) (lf 12148170901)) (node (lf 62128917192721) (lf 8412724209487914467392) (lf 62128917192721) (lf 62128917192721)) (node (lf 3178765) (lf 7305766411889671651336) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 7674755338759085572108) (lf 1409392645)) (node (lf 87046201075363972919787536) (lf 1035951066443415563) (lf 909820589123387434) (lf 87046201075363972919787536)) (node (lf 140200551866527) (lf 1080983768879988780) (lf 140200551866527) (lf 140200551866527)) (node (lf 123710025195679) (lf 139653681938516) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 253969) (lf 810731505138958360) (lf 7453340371076686266388) (lf 253969)) (node (lf 127005338427555) (lf 8486313005409049673752) (lf 127005338427555) (lf 127005338427555)) (node (lf 117111747289221) (lf 1117012566435889204) (lf 117111747289221) (lf 117111747289221)) (node (lf 16711999717) (lf 114359142055956) (lf 16711999717) (lf 16711999717))) (node (node (lf 46732801187861) (lf 102266661404683) (lf 7231844337501482516506) (lf 46732801187861)) (node (lf 7449468967) (lf 9150359765465805717532) (lf 7449468967) (lf 7449468967)) (node (lf 42336231399437) (lf 1080980471284629588) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 6272586614173472079880) (lf 2023603) (lf 2023603))) (node (node (lf 1270031589472165898) (lf 1026926274868150283) (lf 8781559994178788212768) (lf 1270031589472165898)) (node (lf 105015642841255) (lf 8855464061865049227292) (lf 105015642841255) (lf 105015642841255)) (node (lf 8855446076609906966728) (lf 8265096218100487585864) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3293463) (lf 999873890375893000) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7231862348606289805445) (lf 3277151) (lf 6272586620770541846548) (lf 7231862348606289805445)) (node (lf 8264866511433774596240) (lf 139653278654564) (lf 891809489148756016) (lf 8264866511433774596240)) (node (lf 12953575609) (lf 7822239241346715402292) (lf 12953575609) (lf 12953575609)) (node (lf 53332689952801) (lf 136355147104376) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1695879) (lf 774704900767711243) (lf 6272586621870053474326) (lf 1695879)) (node (lf 12416589961) (lf 1053947876122034200) (lf 12416589961) (lf 12416589961)) (node (lf 12027736546106338197510) (lf 9150666023434607001652) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117024664420122824) (lf 111061815083046) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 7822122132367603810436) (lf 128654941151284) (lf 7453250302382673575962) (lf 7822122132367603810436)) (node (lf 11215908654132681342992) (lf 900822190525055004) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436465227) (lf 1117018064396681316) (lf 5436465227) (lf 5436465227)) (node (lf 3080313) (lf 6493992579054663139336) (lf 3080313) (lf 3080313))) (node (node (lf 18143888187405) (lf 1035937874518523976) (lf 936849888569327652) (lf 18143888187405)) (node (lf 16711622839) (lf 9150395803058917769260) (lf 16711622839) (lf 16711622839)) (node (lf 48933972254741) (lf 1144037464076976200) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195173) (lf 7453160222693544607756) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9731907717) (lf 3162479) (lf 6125057704176870785044) (lf 9731907717)) (node (lf 15235113123) (lf 139654620708875) (lf 111063023157322) (lf 15235113123)) (node (lf 13624713411) (lf 981890283963154484) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 1117021365750136932) (lf 15369789603) (lf 15369789603))) (node (node (lf 9731940489) (lf 1116978478555529244) (lf 7453232285785140805654) (lf 9731940489)) (node (lf 6862972516324592599178) (lf 8855392002071987912728) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535120437257) (lf 8412724203990356328502) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192090855) (lf 5460866824533992112136) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12282224791) (lf 105565599039499) (lf 7674737332057157451802) (lf 12282224791)) (node (lf 12550840499) (lf 7527172387765978988572) (lf 12550840499) (lf 12550840499)) (node (lf 16040714443) (lf 1053954475876253760) (lf 16040714443) (lf 16040714443)) (node (lf 3227907) (lf 7453250292487068925960) (lf 3227907) (lf 3227907))) (node (node (lf 720662262378037388) (lf 119860995612756) (lf 7453277330577507614758) (lf 720662262378037388)) (node (lf 105015911276699) (lf 7527136367765052981292) (lf 105015911276699) (lf 105015911276699)) (node (lf 14966907031) (lf 128657491853388) (lf 14966907031) (lf 14966907031)) (node (lf 3506477) (lf 828752500785184780) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 548869) (lf 3260721) (lf 7305658327697637818380) (lf 548869)) (node (lf 6375612447) (lf 1026937269984591883) (lf 855775194571587622) (lf 6375612447)) (node (lf 1532085) (lf 1053947877464211500) (lf 1532085) (lf 1532085)) (node (lf 135254024700054) (lf 9150593979034708475980) (lf 135254024700054) (lf 135254024700054))) (node (node (lf 7379382255801213173892) (lf 3441009) (lf 7305649324896429572116) (lf 7379382255801213173892)) (node (lf 29140078338053) (lf 981870490874511384) (lf 130854232637528) (lf 29140078338053)) (node (lf 15235342531) (lf 1144019870548492340) (lf 15235342531) (lf 15235342531)) (node (lf 15772442787) (lf 1117024664687673456) (lf 15772442787) (lf 15772442787))) (node (node (lf 11879456905) (lf 102266124468231) (lf 765694405930991638) (lf 11879456905)) (node (lf 1417261) (lf 128657491427352) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 954868686601748544) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203907735759) (lf 6272523563778688778248) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 48929945346069) (lf 116560715931732) (lf 999883785980543002) (lf 48929945346069)) (node (lf 12282388627) (lf 8855337961075482624028) (lf 12282388627) (lf 12282388627)) (node (lf 44535523156041) (lf 8486457142587358347328) (lf 44535523156041) (lf 44535523156041)) (node (lf 3326211) (lf 7305703361494888349704) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335435) (lf 3440961) (lf 936849886958714892) (lf 1335435)) (node (lf 14966841503) (lf 126458467762187) (lf 909828291207708714) (lf 14966841503)) (node (lf 106115691405495) (lf 8265096202707324796972) (lf 106115691405495) (lf 106115691405495)) (node (lf 122060489244874) (lf 8486511196778003169364) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 81000834017453136196747268) (lf 3383707) (lf 7231916391796985692180) (lf 81000834017453136196747268)) (node (lf 125905692565637) (lf 8855211858086892765208) (lf 936856480538820676) (lf 125905692565637)) (node (lf 125907571876035) (lf 981901279079596084) (lf 125907571876035) (lf 125907571876035)) (node (lf 16040911075) (lf 12349177868) (lf 16040911075) (lf 16040911075))) (node (node (lf 14161207443) (lf 1026915282369413164) (lf 891795195497594902) (lf 14161207443)) (node (lf 11879686285) (lf 1144050654995480600) (lf 11879686285) (lf 11879686285)) (node (lf 129206375243971) (lf 119860459159628) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856716849) (lf 5903633718300100444168) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 101715094446217) (lf 17047175175) (lf 7453340377673756033056) (lf 101715094446217)) (node (lf 1499191) (lf 1026940572277702684) (lf 1499191) (lf 1499191)) (node (lf 132505178595529) (lf 8855464081656258527296) (lf 132505178595529) (lf 132505178595529)) (node (lf 3162383) (lf 7674728314962298044424) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 999876089399148556) (lf 4630814725)) (node (lf 123708011454623) (lf 139653010219104) (lf 909828291610361904) (lf 123708011454623)) (node (lf 9371810785588751548574) (lf 1144037462197927980) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 140202833862815) (lf 128657894621280) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 81605370723245044590002182) (lf 954846692946640920) (lf 8781532965983954173972) (lf 81605370723245044590002182)) (node (lf 11879637129) (lf 900822190256619544) (lf 11879637129) (lf 11879637129)) (node (lf 8412634141899923931268) (lf 9150593965840568942644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2040039) (lf 96767761055776) (lf 2040039) (lf 2040039))) (node (node (lf 117110136283283) (lf 918833289358835764) (lf 7305649328194964455450) (lf 117110136283283)) (node (lf 11745452199) (lf 7822230220953321111580) (lf 11745452199) (lf 11745452199)) (node (lf 1495239061920055308) (lf 15705260218) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 17114800375) (lf 7453178234893030866952) (lf 17114800375) (lf 17114800375))) (node (node (lf 120409073901723) (lf 1116998268757737483) (lf 747687704002871332) (lf 120409073901723)) (node (lf 7010591510958326464662) (lf 139653681479708) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8855446076609772716176) (lf 1144030867007111240) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3277083) (lf 6493920523659648335884) (lf 3277083) (lf 3277083)))) (node (node (node (lf 581639) (lf 3490145) (lf 7453178241490100633620) (lf 581639)) (node (lf 1335331) (lf 139653412872294) (lf 909831590682116158) (lf 1335331)) (node (lf 12953526449) (lf 918836590645182516) (lf 12953526449) (lf 12953526449)) (node (lf 12986944728738332016672) (lf 1053967672163467360) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1187857) (lf 864776894657298443) (lf 8191048005539336503318) (lf 1187857)) (node (lf 1400875) (lf 8265042148516679974936) (lf 1400875) (lf 1400875)) (node (lf 15503777987) (lf 981890284097372214) (lf 15503777987) (lf 15503777987)) (node (lf 130857656139978) (lf 111062486171696) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1237015) (lf 1080962875944468532) (lf 7453277323980437848090) (lf 1237015)) (node (lf 12953460911) (lf 128655343976476) (lf 12953460911) (lf 12953460911)) (node (lf 6375989323) (lf 1117024661466447984) (lf 6375989323) (lf 6375989323)) (node (lf 140204310388927) (lf 738665111585325064) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1279039888305586188) (lf 139651399090183) (lf 7453367401470543560740) (lf 1279039888305586188)) (node (lf 12953526425) (lf 8412535047308448284716) (lf 12953526425) (lf 12953526425)) (node (lf 1531272257522401300) (lf 9150666034429723279432) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260711) (lf 7231817308207136849932) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548883) (lf 3473717) (lf 828755799320117260) (lf 548883)) (node (lf 4228112407) (lf 1080980467862077524) (lf 7674737338654227218470) (lf 4228112407)) (node (lf 1581229) (lf 7822320301741961707564) (lf 1581229) (lf 1581229)) (node (lf 66526963769429) (lf 1117021364139524172) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 352267) (lf 3539313) (lf 6494001592850987663380) (lf 352267)) (node (lf 10773348927599370608674) (lf 8855139800492854706200) (lf 7453376422963449479230) (lf 10773348927599370608674)) (node (lf 1613893) (lf 8265042163909842763828) (lf 1613893) (lf 1613893)) (node (lf 23891583012) (lf 81372987424776) (lf 23891583012) (lf 23891583012))) (node (node (lf 14027202705) (lf 900814492534374444) (lf 891813891356016662) (lf 14027202705)) (node (lf 26941055082509) (lf 8412724187497681911832) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399365) (lf 1116998273187381312) (lf 14027399365) (lf 14027399365)) (node (lf 131407411994799) (lf 7305541231908302716936) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18143619751945) (lf 123157785698400) (lf 828753601639006240) (lf 18143619751945)) (node (lf 1482805) (lf 8412634117704157593628) (lf 1482805) (lf 1482805)) (node (lf 62128917192783) (lf 1144030866470240320) (lf 62128917192783) (lf 62128917192783)) (node (lf 3514795) (lf 882806691161735176) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 3547567) (lf 855760900920426508) (lf 1597603)) (node (lf 35736342732825) (lf 136354072559627) (lf 855777393594843178) (lf 35736342732825)) (node (lf 140200686117047) (lf 8855392013067104190508) (lf 140200686117047) (lf 140200686117047)) (node (lf 999919527894007962) (lf 1144037464882282580) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 112711552966797) (lf 123154362793995) (lf 855785094202769428) (lf 112711552966797)) (node (lf 10846928735012479320070) (lf 7084360455804573614104) (lf 936857580050448454) (lf 10846928735012479320070)) (node (lf 117111747322053) (lf 8855392017465150701620) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911015) (lf 114358605185036) (lf 16040911015) (lf 16040911015))) (node (node (lf 1220629) (lf 128654403534859) (lf 8191264178321450680342) (lf 1220629)) (node (lf 3288719403) (lf 7527046286976412385308) (lf 3288719403) (lf 3288719403)) (node (lf 8043708269824413548682) (lf 1080976073238118476) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194321) (lf 828744803935240200) (lf 16175194321) (lf 16175194321))) (node (node (lf 828750302635278484) (lf 900825487650652224) (lf 882793493800976416) (lf 828750302635278484)) (node (lf 170427993604118) (lf 139652607737884) (lf 170427993604118) (lf 170427993604118)) (node (lf 132506252353741) (lf 1117021363334217792) (lf 132506252353741) (lf 132506252353741)) (node (lf 3293455) (lf 7674737322161552801800) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 6124994653782087483412) (lf 13221568645)) (node (lf 123705863938193) (lf 1080989263955099748) (lf 7453340386469849055280) (lf 123705863938193)) (node (lf 1581121) (lf 9150620983040286703660) (lf 1581121) (lf 1581121)) (node (lf 140202699612367) (lf 1035953273251348580) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1433745) (lf 1026904284635267083) (lf 8191246162823429537812) (lf 1433745)) (node (lf 1368201) (lf 1026922979823222808) (lf 1368201) (lf 1368201)) (node (lf 1630279) (lf 8855464075059188760628) (lf 1630279) (lf 1630279)) (node (lf 1974501) (lf 114359947362336) (lf 1974501) (lf 1974501))) (node (node (lf 99516071190661) (lf 119858848129076) (lf 7305658335394219212826) (lf 99516071190661)) (node (lf 16040452263) (lf 1053941279320604700) (lf 16040452263) (lf 16040452263)) (node (lf 114912724033677) (lf 1026943872825852000) (lf 114912724033677) (lf 114912724033677)) (node (lf 2089207) (lf 828750301493461000) (lf 2089207) (lf 2089207))) (node (node (lf 8043618172539944263818) (lf 954873081225707592) (lf 765702102512386084) (lf 8043618172539944263818)) (node (lf 9076653869361651826838) (lf 837768498280562732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916691) (lf 1080983770759037000) (lf 14295916691) (lf 14295916691)) (node (lf 3473693) (lf 7453151215494289850380) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1630343) (lf 3424613) (lf 6493974571253223391252) (lf 1630343)) (node (lf 11476967587) (lf 136355146424440) (lf 936856486981271620) (lf 11476967587)) (node (lf 869299194036617376) (lf 1026922981702271028) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101313184) (lf 1117021365481701472) (lf 15101313184) (lf 15101313184))) (node (node (lf 5435957261) (lf 1008892087498440732) (lf 6272631657866327261206) (lf 5435957261)) (node (lf 1342097980609806346) (lf 1144024266716020760) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 44535120453701) (lf 8412670160794827784246) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071985919098699946) (lf 13960151120) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10256632915856673923078) (lf 139650057429044) (lf 101165405241370) (lf 10256632915856673923078)) (node (lf 16174686381) (lf 7822284264148849655836) (lf 16174686381) (lf 16174686381)) (node (lf 7449862223) (lf 981894682815037504) (lf 7449862223) (lf 7449862223)) (node (lf 140204243271870) (lf 7231871349203642138632) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 86322065875085) (lf 954875280248963148) (lf 7674755351953225105444) (lf 86322065875085)) (node (lf 9150449853405433594008) (lf 954865387127341100) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 117112082825364) (lf 8265096220299510841420) (lf 117112082825364) (lf 117112082825364)) (node (lf 3195179) (lf 8781343810401557757964) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 828759097855049740) (lf 1138821)) (node (lf 10805829783) (lf 139652204494855) (lf 909818390100131878) (lf 10805829783)) (node (lf 1417373) (lf 1144024268058198060) (lf 1417373) (lf 1417373)) (node (lf 66526426865689) (lf 1144050658485141580) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 1400971) (lf 3424633) (lf 747678907909849108) (lf 1400971)) (node (lf 11611185315) (lf 837764098891808792) (lf 909831584239665214) (lf 11611185315)) (node (lf 55531042021443) (lf 1144024268595068980) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369543845) (lf 114358336749576) (lf 15369543845) (lf 15369543845))) (node (node (lf 1812111379) (lf 954857688331354156) (lf 7305766419586253045782) (lf 1812111379)) (node (lf 1351104630041640972) (lf 9150593950447406153752) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 936859236700815496) (lf 119860190724168) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 140203773452463) (lf 5682263782215928414216) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88520954929301) (lf 126456320278539) (lf 765699903489130528) (lf 88520954929301)) (node (lf 169328347742228) (lf 1144026466007744540) (lf 169328347742228) (lf 169328347742228)) (node (lf 62128917192777) (lf 1080983770222166080) (lf 62128917192777) (lf 62128917192777)) (node (lf 3260681) (lf 101164197281800) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 7674737324360576057356) (lf 1409359877)) (node (lf 53330676293657) (lf 1026943867054456839) (lf 7674737340853250474026) (lf 53330676293657)) (node (lf 105015911309471) (lf 1026940573351444524) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321435) (lf 1144039663905570900) (lf 15101321435) (lf 15101321435))) (node (node (lf 7527046286980976582794) (lf 774702701744422923) (lf 936849887495585812) (lf 7527046286980976582794)) (node (lf 15503515811) (lf 981883685014241304) (lf 999913472794493008) (lf 15503515811)) (node (lf 117111478853765) (lf 1026940573888315444) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805726941383) (lf 96766955749396) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 29139004497941) (lf 1116987274916986924) (lf 6125039693076896153626) (lf 29139004497941)) (node (lf 3154468903) (lf 8412490002516081475612) (lf 3154468903) (lf 3154468903)) (node (lf 1679437) (lf 1008922877246570580) (lf 1679437) (lf 1679437)) (node (lf 132507124760752) (lf 7674521149379438624776) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1269787) (lf 954868683447631936) (lf 7674755349754201849888) (lf 1269787)) (node (lf 105015777091751) (lf 1144037461124186140) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085524113) (lf 9150503904843137646664) (lf 123709085524113) (lf 123709085524113)) (node (lf 3211543) (lf 8191264170624869285896) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074183301) (lf 3490133) (lf 675621313871790100) (lf 11074183301)) (node (lf 123708011454617) (lf 1117018059967332363) (lf 882802289893998640) (lf 123708011454617)) (node (lf 1441187619047604256) (lf 1144046258291081260) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9371954918371161129118) (lf 139653279334500) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1695883) (lf 1116976279800709144) (lf 8781559987581718446100) (lf 1695883)) (node (lf 12416491657) (lf 7822284261949826400280) (lf 12416491657) (lf 12416491657)) (node (lf 56630151012419) (lf 1080992565509881908) (lf 56630151012419) (lf 56630151012419)) (node (lf 2040049) (lf 111061680865316) (lf 2040049) (lf 2040049))) (node (node (lf 117110136348821) (lf 1026919677798285323) (lf 828755800259641370) (lf 117110136348821)) (node (lf 62126769446959) (lf 7822239228152575868956) (lf 62126769446959) (lf 62126769446959)) (node (lf 112713499443340) (lf 1035953271103864932) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023607) (lf 7674566185375712411656) (lf 2023607) (lf 2023607))) (node (node (lf 18143888236565) (lf 119860190339144) (lf 855785095276511268) (lf 18143888236565)) (node (lf 12953526455) (lf 8264952087519248678956) (lf 12953526455) (lf 12953526455)) (node (lf 14698569923) (lf 1053965471529566280) (lf 14698569923) (lf 14698569923)) (node (lf 3244321) (lf 6272568601973985820684) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9740205138888510980100) (lf 3359079) (lf 7453205263087864905748) (lf 9740205138888510980100)) (node (lf 12013854883) (lf 1117024657037197323) (lf 108863999901766) (lf 12013854883)) (node (lf 5033746499) (lf 139650460450868) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 1144050659827318880) (lf 15504023779) (lf 15504023779))) (node (node (lf 3288604689) (lf 1035913683047514123) (lf 7453223278585886048278) (lf 3288604689)) (node (lf 129204361715875) (lf 8412670144302153367576) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535120453641) (lf 1080983769551077430) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503521126143398363182) (lf 13288276038) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10671562903) (lf 1080963975187660854) (lf 7305793443383040573466) (lf 10671562903)) (node (lf 132504104607889) (lf 8855301932278463594524) (lf 132504104607889) (lf 132504104607889)) (node (lf 16040730831) (lf 1144024269400375360) (lf 16040730831) (lf 16040730831)) (node (lf 3162371) (lf 6494019600652427411464) (lf 3162371) (lf 3162371))) (node (node (lf 10805813397) (lf 1117004866834595916) (lf 7453250308979743342630) (lf 10805813397)) (node (lf 12550824107) (lf 128655344107564) (lf 12550824107) (lf 12550824107)) (node (lf 14967005335) (lf 9150539935839179931724) (lf 14967005335) (lf 14967005335)) (node (lf 3391789) (lf 7453205258689818394636) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204359) (lf 3277119) (lf 792710506137124876) (lf 1204359)) (node (lf 12819095707) (lf 125358956118023) (lf 828759099868315690) (lf 12819095707)) (node (lf 35738356211743) (lf 8486421102795223040044) (lf 35738356211743) (lf 35738356211743)) (node (lf 66526426767385) (lf 1080983771564343380) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 42334217805837) (lf 3539321) (lf 7231889370199221420052) (lf 42334217805837)) (node (lf 15369347237) (lf 7822194189957278826520) (lf 1071961172301512766) (lf 15369347237)) (node (lf 55531042086981) (lf 8412634130898297126964) (lf 55531042086981) (lf 55531042086981)) (node (lf 196819964190790) (lf 87970325725196) (lf 196819964190790) (lf 196819964190790))) (node (node (lf 12013707411) (lf 1008900883591462956) (lf 7305793441184017317910) (lf 12013707411)) (node (lf 95119232770189) (lf 1144039659879039000) (lf 95119232770189) (lf 95119232770189)) (node (lf 113813212455107) (lf 1080973874214862920) (lf 113813212455107) (lf 113813212455107)) (node (lf 9372026984762365821102) (lf 828743704423596040) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 101715631349911) (lf 131953878499339) (lf 891813892027105312) (lf 101715631349911)) (node (lf 12416622741) (lf 8855392004271011168284) (lf 12416622741) (lf 12416622741)) (node (lf 101553310987325458780586000) (lf 1053965470992695360) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195149) (lf 7453340364479616499720) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 909804096448970764) (lf 2483134469)) (node (lf 88521357631641) (lf 1080987064931844192) (lf 8191264189316566958122) (lf 88521357631641)) (node (lf 140200551833775) (lf 1117012565899018284) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321423) (lf 9150666041026793046100) (lf 15101321423) (lf 15101321423))) (node (node (lf 385041) (lf 819738704125280280) (lf 855765298966937620) (lf 385041)) (node (lf 8486322024707295297670) (lf 1053941279052169240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840311429) (lf 139652607934516) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023753) (lf 9932832788) (lf 15504023753) (lf 15504023753))) (node (node (lf 83418980732527781374738436) (lf 864790088797028363) (lf 7305631313796454940698) (lf 83418980732527781374738436)) (node (lf 7449600047) (lf 1144008873821437980) (lf 7449600047) (lf 7449600047)) (node (lf 44535388872717) (lf 1117009268303659092) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 6493947543058389352456) (lf 1859795) (lf 1859795))) (node (node (lf 1270031589404983306) (lf 1026926277485690944) (lf 936836689329520672) (lf 1270031589404983306)) (node (lf 105015642841239) (lf 9150611967044938924060) (lf 105015642841239) (lf 105015642841239)) (node (lf 8265082710607389065360) (lf 8412670170690432434248) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3326231) (lf 1071931485487562760) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1105927) (lf 3318163) (lf 6493947549655459119124) (lf 1105927)) (node (lf 8265006124671624773784) (lf 139653278367755) (lf 7674755358550294872112) (lf 8265006124671624773784)) (node (lf 12953575585) (lf 981884786404933684) (lf 12953575585) (lf 12953575585)) (node (lf 53332287299617) (lf 17047568602) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1433759) (lf 810733703893778460) (lf 7010456384819777716246) (lf 1433759)) (node (lf 1515697) (lf 9150449835259330035736) (lf 1515697) (lf 1515697)) (node (lf 13490512067) (lf 1144046258827952180) (lf 13490512067) (lf 13490512067)) (node (lf 131407411962059) (lf 11140792358) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7822230220957885309074) (lf 128654940471307) (lf 7674611231267590848538) (lf 7822230220957885309074)) (node (lf 11216124826914795126800) (lf 918836589034569756) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5436465223) (lf 139653279072356) (lf 5436465223) (lf 5436465223)) (node (lf 25233924184) (lf 828752500516749320) (lf 25233924184) (lf 25233924184))) (node (node (lf 10477894764999764770828) (lf 128656283361352) (lf 101166076330020) (lf 10477894764999764770828)) (node (lf 136901614297241) (lf 1144013272941756460) (lf 136901614297241) (lf 136901614297241)) (node (lf 186922882998340) (lf 9150611991234194735176) (lf 186922882998340) (lf 186922882998340)) (node (lf 3227941) (lf 675616915825278988) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10268778629) (lf 3285391) (lf 6272631656766815633428) (lf 10268778629)) (node (lf 8338730055520019054755) (lf 6346382606463792283672) (lf 999910180299456586) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 8265006135112823734324) (lf 14161584323) (lf 14161584323)) (node (lf 15772475619) (lf 139653682069604) (lf 15772475619) (lf 15772475619))) (node (node (lf 10805715085) (lf 1116978477548142603) (lf 747680007421476886) (lf 10805715085)) (node (lf 8633859947400709554314) (lf 9150539907251877609496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166948361) (lf 8855464076158700388406) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203907735787) (lf 5534653800828964536328) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 6715326495144419672198) (lf 109963646132296) (lf 891797394520850458) (lf 6715326495144419672198)) (node (lf 12148170915) (lf 7822320292945868685340) (lf 12148170915) (lf 12148170915)) (node (lf 14966972615) (lf 9150503900445091135552) (lf 14966972615) (lf 14966972615)) (node (lf 3252619) (lf 765686709349597192) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 119860995194891) (lf 792724799788285990) (lf 1302559)) (node (lf 105015911211163) (lf 7822284272944942678060) (lf 105015911211163) (lf 105015911211163)) (node (lf 16577519767) (lf 1080983771027472460) (lf 16577519767) (lf 16577519767)) (node (lf 3522861) (lf 7305649320498383061004) (lf 3522861) (lf 3522861)))))))
set_option maxRecDepth 524288 in
private def p39070 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fbc3fa88911146217c3ca87a910061e940398077018e0d7c1ae80a1014a08bc276855b0e4a163429b90eb225604342e0482190be208240ec33b00ca082c210881d26751fa699d81bf27aa1fa240ec7e511222072a18d20107524442a17c20f26911f0645087c0a85b022c076830f007e02829d9c01327661fa2a15c115030605aaa14c66f0b89509e08e8030a84b085c07241738332181a096c17302594e8e9d182eea5a3025c9684511809e1442158c0650561508e07d8561018d50863d680c6a83f07540dc53e180ca4f82a0ec10f0ae60392a0dc10f283315d4072536ba6d60292a0bc269055d50561b380e4a8270da40725411830a01caa07c8350f21223e447882f105a116aa06c1d504b5502e1ed83c88f57046410487aaa8130c1c1ae54078f2201eaa02c3372675211e45188468a67026429954038786113229ac0990a694ffe105808d27fd50061d49348a7ff04641d487aaa7fb0bbc00681b8a7ef4fdc29a53fb806a02929fcd3990fe14fde01180e48f631ec406353f5818e1e9c450879100ed4fce030818902d94fc63d380c6a67f4cfc15853ef8fd2217c3de8170a77b4ef43f453e780c24f9a9a5d34b0fe14fb69cc8804a7d71e4445087b502d94fa6030807aa7cf00e403953e5831203c41989348a6f711441b0534980c24dec42f87e9055e00340029348a6f701843cc87bd26f54f8e0ea823a903f21fc40f53e18232082404783a903724f249efd3710f894d5e00980c726ae1dea9eec85f0fe94f6e11183c8a7af082c04693d6a7b3046c9d3483f904620fa9ebc421037220849eac85f0f914dae9b580c6a7a71ea406353d1a772116a9e7d39b04714f3603080e9014201d49e5d3990f414f2608c816aa78f0d0c22442e9811e0ba29e2d3710fad4f0e43f87f2a78302849dfc7f5277b217c3d2432581260404192938ca777095c33a53b9912e209a9dbd3b5157e32b409c8b4ea76b4ed409b813b17394ed657d813d15194ece42f87828f1f1e3c42b53b18b8e198a44bc899112d1ebe3d780c690ab229442a52fd8fda4bf41ae53af8b5e1cda9d6c0ff11114eae2bb80e4a75303f43c453a780d6088c1dc817ea74b06a4231810504b54e8e06393570fdd4e8645087eca73f0624039539d91221f929cdc7d7273322443ca539180ca4e423d5c0630f554e5e070844ca72b0f6c222539387224cae995875c8f57031c3d5877f8efe1ee40b853758fde4dd41af52f780964bda9c8c03700e51e7e451879e900320041af538f82064e3602980b0a717023c032826d26fa0bac9c4c7e3270f228c3f7538580ca4df29c1c20103b2031c051936b8f4e22843ce47e181da0c3c1af4789812601240584785907e031c3c487b08ef31f843f487790f0a1e4441e936aa7031eac063536ba6d601da41cc89110714dfe3f4885f10794df613682b0a6f701cc001816aa6f302849bbc35d0f3e4dd64518802a6e702642b880e4a6df4dbc063536da6da031a9b8c8910f714dbe3dc88910f554db63d692f502d520263c28808a6d7001c26d4889812607d4444536991421ed29a7c063269d4d9e031803901e2062499bc073018e4cdc3c8536590fe1f1a9a2d3450fc14d8e104816aa6c30d341e6535f91421f829aec8a30f8520d64508834a6b706ec9acc0c70f864d5e45187a8a6ab1f4c11d535381ee08e49a8c0c7266e1f4a0e7c095039d4d3e08c934d818e1eac9a5c77f0f7205b23f3c11b02fd1eee3dd887f0fcd4d260b58073268f1ed49a2c8a10f214d0e3ea87b391461eca99ec09726794bb604c92eca6831e143f4533f8fd2031c3c287aea67b0d24180533b84da0aba99cc35d1003031c400933791421e9a444c05101611e3606680cf0899111e3c6888883a702540e94445888e037c22247058e0a1dba99ac6190b2e4c1a13cc4af0bd509de13b82790e891e3e3c7889ca66702040d953318462198a997c17907994cb60558558a6572254405c8a510151e2e44b878b104e114a994c35508a54c9e9778030a64b08dc22a532382ae17b240ac8a710294c8611a8454a63f172498ec14d0bd9203640684550f16209a98dc5b30e6d4c663a3876ea62f4c443a253158f9a4c4e44c880c86d70ddc1b580e4a62300ac0168688a61f09f41a582fea61b0d2417e530b868e0bfa419c4bb0aa1128e2518013106622843bb53098a521542983c75b0cc2171e44b889910c916f62de80d10b8d4c1600c802d09894c0e137831d05f94b5e24192d6a60302642bc84830a694bfe08d815aa5fb228440052fb81a2038412e52f3a5e6181a97cc06f0ea613aa97bc069020a068c04352f590fe1eea358c6a90d621d12979c21b0e9e195a978c0d701ba00c2977c27104e61d12301c7530c0601bc2bc84eaa5db15ec29a52eb820a085c0ce825aa5d3160c07252e78e721cfc30252e5820a085c0ce825c84cb032c06c826084bf0994066825ea5c71d1c3b152e18aea171296fc0df04c14b7623592db82160de296cc3450e414b5e04c85790a5d1826304873b0c054b5630286030ea6141a969c09908fa4b4a283c57300de141c23d84ea8a2301a40848511010d4b4e2a485710a5d4b461a58300a59f09d417e52cd8eba4b2e34792c9912a21b6452886c8b4b16942db80e4a58f04ac0e652c58b9a173c01852c386b21cb2960c275068e0afa95fc35906254af62c985971c0d) (ReplayFast.packedGroup 6 0x228c3e187ef05de1fa4006941ea8a3206c211544b831e075c9c482388f13023c199877f09221e24136944b0302067c0cb944f11221fc4177544f8f2a3e4c85a944d81e64e42a25c26d042e0ccc035817f003200b4089811b288e3d1c83380f3006e512c1368065011e084c8c285fd22f6460c27c80770f2222843f682eea8973d1c01b80f304da023c199806b05de51261368065011e1fc43f7889111461df43ca87e50f52004c03b937d018e134c276869b0ab613ac8bd544581fe024ca22544781fe024c9a581d5288b02c4a21c40f04b51e263bf84911ee645443c49409833e48023c4c20b042e03fc035817f0226046c84a87890f8b00dc0798061042e023c22787c504b51e2601b81130032082c079806101fe023c3c4826b238a50243e2c1d503721f14448879500e6064c90b540981fe024c19480b08f13044c00c808f0666024c177934b0fde075445180b1100650223bfc77f0f114e360358217033a05fa916c08d0226046c0dc81db21511e2617192468eff1244916877f05c6489a3bfc333011e09b43bf8789271a3fac8a0830b28830bac3f788a310064f229c6c26d06664e3481291a1287f03b418581d928194ff69fe943386164092a0bc11302364d2ca08d41103b2075c7e754119fee076c83b538d84da4e34185830905ae40029c6c1a10666023c17787ef1146200c3f888910fbe4f247fb80ed281a076c9c6804b20ed503604782ef0fea217c3d2934b000602829e4c33327914e360ea8ff703b641dc08d815b071e0e848c5803f05191e269c6826d011e0ccc10582ef0fea217c3e481bd01fa07543c4830705c64ff63f788a310060ccc8d093c981ee11441ae477f84da023c199806b020a085c0ce817f0226046c3bf93c91fd6419c076830b007a4fbe17587ef0fea228c42f88030f4a0d74050844f28194f261368333269607549758469204a076c85a53c186160c24800477f80d6067410b817f022609b4199877f03aa4d2c9c6c2e322d54d2e047820b288206e23bfc1050efd48b619991f722a248b48c8845101ee0ccc9a59200a713023c3ec87d510fe228c3f987c327f94d2e04782d7238a09ac18492fda5fa0bba916c08f00d6085c0ce817f02364254916900901da0c2c01e81db251f4f04176522d820a07e43bfd2eb081e1e22248c4910efe48b2945d1e305ae499a916c2e324cd1dfe916916723fa488c885808d04160464032833b04da0ea43bf5219866647dc8a890fd2012023c1058063023203b418582ed0fde1fd4451885f0f52200c3e480c7037207540ec81db2322425408281a325ee0d74227825b04364864a11856b242a1434906522d86661344916915d220a082c1d49227023201949f7806505ae505c8e6522d84da023c19982ef0fe222443f2806506664cec1719430a233082c03283a927912226031934a89a30b8c900449189221344902924f22e248b47cf91191112063494b488982320824079826d011a0cc40329407217a4a2c4449389234d222607f8889060e4e32945d407217a014410480f304da0234198806503aa07d48d387b527ce01cc03d941123c600ec276810301564a2c94a84f7251e11ec34b84c68f6b0464104879111421ed49f9541181e601ec276941105d61fbc45187a90faa200c063823b06be156c32c858b0e4a171494a541181e601cc01d928b00f6024c18380b50a9e4a542809296a80f046410493eb81e601949f59390a713501c9c582eb0d361fc43f7889111461e543d4880300e601ec063835f007613549c45407831203cc0328093060e0c248f180530162040c94a816d252e1ed428088a1280d4e7e017802d055220cc0b1538da6960baa3e3c08d2885134624884d123fa47dc7b9915121fa023c10581190f8e06fa3f4c08f01260bbc176826b060e4e348e247c781e6018404783330f8a1f1c448887f0f2a1fcc17782ed000a0c1c3f4939f23211fa603093ad282242523dcc1190416023c19981bf00c2023c3e287c7112221fc3dc87f327920bb40c48185060e46449d6909489a31244032833b09a250c41d490e322163cd4882808d041609b417787f10fea224442f87950fbe1f243f453d5811a07540fa81b9022e41523f4c0f3011a06fc0de81130006045c0ea807320aa0604028815b071e0e8487b83090519134619d806509a23d1c8b3915d21c603cc047826d041e4f9499d934922821f940c2889120ce1fc49d6830705d5134619d8065011a1344105833b244650fc88244918fd212423bfc2ef0efe1fc2268c26d05de1fc444887e526751246902924f22e248b47cf9119205a0194198808d04da03cc1048119006a0c2c175938b0fe21fbc3fa869b1122228c42f877d0f2a1ea440187a5002601dc063835f014a124426893898b1a4a2c947850725291fa69ea87e922a2459c7f5915d00ca0cec04593888fd34f54046820b2866082c046833b0fd2488c885826d0232510e0df9441a7860bbaa1bc5d10c5d1fa619d820b286e04643f4943f9efa03cc9a4943d831a48f2a1dc6572873174431647e986760194105808d0fd150de19d8065011a44147ee9389a6760c2c9c482eca86b1bfc3b953d5a7aa45441d490e2a7ab023410593d5286747f48fb90fd20120ccc08c830b037e0bb49e1d3c30f8d4f56105808d00ca0cec1d4910b1e6a44147ee80f304da00d418582ef0fe2)) (q (ReplayFast.packedGroup 6 0x42523e2d15104161ee487e82170f8a4b1e07f833904b61fa422787f3103e10823e2d151022e03fc3dc90fd04160ce40ea87c527ad4b06100944aa51f0cbc97e52478672503291fc01d273d48ee0459378a467022c9b5522d80ca4cfa453c0eb27051de60338778914b080c9b346038c061812451c33926952286199937a91330cec9ff489181164f32445c2032855220e037941c9103080c9f9487f84064f9243ec08b27f521ee19b938a80ef018403b407380c201ca03cc06100f101d60308074855f019415740a581160292053c08b014d06ee04681ba837f02340df44db80ce136a050c08b0141136603384d889bb019c26e41bd811a06f20b8c06302e105b6031816c82df018c0b7416b80c605aa28dc0910a351476048851c8147022c05148778b2a1502177c08f05dd0bb604782ec9033226440c486f913221ba23cc8a508f12136452884c8fef22943fb47cb914a1f2a3bec8910ef91f7e44887de90d322849f8477791421dda417c8a110f920b6417882c902720bc40947ff905e1ffa433c86910cd215e434885690a321a4428484590d221123e8c8690fa121c6445887a909f222c42748439116210a430c88b10e1217e45388769047208c441485d90462182418c85f11011f7643f885c8fb321fc3ec477b91461dea3c3c8a30fb911e6418847880271e1c00947838f06004a3c0c78100251df63be80128ef71dec00947778eee004a26bc0f100c2135a8d6c20b0672108280dc061040203cc0c7803703ae135a402c06528091fd608c806326c51e9e10087a68fdf08649d247e58e921d8a3e1c097261d1eb604b930a8f53025c9864795812e4c0a297c0990a5d02e604980b8816b024c05a4531813214c215fc06d057d0c1604b830485fb025c17e42ff812e0bfa180c09706011dfe04b92ce8607025c18144eb80de13aa0bfc06b02fd021e03480868167024c05940b1812602c205bc093016d124604a92c6839b02540e641cb812a072a0e8c09503a10bae0cd93d8826301b496040c786a24eaa03dcef309221dfc03d80c722ce47f4911901b011a082c19d826d05de1fd442f87c9245a491c098919b03b206f2098c06b042e067c0bf40c7866604c406391511fd645748a0808b061609b4a2040c784160bac03280c71efa404c8ca80f3006a11440ec87ad09af4f3c03940c780ca082c046833300d609b4a2a87c3282e0bbc0bf87f10fde1fd406680e11122228c42f87950f52200c3d287e501e6031c9fe8805235a4d2c001807309ae48ca8d6c0f300ca02340ea91ad246600d418581d900ee4fec1af84ed0a6e161c39285c1236d48ce7fb8195207d46b603293e700e600cc01a815b07424002402d0771f9e0c2c9e447e586663d54a1f8f1089af0c2ca0642eb811a0ccc8fb8f732322402407981d9006a0c2c94741319dc61f9c10b833300d6023c26b906722a23d1c7f5803700ca09b4079830b05d61fc43f787f51122228c42f87950fca200c3d2944d26760d7405081810262107c0bf802d2891135e04787e7042e0ccc035820b037209b417787f11122135c0bf8181033e513a26bc333011e09b417787ef11461ea43f888910fca1e543be8065041600b4089934b0fda03cc063937d0ab61a6c40281db006e004c03b84d709da13ac81a48058d36156c7e78035002601dc26b84ed09d643223f6cf2303b63c420dcc08f20124254185811703b60bb49e181b88fcf085c03581970fcd01ee248807b22ce47f4911808d04160cec13682ef0fea217c3e492470846466c3d390a903361e9c854811b011a20140ea81bc8f4f023408b81d70371108e0358217033e05fc00c8113288d01ee3bf8491084645748fb8f7d011a082c03287a7232a11443f690a100f6066c91347fb8d0a00c203dc11b00d605fc03d87ad832a48f203dc225247e0384066845101e601ec11e865b247901ee07983330fae1f64448887f0f2a1eb4403807b00e6508c9bd84ed007648ec39292330a9e17023f6c0f3031e075c9e793908f4f1e9c0cf92268f4f085c035817f003207e4a22478991161fea211c77f09221e2421187a70f863d1c8a087ed20ce066c8b547c384da023c199806b0416515417787ef1146206c3e1819b283e46823e1c20b066651423d3c3331ee645448c880f304161144a25909503364802211c06b0f86019413684231e8e45043f69067023605fc8b58225230a033408d805108a20814079808f0666024c40281d5271e228c3f782eb060e0c2405a914907420584a2980c70f4e22843e991aca8a717242b091810a9e17aa9c7c7d5235b08e40ca9182900b01441cf815a8fdb114410280f304da019404783330126063c9c887910f2a228444887a70fda1f5c40280c705d608f411c937b060e0c242c781d522924e3c8c0442384da0194047833300d6082c17787f10fde224445187950fca1ea440d945528a6046c0bf822528ae03cc063937d0d36108c22891bb284615ac8db91b10a0e46e48d6803b09fe01da211c20b0666108aa2bc20b0666507c7aa54558666023c13682ef0fde228c3d487f111221f943ca877d0416019408b934b03ae3d540798037018e4df400980770ab61a6c23884d309da13ac8d854538666023c13682ef0fde228c40d820b28a341dca0fc45108451f0e047833300d63dcc8a8919101e6082c228944b212a046c0bf80cd28a2) (q (ReplayFast.packedGroup 6 0x1ed69f281811dba09b403282e300f64f0407b87b51e8e46049f7906700a20bac87191830406140432f93d727d20c1c3cb80b10fb24f8a3dad3e527823b7403d87f503023b5c17587b49daf060476b53f182324e3a9e0c1811dba09b419782e308f23d1c8a081a52782419a9f2cedd05c601ec9e293e51e8e4fbc83382eb21c6062491f82d922914fbe136832f031e4f029f2d3c51dba01ec3fa820101ee47be136806527920bac3da8189225647bc9efc2d921ed47be197808f061200e4174933f0fe24e1c9cc93d30b1a01da3dac2d9247e03dc8f790f70f6a4fa428091f0a7af0cbc04782e9267e1fc49c3939927a616349f453c99dae063c0ca90d2a78b01ec23c93c922814f069c5944c8cb7196c11d93c502d94d564349354a6170d44390528f80560aa277cc5dd027d1fd623c8edd00f63be494780cf019a03f40818fb301ee08041368065065e023c9d182eb1e6a15842b18fb71f721dac9c1930b0fe94e0e226840508954a3e03d8edd08f23be410082e3251e06041758f3502320144136832f27060c1c9e180b0a70709b41978888a51f01ec76e84791df20bac1718f35251e4c2e0c58fb4a51f01ec76e84791df20bac1718f3502320804136832f278601ec76e84791df20b8c049806504da08043fa938326163ecc2ad805101ee08a404780b1060e21ec947933f089e1c943798409073e11141f78fb90db61daca14538381ee0cbc04793a2a617156c2b0855f0ac63edc7d68fb9044e01bc985537f82da4f7c0dd5379822e4e3a3fac3a707721fd479a52fda6f2110a77cc26d065e0bbc3f9936505c61e9c7914ecd834a096a23ccecd26fe4bf476e807b08f20434079826d065e4e0c77c927b204a0c2c01a82e9267e1fc49ee93990f4a01dc2c9887c9df34f5c079826d065e0bac981879d0f224f04185803510fa4cfc03b85931df14f5e136832f26064f5c9eccfcf032640fa9ebc7910f3a03cc185803510fa028499f807703b6164c86853cf80e600d4812538381e60cbc981879100e64fa401a903d0a0240fa981c26d270511e69bf92fd01e63b74136832f00f611e49818181034a409491dc30b006a48ea981c21904da4d2c981902505d64f067ee93a5831a40fa981c26d04324d2c91f900105b2409223cd37f25fa3b7423c818127ae06040cf930306163f3ca038fdca60709b4197887b05d21a6c3f89399274911e603d821926fe4bf476e826d26963f3c23c83a7100a4d043cc944d204a06141dc8fdc88f33b7413692fd00f608649a5937f260611e4812534b81e60cbc047830b006a4fba23cc21904da0cbc231826304b6102c20a844508860fbc1a887470eda19ac16c93c1279e11e2981c07b04323b7476b934b04b6105ca199302a69703cc136808f26954f5e136832f204a42d4185944d279f4fe41744ed785b23b5a9e1c1d5271f06ec9e182eea6ff3b3497e8edd00f64e3c9bf8eeca79b4bbc154537f83024dfa9e4c21908c64df29dfd39900ed11e607993bf022e00dc0c980771df213f423c830923e111e61368065065e023c43d82e9267e1fc43be84d30e4e1a7c23c8878a77f03cc136908921a20c2401c887b267e01dc34d872709da13f427b90d7218643249cfc581272311ec275538fa7223bb49cf805301fe03cc136832f034a4efc3f19341270e1e64174944d27d24e3c18390d30a0202d42a790d0a77f09b419793850d364e2c9d2c0f3289a4fa49c790d30a0213e4868850721914e7e91f91db247e06940cf9089280e43da9c8d37f1dd94e3e079944d00e600ec861523f81e60cbc184923ea6ff0864231937ea7171e449c1d3a105dd4dfe07f937d83f2096a76bd37d06123b5a9bec0f304da0cbc91f82e921121fc49cc944ca6f71114221874f26f30d443b653758e9e1db29b5c22326cf046c0bf5363841204640b6534b889e50cc947530384322a9420593030dd54cfe197937505d14bf697e8e94a677014c07f8329261f07e4058530d8ed60d4422547f5900a1eec3fa530b86a20392981c35108854bf61718eeca59f1a5c26452c78142001417452c1a73201ca927c47b098d491e08c80730f224da4440523f84d600e491dc2e927f201ca90cc03f04d6485605093bf05d1222644482e8a40b023c184826b251d11fe240847f0e89471603993470fe9206e0d2881aa3231d3c320876c874301cc0b8c79126d205b203dc07b02e20e84911924f04da0ce40dc44d183b613428a8c33121fb03b401f830f24750e861d08ee2a01304342df4f7385d21fc49ce8804903701440fa94448fd31d5c1e847c585de4e1c40d41b9874e06e23dcc7570791134608b88a2879f4e7415743c7878e1cf41e74421a6fe136a1d0c171066201ec1d3826d037320143f1938705dd05c603d83a722a248148fb91fd0672082c1d0900903720c2c07682ed0fe21fcc9c393dd27324dc440f88030f4a46b42278451232248040d284211ee600d443e80a103aa05c487e821704b6043490a835f0b2601da0b8c11902e1108680480ed23ee0c2c8a8921905ae4bac8e281d504d6491a1d0d151240a082c8fb833923fa01ec1d3809309a23dcc07987b921fa01ac3e2919108a21084960881b212a4e1c028811b05de0bb4133800d04d60c1c01893d7238a07543f480b9020648fc1d092008f8b45443dc90fd281245443dc90fd042e082c96387c503ea) (ReplayFast.packedGroup 6 0x13b426a869b23ce4e448f4419789a242d2083cedd00f6065c08382d288c31c443b64107866e09b423081070202042c7888f5503b208042868f351f260bac9bc8f228a1b08047d94461866e09b4170850d1e6a3e4c111846105d643ac79182ef0fe64d943d38f55033e102c12d450d9f260cdc4448f110a1a3d540ec817105a23d92286c461043214340ea8ecd0fd9222608c8209066e09b49c7918b0232082419b826d1f6e0c1c444518b841214340ea881f0432024c1a1855b01ca005419380b0a1d7088c1a184610772110a820c6ff0dd53ece19b91ee9f3f080410490ea9e8f102c224481f866e09b4047806527451626106927e8a1b0cdc136836584124fc20cbcedd066e09b4047806500f6065c08381010216043c7a38f9f1eaa3c448208fb303b24e249c782ef233608ec00193870f3a4f4c2c480a2832f01ec0cb82d39e8e0b748b541979dba01ec1b281970a1a3a5419b817105a60b748ed450d81360cdc13681d503b250447aa91a700960bbc3f893710fbe4464875941703320b4c0ad918b071e00fc186828c832f0cdc13681970a1a3e7c26893e105de3c8c79a87f124461f9a286c33702e24a2c19b826d11460bbc08987f1273a1434776938c832f026c19b826d03aa076c90c8f9f0fda0bbc3f887f326e2207c88c91ad1e6a085c0cb825aa433486419b826d05de1fc43f9939d103e1434975846d235a42d2286c2dd286220121b2cedd066e09b41b2850d208206f617787f326ca06f2286c3651dba0cdc136807b0a1a3e7c78888a327c20bbc08b8f350fe63c8c10b8197103e07d48d6825a8a1b0d9476e833704da143481688a327c20bbc0898fdd0fe24e34911d39d1dd914361b28edd00f60b7428681f524ce09b481ec8a3022e42d21b2c07b06ca0b8481e521985ba499a1b2c36503aa3b7419b826d011e01942868f9f1e22082c04982ef0fe24e1c9b893d32232156c79a904380d65092286cedd066e09b403d850d205a0bbc3f8937122323f7423592ea8a1b0cdc13693a9060e0ba43f8937106da4bac16e9267223244421b2c1d51dba01ec1b2850d207b3c441938fb68a1b41041a2833704da023c032903d243240b4821941100960bbc3f8938726e24f4c88c856d1fba40d40cc850d010d40f61a2833704da019490c923f207948660ea9246a083082c10091a69f731fc49b891189f6f07549d480b11eaa01440eb8f2286cb01ec1a280df066e09b4047806506ca098490c866b20823e7c7dc8fb7041615bc9d1504180f60d1406f82610cd64bac923902d208641047ee856f1131486603d8345011e486491f92471f3e488c7dc524786c64ea290cc07b207a0c9c90c436586ca11b481293a91f2548fe047902d2086488e1058563274548667d993a920794856074803500e547f607185bea3ef19ac13051ad889e11b48d683a70fce50c28e9c227088547368cd879100e6000c00288a2a3370ce43e093a1232a00341775195841606ea8c0c343044e506a890c2271035442e390871f220b19fc37650a18b9209e27bec47309b11c0638080e4818f088c03580c69ddb0e9c4024ee78f3e1f52756c47f09910e862c183a090f70f141df874490370d4497447b58cf21bb23d2d39b04750e863b5930a80f73bb403d8ee682e30c3490c407b82e201ec76e8331074203dc3d2915d1fd609b418582e90fe24e643da906705d6438c1718f47006a062403947b581ee077401e84788f4b1ed4771833104da3ab401a87a48f6b1ed41718f7c8fdf0e9c22147b58fde1ed41718f111e6a00f41758f228fdf09b419882e30232080478881d9271d1ed613683310f4a0b8c78847a581ee076423cc30b24290e8676e833102e201ec1d0915d1fd64504136830b01da086417487f127ba4e643d284791e8e00d4039807710fa4cfc0c08593269604348c0447985ae1fbc8a481d524310e860b8807b08f2404c1718f7d074250f488282eb2142064c91e43a185c63df401a80ed00e61e4c3cf83a1220a0bac85081db01420c3c89043a1806a01cc3c8936926c505c603d82e30f6a47f48b392231f1205c48cd881b0742497c40d80f10402023419b826d10f64e2c039487b82060cdc1368065006600ec92a854f016a0c1c174887b0fe24e1c34d939927a6141c9f484d524b1206e0c7818921520bac88543a181e208041d0910b05d6206c8544ec58cbe08ea40dc0371d890e8608c83a100720b648e94171a2ce488c3fa881b221642a40c2803702e13b5e97a878082e3082476b8119066e09b48ca817100f146569e191cd00aa46528e6c0ff0166153c8cad26109fe495276bd25f1d8b03d419b93d700e51ed6171807b0f6a47dc8ae8f7d01e63b1485082eb220a082408c881b232a3b5c890c2d923993b5e0c4817127cd206e10c881a9d8b45747629195031e51343c887c10f4d3b168ae81170fea4414104818527d51fd623180ff0432067c9be47b59d8a1ed40818ed71dba01ec3fa93c905d644840ca81892259448617580510402040c91f9121060e02d42a793df247e03dc92382d923cd448607b810304da0194197808f05d24cfc3f893870e4a4e649b893d300e64fa42ad8003007613b42e0854f110244828f7c26d27e13b5e9e093c48f6b3b143da80ff1dae3b7403d91ef0fe9491e01d9246a3df080407391eea7cb00bc26353d7a6061e4276bc4792281)))) (q (q (ReplayFast.packedGroup 6 0x4e0400582b09e8f02442b488689dcf024c07f80e49dc701540594edd8a6614d423e855891073b7410488829dbb3b7486f821122e93b76107820b0426439a451c10d23ed220e106820b2239208e07a80e901e6407226dc4db281e01da40dc21b021a5062402c67f0dcd1fee3fa925d09fe494a3fac4f309f2495a3f6c7ed1eaa03a47fb47ed81e203ac78847eb809202ca3e3c0950c8a18ec072801f03991f1632486f98ba2189a2c4c21d0246072a2adc17125c91246311849089a31cc41bc447181423b9c11d442382520df40e54365833605fa192c451040a135a0ffc20f075205aa0dcc0f3066e09b491d41718ba218dc31340bf823a08540f481ca817b072c0e7812b0c4d01ee03d87ed017a01ec81981711dc603c407480bf037207fc211902483ff06e485a819324f906e60dc8feb0846419c0c9918283730cdc13681b908464e941928fdc83731be49ec83370fea06e485e8193252d065e10c826282e301ec05e8ee302e20b7c0cb41bd8d0e1fea0cbd1a1032a49f20b8c07b08e201ec0858ee320660cdc13680bd0302065c2ad84d1037a0d0c10c825b04c63d1c335817106ca44443f383a7078a1db43998379060e3dca0b8c10b0302086412d81f503aa0bac0b8818d05a246020dec07b017a40cc771819709a20b7c0de81ff042e0cdc13687c7222106f6085818104b60754933833704da082c0de44d1866e09b423284d08ab701ec05e90331dc6065c08581810ab6119410c81f704b5161e344874486cb042c0c084650432096c0ea83648ab7042c0c0855b0b0e1f140ff82170436162493347c58302096c0ea926704da01941058edd1146046493d9119222215842fe927e8b0f0cdc1368065011e161c0ff82170436162494a92990ac21ebc9ee82e9060e4eb481682d1061a478a2c4c33704da019476e82ef0fe24e748c5912a8b0f042c19b825b03aa07d4868833704da228c17781190fe24e7440d81719fba05c416890f68ab70cdc13684d188da1f149334197821606042c384d1225e085c0cb834308ca096c1318f470cd6105c20592dd08861ccc1e2876c832f13448978217234e161c085833704da01940c0926704163b74177855b0fe64d9423585892336065a268c5870216060423684d10432096c80086f9900a41540c690d289a311b4085833704da01940c087eb04b61be40ea809305a213423f5c1ff042e1fac402c185032644b23f5c33704da1f1c82a46f98b12042c0c0825b04c6220c0ea866b0df242f486a90c9041615ac76e45898216060406f834504b6098c0ea866b0b121be608b819311464a5a2c4d0bd21ae4354105856f1db9161e085833703020b7c81e834308ca086412d826303aa3d1c2c49025006a105c20592dd08861c941d39303100a1e743c887eb014601dc411927b0b0e1be439892808b1344bc1a180930b123eca897d1a7222140f616f826d24ce065c16f9267021611ac81e80df225d40f60c082df24ce11ac136810b04b6075481e51a7830a42d2868c2d121a144be19b826d00ca06041058edd05de156c3f887f3273a4d948c5919b042e086c895d12b0ac244ba8cdc09304b6039403593d4a3170ea44025181a07e05c48f85119a4ce49ec939855f1db91f1e08c87c6a1d71d443b647c58f8a46b240fc6410cd916262ad86450b12207a268c4d121a340b40b891e289a3228c268811702e23f3a242c487090a1d12819d0332401422641f84d8a0670b7c03d5001881643aa7dbc08f06724d6a76ec08f06724e8a05ec07b017a1fb616f92268f770ea488c87bb055d02f603d80bd08e30b7c8b540c58752045440287bb02d502f60628ee301d201ec05e82df204902f605e80c51dc603c403d80bf08470c9c9d640bd818a3b8c76e807b084603c405e80bf85be468205ec0f505be42d493d80bf022e01c413680bd2786086423283430126039c12d826103623ecc2d08327016d108e0628ee301ea03c476e826d017602fc032842320ee46dc08b803705de1fc49cc939d0efa11c403c938509da134c34d8f9f2361108e0628ee301ea02ec05f80e71dba01ec3f682df216a045c01b826d00ca0bbc3f89399273a1df403c938508e213b4269869b1f3e49ca0dcc26d0372108a7cfc57309d51fb6136929521a2045c17788a30fe207549b8911922561fb493d4f238b9217aa771c07b05c20b7c7c9481b900a0e9c3f3432583721f9a169c7070ed903160628ee2820f09a49f39345055d031676e807b020e0b4c79180c505be3eda062c2df064a4004062933b23b503160808093041a080406281ff06860cdc7cf91bb00d63ecc40d91810afe46f48db91b10d3a13dc3bc9384a0030cdc9eb93e68a1b14242754325864a14327dbc33726061e449e74325866e4f5c1924fb380d6088c0724325a7ce01cc00182df066e09b48ed93c306493cd6335826285a7041c169807b1dba3c8e8b5833704da4e2c9f382d122913bce3a786410ee1143619b826d0a193b360cd815a832f065c81247ed842e1fb2268d00109a24222444c22502fd1fb6236819f04b50b4e169820b1de50b4e76e8107066e09b4169850d85de0cdc04780650fe24e1c9cc939d27a601cc9f493850ab600ec01a84ed09aa1a6c819939120690b4e03d8edd020e3bcc19b826d011e01948e682ef03aa1fc49c3832527324e749e993e700e64fa49c2855b0076) (q (ReplayFast.packedGroup 6 0x486c95791f3237e498c0c489af066222a446884d511492766a5194a113b1528e46588c329421834463549d81ba0364037806b293a195a795c06d00d601a47ba90ff0312464a78ec06d00d601a478e8f2b0326413a78ec06d00d206340c38f1ca94301bc03585c90c0d2766a5086150c222762a50ca030c36273aa4fc3e9291152762e88606a92f525c035806929373e5c0c58f2ea933060c797549780d23d3aa4ac01f002a057420a8160a927524c0c4818f20a1524e838818521d1524606c80cb291f098c208825c935f27644618237135d52361c988eda626219246fc8df11d9522e036806b08720e0c1e854898db65222448c03b09e62242a44c6d701ba032c2e28eeea90f1b44264512fa8be44baa23c0dd0196511a005c33100151de63bc82b0a77f09a4429c33d0561167e2cf93bf10a5500e02480fd010d4b1e2c084ea8ddf19fc377484b869a500a418c54d0f9311f429747a38ea21dba37bc33501da4e02311c62303a511e628d86f71062212a006c30b0f4606ec001800d08f11e8e3e4936527ba1e8c9635485881602c223cc32f08f107ae07f81eb0161520e2e9848b0e89520629087c4a8ff130402b8698a8fb07c40b2547b84b216c433854418afa1b7c24585308d6b19048c88ef323424fc4a20866d0fce0efc2e486010bd6141c35a8744a8f340cc3385477a8ee51e4545813b173551e609b813d15ed51de55d8b4d027232aa2dac023002a19d42da85af098d23b645988c7027a22ea46fd47711be04ec4765477827204dc4a45475a3c62252a39c74d0ed951c62e4946f8eae1d1242cc74b07ba1d8a2f1c5e310b2204c1ca546d8eae1812a35c751085e1dc2a34c5d10c4e1334305546789361a32a32d46510c21a3aa32c80f0729518e2e5866b0c5202fc8f4546184324cfaa2fc49d23c5488e33c87b524461b9aa2ec5290aad516e346854110a221caa2cc2f10dd112e63ab8600894f129c25c8030a8af015405c51058132025c882545585021a3aa29c86f110d51468f78874a89f18c433247058e9a1c12a25c41b0edd403e187900ea89304bc2f054478e5e1712a22c289072951062e486410e9e1812a1fc5ab0ce950ae04c80970f6a024c0148017285550f624f868c9f9341c483081d91f9150ce30b943182765092a15c5570aaa16ac2645429827a50961c988132847227c3af541fa1ee198aa0ec861101d506e09b8392a8330f9c1f0815aa82f026404985af0aa9504604c80950c7618aaa07c099012a5022a06c39310262162a04c5cb0c59501e0b383ac8d4f1a9c3a2540587da1f929ffc6770e894ff604c809527f71744325862ea7f3026404b9040a7e744642f053f18c8219ba9f7c5c50aa94fae04c809528714fa637f8736a5974b2c3ad53e183b63fea4d6c099012a26342e8862f0c9626b29efd0b922de076c81440b580aa02d29ecc1790b9217ac30286070afe14329eac27b04fa1d12900d201082e02ca2e1c10f0b851dde03282690eed143623d850ca79f289c29a53cb8122159c43453c981da03dc78153c584d20a329e1c21f07fe072a9e0c21901c94e9610d80e4a74709bc17e539b809a021a9c7c61f15f54b26964875ca717137c018537980d64de2991c5c9264527c69c589cb093a27c29c5c49f0932276a9c4c72b26ff111c44d537d830a064c886537980de18229b7c5810ed94266198833521314016197833120094d6e104811903754d361a18442a6974b043d05345a796028277cc0451df14cfe04b834901c94cee0798072a5d311d43bd8792a5cb018c9a652dd822a076c94cc20926fd4a56135830d05d14a2e3208444a5031a043aa8744a4ff11d42399258a4e70cbc135830905d113362bc84cca4cf080c9b7816ea4bf087c1ff8349088549561ff87a89eab027c2a38f5503c9491e9898826a47f21b43474165823a072a0afc1650032057a91dc5cb04f1489e2e585eaa4470d2c3ca52198206170a1f5c3eb0ec5133624184ea8987130c00e84cca403040c05a51f780aa153423e84c4a3df204c1c851e98b9617b28f3c52902e1478e436868ca3b7127c2a251cd8b9617c28dec4bb0be146ee15183a4a36f1d5c30551b18eae0f2a8d6c5c90bdd469e25a85f28b6b16d433a51a18b9217b28cdc37b0749462e25d869894d31d5c0bc83ca916322c453451818cf21b9a8bac5290c4d44be4318660a2571d5c0bc8604a23b19a42e3c5c70ebd446642b889d0ebd444644a875ea1ef218c42a85e0a1cf08dc33450df891e1a3286ac1550be1434633e867b006142f62e58626947b0714513c5d10c51265e32086709163289c2e888b091ef1c2438380e5206616ec33848b1932e23dc51e8641116202245138629217a16a42dd874f0ee21db410f90c98e12039285ec8f7103e28f2833c75f207b4ee422a5033849e09040724ec186b20c52524c3510e39265e47b8a3d144e05c447b8a3d0c7629243a787710eda1b8c4cb4a63827a07924cbc08d011e3b041fa899694934dd42be871d06a227063a7877092b3106c22a492985ea1ba247bd0331382265c045808f11ee102420387cf125225643c48317062a0a241ac8a490d9e298a819c997144e40b63a7900188523fde32587709fbb024404585950a853ece046808b03c523de046808b081623dc0f1c23503c53dce2ba85bb01c93d5642787ce8017019441e88392682) (ReplayFast.packedGroup 6 0xa4a537c33b280111e616f926283eb0ac41d392b88017229c27c8479001605bc27689d901ba032c0368a6f26f2171490d82d923e600e413482df24c603cc19881f511aa01cc08383e707b61e4495c935f056107d6036921b066201ac89880d9019606040c491bf04ba098c0ea81f5089e43f48224a6f914e13e4279816f09da276401180150d8a299475d8edf0d9e29bc2644edfa54e511c9554ebb89f21a740368ede914f276445386190c1a284c537d4b914f5229e005847902de13b44ec80dd019601bc95785c5288e1cd4959925d260e0b6436791ed114e46d40d29490914f00e4037806d242203cc19e806b224e036c06c8189040621fc46a940100e60e9c1f383e325261e4453793031e76110c17a92389007284c3f6c75329411bde9838a6488f311e40378eba88f3002c0b784f909da13cc86c81b981ba032c2df85370b8a1cd4392944700da06e484990c7214e15b423c86f72186152c2028fcb0816022c1328803061e0b6484246f780da424c34e833d0ada037406585bf0a6e171439294b488f301b484990c70d3a0cf42b685370e4a11e4a5a90c288f301b48498735214e03cc863833d0a6e1c9406d80210a963f2c04588a705fa427c1859385277a21f20dcc5370e6a1c942a4854f0dee1fb486986f701b600840488565114e0bf423c9491030242ac7e881b92145229e06c80cb00be007c1838417081e072c130880320de3f1c856905f006a0cf4453480380d6017c079833110020d7c401879f10fa3f0c1018fc08fdb0364065806d00d6017c00f908f209e42547e280f32132159401a87ed060e105c2079233039609841048203226d1fb603680db00420bf4375908d061624b237bc0d9019601b4035805f08161014130847920da423c82790951f8a03c410190990122159401a9233114e0c2c82d83f9211911e6035805f08f24164856907b21ae3f4c07983310312080c0488565006a4cda23cc06b00d2017c2b684790fda41dc82a90a91f9e0624101808b006a01cc9cc86f6801705bc27680dd019601bc036800b216e42cc84885c50b7e13cc392853721621524a2390b5217611e62b28477067a1a7423c400b801605bc27680dd019601bc03694b3240649dc94184f30b8a16fca2392710e4a14dc94385490ada0cf434e927d296b11dc23c54b380de52440b784ed13b2037406c80cb0c3213e430684ff24ea49e4509926b0b7e15240a694b9114650ec20280be801701ac005861b295f44540c491a4801705bc27689d901ba032c037806d00d601a40d988d50c3249dc88a92032506469427982030b8a16fc07892710e5e1cd42a49287249649f42b6869d08ee002c26e54ad89e649ba967c023002a4b3a89fc1fb016105be0378069296605bc7c8850124ed3fd6a56913f03b63fd2a56c1dd03ae3fa2979c1d503f2028c81c4e938d9e131a0b7ce930a0205bc0c09491295916660c490568b1751d43b0416f9d2613f428094b30b221664276806f00460054a5a816f25e6162c26492a2a5e70374037806b00d21724a5781ad23d24bca2c5c58b09fa140403792a28b17140434586970b1553263d390e08b1701bc036806b00d200548939211219a06b48f68037022a09a49f387910f264da43cf878702da07fc148820925260c1c8bf846303d6099481c81d5014505be27e85012966162c2cc89d900de23543b08895113a21b443386630d1a23340b792a2a37b17248de54c78a521b9aa5ace9309fa1404a59858b0b3213b44ec94b511aa1d8444a8855025e179ca62d4c5118d499e1d4833b24cd5316a5c88d8a96b01bc0118015034a4a8c8da816f296a13220b7c06b00de449c101806d24220084345869723da00e49f382690f221e4c9b48787110205bc148800902320ea418388a522fe4a4c19b9255247152d6037806d242201ac89380db01b252e4a508757296a0f9c22592929d2701bca5980691d2552f60578558a967165c4ec84f509de52f453a8761112a2154a5994c48f0b1e1426e54c58bbe283aa61d3b10ec152f627784f709ea01a4a5e8fa8a98308249a754bf81b2007c0e6840b03a552ee0118015297552f6011801509da52cca5dc6cf099152de06d80d9296d52ce27b84f50b16166403494af1f2e52cca5cc74f294152ce03680691eea01ac79c89d901ba036c06c801f002a527432b875723d20e7ca59815b030206947ac94b51f4252de22e844aa96b017c1d4833b115a499aa59c39f082205341f74f3b926625a41448a549e2f225440583909d1f01a47474efd9e023c6477e81d91e2d3c067808f0303b63cea780c1dd03ae3c02a58c2890d2552aea548f9089b7004400284daa95313dc27e926aa91304ec2f349d9a80a2764a4494a90fca0fa4a5554af80de01a47de84f7256152ae06c80cb04c61b6c03780690046005436b86d1295652b47d884ef1f52529c26454ad80de01ac27b9127031246d2a55c8cb0b2e234aa54c6db280a276406c80cb00d601a400f801511861f941f483e504c626bc8768f59030a1d2483c94a102c12766a0286db0e922762a53c7492941527e037806d00d213d42808f70a91352241f6949ea94b514434754a380de01a47df869d1f614ae606c806f00d644c495783a90d3a4a6c98692b8a93f1d24a4f948901ba0364065806f00da01ac03482630db60b7c16c86c70dae17144ec8fbb2262))) (q (ReplayFast.packedGroup 6 0x3c4444c8f0f09e23c32020c785019613b406e85c100de01b40348023002a01047b884f11d263dba020c785019613b406e85c11e7e0102788c0cb1e210106335806f00d21cd43978f4b073e01047d1869d1f550106037806909e201047c34f4b8cd601bc03487350e5e0e7c7a58f8509e23e1a7a5c09b011601bc035806900be0cc49e480411f463cc47a88fab0316080c2b692e51072003c26e404180d2026c9e4806f00d613c40208f331ea6062c1018f4b08e20c3c16c8f629e9703640378069003e00540ea81d902c63d1424885ea8f0b032c27680dd0b8219ac037806d00d601a402f8fb11e723dd47ac820311323c4c04580eb1e7e3ea423987350e5e3e2ca518fbf066215b43c24f3f819613b4788c0dd0b82008c00a8e929133032c00a92008f771aec0dc93790cd6036c06c806f00da01ac034805f003e005429b889905b21eec7d88f391eea3d647b38fa90406011c16f8f8b066203dc1cf8a6b1e26152c0fd8f031f6a056c183840f081202442b283db2672110c2288fa094d70cc4134830f14d53c0e0658015227d29ae91980a509aa1e849ce82b08f77002c0dc86bb26f2226416c866b00de01ac0348f031e663d4c7b18fa30316011c034806f05be3e1c07b806d1ee20cc40358f3304063d8c134839f0f763c440ea81fb08163c3c53584709e2301a403782df1f0e032c00f801502b602c4787830f12051eee1cf806d00de01a47b8806b1e66036c06c801f002a103c204841728fa056c7a283db0f76110c7ce4f038cd6036c06c806d00d601a400f801509e23dbc7988f511ec209a40c582df1f0a0cc41cf8f03081e102420b947d02b63d0c1ed87bb08863e6a781c0cb00d20054781830f227e3c32781c6411271242620883e702b522662a785490a6e1aec0dc93790cd6002c06c806f00da01ac03482d912121014781845d08ce51f47c18f871ed63d347968f891e123cfc2b280eb11313c0e227840f14d601a49e480db00de01ac02f802105fa22ac7818f11200a3d8c7948f671e963d941018f690aca4d42802c03f26ee02927b4c18b040608f2788c06d00d20cc41978f689e0701a49e4806f00da01ac02f8f0f1e063c4477f90050406159499c4a6b81b601a4010830705fa29ac78283091e0d24260dc84ed0d7616bc00f8015073e24242059045947e058a481c90307da24cc7e3d32b072524260dc84ed0d7615241cf82df05b2153c2d7890894d70c2c1878f5a9213242451fc4bb14731fb4a5386dc9213036c0348023003e005401084c902c6105c17e87b5121228e47848f5d061a3dda51cca6b12f70d644bd49ef93e227bc24d8a04915f1d44a4546f7a34613dc8cf46bb8dee22bc00589d9148613b406e80cb00da01a45018613147e3dd47e38fa909de12747dd86bb14713f1e00589d91486280c309848f10751aee2e294470d76528c51d4a3f801627645218a030c2622bc2798a03107720ec3b048af8016276452184ed01ba032c0378069115e1bdc50186131f624a8c27e849d255e411451c48af801606e47e386f70b0a276452188af09da01bc03580690046005450184c90c263f0c7d89277224e0b6479086cf05be28fc92e858d066222948da81a529293f1e00584ed0046005437b84c901ba032c27689d91f8e411636785c48def002c37b4fcf90160e4a7e3ca4301b60364037806d00d649d49079125255e187c30988cb140652e4a50875707ce25d422583a925213f0e037806d2422527c9074f21a3da14048f546f7a972291a0dcc1b900de01a479086f7219614048664e8f8c82236241dc89510aa179a37bc06900de06e479090cf09da20ec86684ff218201a40378f2100d6414c866818d0cd606b483a8023002a468431b84c5297e153c83281fd0dee3f3241dc00b0372161427680dd0196276452185c50d9e28e441d86132342280a41dc9d914861d6c44d88430a06123c24e91ad140506e674784f909e6002c276883b1f860374065806d0b8a511c0dc90bb21221a743628a3a9f8713e427b90d8907713b474784f309f213dc41d48458816073241dd0db234218dc86c806900d6008c00a866b218a415c83c81ad098a06242a794bf1fa207f483486f783b222ca005c0690cb2002c42286f71e4920e641d883925ea4e04004816c8def211432c800b00de01a437b8fb09f83226c3ad4f99881a10440ad48458cb22764005816f01ba0364037806b00d21864306861b1426235498f86092972195c8f486f71f8e21147c846f782de276403580690dee1864306861b1f8e284c46a8229029a06cc422c3e71f811bde4ec816f001613b406e80cb00da01a44228f951eda1714a2386f71f312116422800b00d20b647b34845801627640b788451f8e01a47cb8f591f8652427e3c6190c1a186c46a8a1302a625a4a4686649f8706947ac4e978e7e1ce4303484581ba032c276800b1d2e16fc0b789d900d2007c00a8fc3292a3c8c24784bb108a056c1cf840d1f2e18647e0484582ae105c4228f3a9f87037406584ed00163a5c2e2944702de27647e18fc70c3218345094fc780da01a47df8f750def1a7436286f69f8701ac0348229036605bc4ec814d07ce3c8c2478fc1108b18643b08505108a22727e0c8fd046a271274bc16f00d23a5a453c4d50561002e0b788a709f24c1c0054ebb84d200e4078818900e61e4c1c987870d1a) (q (ReplayFast.packedGroup 6 0x2c47d68faf06420c9c2ae8f87121203ec9a740a789da27f42ed8023002a01bc03485dd1f46131429b860d00d63ccc0c3811501b600840ea81eb1e1e00f451c81ed1e8a0824205841702da0bf43db8f7b0f3e028c05380ed12f528e6034806f1e1e3d4c0758a3883d713b40118015098a01b403780691ee201ac79991f70a9e02bc7d68faf0122157416f8f87066203ec972820304123d4c0f58f4494d7468446349fd825e29ac8d089fc9d2701a4037806b1e66061c0978f53035a075c4594a6b80de01ac8f486090c6e2764501ca030c32284a51fc0d9003e28fa530c06900de01ac79980d9003e083c1048f9d1e8a28fe0f683f5039528e6034806f00d63ccc101811500da3dc406d80d900be28e411d87d70faa4dc49ae888b03fe0e9c7ce845d08860fd43d38f44947301bc03481dd1e1e0364065806f00d2007c00a81d503ae3d2c05849ef8e7e17c24bdc30d1f0e0b447b14909866224224bbc4ed13dd242619b8f7692071cbc39048ab875221fa3d2c1890f4a01ca453c30f01491ec620584428c6b18d43d848a5908e146a420c7bf0c6b217431a47c78f763e4427f926a8f7713e42788f8e8f1f1e3c2ef400b80161aee31893788a0703cc198886925ca1e44001807288cf11a433741b980de1eec020c04109f213dc9414041a4ee140493a400b83721aec020846709ee13e4005850305be4a0a281c4f901b6032c0358069003e005428182df03661cd40068f9906f105a6206815a801b007c00a8413082e056a005c04108ce13e427b81b90d76002c7b09282801706e435d804108ce13e427980db01b201b403585030cde002c8d792712246482c3fa80f10312080c43f833128020e9c94694b708ba110c3b583f507e64aac8bc92350ada1a74046826d2459002e0dc86bb0082119c27c850300da01ac00f8015001643b488a910d21fe03c41cf82d9066243e40b48f031fbe0c3c006840b1206056a006c06b1e063f7c03690ff0662036c06c802128fa0bf4872910704020764006416980d613e403690ff04d203c406c805f003e0054204841728fa056c8728181011a08049f3879126be229c434400b83721aec020846709f2140c00584ed01b201b4011801502d2492c8ff919d073e0b6407881890406475401c826927ce1e443c9879727421e1c3ec823b047a113c3e3830708120a44a3e868b22d2131c0ec854f203d1f1e0ea806d23fe3c0c20c901f03b245a41fc9225066e4a520b4c1b90d76010423384f90a06002c03680f302d2480c8c98f2b05b2080c8e3803900e61e5c3ec823b047a113c22892070f8e10241fa8f0322a6076480647c781b60364036947d0886454c1d391c48a0719ac7a6928482d3010423384f91e7e14dc2a487c70a9e0c1c2818169012240fa3e3c04108ce3cfc2a486bb0b5e06e478187c7108213b401180151472132244cc289072e507434948418082119c27c81b901ba036c06c806b00d2007c00a80210d2a12eca4a81b3073e24240b1840b05fa1bb436083db0e3a110c4bd897714c20ea434e929e8f8f13b406e80cb0046005445585b50a070cc427c85370a9205a48148ffb207e0b642b288a5200505a619880f309f201ac02f8035014a1e849cc939d00e652bc0c482d9231a09a45358169055d119e0dc86bb008201bc23385030a023d8493a450380de3d8493b4467808201ac0378467224e1aec0dc8f6b0cd646d40c480f124ee002c28192a3007601cc035806f224e19ac8da8203031203c4036921101ba036c06c80cb00be008c3c887970fb208ec11e81d5089e0b7c92e833110fe11441d3929308964c3431d87c7256645fc7a381d9255a40e42a5852e8a0701ac0378467224e1aec0dc80411ed619ac8da806d242249dc2c2848f05b2140c8f6884110da202c75d44678d7606e40208f6b0cd613b4037806b00d213fc233926b0366525478885af147d16d674985c088cf010427f86bb03723dac33584671f063e142da88989f131d5c9ec489981e616bc33580db01b201bc036806b2356447c904818910fe0ea41988899074e4a248188443006a0fcc03993d724613e16037806d00d616d48d5911f241221fc1d4845d25113e0e39a806f0ff616d636785b488cf010427f86bb03723dac335806f08ce46ac7c182df0ff53e0e037806b223e01b4904887f074e0ea4944845d01b60364221806f003e00541cf840b08120fcc0ad8f03120648c4185903088cf032c27680dd0b8214dc35d81b900823dac33582d90a9e119c4848f83082e3e1451f94949f0b13b40118015029a13247c2891307da184c4994f859366184c36889c4936726cc1ac8a0e9f0713b40dc839f003e005482249c594ea0d644e2487d81e601bc03691c3200e00e4187934b10f924261cf801f002a2422233c39f01b201bc036806b003e00547c1840508221174233947d02b649348fd9109233240648b28181075203c401a91c49f0701bc03582df2212466480c91d1031a03c401a93e70f261e7c43e80a3060e0c340ea81d9244210641fc91649ed701bc93c8f4d0cdd3da694282df24c93d96107940080831aec0dc80410f763d8633a8f4d834a007c00a839f03ee056a3ddc06f00d23e447cb84f51f29010635d937900d601a433580410366525c74740418d7606e49bc800b0f7601027a5cf450f0b10240e540418f0a13b403780690082) (ReplayFast.packedGroup 6 0x4fc92492431212405a09fc0c501d2010427984f909da0374065813f0e6a1704814854f24e104fe06280f101d2010427b80cb00de005481386f7064e4c3a062c00b006e01cc0dc80c5056204fa2dac2a905c90ac6034800b025e01ac158413f8f224da43c9800b006e010427c812f09da01b4035806900be06ac45485b5234a445490187c11116080c08a927d0aca11dc09f45b5801601ac3c89369008213dc8d1911304060d7e08a816c827f1dec1568868818b010427984f924e1029e20281ca8083029c005806b00de04fc0628069025e0104158c1b102df2204a48413f814e002c27680dd019601bc0358023002a0b7c3d2813f26fa4974280925b0b6a01bc484901901d200dc29b816f0f2601ca0b7c0e900de01ac884806d23f600dc00f879f0146029416c81d503b647448b2830d02de488408393c30752493209fc4ed0f4a031400580a7006e01bc0658023002a03cc48f8185022a1ec44848fc3066251343c887930f324d7c3d9878710120b64790826905621a6c09f84c90d160a44183930e827f0d8406c80cb002a176c25d813f03aa02c4183835d06be113c392825b07da1b721b0c0cb0046005405984c503aa0d823e0c023002a152496991e909891ec648f818501e600dc276806f0f623f0ca2687910f264da43cf878705b23c843e090370a0240e23e0c269004600543e0830f0a6e0a4434584c68f6303740658023002a16d42a48537022a0614079803700de036c06c80730f221e4c9b4879f05b221f419881ff0f8240ac7ff897b08c6041c45183a70f611f060378021014602940ed88a7060e0c2c3e0914724aa472a4bdc06f00be40ec81a82112795247e079803700de13b403591270a02064c89280730f261e643cf880912123f6c48f8537014a0c3c16c90f4923f01ac037806d21f60cc406e80cb004600542e084c70e4a1a5c1af830f21e9242606580150a9e4802050c30f04d20cc487e80a1089e1e843ef939d278a0abc1c783a707dd028618780a08f8301bc03590f523c204540ff47a5814e01bc00580c50f821e92450c35908b5220633593788f8311a43e047fb86623d923e0c2df006e01bc276806d00d61fec0798881224e48440c28115289a1e443c993690f3e07fc94988a10cd628fc95887c122fd228603780dd019616fc132853725e52206079803700de13b406e80cb00da01ac0c984ff223e482408a944d0f221e4c9b4879f110216fc132853703aa028c0fc9030910301bc035911f00da48240ff92890cd628fc95291770f8308340b647a58f4a140427f92a08f4b4a8c27e92ae8f0b083c53740c5818a01bc76543618bb604fa0b7c06f003e0cc419d8337249a4f0c91040c5818a19d406288a106c2029c005818f01e200dc037806b00e61e443e0816f224a45f40eb935a82df029c005818f01e200dc03987910f8201bc035816f299203c401b806f04061e940eb8ec286c3029c005818f01e201bc036878506c2080c4409037200e05bc46582df203221fc1d383e711de0cc4a00902a91df036c06c83f50885228606280a70016063c097806f00d601a493a81ab02de232a440c00b03ba1e141b08203014e063c078803701b201bc036801f110205bc90788a103960fe41fa923725220cdca0048a180da01bc9078203031e03c406d80d90042102c20b841105fa48dc19b940126921fbc9484881840603c43d24361801601bc035910f224a3f6c0b783608f0b0364065801f002a07cc3c280b086c3036c037806b00420774477840b082e0bf448f910306160c3488482d121e90316053800b09da037406d80d9019601bc036806b003e03141018201040a081c88790fb21c2445c89494bf08ba0fd422481cb0c7607cc2df85c50a6e1cd4392818f01e200dc06d80d900de01ac02f80730f221e4c3cc93690f821e7c40481eb1fb6406444588a106620d841d3902b089e110c1fa897a818b242427680dd019603142df8537014e2204005497b8f4e3fa2440c18f01e200dc037806b00e61e443c993690f3e07ac4408fda9213037406584ed018a17142df80a70016063c0788037002a00842a7854b121201cc3c887970f321f64404823912f60ca405884150d9e0aa2440c115110125ee39a872501e200dc037806d00be1cbc4bd89fd241a484c19a8f4693fb03c406d80cb002a0084198835f060e521417e89fc92f701bc92c809112f527f6227818f01e201bc228833106be3b5419880db01b201bc18481070fde48aa4bdc06f00da01ac8fd910924a6474408a927f0eed0316053800b031e03c401b80c525821f5a062c659014e002c0c780f101b201bc036806b003e08ec0ea81dd12f6401c7fa8fdb03960fd41fc902b018a40424bdc1d501960054059854f0a96242606581d5002a02c40eb818f01e200dc06c806f00da01ac02f801f06420ca420481cb22f6451c8ad9177229e438423a93e7022a24243c940a780d201bc00580a71f2105be32e816e83d707740f54909811e09b43bd41eb81d6028a053c06f00d23ec4034806f00d63ccc276818713fa176c30685dd1f46029c0f5806900de01ac7998187025e036400f81ad1d26232c7a286090c6e07320f5c06900de01ac799811500da3dc4530816d0f7a20840f58f45147e3e7419d83a9084907ae034806f00d63ccc0118015098a01b47b880cb011a4b7478791f70a9e))))) (q (q (q (ReplayFast.packedGroup 6 0x126ca2d48a7807e229a465c039278922c608c929885d30ce4174405f8442017a35ac74f0d69212e111884a915b040c90048a38436228a452c69d116104ae110812a8f871b843e1477f868e1dfa445c6c50db213aa26dc69d09b522060e2862a90fb4c541c948538b2a1982417c289062d1fd644b875c8fdf071423b47ed811e022c14487eb862e1f063fc87bba6260e423d9c38307911ec625c87e68f5b10a43b747ab885e1e8a3d2c74f0edd1e7607f930e8f3312147cf478f8e5a4dfc3b0477981e6136a38dc74307991c6608180b689b7136c3bc46fb8e9e174432586008def192c513462380ae058a0b7c16f27c2450a039c03500e504ae09586228d8709a419d82ae89ab03f43f544918096046c0cc815c88f32cbc59b849f166111de2e58628889708840b243b58e8a11fc1b2c68300610d8635692c6866f042428a8086864b09d43d6407381d24d1403942b1889243ac22142ad82464e9a148c6850a4e1b9a0f5c037267505ae08d83b506c9031638c80e30e35028602a80b0808b013c2898086808351d43ae400b8d3a214a000c0dd019601b403584ed001601040628001008a13e401b84f309ee43fc891913112120b7c7ef910d01d202842df94470a6e44d434e82d921f2229c9de93be814301ac03680010082002c062804509f243fc03484f7226213cc89182df221a24247ef80e9006e04bc35d91330cd606b487682d903ba063c19290f902d607ac88d80a107ba23ba022c06b00d204bc79c84f509e23cdc798890905be3bfc796804526f201ac0348f39025e19ac0d68f2705b206440ee8f2911660c3c20b88b483ff1e843ef829083eb1e3c3af411590aa177a083c7e3055d03be09791a081831e2c3b0405f8c4a0732000c05f0082000427b84f90182002c06286bb256e19d423c806d2436061408a80f3289a0cc43c8936926be0b640ff91f32536041c134846303e9030602f800b0002061408a812f00d601a407781ad0d763a3c06041eb80d204bc03581ad03fa22cc0b7c1dd03ae3fb20b5c069025e01ac0d6840511810306276804109f213cc005812f25521f0448480c081df220402f40c18082002c01b84f9018a01b490e9047256a3da40458477289a1e443bb82d923e9017e02f800100160614062812f00d601a44ec88d5035a0364065846904c2102c4d0405f81ba032c276805f0b8a1c940058001030a010427b84f309f201b439a80c10fea482c76f944d066215b434e8791105e1bea060c4ed01ba032c02f85c5001604bc8d094ba80bf002c0008185008213dc27984f9018a04bc276806f00d64a9c304863100be4c1c06088ca80bf01ac037860901ba036402f40c180da486c011801509920f9c1ed86c112ea4ae451d400790ce19a2000c00b025e0004003804480bf47a4a5c8656800f010400084f109ea01a40038fa7001604bc276805f0182008c00a91a1290d0306037806b0c1218dc516405f8002002c097806f00d6184c30491a10c822862003c00b000201040978007110201168d089d9140618343098a42800f061c2788115025e01bc0358069035a1824060863700be3d44101816d0f6e1efc9b8879f107e1f5c022800680bf2424a5f805e8183232c4ec861911a9017e09780691e0207f4459400780d601bc30484f1025e13b406e80db00da01a48d68f6f118e183430988cb11aa190400388d10d3a240c7d5400781ba032c034869b0d8613742e0800708ee14dc0f58fa50a963c32022c06b00de182427884ed01b201a401180150182135446887ed0ea6231c303860d0c2608ec46a81d503ae1af424884c91e8500060058115008204bc276806b00d205bc0008f59035a080c02f855f09aa15947dd88d102da3ed43f687b70f82231c3cf8fa90932011446281eb0a963c4a02fc16f00d2002c097806b000206b44548f59018a080c03680691eea045416f8f8b066203dc972400182de0314020800b09da01a41588fbb09de157c7d486f701de1e64000820f0559000608a806900be05ac9b687b70116024400087b31e263ed42a6836081df03641d380c5001604540b7806905623eec020855f066e036c0368f7507523e84225881f01b201a400580c5022a05bc02082b11f76157c19b80cb01de098237bc06d00d23dd419886f68f3301a407d86f785be3e2a19bc06d00d23dd402f846d08c63e2c7d0833101f60ea4107936d11520f6445642b1818a11a427680dd0196002c0b788810b7e14dc2e2806d00d23dd408a80c501b209840ea81f91e2600f415887b70f7a1e7c9a080a301da3e2c3998fbf29460b449df8f66856301a40368f7503fe05b4156cfa1041228fc7a441b98e761d0c1e8416f8016031403481831eb211a40208069001606040c18f5902de3eec06c80cb04b603be0ea855f00da01a47ba811501b6036402f802103f207b420b840b1e263d2417e808b01de08247bf83371f6e1eac3f78fa0818b002c03480c5037206140c38f968373010403580691e5e13e488a40c5818a06e209fc8611f81031603480c5008204fc3dd8f96827f002c034806b018a3cbc08a806d1eda010402f89091e163cfc29b85491f26159423b813f1e9e22943db81ff055a3e341048a3f1e810ab60628069001601ac1af8f2e827f00f40458115040607ac07587a10f3a4dc43be8869055a05aa062c0c501e603a402084f709e6) (ReplayFast.packedGroup 6 0x16fa9afc615191d170e2e1810f01c60de29adc34b0f494d463a6876ea69f1bc420d9318a697174c7ff53498ba61d12446c86711194d161ac872aa6771bdc74553398af614c299bc89b10e21a82995c5850c621982994c3db265d4c3e3188770a61b0f9c0da5303846e116a979c74f24b14b769b287808fd305e43f452d5803600bc26252c18c9628f295cc3590f154ab69568aeca56f183c309861715cd4ad600e80ad097e3f02959c60f0c263772958c1f51c454ab630886151bb54aae71786191b8d4a963f392d4992b4a946c1490992123254663860d1961242695589090c32322a955cc8f0c2632a2952c6191ad92bb658b8aed0c1a2bfa94fc0930132032406b93eea537000446152998b2e2ac219dd11524063e5c92590b924d20cec1d4818501e650ba94ac67d05361a62949c61915614a4630f8c8e8a6714cc944c57b0afa4382943c5c91ffd49fe1c4838b006149e633e827ea4d7271449952638b2e4b0a7e0cfc10aad496e1ac8452a4b310a43b852558976494e23e8530a49b0e2433e8744a49316542c88dcea4730b5434c5237825e509291ac41b0ee548c609e8392a45b1b4c262522b86b2165c3c7522190fa079a90dc13d046a3b7e1ac8edea427057c908c25f1d69483ea148bc6a41b52c4a2992c2876b1d341da51e1813e3a8288fc03107120ed27d6c28127253e4602880b087e305fc305427984f23e443a782d307e13e4613c8e5e8d9708d433142798d9609e42e586291f063eb213cc6d7080a1b2c2e58629036e1fbc13c8cd919062d3c66186cf199a1d740208895091e3e4213cc6cb0fde09e436784090b9618a40db911f1cfa383c5e28daf1cde314414491c523c21f3288fd20d223e2eec88b8b38a23f172c31481b72416447a906ce67222e310a88fc87d13fa07946be809f180d09e636585cb0c5209e43a7911e84f31b2c20285cb0fde09e473885cb0c5206dc6d88e8b178e379430c8761112a1f2c4fe920b825e47a2904c36905c9481e3aa92018d061d128ffc051020202c28fdc0ad097a15628f9c5910cc147b611a8ed487e314d43b883f1290547ae1c19470a3c34c4c437839523321a428e8c5cb0bd647a423e91cb80b2131a8e3c12f0725471604f81e2a3871d4c3a242b7856e1a0c13f51ab80a215627d6d0850a6200bc011801d1f594666247812f0be145f63aa83b4a2f7172c02d917780ae17c28b2c2891c49453e1aa878b8f161d72898c38308051b2e36591312602453c29a84890e9e18028adcf0d27e5453e3a782d2a28f04ec2f0513f8c1a12742ef513780b6132289ac49f23c5424615d9090a2631b2c72f512982722b1283dd07b10e5449e0e3843d0c52449639d87708d974494365485f90be224a892c74f0dee447e1fa877092b308a44ac511785124b32887c28928c944263b9876d0e760fd431450ad899e1a7a84ac41b26511b2e71e840b178e42547c186ca9bbf1d541e646cba15a377c3658e8aa15b336c09e8ddf0d9a42b2881c5d1097143f606f825a9bbf377c51e8bc6a1f70a2478b50f58db2325a6efd0950812336c6ef8e7f18a60a2409e8e8b072e04f479b849d0daa37926efcf830eb207546ef437586ea504a875c235045e2ae2870c7470ed9436614494a4a1af0a24867d4510d21432e2058b4ea12b425480386faa12b425471e50c780a602e284ac40b212a2f1a861c2570cdd43061448390a12b1b3c84a50ad9ec64fca84ac409212942a6144849f1e6e0e5a853cadb1cd9427e3a993fea133027c2a2509599b604f473f8e11093e3cdca228c52a12715f407250918eaa1eca847c6d71d15423630793f2a10b15c4336507b90ae179a83bc48b0d1141be1aa8edea0d70a041c8505f9d7614c27e9d06b20f607647e94ebb8ae23aea82cc5d9039218a282ac49f209d414e2b88530a09f04f4822c3931e6f3cdc408503b893e010281ac43920631d443b8502b8b221502808c3832501401e24185790a614016397876c8f631ec43044fff8e9e1d127edc0d10a693f0e11a822f161d3f0629a85710ab13efe0a1812c947728ec5b94ae995d2375430f8b0e95d3186430e8ae89f6f08d45464fad813217ac2f6847d284d3eae25e90d49f4b0f5c1e340bf817e19ba7cec2351f37165c3344f99800227a27c9c00113c53e463e585f1025e27f27c6c21f08913e1e30787609f0b174c0184f838b5e19b27bdc1790c113dc69e8875a847f08fc0724f6f891614d27b6c7530d7117962f28f6b90ae21ca7b2c57d06963d927b4c74d0d713d96182802f0a693d8e30786131bad376630786131bb13d8639f87390c01073610e812303993d4e140848f0d313d4608685c49e9b0a0478bcf170ec1203640683929e9716ac3364f47912a1d727a2c57d1e87520c29a4f41827a3cfe11a81e69e6f215c2f24f31910a1ca2794c7490e893c8609e813b15253c46018838b1e1f17543a24f0d827a2ea2781c49d28e93bfe09e8edf8726491c22d4ed588b63b2e9dc875c9d87168c75dc57d0e6d3a4e25886989bbf3a2c7388bc715b7183ca144a61897e0a9e1538698948700044a04a3f8c1a183c6ef4a3b84622b6a2f1c13d0bc528e600088e8940700044e749fd846a07824ecc237150125ee3a3877092eb04f448fd40d0bcd1c7e1a5871e921318343078c948b3f03d42cf447181d611c232dc2070cb5240e2e8912a91df)) (q (ReplayFast.packedGroup 6 0x4214313556984ae4fc2ab3c1790365559602d82a8aac704e42f355618e7e18a4316848b2671557e2bd852eaabb1d0c39e8604aab35564551860f153d556e6188c450c222aa2aacc61d0c2e309aa29c72928a61a32aabd2c50bd555562e285230aad554e121842d08dd55462968626aa9f1754303554d80b653ea90cc54b24311be632586f88ef30cc43bc4215842a072aaa5c475008e1e029fac06127e95526359850c868f025c1a380e4aa8f0c0417e827d0dcd1c7e371871eaa87040c2b8854b01660074297553d8cf21ba2a6bd0950e6d4ec637f86e8a62b106c9874a6b8cfe24a211cd31503c1000e3a4800329ae099450e953d0472187430c860f01ba036400f80150e9e4de432b93b102b629aa9d8c06b00d2007c00a81ad02c6489c24793b113d1535e3a78a1d2a7a08e430e94d7263e2362a9ed53d0d76550aaa2c2290359550e001874f139228743a7875f113a219c3658901081626a2aa0c04111993e6624785850a2d000ea9e80030e9e3e643a780dd01b24de432b9227091e4ec625a804114b9000e3a7896f143a54f49d893790c62113c0358069003e0054aa095450366058446395430c1e000485c8f97222a04f400155458e9e0f9c46c5541a6f218c40358069003e005411495430496058caa081b0aa8754fc4635541845218c4a9f83e7118d54fe30794c2a7632874a9e93790c6201ac034801f002a060430e81610ebe4ec42cc553d8e9208e63a78a7a82db0f9c0d9400381e2080c11c87d727324dc403a800302d9291e09e85e6943b291c50e93b38e9e01bc03585d10c96182a933c06d00d61d0439c83cc8d8709a49d986c29ecb02bc2ab48a78dc63d923a5c0ed114d0f7e3a583de9073019493344d1868a1342210c0631071002e34e8421001500ee27e803b00e9530604694c0aa770164982815caa731d1c3b6835112f554de02580868e2f1d3438b876eaa6b1fd4443436b86d61cdaa99c059098954c608693aaa9630d649ec94b0aa5f0964a94503da07a1d72a96c1372849432638390c8aa5714843135529886610c407255278c7619c2a92c0852a4705e40d84f639ec6370430c8e28830b42e47cb81852229480e374877f0d71454692591df205245449014a6f9e9245cc8a98a6f21c9548604980990aad547e04a80990c5954762668f9f0aa1546e0bd95198c0e53c4302551782f60f32a8ac17922561d0c8d854e3a55a538aa89c7410e720f2aa88c2b504fd543e1e683cb05721122a86c2270891542e2e585cf03a54d263ab9348a9b3536439b5509829a093433781fd025617b2a83c7030dd107b631b949903da19baa4cc637144d524ea498f4f29323c7a0f8c5cb0c5a07c42f85505895a17342f8521f8dfa1ba2787c7531e1d403e90f900f239153ee04c94faa39f473c912901f061a47528e7d1cf06120c3c80a51cfa0060c2c8e75503a55a51baa5fc1c3297d0d061a08300a8df1744a375501a87618aaa7fc341068a1ba2a7ec34105f94db6066936c843b477c814830f2495048e10e812302fd53ee23e8030a9cf539c68c86131a6d539e30794e68b33060c83c85991e4945e63078ac88307060c79c818f21d9060e0c181851eb1406e8d78fa924ae431480d9178a9f3122429754f7a93a4de2a7ac3510e4553ce8b48451228553c62bf84eaa9df0deca3754ed8bb2070ca7693390c5953b631386290a62070c97841c1838218a2a75c5910a8d53a63aa92ad0e89539e30c8d14a9cb033c0668448a9c71d5c78754e18dda1c0c17e54df9826183c60754dd86fe0e0401852ad870a4ab2a64c06d01b6532260acc15188a183461854db82ea06aaa6cc0cf01a21c8a956c387006136f62ba85be95cf2b9c571861d1b792b9e30b860f15cd140e03285029b8b16443344aeda55a2bb46e28e2ca9af286453d860f148d53563ab85d5070e1d12a68d2c5006205142f652b3a9a24aae95992aaa65f1d5c99754d3815e15526bac179078d35c67cb80732051325664a8d751b1a18346d04c95992a184c3078d70a9a337ac721860d1ced533e934924b08a24692a66c11f02421d12124c0d101c2098a11fc249047d532e0928606a99301ac06c8449078d52fe2ec8628a977184c65952d98d824b626dac597249236d2a5bc015004601a403784cb0a2d3b761f487e48a3f155476e851f25d952d655a861f19154e3e9c786130c2e2a6a9c7cc0f0c3e2a7a3ddc7bb0c26185c57547bba71e3702189c7bb0ff20c4aa59c60711121802a57c13f28cd527e000890ea92f0714316548d891e0102a45c4391de5521e3789190a8b710a477954518c6e28f2a24cc5505123372a23c7f7062d511642a9448a85f127c24e8db491ef23dc3b654278b62168407253b184524ec2a0ec7530e8a0d963408364a82712a42f8540d85320a8401853298eae4ca2a04c7f7104950062e99280a7ff194c3b653f7a58239729f7c6310de21dd2400c0fb0e4e0cd440053e1893601029ecc87510da20b44428453269e1caa9ebc09927ed4f4609d8392a25f1834897530386b24c0a9e5c82511410f7e1ef87628fff1ffc43a53c9a5864f1691f8884a7870d64447c88f0e5944be2cb912e9e63165ca2f8f30a48f491c1c953bda632160c4bd53b98ca61384304539d838a50229c2c6050c0e15fc32b537f8b2615029bec13b123d371630d8dc4a6ef111c414536d81c2) (q (ReplayFast.packedGroup 6 0x94c999563587b60ae42158d74ac6718fc33985730c1158c637f87a49b6b36d49248dfeac5f00bc17e830306960a42b16c529208158ae343960aac530ffc09556278b2a1ca2b12c6ff0edd1c063818700ac4712f42f843d586f60f540a783a4ac430dec1ea8a68876b17248d0906d0bd605440a184e7255a0ed2026c057009a06c2b0fc37b07aa4cbab0ec5590aaa11f429a561b84aa19cab0cc02d003a056ab0bc13902762d2ab0ad615027204ec5a85615973e04dc65753a5a1262e6409b8ca6a12704e409d8b48a0a33154622859518412c4604c806d069e424a57ccb1115f13cbe04c857b2749064e2d58558830b0614b0a905103263cbab0ac18d030e3c7a7d8caed09fa3ec2053c411014d526e33f86790db94b8608792e09fb3526c7ec47c18b92563a188c7c10621584e25785f2ac231bc4a9e42f585ea1bb2b07d45d09525836018868705f6582e29486ec85ff02c4067810326120bfab04c5510aae581e08180b0a9ef1d0439c83c8a783000ca7b48698ac2084c434435186a24f02b02c3a90d851cce1a2873306f1580e06287210afa1bb2b00cae7217157fe2918804a4a713dc92955fd80de039401484eaabf719e434c55f98d5a14341b086dd090e1a62afbc69705c93eee23d8fbaa757043c9d555f58c5214d2af9c7650e890c962048325080557c62be86df279d4efe2b1833f27014eae1a293aaa54f1ccc2e2451b88ea146a163c2c708dd20f604783392701137626e869d107a4d049df525381ea01da182c30508120bfa244c57b09111aae2a4925289bb1a74239856d09b91a9e35586a69f7714241b041658bda4c740b24aed95da3ea427b92a695db13bc2798fba95cf2bb457392b70c3e186457a55ef8c2e187471250f19b3a183c6c24fc99c8e183c70e485f8eba217c352494d929a3f22825cd5f008235aa7ecd1a51e9e06348744195831a064c0ca904a9fab3f5418683091fb13f567ea830b21e157b66198c470c1e3162aadcbff1806183c6055559aab2556aaf5cf21160157a695691b0abcf05f4a3655e5abca579c598813b1651579e09b813917a5579654f8a7f027a2a52af1d2f52a950b4e32282d2abc31edc9c382e8a5cb01440b1442180b2058a007d2e50842003c26c5129848a19ba790cf2122522d52aefc6572a020392aeec1290395576e08495369e03064c78055d983b211c2aebc40d0822057a8e1c5c9238557562ca86689f8b027c09e81e682df05bc7e2501789765482807d00f1da60c241869016aba7123c79155d1896a3c8aa80c0d701a6026404a9500ab9f0b0419555cd861a0c2c84055cb885e3bca377c099012e1bba7fac09f0a8d3f2e88586ea9ebb4a7c25895209e0f3fd47e54f059e0e3d7478283091e113d76185830d1eb9572604b8095087244c2ae3c099012e1bb2ae2c1d904753d6e20289ac9e0f3c1c7ad830f1eed570e2668f9f0aa95706017802d071927be25d89ef231548063a69200ab7f00b42eb95778c5a55dc31355bd812e02643da42a789820a9a14ec67d053a462aaddc64b26e956e609983928fff0c643ff8690ab6f148c37355b5843246c2ad9c269072156c6128866eab5f3bcc8c8881f27e210c421995308b3f157c2cf4ee38a9e3b8aad6c2bf05c956ae107835eab530914321866eab4f0b7c17081b0ab4b43248c855238ca60b4a51fce35147e39aa713c6131c4d37561ed95229b7f375451f8dbe9c4f18647124af99c4e187457c4b118c1e185c58855a3974204ec5a9552587b65492274c4e90c11568633f870b0dd1567eacf86c7162d122624486210a69567eacf8ab9080e2b32acfcb130e1619fc37486c1161e445c55182f515995676316844b0c4d512e22986f12895566e09f8692a7cb006c9f2559981e64f9aacbc0510171565614092ccab271c2c3d55591820a0972ac7c4bb0bd5538ea718030ab1b1c2c87048818a5222029f6c74f0caa1dc290fc5d129f13cce030806300ce3cca89ec06101e60cbca10513ba7da4f9a7dfc5cb070607247df512baaa610bc3d1846f04a64322836c5c90eae05e430350658b9246842f580591d99416e2e4912a9fcf468402c85ea9fcb19fc90f494d9fce25347f24ff3823a04843144ff18b5e154237ec6fd10093f9e0ee8fe489b715b426d4fd3818a1c742c187709fa354a43b84fcd8cda043433741db9f9a076c0eb8ff29f9b3f9c0ee913c9f973fc47e6400b9fa6002c7e2cfd120d2076483c400b9f8a3f2c1348ff10016418c0ec90729fe341d40ec9064801715b40054fcba0b607648364fc59f963f147e6856d04d2002e23984f100153f967f881d71fc925360ed913a922f54d4396474b929a245c1448a0883ff00fc18781ff0e95201e3ec8806a937526c0ca818922293cb6796819503124432796cf2d03163e2aac5c02b02b5562601484c6ab0f53340ad55858e1e0bdc3745583a7aa0bf2ac0c21f07fe02f2abfd3d50f514fb69f6835caafb09dc5374ecd82363b32abdc0cd01c21702929c57124a555e604f8aa8aae70064ab955778442072a1ddc3c3077611baabac08f011a3f8aab9c02d098d4bfe017802d071a11fa051c03f01453b1628886749b4703e47624b7b80964bfa570d5731b462b841188b7aaae755cc5db822f163155ce11b8235152555c62b785630cc155be0318065075d55b6294862caad718ec31450858c72) (ReplayFast.packedGroup 6 0x49d236ac6d5046208dc5ba46d59f6e2b722c5c49f0c1e162a352c153234113f630e85c72661115e27e86d519b2256466190011906115c20d86a51926186483346a58daa33644ac8cc30d4a32b43078457083613f4800895c8d4b336c85092a688af336c3a784570ee113f64ac8cc32002320c11a871d169d115e3258cb880771b5466c895919863334656860f18e2432c76890011906256466186d519b23334656860f0eb613f466a93f318e2227443390cb112a21542ef866908162d3c09c8abf0b2e324c2ce866312b6257c01d433d86ae1bd4395403b8b0a123c3ad889f105a226c43892af0a2e3a64267803b0d4a1a7c3c8833d0e4e21a422b44fd8daa33644ac8cc3199a32b430793f318e21d6c44e88672196225442a85df0cd2102c5a78139157e1a6c27e8ed11d324abe0d48ef0a19740046418959198608d48654ccd99b63334953ccb9254b192c37d9007217933362e486d519b2256466190a10bd6324c30c8ccca2fb18b40f985548dab1b5438ec40b18e11b564ac9001280a097c5a790011906256466182351da232e466d89591986192c37d95bb09be54e42c086ad195a1c7430686d4a003336c3a78cb9200231c2877c631298542b6a2f911089fb3354247858509fa324c03884e30a2d333624784bb0b16333236ac6d5192541462e5931c9f63054425b85ee9ef30fb497149599ef2256266bd3890eb9258609c93f292b3256466d495da0ce320a4acc95d12c22564ad78c8292b319b42c28fb119ae19b43378fcd12ba25847ea895921c233624accecb12b13f562bb835092b325643374cd799ae25ec3b98cd90de254d27ddcef306a246427d8cf7919b625744b08fcd0cde3bcc10c95a49efb416c32fd1a10b92197c2f54f6b9ed61a327bcc64119b53a467d892ae989f18ec8704c2b9f9a17043364be9827a07825f0c4c3099201542aa48858aee4a9a43cc7530c0d20de328862b0c4e087c39d87749037206c07286511fa1206e3278460838319340e04817824a0e323d8c5292b3a17640ae805900a251723cdc6ed0dce0d2c39046aba1de3f547eb46a38b96503c8d08637293205c47f3811d26f211f435586030ce61f9c2c487b1070645f4266465f8cda4a943374485ab8212122eec607023652ca26fc6fb2b763eec91343af85f609fa116c2e502d70d3415f404d8b9246842f58059098e00b4240847b0c02181c112819b02fe05aca38400fac8e003c41b800f2c8e1b6c607400f8cb257b4026860f184a0134307800f17fe1d3c325925917dd003e026874f0c1e003c3ae889b113e111c416872b0e5a3094378865f0c96116420d8774809b1964007804d2ab608b43928659187e2fe462892c115362cf48288235111d0eae3258902809b0134116c6592bd901363a78c3f20022fe2007d6470f3620dc32c800f2ab6183c2028bf8801f1e6cb2388370cb2003c3a795ec801f591c3cd88370c1e196460a86c9189e1b4c6259559010a24dc4998355001e2fa40bc83db2a4a06cc0978229009a21b43e5868f0d1a50f4140848f18420b9415c822d09c2142c11f8b3d03c22fe40db95ed187e10e41c19309064908b67bd881b0a2d013632c955907b6305404281790366549449b893306aa1c944318879110a08b4394858520a201343038517096658e2026c3db02f2021426784df0d460aac99782e5009a4ab2116c2290cb21bc439395ed0cca18c43b6400f8cb255643078c15010a0d6c1ab89350c220d545fc800f07c62f74a5295ed0bba0a2c412886310f20eac379822d0836115411a8b3d258230fa116c35b06ae083c116845127ea3a421d5c69f099e1bec61f420f8de21c9cb25400f97f2556460a8085126a101c5ee94a50bba0a0440b887905ca0aac1d786a10d4a0eac10786f3001d20de30888370db60fb49718c169537192c41fc5d122e91776436880b0d1a17741c948378db62a6a3cdd647181e196436d86d30d9230c4aac8c29185618740428be12ab20f9c1aa92cd00821d74140804711360b9443882ab0d42217c37886f31efa57b441b883f0f564e1c3cd813124e601e47bc4be1ac8e303c36d8c310d9230ac3698c290cb25564042835517fe57b485695350de24b343ae82811126227440a88672c92217c15582e507c60f6c5e98be11f8e04bcb26822908a2501c0d6564d8e9e40f420d964ba89e1dd2b24c4cf0df63092856c5850e4e01043ae848f1136145c43890acac8f1964276860d0c36186460a8a9f07da4b8c6195645851248fab21d60b0e7e55b28ebc1bd0dd94546a679150a38347048eb83a921e554d6a9a8728ac8304dc09d8b6ea8db586434493110036056a18fc5cb0a5256742f842ff8cf2582cafd945d04de014c18f82fea71754a49f690c88e2b1d3432287150ed94406a3684b902f64e2a455d0bf2156415c79290791156425a877c09b1faa43bc1879100ac7f006c015815ca1fb0d348e94c91819e43f2644cc911912127c645563d80b23ab2afac0ff016d4d0e37f87aaa5fb4bf43b84da3a5ae368c28b52dd84460d3422142eb83360bac9f6817ea40b03dc22892049df3023413592dd2329368e2b8852e832306446d193431df149762bc84cd0bf217f43a2867f2be93ee692e85fd24c909b61368fb905d158ee06480d304c158e62ea85d300621d0c0d29637856a4cba7c2c1211f090b1e1638fa4a667)))) (q (q (ReplayFast.packedGroup 6 0x9a497a936300e5068632c949d0cd600cc13681170c8202340c0804d0812103c3eb87d50fa64dc49ae936305ae075c1658179034211148ca8fa08597105c79c8fdf2a860ca44ae912d21f2448c23a80430eee0b2c87f42698cb25274335803304da0604134807385ae08040eb823b01ee01cc0d08fdf064e443216bcf59034243b2134c7f3025e00cc33586410c8652740c08659009a105c204840f02ce08240d6826905ae550c194895d07b60b2c22294ed11610b5e0db8409081e0c1c7fd816f047603dc80f831b202a0ba49e3902e84d3082409781b7030219641348ffb02de08ec07b901f06360c8c80a826b200509a60978167035a08240c08659082e1024207954306420ca4193895d07b60b2c22294ed04d246341d991d484d309ac13491f884db0604026826d26c64dc497a87d705ae0b740d38f1306420ca47bf826b1ecd0b7674d83210652428c135908a85af0b5c13682090232018c04681810762069c83c82dd076703dc11d43b1882e3c4caa1832912ba3ed47b3954b1f510b7604681b7082e05bcaa1832912ba434c845954b21890b5e03981a71d360c9c85540739e260c9c7c540338cd6080ca4e81810cb20c1c019807303b2080432d84710fae00f401a937126c609b6136819b034e3ce2136d05703423c92039c66b0cb2026c0db818104da4d8c87681a103363d640b7807284db026c0db81810f6e0ec43cf81a705ba0b5c0b7919d285a4632019c181006609b213bc75726c257a2019c4130302105c1838175234a07641008471006600f40b190b8840752740c0804d082e104c204840f060e46847be8f23089619ac4ae820320ca06648b791a5205207646b842039e464b4c7be866b2342112c35a86590406069c8b78f230cb246847be86b50cd64b4c10181a712ba40a48d081a71efa19ac0c0865904db44549b193710fae196c8d2420392ba17240c0820304da21e4836844504ee0ec49b18f3921da076403943b1a6e24bd43eb87970cb648547ac4277a74a3ccc7fd8fdf207e3c4c817903926c603c42b293710f0a20f48068131202909b62e4806f0bf6141c23d86a90366050c0c083b107663a4413b93d504d90ece0138097071a0ecc136c8391fbe40bc80a826d201920e69d288391e7243b401a95d890734d8c9b887d70cb646a48cb826d2325080e0d9895d0896050c2e4818121ca450c8c18fed040603ac41c85fb0a0e11ec03786a90762454c013838d076629ba8a9c1812afa3a4241cc091030241b48bf84450aca45cc41c82cd22a51aa62e491c30d5221e29d2c20b0412446a579d3a515e604f455b54aba9562b24556455d8a761572a76c08d03ae045c87691a9237246348d7919300c611d40219604a40b422c8519205215552ae09b813918d1527602684170812103ca4e866f288208649f68d4ca93b013420492338c8235322aec55d246551067e6825b0cdd501e3b893f5903e33649f853898812352a999c40916c52fa609e887d17d14c5e09b8cb299634c5cad18139026e32c298bcaff152204f4561404d8812013420b94990b1218dc0b885d10c0a19b430487530a16133279ec2811ad64b346af450d817e4682026c4090826105c96e8c770812105c0268f3d0a1a4abe8d09219825e3f1a79ec4090826105c02692dd18ee4ccc6aa46bd84ee1fa2286d2dd1ad5013620b84090a1a4b74026450d8e921744a4c8637255d0136204841318ee103c2048413082e3cf40268d411a222db42e8813d10fa34cc6aa8393046a27f44088f3703ce06dc433853f289e18a2026c7490ba23c8c8d087e50d7a4a8cace804d0af2138c286514d8e82543a79ec409082e1b1c79e50dd8ba2486279ec6db290233343a485d109d6181c2c4956d0e92181c3f288590da20fb4a598125262d21fe8aa9139229a437443f8f3c972f38245cb8adb1bf14dbe34c95fb2ac14d6e6608b4d046a3202999cb6d1a822b6c6b54ac995922d8409d8a82959304f409b8ac896d32da469e5327a64e115a5b4cb69027a31ca90cd2190c4d203611a813d10194c9e5b3813d1a754b762e8864b0dee1d3c957c5890c094a9e69c923116c94a8e3a487e520ca181a950c00329411b5636a8d9f176608bc58952198ba2289c2c48602a40f04c415f834f2a793b3639e86068d7b57442e887491e4646843f284c1095a567476686bd0c0653c430343b18762111289ed4410c4d449e2e8864b0dee1d3c3b88fff043e5772865d4990c6e085433850a7977a333c71994291d01400671b90a717813f56001949c817f526431b80be9f6f174432595bb0dee1d3c85e85890c1651a438590069f5f1bfcadd4fa79b6a3bba7d1c65326dd3cd609481d09dc7165c2c98dfa9d23050c0a880308cb7080432d4cd9821a3f52175c11b05d533561f393328917122caf84ccd8a4a56fa661c08f227932b610d8f3492b700ac4ad4885821e22122dbc5b72c35324e1e192dc8e67043c3994b7b83322dea341c6832b09320e2b892188e3f15f438f434780da0d1a5a7c3d92aa52bb63a79522957f022caba495f8b923f9a4aec1031dc520062b1880092b70064a76495988624d6a434c651224d1c9e1c292068e37015c993465b81d6571227fc24308dd13ee0c5865a89eb1cec38d44f189f62bb427c84f509e23e9a27dc72710d213fc27d8fae90d34a842808fa28e4f3a44951471da956) (q (ReplayFast.packedGroup 6 0x12478f8061022e19d485b944301ea1404a7280ff021642bc74d90a504160ccc01a855d216a066c18e909d05da1fc49c3939927a601d42af81850bfa42ca0cdd0a500c20c1c19588a7100242ea08bc4090826105c08c94ab02be19ac838822f15950126209841702be102402681cf2956418408b819b00923a6c0ec907083370cdc33a411995062d8430b8b6a822f105c082944281ef013420b84130812103cad4817901ee031c08b92332ab9031e00a801f00d2031a08bca69265e0d3422493f5232103de0bc875712be468435a8f2329424534076d4d528e2056c07692ac81e353c474b40ed88f641b2075c66f033e085ca2040e9809a10242078d0880f71c3c402406381aa4ab413b403380661024026806280e731dc5b6813d1a81018e40f8d4c806710240268417293a56a40e7803322de52741ed8409009a105ca4e95a9039e00cc03983271fda0c8c8a5803f030219642078307006e45cc0319143040a11c4075816f0336069c1628a6e80c700cca4e8409009a105cad481cf00e60c6c8b0917306720c9c55f8fed021e060420788a3034a067c0d49379230e41a4872860925ce220c7a495ab00c6075c074937100f6460a063c163036101ce204804d082e5274ad481cf006601cc1ed916e80e75274204804d082e56a40e7803322d2060432c840f006e45cc199916f00e653cc12a88a3034a067c0d49379230e1824973888320d243947a481d706be018c079918326e2024403dc567270101ce1838333030201cc8a181a5033e06a483490e51e9207ac9a395aa80e708140784037a5164dea019d49d006619bc01b8073033e492ca4e80330cde01cc0cf819d02f21f9c0db8181064e0c1c9ef8d7080e700dca4e803322524de47e682030302196402684170826182497381d700e60d8c304857326f2039400b802502c6569a039d26524c201cc8864037a93a00cc89493790cde3f340db82030cb20134204840f006e031caae860925ce03b42b981d728c24dec9a480f708920d3403d40f7a322142c1b040c782f226b40639191088903b69bc81810c1215cca30811701da44cc106856701ee1f74661820081db06049bc86090ae6518408b804d082e104c10493630f7e217407b93630f6e4d741048119037603b42b492bb19b2005c0128a0112a6058c09e90da81db4d8c3db884725ea082419794c1198603b47de904709aa257429b851b2551045e920910700e7083411e4037a93a00cc33781810cb2013420b840f060e00dcaa18321065201cc1058117034209a411d9241047a441a134d1f521f208f62b3884126c508ee0c0826b05d21fc49cc93712b324d8c100cf39035244520d0d23d23e244b413595e126c5045e0cf819d24fa0ccc1058f9700c203cc942808d0ace18d2039d29d252e48bc10685670c66216c3ee937119864d8c7d092eb223500dea4e803322524de43378fcd030219640268037253a0834039911b0c124b9c9b181d70f7e4a5c42e80f78ace18ca039c19f24d100dea4e8033225219bc7e681b70302013420b8409006e03b4039951501ee045c88a87e727be2d8a08bc3332982159c94240f7a93a01cc019866f036e06040268307022e1f9c0ce927d25a603dc7cb927127be224493b40f7a93a00cc9bc81b7009a17fc07b8741090e4b5c7a5925c81ef44a47e680f6822f5274019912926f23f34026860925ce03de0eb927c80e703b4199820b293a00cc89493790cde3f340c08659009a067c0d4860925ce15cc07b811700e606840ebd37309064b5c9808f4b05e21ba43878f9e834344b47da8785242d045e8998fbd0ff6487207bc355068e573a039c08d0ace18d4a6080611e7100de1998181208e40a40d2819f03523a6c7ef8f1326c603cc97a94c10f2e159c2b7944d207e4124588900c806700cc01b9029293a080c3358037234a080431f86410c8618c40c08659009a105c2098409081e0c1c049954306420ca4193895d020601cc034804901ca0cb407b92e5035e05e422294cf01e242ac7dc9251244a475492b81170086075c03384731df103de1968201030200b40898175035e047c13b8445299e03c4886806304d103c607b835d100e08f2039c1b3036a05d49724037806619ac31f86410c860234101949d030219640268417082601cc030803701e23fec83c954306420ca419392e512ba46e48cb918d233a044c8d7826b00724ba4acc40f18cb2527432186410c7e19ac0198073006e060410080f1034208ec7ef93630f7a4dc497a93410fae1e5c11e826d203e0c8c9f3900284db1024207959908a2400c817831d0582111480a8eed201908ee335949d00e601c432080330cb2190c31f8037034206b403082030302013420b84130812103c18380932a860c84194832725ca2574081801f02260394196826904764e54030808d22364a5c91791e5251a4d8c23a826b00723b5a134c08d244a47549309257221a09acaf19362847703c41008451047a44ec3eb90f926e24d8a0d0c409081e05e40cd84451d3642fc1908329064e481201bc07103020134204840f025e045c01b81ad00d605e42fe89ad088a08ec0d087d526ba1e9a11dc08d236a46a41058ffb00c2105caa1832106520c9c4ae810301ca0cb48dc9197231a46748d784750aca09ac0799356834308040eb80f1047501ce019866b293a060432c826d0342) (ReplayFast.packedGroup 6 0x116c0979544900f052c20b86d9263e15ae4d9891288b3052c10883ed14264144516414b8296116440f414b829615aa402c06f00d201047cc8916829701bc03580690c122014403824d035a04bc0a5875d112a202c1c9896e900f18c40358069143a3f54a9f814b2a892016318806b00d2190450e860f2a7e1d7c1148895288a06b22b5c21107c615ac2ed8015003e058c3e980d9019601ac03481ad04520984403875d207a225420d880b07262012403c7d3100e40f420d8ef31201201e3e9813d207a106c402cef312dd15ae36c821107da08443e988fd0ad6201411483e31dfe25a2402c211100a0f8c4b448058bb601ac034801f002a0e3c3dec163035915ae4e2893308122682281c3e3042113d620d943488b30fb410843a982a64a82132cf232ba2123caa0421190720844a6283a908b2099410880d90196211c3de8261025e052c7e3894888b30364065806b00d21ef40d9814d04c10ea613283a908b248643de4459900a1ef40a995d11e4652344aa43a98752099610887e5142601a403581b30f7a053413287e50d6a29ea108c7e5108208444b484071341084641c821108b2211450e4459842228742ed83a9900e01a403581b30752106c779840713510ea63e9822920790846420883904220ea4114884700d601b493384f508b10ea6108926700d601b427a884110720ea422cd4ef1175084642d82110753183c037806b0c121ef4318812f283d084642d860f0cb21f4c41c80d9019601bc036806b00d222a413188bf21d2467c8c78f4f0ebe0ea4a9f889f0ad60844416850308b1216e42088390452211c45d84071181211e03580690365210641c806b00d2210409781b111b24ecc46448459d1e4de2403c06b00d2201a420c7e510720e3c2ed806b00d24de441e88d50366031c1268fd5276628b241ed37900d60e3c2ed8069211a287432088d9100f201c0d9483980d601a47ec80d90196060412d806b00d207dc0c2481f945a4ecc53d4807849a031a402c0011003274c9d989e88ff701ac03481ab29264a6a3f9c9f112ee273a3f8c585122d1f76037806d0cfe1c2c7b447d7a32228723ead4c70e7e45d23e9c9c9276626e23dfc3e70f7b01a403581b08f6f1b9c376834b2b051e9e3d38d130b2a347a3d3c5910b2e34ba3cbc5a30b66577a3c2d34f08a51dde9268f108d7b1d3c16086068d534e2ca9487a48cb710e4b124639991232ac24c8c9e8c6b39cc6ec8e2a8c67022c0488fea8c4318842bd94f88c47034c224c407089115ce96285f08ad34d24a71405f805a017a2b3c7450abf17642eb80308abb17443f287490c6e03ae07586048a3719d410d866c8a0f19e403d879a8a03188c210869885bb19e416e447584622daa238c5bb0e6d0ff6426937e87671a1c17986e8876304c43744363908a100a1afc21f07fa57721aec0cd01c217121a3c6850d0e3a4219cd309265645d2197c27921790cb607892e68657184c3078c1286530f0c0b543278ba21812191ce9b21460c2c8554321ac2a2a3c09e8ac0863b573474d431b8c7218aa007cc27001e30ba176c49f20f650f2174c12b089617b2050c5550142154216ec29f0d310b2e2c2952683770bcc3439510834f1d4431d8770809b1a1c13f403381da0134019938881d3202c0dd4033809a105c2048b630812104c20b82cb058a013469a8413082e102416582c5280a057c0d3813d05ba03a411a840f0066484216ec04d006610246a142c5858a0ba216bc2dd05ae4d7c65442dd95622ae43068ab4858b0f7c3a485c91e464a8c16292ff05b90ba62e491a11e464a8c162961905bb1424a7842c58e92172416242d78c36184464542cb81da01343639388858b1f94832860484d7172413542c18e9e11ec7d184ea84d717ac836826b20b509de2ca872c84db0214ab341a182f20f6c8d840ed806601342048d43009a10240d381a101da50943078d3484d711eca7840ed809a102420780ed1a1109a62e491a120da3a4423d85ea81db0134204841716c6069c0d09425009a10244c68235034e068483784090826187430c826900664a8411a81a7034203b4923932084d317242f5848f158e57440208ace81db106c2e485eb234201342048417034e068420980ed10fa079c04d82690e9e3532134c1430826102497f871b1d224f54195423d8ee2219c31886ca81db05442e4875720da03b423d87410d7a3a4211dc70b1009083610c93ec839f3cd40e7821f14d1082665a860f194d080e95680310d0e51c2100c0172b1106ee4318825046e06ec99241eb976e183c5d141d7a23244fa0ddd3150cc506a620d9630834304bc8d081a0834f1024209804d18d506862048413009a31ac0d08409009a105c09e8b62834310240268d34833f31a4a928ac8833b12c4afd4033809a10242078033023235320cdc57d0a5d04663a786410ee24fc410c92fc822f190caf340f783163c5207ac093065501d679095eb262e2e8a030c02502b500ce42c8032809308bc0ca8f1880670134204898d081200cc320804d1a9900ce20b80490066103c1ed94408093013420480d9019a0384321866f1f763532019c0330c8605f4337955d2b6900ce07b8757082e104c204840f28821904a64803312be4684b0c815b255a046ca874033881e105c07b803328821904204804d039e03a4209830702be0464a559061011a))) (q (ReplayFast.packedGroup 6 0x420483e9087211641340798331031a136ca9a88d282d3005400f816300d601a4063818511be22ec41e88c68007092c40f800302d201bc0348517091e1b4c020895482d3207c00186d302d201a40378517091e1d7444a886d04a252dc34694b914b90946034806f0a2e123c3ae8895101621b4005806d002a0084257841705520b941f3868d140a4f4446641698eba225440581690da61d7444a880b11e6430446d840911c505a61c8941b24620e4c140812f2342002c0368069118e0f9c17240d982764112001c2632342000c005801f002a19d412b825102d1008e005801f002a5062001c263001601bc0358a1d01b23e4c1f383e12536000c521861d0b92182c31892370002002c1f3929b0c3a0f84521952d11d21d7c44e88670be2008c25d841713b643eca4f4023804600544e584c710a61b3c4f040d984c6036410894910ff503667c98263000208440978a1d01b2032c036806911860b9430e82810ebe225440583951486055c12e88e904623b22131c00b1f260a34131840d05d90c663a18ecc85db002c00f80150822058a146c00b0002280c1f383e12536250430b952d13a628e44bf93b328a24f02131c06b00d206c4037806d00d601a40c288c305ca4b3c278424b881a002a108c3a92341074e3188585260d06564299627030f18c4378876c8307002c03588470496031a0b0c50f244d052e30b813905d903de04f831881db002c035806904ae06ca059c06d1e3a425a024c19501ee012203bc86f0f99011e048808d21c500463a185f0801b18dca34400b80020374065800b002202cc4ee8047001a171400093790c8201da059c00b0db61b24532800d029623443e980cb00d601a49bc8631195a299ca5c86411416287457c82370cc6060c87b40478d8e1b244f1400d8422000400582df0296037406d80d9019601bc0358759008e21e49bc85d100ee1f7432093d70d92003494d40778d9227a2023c00100de01a44ee8517091e299c9bc814b11a20364065806b00d252e43208a0b04c62be40c1883a8023002c00086c50db22772006c0d90296032c1318a1d001600043e98237001a18743088802801b01bc0348f2b1eb246d48dc919d0aca1de2005c0110016052c10887d300de01ac034804701da235452a86d905be29d4006893324d601da006c00b01da011c0b08417001901260358069032a3c9c0c38f18801b1f4c0a588d501b2032c0358069003e005412d88fd016610240e5800d02de3c040244161829623543e980d90196007c00a841704b623f40b090a102b9058603580692c2616645098139009103b636d804680ef0a34796888f104a161443690df0a2d011e008800b042200047c989db07ca290ca528289121e011ca538a02808f1f4c521814b25360364065806b00d2007c00a85db0276058420b825b03a628e2008c00b0da61b447c9400b8016011c00880ed000201dca5c89e880ef0844000875d113e20b40a5929b05be0a3448780d9019601ac034801f002a280c30b841704b601da076c00b029603b436988cc81db1b4c0058047002208443ae889f105a0b7c1468a5d01da248a146c7d300d601a41ac8f2d114103b60a580d9019652e4502861701da0a3420b825a851b28840d6c63b0cdd03b60a580d9019601ac034801f002a098c20b807782ba1662023c00b00021b6436789da802300044f086d3149d002e0058011008e523403b8047080e267203bc6d900ee052c06c80cb00d601a45018617082a525412d859880ef000403b40478eba2254436868b000203b429b943d0d1a123c02340ed8eba227c416889d10ce52343e9814b00020364065806b00d2007c00a80ed13c2272c5219117121e06b4a5e825b1472056c09b81d3809216620d6c14b000216142d78a1d135e187435d866681db052c108875907de01bc03485170db2258c4fa91170b5603b2023c0470fe601de91389d2808f1b647918a0e8023052c94d86d911a5002e3e982110eba2254436868b0eb21a6c0a5806f00d21c94347868d008e123c00583ef071e06b41ad83590dba145c2c295350de21bcc22c801103a622d420488c080231bc4000856b00ee1e443c988350f0e0a34465801109b2217a2b5c06d00d2528c7ba4459927210244d441d38c3a1f5a0d6c7250d161d6434d88050db9002e392868b0eb21a6c36e87d304221d7444a886d0d1a123c347889f105a01bc03488050a2e0d642c283d32a6a1bc4076800b115e102449c40ed80de01b40358a1d0006181c3a183d1083603b40a587d3264a22d2005c06f00d2145c436814b01ba008c00f80150b56002c91385eb0be614bc39f815b082e1b9c496400b80162864a1e89fa801700540a5801f02c20364065806f00da1d443b68cad0c76074c0d288df0166002c47141a5915a07f20a5c00110021b4c0a58459042201ac034801f002a0f8c3de821107c60fb40358069035a04bc0d2896914aa0e4c40788610d1a28b4281c48f244d06963ae889510da202c1c989550d1a123c913894e82971b641088229034a052c8f491a70be6123c10883ed145a1d7444f882d0a06010452745038fa622840208923081226420a5c2290db2052c10883ed14261f4c3ae889f130620b422d84090ad5116622c880702961f4c03580690a0620e40a681ad04523b5241cc9490eba1f4c0358069112a227c405882d0726) (q (ReplayFast.packedGroup 6 0x92e00a8dd3003e0fd4a4c40cb802a374c6f580cb04963774959861d23d22bbc09781531f8e325a125c24b002a18dc6e9424b8002032c00a8de51ba627b400f824b2566172c3f78477217a47a42f5917520b20d7c1ff852b23a20164a0e930b2a79092e00a8dd31bca479c0b8852b1855037604d82e71d81032e00a8deb1ba6036c64b80cb1b8e172c91b85ec8197005400f93f3027a102c5c44015851a005403680dd055a37040658d73003e106c06d84570716375c406824a87170a343a380150c76028c00082ad13be0a343a39406855b0054146864b0e8e1d8c4bd958d07da174437d8605099a0ab4a1b43238002102cade867906460bfa010c59500410df626686fa85db14a4b0595810c550a3606e8015051a378c1768f6306b71d3c07842ed851a03746e08de3003e4fcc2038457027a092a146c2ed0d820a32176c0150c960bb2191d60b097e0bec1fb856685db0a3433c8015003e174437d8fff099a18bc20087b4851b00543258015003e0a3437f9108851b02bc36e42658002157caa8803084c718ec39f87390c4e1b7c05142518d2a1d12125c40b1709084600084c72ada0724b0641bd82d21d1206ec0dd23d200520d4c48f28e9060e1c5837d02b505a600081bc81bb005400f80010c96416485e874f281e172c2f586fb00b211f406e40f1800218eca0894070145037688f84cc81b7101c00f40a38c761db200acdcd0146373c06d80151b92032c6b780f1104e219406e83550e6e16140b4841b08a2513ca1a416981e2209c00a8dc9019635bc22a8235170203ce205801e81e3028c6e788970eba060a06ecdcd0146373c0658d6f0352114a051c0cb1ade028c079801e8147007c06d80a3263210e4675841b21c21c9400a8dc9019635bc6e68453104e20a440c8447075a1cb40b38db5052203746088a6b01e224a206ec0a30e8e032c6b780db2632106c2298763104a373406e86791b96591412540dd8146036c00f8dcd26320fcc37440a38e4a036c00a8dc9019635bc6e689d513a2007c6e880dd0eba225444d889f0fee111c416949b125230441ac92c31142114c924858f0b3a081411a833f27a61ba43cf82e7257e028c18a40db82d2036c6e841699b9a1bfc6e786f101b9000e001934481b7373400a86ff1b9e1bc46e480cb1ade007ca028ae5046e094406d40158e9e373400f8169002a1914230416988761c4c3b74015819635bc1088dcf02d246443788229002a09464509377268905a61088dcf02d237448c886f10002275c00f86d11b96190435a8ef30ce636ec21e8585284e50bca29424b87ca3232108c16903071b5c6e841698002032c6b78dcd13ae007c0b48dcf0dfe589420d843d01ca453c2384169819635bc00f875d113e20b406e86f10ede106c22980f386b2036a076c6852abd03763ae889b088e032c6b7801f268a036e2048c108197101400f40c785ce5842059c74f144e048ca3440af8e1651ca037c3e708dd01b6325897a803f348c68b92dd003e1044681401f803e319420a8d2325ba345a034c15323d1008e334888d2585008624f8ef4803f007c0118d151a32348c0108d210e8e01a4563806b82761844074839280d30084a028d208093192c302401f8042007c69040239a46137c68b40219a2e348c0348d150092172c56380211a321874a1194250ebe20b409788950be22134247864b004501a668e8d170bb601a468c94e715b63c5c3af8b5d0502225442a85df091e57ec68d849f21f6344c5f580af28b901a668b8d2328662b1c22783ab0231012668b8d231a2a172c98e92dc8047345c2e58d1d1a4642f48ba85191a2615042c287a70dfe535ca1a4021803e348468b8ac72866143468a401f8002345c691863b13021d1ca038c4e802b30442048d16801712a42f54001801600041f487e50001000e14493c48003000c005840d00da005400f802102b6032c000800b06da02c401188d511fa25a409b8e9b013e27dc7c9804908da50fc50e82311d69012603580690309008e011802125360994011802125360004005836d117622cc0368015003e056c06580b1118e237c8468e9b107a287404f846d287e2312011c015003e00840ad91a10002002c00a801f0042056c035806911be0614011846d009101b600a801f0042056c000800b06da24cc45a80230c2e46844894023801601ac034818508da1662010c00b00d601a4010825702d9008600583e7042200840c18211080e260a010ca1d004201bc035860f108e182411490ee8043002c206806b00020b7c036800b00d205b423283c712f20b541b68f9323821b4c79d40018016104400040038822002a000c81f00060004010800b01ba032c36983e70d9e03b42e240218002092c00580db019601b40358069003e00540ad802111be1b4c146840f030a0b9405888b5080a231c46187950c260c8a000c24b00061614037806d00d2007c00a80010502008c0b180c711be0b9414686d90eba22544368fc712aa252445d89630c2e02cc346953509ba4332063c00b00d60f9c063402380020a04125802101e601b4034802305c9008600f801502d10006125801f002a0004010816982b64682010c24b001601b40348015004203cc01182e5081e0aa2079c7bf001500061258015003e058c0018585001601bc036806b00d205a414683e705b2000436c88df1e36) (ReplayFast.packedGroup 6 0xc246dc3591ee123668bd93cc884f109c1eb909091ab10b407248d385420f52271c4e320d921062e9884091a3185c4b048cd8cfe470a465d1c72341232612b860280df095c03748c78c6e0c9a301c5af0ce9139e304860309ce1332351d1e70d45231609e8fc68e1b479c22b43d18c6e56c2192c70d0e1e0392110c383044a088419283d09187027c74f40f38dfe03ccb1248c186ee4c6a45fc2b906a522ee3239128916b1d3c7fb40f381e603b2459cfd30edd22c62e48840915f181c2f6486590ca1db2456c22f114122a6b118030914f033c96f42198ee6086415848978e9a1c2c3ba453d81a2038412d453b8ca6039229cc53d112e14ec29c9020912f49b429f90248a7b409c93d853d24dd22464d687fa9107191c3b848818a524e7211dc529047521e602282e4834b542498e814d049a17cc33a866f00aa153c09581a48d532bb4354480586e22012437c2590ce915ce08080b6800300042b9455f8002157a432c001280d15a60008568868f00041a3477780021dda134c00104d1080e00082028e37000438d486380023a42031c00100c5206e000881a86eb00041ba485d8002475a1dac0010769216e0008f2e908f00047c24845800251e21b2c00106c92106000941c907b0004880470180021c02354c0010d5120e60009372906b0004aa6482780024eaa1a8c00106a1207e00094e890330004868480d8002577a403c0011e212016000941490070004895480180023f423ffc0012aad1fee00095288fe70004a97436b80020daa3f7c001219108fe000823e8fbb0004a7d47d78002540a3e9c00129a11efe00094dc8f7b0004a13479780024ab23bcc00128191d8e000927e8e67000488f44a78002129a379c001267d1aee0008ee68ccf0004819462f80023dca308c0012241039600080e48b4b00042d24031800200c2303c001258915ae16a87368acf08d4450402180021d1c32080208acb1a149a544f1870610e453442cb91424b0c11482ca89bf18ec8ba44dd893e2df226dc6ff0a5258b4a6395470e720d24b1244d98dfe50d43b6873b0e721d44314925f276112be00087510ee2110447b40bd817a18aa236c1b70ded119631d80f118561cec84244618c9651aa22cc61705190ffe39e874106fe58943d493b087e717d4ac140ff8b5e3e0c33a851f01fe1e74050801d25d90ea633f92028647115c5c294291bc503ce1a4954701e655fa076d04101da4ec2146d1352221082e04f81e481e71ceca7c862108c1036ea4393448043501c8c8401f803e1cec191401f8a5219e437683f92ad9005601086cf004200546f28dd313da007c06d85cb01e6032e0658113895212f410840f3802a374c06d91d1000203cc00a801f1ba607145c481c91b72036c2e58de11bca27b42048c17013e101c1fc8c9723ae0a248bd83a91d4103ce00a8dd301b6172c8e8862c81970004ab681c722ea14a47f893090b661e5c38082f90dd501de0548554804300546f28dd3003e032c03b840b004212ec17f40218002005400f8dd31bca008406585cb00ee19e404d840b171237a44f589ed13ce36e40798409182e02e404f8ea9051a14ac296862524fe101474e8745080635dc10592f905f60be438f83591d5600c47598ea5022615b419f8379037e039c9ac428d8b961ed41fc862c81e700546dc80cb1ba6172c03b8de50cf2026c6f489ed003e416431387ef04ca14ac5c482fb08121014a9e8c17017235dc04f835925b23a9204dc4c128fe17c203bc0151ba6032c2e58de513da007c6f080f30a5255b49ce81b703922e24146809b00ed0a36000960f097a5172079c0151bd236e41468ddd0b7a165407980151b72374c06585cb003e10245c48c17013e3abc05c83a9a8ae01442f8428d802a374c31b828c80ef00546e980cb0b9647a42f5812f091e079403b868c851b00546e980cb0b96474431340cb800200546f28dd313da007c06d8679019614a4376840b05f60bfc25f84ab0abe00c40e4956c8197005406d80cb1bba37a46dc8595051a1b441d443e18172515c02995fa875318c400a8ddd1bd64acc983428d8196036c36880151b8e374c00f8deb256628f45c4828d27e5036e00a8dc71bc2007c2058409182e2e2406d8c97027a443a1cac0012a621ccc76340cb802a374c31b8001002a37a46f28dd313da007c0658679072a14a48ba88810dda1cec3a182ff05f612fc2b34395802a37946f480cb1ba6007c2028d770cf241646e38db9081610242038b890a02305c64b813d06b2027c75b8e9b055b53fc0808378851b005400f813d080e325a065c001002a374c6f289ed003e3784065852922ea18ac39f85d7038e1bb417c942704972f8498440cb802a371c00f8db9093e102c2028409080e2e246bb8c17192e0d6404f82890ffd008600080151bca374c4f6801f01960a3401085cb055a092c33c91e90bd60164256927f1e510ab61c583ff2ad9092e00a8dd30042172c1258ddd1bd237944f6801f1b7216548e891e90bd64e74316812f00b2123c5c481b7039205a47aa82ac8043008436880ca80430a3412580151bca374c00f80210a520e2c1ff9438871714a4b0586eb0cfe0e82146c0151ba6007c14683f508ed0a36125801f002a374c6f2828d01961b4401042ad85ea305a146d17511021cfc1764021802a37846e38ddd1bd236e42de84c30041)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bec2a94be187c646ea592c3750e6d2c8624791cc96270d7c3a24923a02e0a74491958e95f74c0428b4aeb8976473256ec40b0349036e06d8add15d62bec3078b13164a1d3c0788b0695d72b7406d8aeb0d6a2c92575cb130c322c9457590a1254a2c1a56ec0db0c2e187456e8b211b122e74714822f207a106c7798e3c9643036c30e861f16421ad46f28f23091e1ad4ae88c129643375c8508e71254a391a56ec0db0c3a185c56e8e291a76514470e4add8b924c8c2f6921908ad265e55a860f157122b61188c028ff737c42ca8e248f7712b43df46d582aa051440c420d93de462c0aa8145202e2062105cb73180a082c6bd40db8eb6225444f880b105a08344cb80db00662fac22b8023115a1b548c88a491de615dc29e841b2a4e1fec72d46d58f761d6c44f882d112a215436a8be10bc22b744508aa511a22ce256ecb2102722f0a3ddc8ad0d6a1eea456c75b113e20b47448c53178e22b459247bb8eb6227c41687bb080e2b725f5c393025e2faa609c0411cfd036e4cb820d0066036a5f0cafb185a38e49818e2881b71d6c44f882d17c21d6c44d8447081635845fb80db1ac92f862058d6115bb2fdc56893031aa128ee69d943315a1265e106875b112a2134405886d15ba36b44cb8b752836115c0198c0712c23624791848f0d1a3694151867d096a35f46b98547813e151a4e4d3111ffd265e2058d0c841b2f8460989c90d9e101c1068a3b1ab108362d78d651de619044cb820d26f5304e5f089c90d6a055a4e4cc1313922f843ad889f105a227443386d508aa106c2038b671aa23594365874f261d28ee51d8d3a93932f840118d951b621b644e44c13882a2f863ad88951016115c1c9812f17c22fae8d093b497c346842058ad127a234ea545d0c11ab128ee1468d2c86430c84b0a8afc8a8f164c2a349c98e9e272409186f68a77195429d49d98932177a182c3050805260e87589d88cfb462c80b867d13dd2246378863b2469200e5458fc31476367233bc3d9100510de33b8982844310dc11043c18e7a0f02432c74f10c9190e214889086bf1cf41af4117822e190a5c4c5af0ab12e163a78fa297030434656495b805a256a319c08d0c651b0e2e6941280cb019436145818b0257e2163c3d7058d2df62e8959c82cb542c0b24b5d86563052249c4930d192a2e5b98a8b046e2ec24ecc9d916952c562c992c2960332844508bd095f301447e0432ba9be0cac30c8c268047104c0114ae5a7e638721afc74306be55aa011c6c100452b2633b91c2958f1d1423f85e92a65008e36280229507184c30f8b008d03127424d8d24815b1a0422d405d896602b402e46818d022b5231ac7590c69008e01187bb880e3582311c0d50c451a061178b6c83af38f45e388d11649008e0118157880e3592011c02306f60f4c15d86c9265e055c35a87bb0d6a0dec1e982bb0e9a0f2421c81d70029055e011837b28020f4c15d932f0e9a0f340bd83c908721b2400a8a7b1336055c3bc86808ff7365492d8c3a843f227c416889b088e0d64a2593448047101c3a68023135a2192011c6c900461a9400a8f6303af35643ad8f031a75008e206840700461b240eb8ef3006e087ca4c8d4683af00543ac8ae702af356469d81d71aa1008e20386c9002a1ad453d81570d6a29ec5fb8d0d16ce2b446a8822f0b2e008a0abc5c902ae1fec2f846818b92470c90083a50d02237a53dc6190c3e567a3fdc48f0ec22254436868d1ab1194e3d286530ff5118e3208ef308c619ca53ac5d529961d12537c2572619299e118866894cb08d4aea4a499de629248c84a5d998a183c65749df93be38e252ac1b5023606ca527c65526e9290e660860f195528f671e8cdb24622f1a51cc1c70c5928b613c862a94431fbc3d24a1d8c1e34e20e0c1c10c964bf250cce311cce2b6c5dd49a98e7e26a440c4a139c6e185c58f4a0f9c7a183c7384977abde25da1f8c1c10ba252fc1f84a0b844e088c3044a0588163592501c6370cbd280630f952c93af1ce44eb49fb836e07924fbc95d23d127d68d09619121d0d7e31d835f0ee127c630f8619162927b6256837f11bd190e321865e93d747a472849e98b7618424f3d4bf135d278e0af8e9a93c33bcc320947b0ff5277e22b9425027a2f0a4eec6130029276e30f861315ed275e39f863b227a028a4e9d53d0f6a1c4429749d1a99a05724e7c1270795272e96e8d469393192ca3449c58baa26724dcc43f0e121e8a4d9c171200e238a4d7c2a5053600c233ec67b0cfa237a31ac6190c69045e2e48116935305142f849a18cf253524cec7572a3526467cb90b9031e46924c1c67b065926062d985a301c925fe06880e104c125e698894cc91071d44220888292ef2c3c3078af692df12943e941c18ba207024b4d5470dd5258e2df9009021e11ba4aec5cb2b3925565e08c4d013e38324a7c0cd01a2195a4a4c5cb0e8925067f380308b73012c2f845a78b4e16e40724939972e3292499c43f01c924b621a843701c90f063a183c10c1514c62eb85d90a62085431548df82b2237a494c9230bda17ac2548862924717343038863097a17ca11fc23f029206aa489c6170c262ac2487c95f098e3c8a46cc5cb11b121be2d2886f01c9240608e81d091fb51ac2c187aa91ef1d0c3cb88f3896e4352474c25506a12196320886491c718dc88148df828e) (ReplayFast.packedGroup 6 0x57ec097848f10753c662948d4c9ddb04bc2038eec9e2b3c44272867d0fca1b72789d5550ab13c4620684070d8e1b0400a812f06ca3b9a77ad1ff06f2043c2ac4365873a23341b246e182d21b8404b8cea89cb1f942724a7382722b52272c40709ca3592461c6c12bf6481c7668de3009e1e9ea7f82e489cb101c20988c3074a1d0439e874307020dfc53984e51bc653fca5987a7240e3b3403f82e494e71b0420388c3074a1d0c3d3c0150b7a357c2f684c31a8212746aa87a71de9230e20388c31ac90d9606d839d238605640a38a7306c913962668e9d090e13943cd4f0781c60344689837904ea0b92461c39d025e104c20a8407081a348c7838d6b1a462db409786dd2bf60f84247883b02a612b40a38ad51af6187c3ad889d1186219c304863126623552461c123111211dc4614f078d8223347734dbf9dae36fa72dcdd7068a396c1a782e4852b576c33a428f8c6e18020e2c1c50bae14b43164005851e001414a4f03854657ea780c6851dff58bc6e54e8f8f36038c6f14dd7819e034439046e1818a05a437080d51bad389e3428e8e868b0d141bc4dbf9abe35ac6a0849d2b3528fe6df8e27147d3bf63098e22907735ac6a08d231dae20ea77cc5e50d193bb600a8ee79abe35ac6a08ed7093a20ea770c63721b93b5e6b586131a813b563768d030dcd348695e8d209d9b57ec3ee87b69b43142c3044c9199224b6c17286c9057d2586118822f1b41253e6b58d410c2e2db46b589611a81195e7638657129e038c72d4ec781be033472d4ae18e7e571c30348c384be2b847018baf1186310275bcb17046a2b7a6e4cdc91ad53ace06d8e8a9d57036c6b54ea9a3a2257274ec4eb258e133407189689d23576c5b34e8fa9c21b9a6f0c02d1bc1399e06f80cd06f1134606f80cd05fa3f9437482bf09a20b9272dc3792b5938c617286af0e4137ae296895c9bcb1d3c38893fe9bc70bf46894de18a5a55da6edd5c70ad1375e3428ceb25e21c826e5c5270dd937269f98d409b7714ac3e24db7a59a25da4e6c099012614e44e64db18936127460c4dada93235326cfc23116c5367694f81688d671acc1724d95a6ce182a6b8cd710c0935f62ba85c09ae711ec97c48418cfe21020edcf071dfa13cc0ed8e9b1ae6076483148419e1e21040184d7b899a4b1c8c04d778f921e6a6b9d07309e641d26b8c0e126cd35be01684c89a5f02ac2e24d219bce36dc2ca8dda9a3f1abc1724d1d89de00523e3c7c716cd346eafd87dd0f69344eb0186e89a070d2c17e4ceb8dd21bac04c816899b301644e84cc380b21322645d1d909ee4772644d245248613cc7c0471d805a00740ae425d819e037c12e44ef8e3a13bca568f94989f12ec2de4b6796ce49c2616ce7704622f32615c5911c2513bea5484ef1f1d2ece071939696eb164c24c8ff496cf3e5c2799276830f3cc40c3912e95f741ec34646359bb218d2545c75702f2231a31ac6351b850df61be86f8947b190425749a9903220ce3cb9470853b405c25d89a8800327bc80b84bb2a0a3f040298001053a02c406881030a6a20ca4efc02d0395028e3a880a2903f4a041b2881e83834b040e048a78c2650a23cec281062d11b62d8867486470e940a781930f3a50fa184c20526a90b2e80b89ef2316050c0a8881881b70c2406d832300662a2c0ab875d08da227c416889b088e101c6b082cb1a8d11b62038bf68613313c06dc45708da229c3ae889f105a226c223889510163f1c06d83230612277c51e86cf15f604f470e82cb1c712bee5d482cb1785277e9578456914f115c0198fc7025e036c59c813d185911b606d845718562dd206dc32301b60934019830908da1d7444d844708162fdc6a38d652a4e1b3c2c292c31ac111b619180db049a4fc46d84323806611b418488a706461d7444f882d17ee2d9c6a8823511421b3c6b048a79a1a0c8e203832288db1054191c0330eba0c8c1848d0d1136111c5fb8d510d9e358496185970da63472191c0330612115c3ae8fc7025e2254426880b07220a0420588a70f96322c6448a3d064648c47148e1d08da2bea191c03306121d6422b875d112a202c1c882811f8e04bc42688a71916226c2238bb3173a183c36983230d9e498c4ef4c898eba2254405845700660c247e3812f07220a04205884d114e322c6448e47175247b41ac86cf1cb5322622b8c65a4163f1a57dd1ed061e078a545c6cf0611229e6038d9f16ea2b6c6c489ef1afa027c6ca91cd234e123ca758d7286132a2c45380db00662a2c1848cad080e1d7444a886d247e51d46a38d650502123c034835f18ca34ec1f1849d074a2bec00a43099516322401980db195a0c24453c4071ab10c26203875d113e20b444a923f17ee2d9c6a8823508b60f8c1848ec91dc2229c1804cad882a2a2a632cc651a592a2e3ae8895101600cc22b8fc7025e2a2c6568fc7025e1d7444a880b222e2ce49188c2c9517102c5454cad977648c48d08e309917310c59c8adb185b46846164a8b8eba22544058a8b17ed32266d28c4f0066301c88b845698cb34eca1e8d58809317443a78048989f101c6864c2b9f8e04bc09e8d9523d2362260ac12f1641304e307866898071b4c00a48538816356219ac5952c4e5754429872d2ae20cd410393528d4742843518f2297d71b046c341c18e9e070257dc5ab287e19b49d681a30c76)) (q (ReplayFast.packedGroup 6 0xb940b982948563557c297877301c20ac2011c6a506f6008c5bc86a50732008c3ac838b0b9217b41d185c90bda051c0ac837b081a101ca3885eb0846120434482b506821b7428982e4817f57244c640238d4a0dec1cc840d017e1d5415d8ddf00460f24111867f0e8a17e435c870b0e1e112241ec37b079210348cd8407278e2dfa05fc407071602fc6b243419cce0d049e394f704fd0e2e2038960825b1d4421f82b9079102fe20380bf12c2353205fc4150d4a2344096837b017e0a641508ddb0d0a1cfc1408db70c6e3b84a8f883c817f25846a686a50732466c097841511a22584096838b017e0e044bb412d93ee1a9420a8961073204b24fbc6a512c227da1c0cd33070235024b0c6a5081a105496e875112c21d725bfc3cd092312441724b79804619fca384b6da5b60b9212dc23704b52be625494832c111ec60b4947089bb503c26e438b86f61ec429483a505323b5439f87392ada45d42c4838b2a2529ce2c1879a8dc3123c0e7c585261104b6469837b2c3e073c15a8ddb0dc21cfc0a0812c93ef1034b10961f057254347c68a2692c33524684821f17e1253e39f951e871755fc1c546a5880e10340568119082a1a92468c3991de11a962068407015a1a9406d8a9b1d9620d66a48bf11a122d8c2b38d428d4b101c35280ad25ba351469a8d270b16350a352c4150d4a20d2461c5bd1f4e350a41ac40d080e0e7c1cc825f1d922b2c6cf8d42873f1054203839e89bf3ebc056439987a6103441a80ad080e137c1cc48418d9200521ccc0db131a0e648d6848f008235121ccc5c90731137e1e99323073f4b7405643999fce0e640a3839e85db1bfc3a78faf01e61db2131c63b04c6137c1769124906b0f4c1f180ad080e105496e8d3516c6234456547bb8dfe46423d3c70b23210e7e0b48ffe84b708bc59a40ad815a1b3c20380ad00220f946b58d5f0082123c36c825b073e353238fc48f063d0e7e1cf91cc8bcb18642b8c6d90029146e57391d113ed13464b084d1046e2ed2286c5710dcd139677e801489bb05a44a444d195be25845bc44cb8bd63f9c92744c58cf209fc68d439da90214a43cd40ad80220f942038d6b0826101c6b4840d00220f8c203875d113e20b45fd8d1106b210540564381893e1794a1e437f8bbe39021b2c4cd273e1b9a191c0512c0d04fe24d8d2681073adc548401181061b640089405080e020c09f86cf04b50a5620683a50e861cf43a0837f07023bfcae387b70062148c03f84d106ea0b940989507057d096e00a8d411ad63b5c8568d5e83631c8c39b4175899a3a740178e26827f1a94008c0830db2020c36b80110d9e04fa008c0830dae00420a7cb7f09ba2e0a008c407052a053c206840700223aaa0a7c0830db2020c36b80830d9e053a09fc407027d055e38e8cc2829f101c0a7813f891e00546b58ad51abe1a3430f813e829f020c36c80830dae101c04186cf002a3c8c272408382ae053c04283650106101c2098d6504b60e8c14c82a1064605d40d8425b881a101c209836502ae053c04286a50da63594041825b00b205042868423005e3c1c3cd8f1909950d162878674864720d42118e8e829f1f940a78407052b1054262425b8106055c2898344829f101c0418157091e12d482540838fca020c2068eb28107101c0ab86d31e7a0d9438f8157082a10340a780830689053e38f840d02ae10540a78083810a020c28a851b04b619d20a7c39d06ca1c7c0ab8413082a101c2068f23017e0a540a0814f0646143401786871e0e368c3cd4295ac7e324414a86750e7e1ce428585dc8e3f10347598157080e105438f80110f4e021426247a7880e055c36983650e3e3cf41a2c413080e10341a24011802217c414c82a115c11c7e7918407025e35046b58dc90c1e3552286c6e1052913164a78ad488471a1c370439ba9fe0de21b2c6c902ad0d161d2874106fe0a566f194ff0529055e00a834502ae0a8c20387e5050236fa1a2c39b02af1f940ab42959cb60ec41724157881a108c0ab8eb284eb13043dd41578826101c286867902ae0e943a1873d06fe0e0446141578a1a19e41b281570826101c206827523021ed43cd8dd7068a1dfc2bb858305ca4bdc338427580b20e74286829506ca055c2098407081a11f4262854904ea4bdc33a42758cf21e9c38f86e904ea0bdc17292db0ce91c7e38f9603056609fa3d3c679240e1e9c6f1450d86ca1b7214ac36502ae104c203840d29361b74ae384bb098212b43df83a5052a237c783850d1aed108e2068eb306ca3c0c36e439b874646821b2c40706ca359214ac15325ee0a52008c01107490d96882836505320a841cd884086cb101c78883a50d820d940ab86c7082a29cc20a84072b52108c6d64a73802a2db46a08a731dcd13960978ee686cb0d948d0407b8cfe01ec9d186ec86cb1034363836482af055c27282a3080e2be41408d231abe3504347887310ae44fc6aa4af989ca0a6415083a315c217b241dc4c72ae61f743428e8e89cb13940ab465792fe3d42272c41309ca195c1d284070e7a1d0c3a08f190f6d195e788839d09ca104c20a8407081a3c5441d86d10e925014b1e871d2c7e195c344874513a2174457c46579b2a1c74a8e963f0f623bb432b4d95a752576c2ac46579d8e195c6ca4eeda53e1cfc4238de300a2033c789483b880e359478a84071dda) (q (ReplayFast.packedGroup 6 0x1c4c38882fd0a5e1bb2056c0ad07a60e7a073c6e90dd61a1429740ad880e0f946a580058826001201fc031108e046c30240398e221b9a01ad1d30ed9008e3ac86dc800b008c360802305461d64206800507a60dec8cd8407082a00d401c86d30cfa00fc05686cf0d324a54a90873f0e7219ec05283032b3a132429082b905920ac41e58589023620641ea80510ab252647a88ae7239e533c60640ad807e008c1518039000a0f4c203919b00b212ac056814107a605e4b0f8063056a055a056c0230d2a008c151800507a6466c01c867d00b210540ae812129dd00fe01182a3007219f43698035000a0dec1e98415233610343a8812d007e1b3c34c92951dea22cc5bf8329086d02967e080512c0e02c42a880d11edd00fe01186cf00460a8c00283d3233600d401c803f0956016415183d323360504b0f82b500624bc45248f5c807f0a8c1e9919b0ea219f420a869519b100e601a84071aca00d401182a3000a0f4c8cd837b080e1d4409680390d9e22cc220947d26de351a01cc00506f6008c3a8847f05460f4c8cd8059245a17a4128403580460a8c00283d323360dec20a84072b7a3c0c33c80350cfa1d5c02c89d1299a58dc1d1403585460f4c8cd8f0300b21b4c20a8407006a054c0a092d50682346a01ac37b05460f4c8cd8f030da619e4563875100b21b3cade8415081a54ec24084ad11be35dc06880871e0d001620384150046103406d95bd1e0603cc25584bf0f7e0a8c33e86790da60d94056838f02de0f8c5f0814107462a6c7ff8de512020464002808103320b3c30484c50caa0bdc072400581b612fcade83a304ce14dc33c86d306ca1a2c0e8813105660b24a9e87b50a92153400287e702ee04445884005830218240d9885b01ce09d40028ffd006a3d9c782832a800b00143ed87df0f0e4e843d0879324e600e4186803f014900e680e8f09203200e49294275a39200143ed878726d21e4c13a81ff242a3dda13acfe326c63f5a0e8c74f0d9e131417282f71cce07442fb92fc806b208c01a92150f221e4c9b4879f014a1aac185936322890016149800500723c120e8cb6d036505be206802301b656f478180f3095612fc3df82a30cfa19e4056816f074a1d3c66c416f8046103406d95bd1e0603cc25584bf0f7e0a8c33e848f0d9e19e436980ad05c61d3c54d8fff13a217540e8874f0eb20464573825f0ec2225442a85df16c205bc05880cd02fe4bf42cc863115c62bf499a8af481e7101c011840d01b619e43698f0306ca56f405680f307c609d496a930505421d3c37486e705fa52cc071921e85434c1496a874f0e261c4417e87b5243e52ca13ac275250d0a6618e907e81e7008c20680db0cf20a8c3698f032b7a02b420a874f01e60a644f685e91ffd0a6602c86792b7a4b5498288471d9903ce3a783a50e864b743db8de50f91008e01186c5080e03ca0a3c353208503ce0a380f31ac9055e3ab837b081a234cb1081790c4654342b488470062121c3054147882a272c079c14702ae03cc1cc838b05420a641bd840d0eae376c1e683c90d0a05ec311877887170b0c0a3417d898e55cc3ee8e2682b3126424e8b8e828f055c01180f306f60e648cd8415071612443ab817d02b2051c57c8203012e024c04c8ceb0e5e15520bec75706f61054203919b2c7e13241a0817d0e5e58fc3ab84dd01321b7c2b48cd9235505f615c86e90dd611242d985ad107205d40be8e9689bb15542a880510db23ab2248c0f30732466c1bd840702ae1d5c2488159028e13746a6449181e61d5c1c5837b07321054203919b02ae008c20684c91a9a58fc1a09597025e51bc5be8dbb0dbe1242264c37b082a0f349ed883c89234fac2e887590572112415891b10b1205f4314949906ea169c5c0851b239e533c1c08c048903466c0a3815902d20dec20a8407081a172c6f088df056a09fc17b82b10f7111261648736871703cc1cc919b02ae05041c543ff805202640649521014216b426443a382d23bfc018438b91a60dec20696212c3e188c15a81690ad10d063bf87a929fa12441e342b19f1a54343144295929e571a0b9c0310a5a21720abc02301e6101c3a889b90dfe4fe4b12844102ae15ac4c082ec82af008c9fc839901e6101c1bd919b082a05cc0ab8159028e1ec20abc7512c4a110437f876d27f226e43ac963f0e3a0bf4820857b01ca0dd423886d90e6e222c57381571d2200520b9d19b0dfe101c1bd88d3028233ac3bf932e81e7101c20680db004602b437f81730ad60a8414c93f909be03cc30383a30e9e1e942f8957f25a64102079c3990046103406d80f302e602b437f856b05421d6414a82910db216bc2d984c9002a05d49cd8ae716cd0a5617680ac82e703cc01180ad081a036c9fc86ff0732101c1ff83a5082a05cc0ac814719d605a43bf86e7052a0ac436c852306820da6527837485631dfc37f86d906820da4a7e802f05610d0639b95db05c90a5637f93f902b2051c0b486e719d6101c2068deb09b214ac46f865105ee0dd4072873702120b920b9c0db0dfe1d3c3d28a4f05da1db487e84430db248240ab8d9481e7008c056840d01b64fe437f83990e9e2bb47d78a4f0eda101c1ba80f30e6e105414888a302e60b6c3bc83a329b505ce05686ff0f4a1034527844306924ec439f8aed1f5e1d3c3b680f305224fe41ba888b21fa) (ReplayFast.packedGroup 6 0x456c70e41a38d9e00140d186d302ce05b41bf83d5051e47a40978fc719b50f5672f85cb23d242149139255080a25721bfc1a30da605b435a837f051f391c30c8dcc834705b41478e8903460a3c0b68e11000a1d845e388951cbe21344058cdb18a639c41c98595025e2c847fa428f851e0dfe0b386d30a350a3e0b68ba9034605b40b380050da616f422b8e472a5a3e9c1f38b0683471ad40b68a031cbd05b60b380050eb219e4afd86d3099205b496a930503460a3c95986cf000a059c33c86d32bf605b496a930503460a3c247875b112a21541bf800502ce19e436995fb02da4b5498281a3051e1d6c44a848f10aa213400a85df18662e8c2a38df8851f1d3c325812124b20e320d1d5fb091e059c1478177880a03ca0b6c4c90d821b4c367816709ba36ec28d854d09ea05b41ea89f1002905b6ade81a306ce0dc4170846b01ca05dc0b641a387ce19e4afd86d30d820d9436781a305ca282c98580810de654f21eac6d309921b3c36084dd02ce146c8f48dbb0cf21e6c28c95fb098200140ad8ff30c6257ec24786d307aa1d7444a83fd002913d66dd867902ce146c3cd85192bf616f4247875b112a213427a8e151cea40ac00a44f5802a3bec2cb84f48a9b19e409892070566344a28dc4051f6d068e1f382e508de068c8d044f59bba164c70444ddabf612b426082b10da61374264843d887a005226ec6cf2bf612b426082b109921b4c2de8efb1b6a3932158c5c90cf256f43a792870eee0ac2264c6c10da61b3cafd816709924c1426e9499080a432cabd80a689bb00140b386d32bf61b3c36084c909ba4b5433c84df880a074226ed5fb260a4b5433c945b075a03ca264c6b5140612b433c8d7709924604969955f0cd913262bb85830cd912462488014898b2a7409b8bd089233a6477b84f71df511fe2048d4c85eb14a4a6382f50f36160c07080bc87a714a4a63960b05e600c42af862d22ea04a4af942458baa09121d6c38d0241059e0198166848b1d3ca658ffe82cf1b040b3416f848a095438041678d9e036cafd848f0cf20f4c0b3816f096212dc147c4e5256105be1d6816707a605bc06d95fb0cf21d6436984e506ca0a3c95943ad82ce1d6c44d8447112a215406d95fb091e0f4c36983c8851f1cf43a1828e82cf05bc00280db2bf656f40b384ab097e0eb20b3c6d307a6059c1e980db2bf619e41b28761112a215423f86fb090f121c70f447f87a6036cafd867906ca123c37d87611136111c44a885507cb177c00a8ded184a2c546c043d382de001406d95fb2b7a12b426083ad8ec61062158c7430e7a19e43db89d30a5e038cac1416f81b657ec33c82b1075a05bc1e984b1096e13921e9c16f075a0ac4369875d1136111c4ee83d282df036cafd84b5098219e48c583ad056200140b783e5002a186473a43e587ca04bc00a91e9087b1864726416f86ca46845018d7701c6034431f8d130c122dec08d906502dd0f963ae889b088e00547e38bdf194a2c5464343ad8562036cafd83e5075a12c425584bf01b619e4ade875910ca18d41958c9506b23ffc66b85d50de200c4a9e82fb29cd0eb61f282b102cf036cafd86790eb21b4c1b281670c6a0cac64a83590df6245c771801482cf036cafd86792b7a0d94982846501e6119421e875d1de61904449841b0c1220540b383ad19ed10f68c88ef30c823794378843d0c1205fc47486730b0a54d2158c0db2bf6123c33c847f05624ac424884b78a52531c3cd8dd70aee0282248c2b108fe036cafd86d30eb6226c223889510aa123c1e444879bfe27646e743c98bbe0f4a158c0db0cf257ec24884bf0956121cade8a9b1ffe17540188267056214dc34582cd05920f248ef902903fe492a158c0db075e0ac2248c48708fe036cafd848f0cf23ffc2e88761112a227442a88670bbe386470f8ded173229946c0448781b61206ade8864879357ec33c93a9055a153417281310f6903ceafd867925aa4c141e4871301e60bf468d447f800a036c33c918b2bf60f94260841509021cec3ac84ad2b7a17b423f8ef089031d144a48ae11aee0bec0718d1288ff0fbc16683af10c50f8e43b96270a320f8a20ac0050831104eb198d7687cb036c33c928687c71bc48c043d59b724cd470443d39b1e39046198df9162a371a1e6ca831b8e185c577413982721f2c0f281b72932395a1e5cdf7013e30c21e4d53d23020bf407187c8874b1c2ca9e42f985f203921cfd2ef0b0d0e66ad0957f112d0e2e389871101c9055e3a786f90c96055a1bdc61d22f10d062de9282861b10c438b430b8c2e2b3215cc2350b2e186433442b1a84620b441a400195d60002151ce6b177e08d46d442a18ae61c6439b42938d9608d431884f508a909d63ae88951a8a21b469a943d1a4d09464ac93a2800b00141f287e4800b101c00241218ba23ffa002c00504a1032637f93f913022c92008c4bf0d31001600880051a962a6c6b140ad8192021a008c415080e02b4090801110b20484128c0051ad507466f180e31aed066615a82b91bc505f60be883a8243104c090800505da1b5c6b1412183321b6c002812083334b740cc80ad118506664d68864806b1bfc01a962482df025c098816907360b920aec6ed0dce1c4c9d14157a00e0fc20a9c5d5139105068028670825b4b4499e876e82434b746a54119896e4732079c01d0036)))) (q (q (ReplayFast.packedGroup 6 0x445c65941a7893600520d2cb55013e32920cccbaf161a395c0a58e0282ef2f04a148cd282cf5704a4140f389de2732051c613093207d2021c6c1001b1b4c0b380f30146102c021800d133605dc1f2869882ef102c3a88d47095a1304a07879712b620644a440f38146059c002800d0086102c6a38c71075628ea051c167082e010c0fe8167001a57ec021840b039603ca006c167140a081c0b38a052bf6123c3ac800d01462b9c0bb40a382ce28140b384170086059c36795fb0cf2102c0cc400d8146010c00686cf291629248c8857d0f8a351a051c00d1aca059ca288e5f001b059c02195bd0146102c20b86d3077a1d4433c80f3034e174443d800c8147010c0fe81a501461b4c1e641a5abf6123c0bbc3c90816059a051d5fb2b7a059c0bb8043049a0f04441840b082e0d140d280f325aa4c1405181a70c76549c389871107160994084882707b608fc64982e48783059c33c86cf008657ec12683c083334b5498283db0332378c07194ff0f360b9403f87dc879307d46a043c18eae05e44638412877b1d44afd8679098212b43cb87b10b9e1d120b3c1672ba2059c0218005074309ac1b641fdab7a57ec33c84c103f90de615a83ae8397268433c95bd0c9617440908385094e0d9425c41a18bce424c5798a8682cf00cc0d08167000a115c0d5d3b51f8d06861bc81a102ce001402183ab0d9a072c7e481aa86f306840b3800500861b3c0e58f630355072e5248641170a3dea0d5c1ab0c96115c81a9327284906ae5728cb91e1a38720d0c167000a06840b380431366397a0d0ca0f07a9059e369875902ce068436781ab0cf257ec021836525aa4c142de8ae7039610fc21c82fd06f2346a0e5c00502ee059c0d087590d9e2b9c2de95fb0cf20d940af825f07c212447688eb11d7e0b3c17082e303ba45420d5c1a102ee059cafd848f0d9e1b4c3ac8ae7039506860bb8043000a06840d58439083106ae36981a102ce57ec33c817700860d94367875702f206ac3a18383236e55fc1d0953c835705e43ab83db265251bc16482cf1aee25fc0d541a18da606820e8c6e70c421dd20d0c1a1008657ec33c836507b607421bcc04f092107466ba8a6907060f0432580f2834319e402186cf034211920b3c6d302ee00140b384190d9e010c21a8439070657ec96a867906ca56f4a3785691aee013c068863f06f218241dc83bc83971d8444a889b10aa111c1e441678cf257ec02186cf07e2059c98292d51bc6074406f81cb29310fc6021817707e21b3cafd867929160e0ca378d770a7a19d42bb850c87e300140bb83f1083111961ed81991ae90fc602181a1870606821f2c73f0daa17c21e8c4c1095a26a21dec3c305c90eee1eb82570cea19bc2ba85c1021233541dd82e4875b5334280410fa1864eec0878d7c86ff45bc914881d24d106c612e92fb201206c21b6d1a112be1724b0c899d02b506ae0d582e5077a2b1a0bbc177080a351c0218177080a11846b242b1880a35920d7c25702f206ba0bbc0430cf205dcafd84ad2b7a13044194177abf61b4c33c86c125aa1b3cade804302ee0ac4a7f837106da1d4440d436d86da19e4a7f8de3070651ba0bbc6c10da61b3c20795fb25aa19e40bb84de85631b4c02195fb0cf21b3c3608365260a4b541eb946f0ba20e0c25c86490c961e6c3ee840f009e066417242078cf257ec26095bd008607f6256883282cf069c0794157a63e4a4c55c404382ce105c02181fd02ce02d62058d468087059c02181fd08164c7c0ab8d648087001405a81fd02ce1b4c20580db089e31c43ae8fc7112a226c44e880b109a210c4338391008600545fb94e71a7635446968499040d07f6afd81fd075a0dfc26084ad05610dfe0fe95fb075a0dfc05a86cf091e1b4c3ac875d1136111c44a885507a20f9464a8b5d0e9e087a1e8c635090d0eb60fe95fb0cf2059c1d684b50d820d94325874f263e0fc21d6c1fd2bf619e40b380050da64b54982840b075907f605a95fb02ce1b3c2058d69091e07f21bfc41102cd07f63ae8d5506fe34ca05ac4d702ce07f4ade886502ce104433c95fb016a1b3c002875907a21b4c360854d1aee074407180d125aa0de498f83ef10f10f462058166816b059c05a83d101b502d636795fb016a119431d846a816b00140b3840b0d9e1d643ae8895101613241c9812f23d202d226ecca5162a325a26bc41702cd07f620880da816b57ec20584110cf21b4c360854d260a4b546f180cf01c653fc28380b50fba013c17283ef049a07f4312866e8993001463b446b8a1e19b21fec60f1c110f8e307800e86ff226c2238895109a0f8a147c75d112a202c039839284b330bc9188b3a840f16446e291f30a0a3fd4103818f09ad068e214963082db0964380416782ce103c36786d302da068c1478f63051e05b40d1837f002a184c71e437f88ca00543098e1c851f05b40d18167000a0a3c2de837f08ae11ac2648761112a21541fe89d9173d0ff640592311c710dfe01d83fd002a0dfc2cb8e0487fb00542c9837fa84a3bbc1f393b4851f068c002828f06fe390470a8bcb19be37a424c897486ff0a3c0b381a3000a0ff41bf44c99bea50a45c9446b9b8650a45c343fd8ec2225440583932ad20c821bfc37f19750a3e0b681a3000a0a3c1eaccdb241e38f2147c1a302da0014147837f86be275c090428f8076) (q (ReplayFast.packedGroup 6 0x52ba038c04306ce01c420292dd1a890d9e207840506ce01c488b92dd17e10d9e0388405000a4b74635428d880a2ab20f5cd43239a34da0d2c11702fb489c6354171880a4d0c638407180e2010c0be41618c320052038c00500e2329420783bc80e3103c0b081eb00e218641b8836702e200540d28595051a17247d880b907023194620438185124782146cb3f175e0a24913850f1db106965e58c571cc60a2404f922728ae3a820b0c1eb00e218641b8836702e2001466f8c970b923ec4207859517be02e40d28eaf02c232fa038c07102e20014664828d176e311c144809f1d42515c9138e4c86e301c40f58171000a0dc430e8041091e489c5864371976e332458c81371f8d0d9e207807103d60d9c2f29117188d0d9e0028cc90c3243d20f5c1eb02e21d6ca3a848f244e11fa146c4091aa907ae0f592cb05122cfca968aab07ce3bc213ad117165d09b62e395d483d700142028c7682e301c40218171200206be0028cd282e301c40d7826d02e207ac13a83fd1bf109d682a826484db08b40b841af82e201c40d78b97051a09962048d40835f4b2c144826482e300140388cc91966162c6524117886a31a2087c913296901fe0b884cd11c501c6038807f022e095c136810f0775045e0d7807107ae103413a80638eae3c8c08b895f234212940ad802b004a046c01f80630c7e21ba13ac1af081a010c4fa41af80e2572c03883d7081a052e0af80751d7101fe038840d0d8a052c36c83a10db2095c1eb81af2ace119403f816282971034021814b0db227d20a5c07107ae1034021815f029651dc36c84c3216218e4ae58344829701c420783d7081a572c0a586d904e9052e03895cb029509d602184c302be01d41e6908321624fcc1448db1181d052e2068cb3194a2d540a58ac480e301c48d0812f0d6a280c7e38245800a32fa103c75d28ea123c0d5d227197d02ce35a8cde80e3010c03880b3035655a473f41ab808601c40d5840f2ad208b2059c043016601c4103840f035608b471b88c5178108b688b82259f8e30cc09e8b3e840f0f9c207874d0e2a1c2c1f884330852190c1b880810d660ea20d5c005035655a466941abaad232cc81d8ca480e301c410380050355081e0028043040e51dc7e38cab1576185c9f9420781661e9c1128005040e01d42048380844b001405987a7158a32cc22c8ca480e3010c03880050449081e88b8206844b08941908fc6844b333c6578b511942052c56041ab835600ea0ccc40918d102ce20780b300e2010c01195690c823bcca2d8431086626b42d286730fe613849dc8f61048a05fa09cc1090b8102ce23480b3000a01c4021813904ae008c0428a6f14aa06cc0b184210036005c86182250bfa145c2d28367045a01ba09cc0b300e2010c00284a7027219b42c2819904ea245c3ae8e5f06aa226c22387290de2145428582e51ec20ec213ac15f06423ae20ccc04300e2001425381390cda289c0918da08167066435a819901663bcca2d8463086210cc4d685a4816706641f38641008602cca2d827483330664234ca0303b506661f38043000a11a40cc44a78086008a1b8c37106ce3d6c07241998cde04e609c82070c6e06640e54491a22e32fa243c15f00ea3afa23cc0871d8a012c8e640718d8a103c03884790e5e1c1c3208ef328b626b43f9867088f3464403844718bda3f9c2f5957302b511ae23887370b52190a136c3db04d90ebe34383ae88cb00b44e2444d8d0a372a005c5cd001510f600293cc85fb0754a55417783aa2bca038c04302ee01c436c843d0db20bf2038c07106e6113403782571eb619d44f4866e889b05dc00280430db211e205ec86d089a591405e444d994a519c00a4071808601c436c8177087a0bf63ac92b323d2101475441778db21d6c44a886d008605f40bb80bc82fb10146af41778eb62254436846a817b121c60b4071817a0dcc00280430db20bf41f38257080a3d6c00a87370b0a01c4309866f044e18bc1a6920900fe35048d08f23025e123c9f2817d18ee39fc44c8bfa80e301c411390c280e31d6c44d8843080a0f9c0028043089a0d34904807102ee574c28242fd8db2001402184790eb62254436880b002a0bf42329645090f519c611447993ea0f320bbc75b112a226c421850502ee36c424e849b2c8a32620bbc1771c6d11aeb228465800a3294a3390f485fb2c7c5e0941b19a5076e2028d4c817b10146a681db01790ac61f384fe83b70dcc0ed87370db24db20edc2470c7a19ba05ec04303b602f2150c25308dd076e2e584050db23aa42f640bd86e6076c15081db1eb60dcc20287370b52039405e82b108de0b341a983030056029ca4c40bd86e61b6439b840505fa19ac05e852d21b90bf631b866e856316a43358531017a18a44ef90528543101439b86d91b7a16fc75d80bc83b70ac402186d9098603440678373000a113c3ac82a10e6e11c4086810912c60f9c16684052bae2b9c00a817508ca05fc091802b03b6406c17e91cf08f1119603a88aa886b319c2c58c9d093e51d21e0c3c119410f561ea8e6888272f5c5e8858b17a50fc6385935087ab2ef456d8e328793127c65943c1998a162c65743bda22e308a1d5c49f18d10d1671b8b1f142650c2132cc471846162c619423f90264302103caab1846116461941399c6e2c7c5e0895514261d6c09c88948397) (ReplayFast.packedGroup 6 0x4f45f7422d845a115c20281170082123c3ae889d18d631a44338c6d0a524c24a2e860f0672581c39f801b1da908b620289ad045a445c4328224845b045c22b8c7704c631aa10cc6ff11821aa2105d11717e1081e91f8c6b03d70a245f8416d848e05b20f1cfb1087905f6947815a829f4f94ab24117ab2a004e00280710086004c64f8b8f1f8e04bc09e91a11be103c61c483ae80e30014009804301e201c408b8fc7025e27aa08bc45700e303c40a780710066045c009804302fa078c10381eb1f8e04bc8f48c36840f078c0098043046a3f1c09791e91c8907ae04f9221025e3b2c22a88a1083658c48f48e5283c7004c0218fc7025e47a45d3417d9782313404f8e6d046a488409791e91cad01c60a78117002601c4021935b02fa2f64669903d1d96106c4509631199d05f60218013081231ba0a7c0f10d6a4abc021801319a503c60a780f10026010c0acca1908ad053e078807101b6004c02189b31ca103c60a780f1008601c4009811702fa05647e383d5027a1fec48b83591a72067e2048c2882b333049ad8a4304da333a0a7c0f10086004c5a68bb11736183c3af8895178204545d3874f02b2053c2e88faf0c960f5430085950a163bea078c0430026067c0f1874f01e21d7444a880b196e48c470d41e39c6e2314669419f97820d6c5d3417d82fa23147128235207a106cb188e3682fb33045218761113a227c6698867105a0a4a08bc00500e2010c00981170812342a08bc043002601c4640811702fa21f410581b71b561bdc6c9417d825e47a46c94117800a01c4021801319022dcc4628d84817b00cc20c409d91061d441c5876d0f4619144994013800a02f404e8117002601047e3848f025e47346fe40138026027408b911702fa0e0c05e840903c63f1c0df84c50872067a08bc17d00e2027408b801318f22d1464e8235194a1d4421c8ecb08ae1024b128b00833f233483687e9183e133c155885e82fb027405e8c671a4e010460a8fc6822f02f404e817d0812045a0bec09d017a004c0be8751033e349a0bec09d1a65045e08b86b50779045e35a8ca4817b001404e817d017a115c5c88df315b6381205ec17d013a004c03889390ea202f421c84092c4a078c1038c79193232745e88ca10c1e08d446d40bd82fa02745af80bd1932327408b8f8682fb0274009817d0812078c0f58207a22e3f1c09e8c1883d7522c65241e384ea2d120d6c7510cb505f65af8c67017b3f1c09e8d24813b0014020848f1e460274009911702fa01040d38409035a3f1a04ec17d002602740388041093e31ec22b8b4708721d44b128caf03c602f4a458ca883c70d642048bd2813b05f404e8207081206fe020848f1f8e04bc8e6911718810276009809d1f8e010409781be833f172c4eb8b1282fb05f4020849f0936067c020848f0459067e00a80131f8e04bc0cf41bf834e01d6a92807482fb06fc020848f02f906fe1d58040835b04bca9295e4834b445c5fd40bd846a1654447409d87920102033cc7b222e2ffa009c013017a06b40028067222e3f1c0978041091e02741478adb034a47341d884091a4d069660c84091a4902760978b8d1bf604f48e68dee80cf01c463c8c9d19422d1411a875d18ce227c41688a108122f42032c6310836225a009c071017a06b40028041259a123c250849f092a004c3ae8893102a55bc03291171f8e0a140978067034a02740f591cd26662cca04ec75d113e20b444e88671136111c44a880b0f9656e48f682351f664c843c187810efa107c20e880926ca06fc0f1809d0fc214fc9c096270ade19920f5cb3108122d820d2d11703d604cc8e68409186904ce2048c2680cf06648e68d0908123002032c0710eba227c4168381034a01940338235081204cc9138cbb11422f52099c3c11142104a033cb49244e2d1a032cca9244e32d2009c071017a010424d8015259a125424f84a1091e001410c83711f8e04bc00986c9235a33c2009c12f050a445c3ae88951136227c3e58871105a0eec1f881331f664c84032885f0d42019c2b6908900250fc65ab91cd16b10eee5f2840903d50dc60028c5d244e317a10ccc5b045a33920d6c071017a0dc40028219222e0eec0d6857100e21d7444f882d113a219c06d83f108120ff45af43f1983a0fc459743fd8eba227c416889d10ce036c69483f18c320a4a1ddc07117fa10246824007913a1864003421981b631e464e8b45046a40f420d963119490666683840917fd02f605e8198835b34cc20483bc8333066400281ad0082123c10c822d9f8e04bc2f94219a44e326a0d6c199000a1d74020848f035a005410c91171f8e0eec692840904590eee09e828f96be10245974219800a251c4328ca4835b0014340849d1932445c2048c1883330014038875d0082123c24f849b002a08b40cc8fc7025e17cc20480db1a6a0a3c5b0898713ae18ec17e85b7225206b41c59459043106662478005033210240be4199800a0662116d2cd00e2036c02183bb222e3f1c09785f3045a1d2c6128bef2bca18ec43485b70cda0e2c2d2843b0ee50eee44d844707020eec10385eb244e1cec65d83cd843e2f521ddccb3195e2f4c65392b911224d121c0cc7d244e31ea05ec0bd07010ec688b8c1a817b102400286d900e2036c3dd80bd1e8d0e0603880db06e21eec69943718db24f8400a43678c32))) (q (ReplayFast.packedGroup 6 0xaeeb0c86c2822723cc08941bb870a06ea031c00500c646844af82bb02b501361c282b525de4f54026411982aa0462031c41100c60db21dec61529110aee1c3811b0575069678081a487771984446872887370a249e4437ba8ba0eec697930886f3014cb03432d8d0a0cb21b4c015066b3dac89f41498ea2052214bcd211ce630ac6f341bb852e06ea192d1750a5204d20abc1570c3a4a4215dc2bb1bbd09ae294930928ba3b5400d96068497015c1544241ac6a10bc47e93ed100a0a8407242098a4625a2103c5bb0156147a0fbc3852c6d07c61c183788327172c0c981f120221c9c43141f18b96064cb118383103d06a6850826a8327172c666872710c622a20b4c6ff27d258943b682271301052621c87b281eb025c07a411392de1ffa01ec073082e01cc205822501b600f4089875d112a21b403981490a521cbca63873f0c5a07cc86f945c82271d7444a800500e6102c0d482250eba225406d9309040d01769f486ff15da4fe41b4403d80e6105c01e805d00e6044c0b481930b56005430f840b0d6a2b520b4c113000a00f402e81690b56064e02e822501b601cc205867503f215542948149800a05220b4d38f222e043a0a4c3bd0eb9044e02e807315ba017408985ab000a00f411280db2856219419a411380ba01cc1268674807b01cc20b805d022607c401e866b0cbd00f6039840b044a036c3ac807300ba052401e81930cfe07c42d8839b0226441400283ef02d21114a678bfb222e318a0f8c1130016089406d875900e6017401e8193220a47ec3e9868303e209041278667064a57fa0f8c67500b9044e1128005007a005406d805d23ce044a0c9c68b0db900f602e85ab09da08943ac800502920fbc32c853700e64a0c0f881f703f242e40c990290a26142401e8f970b3e49da0f8d43f00b905260a4805d044a479c06d41a58a52092a0a4c073263e052400a80050225052602e8073049a50fa09aca730dcd01760028073082e06940a482250eb201741f7807301b60f04a0785cb110214a409a8fab2ada45d485081c3074636740f8917d2c560bdca6385110aea4b843ca8e30834b052402e80732142468400a8f23025e187c30c848f02ae226455141699e0256843a685c927aa3eac3e94149844a1d6402e837b07de3bc202ec05d00f3105c039405d80e64c7c03c81a5255602143648073044a06940a480db0a5250e40e1950125924aac347839d050201740b441a5844a036c54d81498292445c1044149984a183c61a407980e6105c03c80730816069202ec14900b901e6039931f00f104d62e588810a523eacab69175038605a4a6387650f6d01e6039841700f2005411280db1536044e3b0889528be044c88b8ca680f301cc20b808509da060403983c108164b2c11287611136111c06d80790082123c9848585179e318c9618c7280f3089406d85290a6e445c145828500823f1c4838bef1216125c09a877d0ef621243c9851d00f23a521e0c07308161d841dec20711290ec62e583b08777038c29183af12d10ec6327952a875f148c2bb85508703021c084932c85230a4437482fb00610dee3ac9559222e0dc64cb86170c3a32a219ac0150c260c7e659911718650c2e1bd830b1a6d0aae2058c6684b35234791422d913a219c44d8447112a21347ee8334844b104403941bfa22e2fba0d4c48f23c5032e1c595b680e7001408b822d01b6032c03981bf044a0aac3ae840904b206a47e3813d025e445c020848f0be630920d4c89b088e06a212cc117045a036c11281bf08121d7444a880b1f8e04bc88b80cb0d1624c412c9613187a0be636185cb239a588c10842ab8eba445c44a889b10da111c2048b3b1666437c1314225844a06fc039822d01b6045c54d8fc7027a04bc020848f0be634d2112c073045a036c08b8a9b16c506fe11680cb00e6045c06d81bf044a2a6c65d875d113e20b42048c7d17aa4ae4450841b046a3bcc65a41a98352098e294930928ba54842c281030e521bc43ea88370dd6193c17c4225837e08b4065875d1136111c08b80db16862d245a8840916524b0c3708040837f08b403980db022e2d04635875d113a219c1318041091e31b4631831f261208d46348585182501ce065822d01b6045c03982ab222e10240df82248557337c64382ab08122f7a155c75d1136111c44a886d09224b0c294858521be1542039c22d01b6045c63b8fc7055601ca0d2c1a518ed032e0198117045a036c065841903971bfcb188aed149e10ec06441138ec22254a2f8c24819708b406d81170226072c06581bf17bd032e3ae889510da1a2c24883712a02172c85080ca839708b406d8117039616b41c0948d2611072e089875d112a072c6238c3307572cfc56d8bde8397072c191d45f0029044e36c822d022e036c1918419282e16bc345811309223102089c5cb02264c22191c6d906450e063ae8895101612446198b3f24622f7a191c015045a036c08b91e70eba2254272832317be30cca148b3e8647445ca2f8cb2845b001411642ab80821c7c6a6422d881e08b2147cde513c108b611682ab051e445c7e3812f00822c8461d428f837e445c08b8405051d0aae1168457080a0c8c1554371a1be0c7a191c117153631aa155c1170082123c65f945d26120c8c8e64275a22e314a116c40504ea08b2147ca9b17e109d688b8fc71656) (q (ReplayFast.packedGroup 6 0x74413c80a1080a1b5c3628489075e0e7a15bc3831d65028613c84090d9e0adc02a840703a21b1436c82d505860a542e5917b11b228e4316846507ea028439783531301028605087650ad50a5614a91370aa109e602a8409080e1b3c0e88279065e28b4313873b07ea1dc414a86c501410a562d6913706f2155a02ac6cf062601540b9c529052a590cb1586eb02e6071c3818701130201da15bc017281e0ffa02ac40506260adc1f980db00a90fce37c86c50812102c05085af0b4616cc39a872f2a0224b489881c7117e2602050c5550896028202ac6c5056e10241f985550aa201541fb948508970404a6c43f7856e1be21f9c72f2b76423a1afc00b12810ade18984070132148429282790c4a10141f9835f00360e2415b84b30896089c1ba87370dae16cc4c0892d08763aca1f9c27901321cf420182270ed20dd4362844b0e6e1b5c2d9892d1d650d7e3629077080e09e42448625080a1d141c180db0dae4cea189c3130a5214941af848907ee1b141f9874527aa1a221f9c31307f21b5c20283f70dee0ebe39c852928de3aca1afc40704f10c4e1fc943885cf24a415d42c79962278a02fc05f058d02be385830d015e1d34189419d833a010a094ccbb08ae02ce66f83f30252010c14f80b30c760fcc094804312ce0b9c911852d06be279c20c435f87e60b9c33c8411224d0b9e1f980b30cf2102c1af812081670fcc0598a5d18e610241d787b505ce2f6c09483f300860a04650840b0eb62d4444a809f288d0ebe1f9812900860a94296896707e631cc33c837b8ec60482094c45715361c3422b852907e619e4b058967075e0dec25f84ab0ba21f5c1ce94390ea61ddc3a293d502510f4e1e982fe87e7259c1f98cc510ca337a1f9cccf08ae337c0598caf0b16328454d8cba81670fcc2838013050202cc9668cce81670fcc2838013053e300c2838b5107e632845ed809f0026431c0598cc509da16442de8eae8a0f102c63945058cf247aa280c06308ad13de25689ae81633f040588fdb2c110fce1f98cde8853208421243f399762a6c22b423d846a419c3b0841b047a22721d4c2d315810e960bf812502a507be028811d03de056a1b1c43907060d8a169c3a50ea226e416988bd02d2115a1d2c6d707490b4e36b82d3074b2b0c01e86cf15750b4e398835505a61b5c3d587a315722b0c557841b018218641b890a115610b4e3a888bd11060b4c1ba4313874a0fcc1d442a98d8e2af20e8c02f003a0aa2099cd37026607446c184051a6d07462148e2d000a32a427b8e2b06b20c4c0e891171c490c4e3788cd683a30744716844f01b654f41738e19086a010c140831289ef001465484f70d9e3892214c4290dae38aa214c42905aa001416f86d11da64594654442986b23b9477586db07da13d457a41d19a6e07442808e2b06b20f7477284291c5d140636b81d19c5a34dc1c18e291c5e1d4421c80052c4a32a4715911706b2389433c87451c32074466b44f79a6e436409944f583022b9c36380150c361854717837d1c3106268798f5f03124622279c65326e9112e2c1876b29e911163358dbc83d3016404a81e9023a1ccc22540718a6e01c2216caf5046a2a120e1c1c30bb255b21a0c447258505ce0e48172825304a41c640c5818a0d3c0988d12863b22845ec42c78c4a557a14ccc7f198a0d645eb4241a66e1d720fec31d053101ee00d958a801b103c369807b134200341eb95bd00f626843688063003600bc4d48ae71de101ee33c95bd07ae10143679635048207dc3608de2801b1014ade84450da61b4403183d70d9e1b0400689af0d9e01ea006c1fd001a2b9c1a0407b934219e4ade875700c60f5c202802f003a174c20783a30f6e14b4461406387ae0b1c217807b000a1044031814a80f70b1c215842f000a10141ef840f00f656f401380170552104406b8099012e25a488594170026269203dc257081e0b1c216842b085e0f5c20284f509e619d44b4857701ca02042dd8dd700f6347a279c2c7085a201427a8257081e10ac20284f312d113d60bc82c7085a095c215867519aa20e2279c8270b0619c2163c2c707ae1044ae58063000a052a163c3d702f2095c16381b282af1d640ab890889df12fcafd92b4896f1b1ca7840ad802e02b2233d0090cd6119c3e344b38ec6100a258c271102d024e04980990aa9014e2d686cd08ca12cc0298558894f0b6468e446584de001415443d3881614a47b2846485eb0bd425b43af896219e436686bf0f360ebc8c042f185ba12ac36086792c16531c29483d305ea0bc425394d289cb033c066844286f714a417f840b1eca0dea270c0191add09261248f5089bf033c8fe44d7a0463c2c2799020899f408c78584f7204d131608d8fd8894f15dc3904341852e0d02250c9ef0019125e01580190551125604380450b7112462f584ad10c50a9e39f82a70c0d09b6307826c870b1d5c1c243d38cf229841e9447f939e1d120a6c14d237911a616d869888cb19e4afd852902b9116633c8d1285970b2c02141d18de210d40e844459e0200c44d784bf2bf510d633c94c688530b240a443e58d2a0f92210c2a92aca45da209cbc10826334a20ec4ab097e1e5a209c13d1c6d0ff65e2813d1c750fc6618813d16790f562e4872704d10f264c08ec30aa50c7674d831d061e426a1e0cb3d026e2aa21c2c3872a2d) (ReplayFast.packedGroup 6 0x10440098bc500fa2f746108c4b0782126c858407d870e07f2027c1810dae007416d86d9015a0344022804f08220344043801901c60384a0180ad06e60f24ac882150b523aec18d853909ed013e068837308de1aa45d9401d8db2500c05682cf05b61b141b9836b0032013c025807d003a038c07083c9028e1cbc2be80a72806013c29c845f09f1051e0708373028e11bca4785a90e6d051e07180e1280602b41b983c908be029e20880a70026126200ec6d9081e0dcc362836b00360c0c03e80ad059e00740a3842b11a9051e2378147078d00761b986d90d8a0dac027801d28060b3c16d872f0ab2417c29c84f308de13e61e384110ab613de0098e0086d702b419b8087019a0344082846f06d613ce21794f4842312747b5956281af01648e582110a52567206ac0970132035406b8fca89b72e546bf82351c0d134623d91ca896713e400a44a18c1235cc3024499929a2f12178c00505e10e1e09b8c74870b10246af42f382b6047c0a9419b805e1a1c179819a807f00fc0ad419b8dd2066c376417b996241c201fc03f02f61d5c1c2408389a2020a01fc03f0baa05ec1c38757000a057caa786b106d90e16284954e807f0f6c0bd8385005a006401580250eae553c01f857f2a911116222874f100213cc389853a88c3118432580490246289a244ce21205a34fa236c5f3009e22ba232c61b0b2e299a225c44b2c32057c27594f10b9235c2225c43d02bd09562e485ed0a1210f20a6c44b2ae50006491814d000102c612a846c8003002c00084bb02a2489c058446385b257ea1a1c7ef01ca1dbc1a18736887b17242ee425b84b629fc54c82351545096e12d88ad165910b62168ad680b7016c21e42eba5c646842e48f2305d61af2225c02b004a24a4270444581a2035c38884f288472b541bec423088a0df456544458db60ffa211c6c707fd0fbe00283ee87ff2b54185cad3000a06841858acf222e00cc54b430b95a600140d08acb06b60ffc02182811f8e3c5c09791e906150ffe5658a9b15a100de01b87e484334fe410c432d8cfe0cb20f8c68703e10fde00f84da821b043422241f787b607da1fac12919b90fce30989d887d73c8c57343e98cfe108a0f6c1ed0ab900de779919108c6516c01b43d3850204bc36084a08753229c099432fac4a42540b442998532102415b43139e4604ca14cc313198e0a6436d8c8e85330a641899405198d0a661d4832f198a0de414c8c7f0626331c66493d90b921b44660868d075f123c2f543a98626331c0d0813307521b4466043a9893a3be46648cb5056e4b04b0b43798626331c1f483130fca331a1b8cc8b1ebd0cbe18986d7198d0c4e22b8cc906260dc466080730ea22f5c1bc8cc5065e1d7410f8c7e86f333241898371198201cc0d682b686e3115c1898b4b19922f5c65a8a9b193a010c863809f05b23a9a1a9c75d112a226c3fb8447018f4afc0639344815f1c2c3a687ad015d0cbe20282b682074c24081945c8627102c15b41138b92044a178d5c10ac90b0e18993d0856f0b0c15b86d31a9d0b56850801285a70bc4169800518da03bc097813328662b34a9282c285a700147e38c6c85870b4c16182d51aa6539c0028f1718d90c4e4088857228d0b0e14082d302660b0c16a8d5329ce010c3b0889510aa177c6aa8d51091e0f4c6a142d385aa354c16982c3000a31b4360875b112a202c83591c709410b4e16982f19aa60b5636882c285a70b0c68c898f0c3e2b34162c7c10b92010c8d085eb028613da161cd4f056f001463690d900662fca154cc2111de312a14accb100e651da146c411080a4b7213cc7bd108908b68c5804283430a34087cac5021e0ea4557815715860b1455d86d304f21d6c15b889f105a0684060845b08363bcc4c141a1958a043c1d48aaf02ae2b0c1628abb0da609e415b822d00762ad43ad889510aa0b4c45e82c306b257ec54a82f1034108b60ab8ac3058a2aec3608ac5021e0ea40ab8ac3058a2aec36982b7057612ec5588aaf2a3a115cafd82c305aa0b6c16c8c8882af055c3688aba821f043c55d8157958a0b1456182a90529043e08786cf1581043e08786d11585043e021810f158a46443788cd705862abca2d8aac821f043c1b88ab31572165402188b902ae07543b0878f058608b2087c10f02ad068624781a085530b1456182a906262b1445e82c500422b0a189c2c515862ae45578aad0812102c54a898306b22abc44786db25310b1622b8ab70eb22b141628a9b156507bea2e85cb239a07bcab642c595860104247849f1e462ad2154c2a90db62ac2154c2a9052a1a6c3a383131572061c55a8411080a0b12189c8bd00410a5636b8ac0806f10cc01b415780860a7c5598a810086431c54a809f15662ae42ca87251d5e2b1455b85bd0a161bea087c10f2ba22ac2087c10f1136111c14a410f89da1d6c08781570d6a2b1214acab30b26010c396829505870d6414f8a94856f09e43ad889b088e0adc3788457086a2ada15bc417152a4d1414ac411155d09e63e0810e806f4b8c3a386411de600dc13c93a7024e00b41b0860084f31824aae86ad0f3100de1ef83eb006d05ce5858e210c2a3742050c4990bc5015632389b90c5d014e57895791521007e2058055080e1024050852902e6007c232805303a245ec14a40a184f2192c20286d7056e102402a84070d9e))))) (q (q (q (ReplayFast.packedGroup 6 0x26004800511c20424473803311ba022c04780fd0fd60d6447d82890d9e23d207ec0090066237400288e100da022c047831105121b4447a40e780120424046808b11ce24fc53189b4818710244be40bb88122612055c005129501b65178109138e01b453b800911fe022c04780bb126a3b043fe87d1015502ee20489a28157023404581e5025e47a4055406d945e002447f8109138e01b45228fb31346007c05d8a5714e227e44d187cf109e1e2400488ff0122022c04784090cf224d418b8f53213102ee00488ff0212271c0368a451f66268c00f89f90f9e213c048808b0a8a126c36c89e480db01b451740ab942a298c082406d86b629f2004c0090816268a004c109024a102c00489aa808f022c047810c8013105c044808d011e00143a38047251202ec004897b21c254e424580ab22c601b4272816706a244e49e78abf011a023c37f8c83055a457c8aa865d137624841ac8a4080db110403640ab8dc604b2036c08901ca0e9c046808f157e455c35d80fd02020ee41db887e8013002498c80bb082e011c0958abf25121d1c002808900da4fb406180ab1e8a570497640ab87160bc4055852e8187023c04683dd22ad002605d8417008e04ac55f92890e8e001404482270012192c2998f4325da02ac49995c08013011c20b80bb0ed604ac55f928903aa0024061808d011e192c418915903f2039c89c854b03f6457c82e819122c104ae9448747011a022c3bf812d0dca1b8c98c82272afe1bcc31080ab1fc23fbc2fa8f6d114a3fa205dc0470e8e105c05d812d0dc6438498c96292afd02ee0f9808b02d5011e20b812b03e6052c20b8747011a0244047915d025a0d244b48091011a023c8ae841702961ea4015812b03aa02ec004876b230a07e48a0916b230613ec02383ed274d052e20b812b0e8e00140468091011e4c640a5915d22e204b468187c32c4a09bc0fc82ad229245048b38451121a24fc144816d8da226f20a5c41703e604ae3a380910116023c8098633025a052c4bd931902561f0c3db414b8116024404790130c66052c92f416b811e3a8a0a5c3dd2049051e002893e824b042420581ed1315043676094091141042676e840513450416002896a814f001463d407d80fa029c12c8045207602de1328c32815b102c6a040a780fa00f4039840b1a6501f603c807d008a00f40398c1b25822fb203ec07d008a01cc020858b091e3c8c5f792c1184901f601e8045183a0104247849f0625011603e8045222e00145aa8087881631da03ed11700f901fe39493ef0cc101f603f800500fa102c635407d800a01fc03a807d0816318a03ec07500c201f43b0889b088e01fc0028457153622744338087025213649fc86310ca2193c330858506ea4fa2043d2c30b2a0aaa03fc06100fa1d8444e88671136111c0028045060e1d645a48041259a123c1408457009e004a03ec061000a0114183868b0c1e186430e8015034201f40398b470ea242842e481e3002501f600280610c3a0684307931f18d24b0465340758eba001411287ab0de2018488b875900ea0fd444d844708ae101439485852c4e01042478c6b2612319a03ac225222e00140b84061800a445c14c404583aa01cc88b92cd0502004c022800505323b2c3ac84571536115c63581ad080a0fd42b38c7c809f0fdc19c83f50e7e098c1354045800a0a640ea80730082123c0d58cb30c1e12749f98015025e01d200ecad3027634fa00cc40506e600740228063009e1b5c2078018809f26b49f4873702da11bc338878d0c21006600e80450db21b3c03180150d8a05d40c0841106e6161439785a90b5e16ec02782db010e0064030810d271a1822030c0870036004ca9b80b7002a11bc3d486eb01ce146423c829503fa0aa2027c373003a1b1402286cf0db205d439785a90b5e013c172814f0f8d013e03182cf02621ba4073868702d611bc2339463098501160c08411003a01149a186d902961b141b640458302007436b84110db21b3c0228373009e17244d685ed08e201f403d84c506bd013e02785c90929013e084810527d21e34237404582be0a54b00401d8822007436c86c50742018200ec1810dae1b64362801d008a013c03080a72c0202b485c807f02e502b685c861f0c2e3452053c181276d018636786d9002a060400e8045009e1b140308247030a05fc8d093110baa049427087450bfe1f1a030c411135a060400e8045009e1b1436c86cf06e64bec12e8185042e0e9482181b10e462302027c6d9009e018203ec6d900c3005436286d90d9e0dcc207841100f6586412582e5057e038c1a7825d111611249d791cb08cd013e36286d908220db4aeb404b802e0182022c01d0d8a1b6436786d706e60604207846f0822011403d824b05ca0ca47ec40458302524c02283c3077e0f1417281d1073e17dc2e4866f15ce2642022c22302fe0e940158019109616d200ec6c50db21b3c36b837303020b6ca01840f003a013c053846f08224cf40228013178a012c03e8bf8809751b4a9b95db0096561c3c687670e6d0116208804528da54dc02595870f1a1d9c4604045a80602b428880452c3a4b743c640ada80602b42ac8b89066e0fac00d846d052a42e2053c6d90302500c36b8105008a029c5c483eb1de1029e16d86d90302500c2078105010e006c181804525ee1b5c367801506e6) (ReplayFast.packedGroup 6 0x2ee0028cbf020a1d8444d844703b6366c72c80bb175e50a471180331882445c9618e570b261f0470140bb820a1d8444f882d1136111c0ed8d9b0186060451981d50176002406040e78012001465f81050ec2227c416889b088e076c6cd87590186060451980e72726395c14086c105961b3c72c8e231cc650a45d78417188203061ac92632586228419e80c101f2163418440c3800a32fc0558e65161a04143af88951016030ca0d8bae818702ac7328005020a043c65f80c31cae3d3409240c381563994082875f112a001465f96450185049602184ef053a08b2087c0ab1cca00145868cbf2866388a055c005197e1b440558e56821b04ec7e74105820a395c0868b0d0c3e043a086c1051cae0434087c6d11cc904360828e57146a184c1628e22820b001465f80ab8156388c08295d30d19041643a88131195039e73280e700e5040667d83df1cca03f688b80bb80663102055c005017639942ed8cbf0156039e88b80c3882e310205dc6db048a374c24e90cf0512310420b904f175d02ae7118baf197e04f47e38e6481373a4c021408f811a13fc510408d86ee0a82044c237026501b603e80730cb24f8a029c6150029007600e8adf080a0ffa00ecb0b16462c9c1ad830b003a2c74002844f0cf2014c044838307de4b04036408982422c9a029cb270616007458e8679000a235c2e5809b06f654140e29618803b00140d0808915e2014c57f849f208a32c4205801c80a7014c59392c10845014e5488089164e0d6c58b8005034247a4097887d1e7e014c045c409084502265938a9b164501b60af825f010605ea028cca316a6027c5ee4047a976325a004c0091e8e0014019808900a21fdc03680470012022c04789051d82259420586cf12ae01cc0d689708113030c028c08d0fee01b4004808b011e0144019890b105e264c33c812b04590146405906b00a20024205801280a3202c835808d00da102404484bd2bf6014429487f70116023c0554051897a1fdc045808f0aae01448e680ab944620bc48d40898812023440587f700da02241c9812f13de02ac39f860705f607c403680470012022c047803d124a3b0452893b114bd02ae046880b072604bc2f640918e860e4c09786c32c461d8a046c091011a02ec04880ab0119030e002893c81571024002893d082e0492046c0ab01ce030c080808d0116011c3fb808f1d8200143e580fd128a298c095840b11d503f614d82a5011a01b433c87cb0112022c3678a2912ca14a42af8a631daa525c47d40c381561fdc023808b011e245476080fc81571fdc045808f018602ac06187f700da011c004808b011e0404022882f1d8200144a289510166007c2d786d903490406080808d0f96022c08640e78f960234045800501ce043a07ec6cf1421039e04580470fee023c760806d0012010c07386cf153628a2073c6cf14f1030e3fb806d008e022c047892513e63b045118a5107ee297a048c84d0fee01b400480470122022c04785370186039c07e8043124a3b0418a8a510a860d542c293e914bd03f640587f70502041400283911209039e29b80fd0502039a07ec0090086004c205899281cf202c0028391081224f2055c915105e02aa061c84d028e00240559117130a102448a406d801201b40028457222e00cc497406d9332293403688950fee011c045808f01863b04204892e81871b3c536404780da011c07380fd025a030c2028009044a26649a189aa828f024404591da824b1f2c046808b024904b6202899e81fb101407e412b92161fdc045808f0f3903f6367899e81cf011c073840f01f9049653188e4820b022c047831681fb0024112889510161fdc045808f01fa2934497800508ae0e4c18b812f0502010c08289ef1419041604687cb0116115c4cc8a63081623e207ec08d0012089444a87cb011603f44928679020a0014116810f920a2454086ca631216102c46e410592362254426810512223f74490835b1275041633c84352c160d2c20293a281fb041400280fc820b002411288950fee022c04783170502041408687f7011e022c18b828100121044009410d912a1fdc047808b062e0a04004822510161f2c044808d021a264c1c9840b025e23d45318a0724760be2086c009112a19e41168699033a123c0848405130904264ee8114820b00245118679045a1a640ce89ff091e275430981f481fb002411288950fee022c04789570f3a19e4392889b088e002402186c1033a250c4a884350de21ca42cb837906b60e72073c009008e039c07e8045222e001428040fd808e103c202890a81cf030c202800d1331030e2028992808f051c023897d0706030c48680090112022c0479117137a01b444a87f7062e0a0402189c30cf257ec0f884bf0ad101b63ae8008808f051c00480db011a022c04780c3121a1fb44de86790fea1f343fc831712fa0a0411689b514c6102c4734009800a011c03680e70012023404580ef03c901b60848047000a24fc019890d00da022c04787cf0f1220bc0b640478066011c07e8101800a241207ec047001200cc046808b020203f445b4101808e00cc0368f791275011e0368047020204143f686d1119d04167bc86d10fda297a080c0470012023404580fd845e04dc0ef87cd2626506a023c005001201b408480fd021e08bc02386d712c903f60028f7912e1)) (q (ReplayFast.packedGroup 6 0x39a00cc017085e1eac1ec86af1ae9005e3ac86dd06e6012c00c83e700de06c402b88fd085e1eac5a78677011a1cbc00b80291aea57f404984c7059e03ca02bc759044a015c8d08a3e80af00141468405044a32dc5b29429234234e200cc04b0eb21b7400a828d000a00641eb822500ae32dc112875b112a202c0478081159d023e112828d03463942040d41b16c9006600287590dba101400c837c80af46844ed404b880a26b43ac86dd0096020420781b107ce0dcc002808f08661dac3b487371302004c0e8849700ae1c6c2e481628103103c3ac804b0dba0a349ba83e706e61014a3589ad011e10cc00286ff0ece1c1c3f7872f04a60204088959712f24b940668551058217a430040cd800a059c29a406f86e6095c037846b0ece0502025c7590dba001402586a901a20334067800500f6012c14680330496004c10c898105e602a4b0e408d87ce02320ccca1d056d05b633c8e930502031a0b5c1b717d102761f2822c80cf019c6c5816b1af205b46c6875d1136111c053809d1b0e066409996270de2341c5358d88833336041ad8d8e82d706640b58d848333019c0b68d8d1b161d74683889b088e01042478d8f1b02098c6c440a7813a361c363816b1b0a2ffc6c69117014d05ae5f5809d838a36140cc809d000a31ec37881c51b0a36247d68043086a360207dc0fb0ac205aa04ecd8f02da02746c6416d838a1b446c2409d800a31ec0e28d85037e0e9c0338d8b136226dc3ae824119ae225444d8331101621c4223869f0e5216140198bff2b660abc3f181d5050e1b4c6b68d8909a6165c0b681330c8256e404e8671049e2dba0eac005272631ea0e2c00518f6341c20490d917fd06fe6c781bf026207146c641bf837e102c68341bf826604c40df8d8c83331b446c641318332029c6c7806703b635b46c58131122e335c2cb86f1232204ca098c0db03be00f46c2806703b635b46c581dd1b0e4e4c14095fb17fe1d7444d8447061e04c42cb81d5026504c633c83650e521bc48c0953d23ee1524098900b0d3a40da0efc1db1ada1d7444a886d1af2519c6c2800500863eb463d41dd8d8236140ed8d6d0d8e363401e93e11af1076e3698d8f0db636346c2807d03ab26dc432406780ce0666183819880cf1b3c03386d71b19019e00280671b0907164db8020837f001432c940515ae04cc5b78c7b030259041189212836310c438487a48023004402141ab99b609d473f41a59f5a004a0cecfad0085064626e8c86830f1864099418583ee15a207cc2050ac603e40bfc42502f720840b541759cda011462341719a7206fc634405ba5de016c12585ee80bb017469f92c11c4101762448171026636343a78ba1046a38ec0ba84551056219c0bd8e3f0dfe1db431886650b0a01720bdc48902e2363422a8829088e04cc1ac8e21153609dc6fb4175883622d4710417186b63882083c16d020d002600493be82db00243bd416b80121eba0abc25b008a200a0a5c2a7092217b20a3c637218505063b5814082571b5c001410f8da232da06cc6d1160900de00186d11ca5000e00180ab000a32ec036810f1c3e127401b8f79161100de30a937c800700dc08780d90006102469a40d9806e04ac036849d021e000c00280c101b2051c0bb8417150d051e036849d208904b624e8334825700dc087940500da00140ab8615025608445a4412b882e000e0558005000604ac5ea8359015601b424e93d90d1904ae03680ab00061274095812d10e6215ca0283bd154104b6036849d0d1904ae036849d296202aa001c005194e000c6124037821e00dc03680051dba360463e8c01093a435a01bc0371dba365a01bc10f006e3b740368d81093a04ac1f68ad90c2a25d420b8b7082574b8c055403780da02ac3a384ed000a329c63e8187006e0a62001c3592c8a000c4128784821f02ac97183dd00da02ac27680fd8d8e0baa060cf79015501b603680fd0ae203047304105813e3d0207ec0fd002a1b646a441019c3623145d340619c8a018461a40fd8812001460180150db2030e65d8c3d222e394a03ad393197501b601980ab018201b46e886d3018230fc03a90d91ca901b605580c3020201d40369117002a03f437886d31b260d6466b40fd80e210e43d14071a22e1b4c6c98cf500120d6488b8a1f27261e2c7e3875d19ae245c141833f083e225444f85630fee20b445080f90f5e4f741778ec103ba102c5d3406d982201b43698c3680db02ac03a80c318022474080806d01fa247443284390ea2304403a92cd050a0a2c14086c9187201042058009186a1d7444e8867113621c444a880b123201d45998071046a56e456d820f094611cc34f406d80823b2c7e3848f08b6114c0978009040a246466b8917067e158c07c87af284220843ec8425074e01b42f99433184904060608d4b00ea345c3698bf1222e3512061c0ab00ea030400a86d30186039e2028d44818710141058d4a80eb03040028cbd191a030c2078bd50da632dc11295cb00e9030e0028c7d01860d6407340fd90ca01f2061c005018232f46468cd70da632dc06180e797aa102463540c38de2464402240c18db60052055c0bb0156399205dc24501fa395c05d86d31ba502ee06180bb1cca0fb40828ef0817702ec73180c301ce0e9c0028cbf0d9e030205dc0c301ce0e9c0028cbf01761b04060c1011cad) (q (ReplayFast.packedGroup 6 0xb3c166900f0eba0cac44a889b002a21542238371099e177c0ff8133026247b40e6402d82821ed405f86cf2b7a19e4080874f0da613340088807005a113423e81711a35050636980bf0282061c00a4141ab7a19e43a781010d9e0044403802d240e006405f81410a4e120c3ee801302e316f423484a68283001400c80bf0cf21d3c1d68171028212ac7a695fa82e3460437880050d9e1d6414c83f50eb6226c22396270cf200142b285d308020fec9fd8c9b095657ec246923908d21dc416c85fd06750046152801080cb08d48338065298504063608019017e1d3c3648015030e04040b881a31776005c05f81870e9e0ea456d823d00cd068e00b800505322d3411e8c8082e3040406880bf0d9200540c380170e9e05c40998067033208f400c86c5173d05c63ae88950d920c8a080c6c9002a04043ae889502e2517c05f80450eba227c416889d10ce1c2c37781870032005c3a7813300ce0d9c0cc819d13720cbc1498b8a833b30bc2048d3c8333005c05f806702661d7444e88671136111c44a81870032165c0ea8669087208d45b041718eba227c416889d10ce02fc3648015030e006400b8759000a06740b8829926b62d340cc8c80833b005c05f818700321d64002813300ce2e6c11a8199852619a42cb90a682e302fc08080190e161bbc3648015030e4fcc09e8171166e10245b241718032005c5b980bf17621d7444f882d1136111c44a88550eb2061c3a7800524c60fcc8538b8f13720cba080c171003201cc05f86c9002a061c0804171800a005c00c8073017e1b2400a818705324d6c6558c8120ce0194a9f4161912a202c95341018ec2225440583910502004c11d810082134b340f140ed850200149c98456806b31c499383928033102c20b8109017e01f40768035002e00640b0875f11360adc695844703b9058605f810900fa03b40cc4035821200d454d80d081db00d408480d11536042401a841701a256f433c804302ba14b44d7864b297d00d620b80bf021201f46a280bf006a061c0364035806a02fc15b403580321d8444d8447002e042401a81311c3e01b49318c24806b006408480d10cf200d434c8061891e07d201ac017000a03443ac82812726068a00cc0bf021201f406880170e9e1bfcb12876d044e18c4367840b006a4d341a493e90b0a1d7444e886702c2105c07685ad003219840304161802e02fc08480d10e9e1bfcb12840b006a0d243b68227269a4fa482085290db2137a084c74f017e067408486ff0eda18c4b12844108364fe44dc875d113e20b444e8867002e05c4099806708a60d549f485850b4e05843304171833a04240d680bf02e2065630782b682e3067408481ad02e21d3c37f876d0c621d7444e8867017e06542c28661056d06561b793e882e304240ce81ad0d9e00147d781c48213102c0ce875d112a06540b884170cf205b40ed809b0d32123c08441db832a06740b88417000a19e4140815d01e714a4079416d9a7a005c03380bf02661d7444d8447112a1fdc5f7926302da34520b8c00502e202fc00281db082e31bc0228bce83b702fc0ed41df8e2208220edc2b70c1e50cc21183db1de1065605f800503b6077c14082b70c1e065478b8c66832b076c05f81df056e183c3a782810eba2274433889b088e00140ca8f170251078e9c98c6e83bf076c05f8043002e105c15b875d1136111c0ef8d2b03bb356c0ee827683bf1d7444a886d008a50f45f641dd97ea356c1ac8d0a83b71d7444a880b000a31a41c88281008605c620b8170830f184c0c341d58e9e517c09981b18b2e01fa0cec417017e102c0ce8bf7008a35620cec017017e1d74205889b088e1b3c6b08d0d17ee0b4c9318c028223001463840bf817e105c08840bf86b6005c3a7819d00da02fc3ae88950362076c0ea81dd28be30da0eec01706b61d7488b821f1b25076e1ad800503b506c600b835b033a02fc0d8875c83ab120406840bf822202fc1ad840b1a910676a45800506b631ac0ea819d0222220c7798641232210fc0ee899b0f7a2114338857d03f215520eec6412b7a379413c41db879a31f20eac00506b6071205fc0bf0f76034205fc35b017e28f408840c99372220c1ad80c9040d07365989345173d04460888005002e00cca458418838b03cc63581eb1a89044608880d1285621920d8c74f0262087c612411180260a04002801700660d6c3ac81a5022203440b186cf0347039c1fa416380e6001465b4111a916001408841419e9a004a088c35b00260a04079d39318d5039e63e835317a9034600b80da819f4e4c5e980c707e903362028d4a815f0bdc675408f880a3b74047801708c2352a047d40504a6005c222840527fa352a046cd5d051231d200bc033051a005c2028d4681031d1493c85d50061005e00b800d080a00141468c6b002e02042088679045a0a345b1875d112a202c14692311a69020600b829b002e01bc0408f012b7a17544d7408180de3c0400b80af0cf21d3c0028745071a12c43698d7b2a9d01be037828d002e010c20282510e9e001433c815d13a600340b3406f880a0a346a3405785360acc172404b85c60b84237401788220a3400b84ed00d900663ac9191147d005e00a828d089e005c186801900960e9c21787ab2b261abc7d283d7084e103c0e695cb1db60c0453d837e80330064025c225051a) (ReplayFast.packedGroup 6 0x226c22383a725864d14450925b24c6158c2cd833f040a109450d817a81a72f540228cb6819f04dc09d8b98819b02fc76e80cc819701fc4628e1e817f005c05540b38da22e9a058c12b015f1b4472240a9815600ae0028023005606b421c903107061e8c3a88705044202a400980af02a647ac01987c306c502be20488d881531d440d6843920620884ae487a30fde1c1c38289b90706007c4c0961d1e8a02a42a884a92b920e0c0a991eb06c609f4018402b81b600ac0e5801280570a040328073000a4e4c630401b8d0e00ac00d83b305221062038c9290d0e00ac00d88bb0162032c1c580af01c901961d3807300ca2dcc0388067000a23146404071a55e00146404065874e036c3ac80650d3602fc01180710eba227c41690a10dba1d3c00293f92c620cbc21d80bc80e300cc0098281074e036c00280cf00e2004c1408005074e01cc3ae9393112a2f6464f816301661fdc1ac80f6819f004c05f800503a2431c14080650d360e9c03980db0dfe1b6416c856b002a053c7cf939305b62d345ec8c9f013e135a05fc3a700e602fc0098281272606ba05fc3a700e60e1405d83a700e6036c62680bf003e357a05fce8306b21d7448b8cd7112a161437887f7017614a437580dd0aa9024675382d11d4901961d3807301b601949c98fc7050204bc0098091149639e401196131aae0be47274091874e036c9c98281002601cc3ae8895101602fc011823b1a8a441433f8091250d02fe1d380db27260a0400991051f8e04bc1c780730826584c6af82f91cad01961d3800500e6334c5a68ccb01b602fc14c80650c32210205fc7a701b502660028c60812b025404c80d328750206085826080ff4e4c1e98fc680c31ad4011404f80fe013c0308af7004638d436d801501022e6c05f81c11c3502fe2028d38810304cc0118e35000a32ac01d86d71c6501fe0118e3514120082030c02310b238d2027c0231ef238d201dd41b11da119201ac4051ac500b624e897480470014011803b005a231422b402d817e0064016804500461d7444a880b000a00d42048b388077008c00c8b9d002e02fc011875d113e20b40338133046a115420d88b51c3900b60118019017e00140ac80230eba22744338019017e005c367802d0266019c71c8b9d046a1b4c6e08f631f3500b63678023003200b45e180230d9e001400c802d007650cc546802301a20f6c3ae88951016006400284f1006900b605f8023000a013c462802d0531013e002812928521b4c6ec402d95b600ea011c759003202fc00280610eba102444a889b113a111c433802d008a008c14c8bd3226a517c020860f17a201b4247804e804701fc05f802d008a008c3ae889b088e01840d684090032033c56d8c2f00824b34040848f0502098c009407f817e00b402280230eba2274433889b088e22544368061035a102421c80190e9e2cc459a8b3b0b16183c346812d165e01fc24781cf00d900b6011875d113e20b444d844700c210240d683a70eb2005c00c802d020202fc002810901e62ee45d88b7311e22ef459b8121268a496c450859d0b1e1bd4102817e821304c41fa40f3819e2b6c0338e330ace30a2067c8c50265008e00c802d017e0014079802d002e02fc00c807300c2033c08480230c1e43c47198b9b23da0d640cf402380c21024011407180e64e4c5a64023805a005c05f801900e600143af889f105a226c223889510aa1d640678109214e01840118141024e2e6c59b85df00e2123c131414180e604c69ad831d1901049e0938adb02622284614412795b608d4098412196e64b0c59b4023805a008a084c1cb00c1033e0028017005a00640398759017e1d3c00980cf0dfe1b643b6856b147e074a067c0730eb2069465583f5193e4d6c1364061803200b40028061019d03ce0398299026623145d840cf819e01cc0b0875c819f01cc637409b85320ea45d84061803200b4002806100260a0408440618e9e01844dc962527f205a4220836f03be0dd2030c0611a7a2a6c0168d450103066403640238202008a030c0610eba225442a85e1025e177c3ac8019005a04040028a9b010251dc24e806c8103549436e4061817e0652016c019017e005c00286792b7a1b3c016875d112a215400880610102026c36980cf0d32123c20e85df030a4ada067c005002e00643678081013619e4140829b053e03cc76a409b8eb2004c140829f27260fd46318353179d02063a7802d070610e4030875d112a215405f87590da60204a05814915ce177c2478462810319e4008802d2b7a0ad42b440618cf2004401695bd00321d3c030828100261a6420e84ab0e8a020421c81f10062049c23f82cd0371020600c80610502004c367803302d901860028061272631a2030c01700ce1d7444d8447112a1fdc3ac86cf000a1024067402d805a56f433c81010e9e0014030829f02ba059c4d786d30cf23a7453a4061817e018433c802d0136539a030c019002e001401680bf0d9e018409981310ebe225444d889d088e219c0408679013631a4a128b6916c23e7468a40818fee1d64140829f019d01860308679005a0404afd86d308d20b7416c801502ba13343e3402d805a0beca9e87110de2006400b86cf2b7a1d3c1c484090f6a4934133802f00361d6405f86790d16048490f853705364a5436985810102123c96988310592)))) (q (q (ReplayFast.packedGroup 6 0x2d6c63088a719dd001e20580231abd000e00180070042089400b83448043089400b8e57000608940038a0315d2005c2088020800f005c11280370076172ca078007005a468479184a901ae39fa01dc037002a00ec0a381868077000c2068225005a005c2099424806f089400b8e56805b089400b80278816357a003c225002e0054003931f1c1a028c71b4007881a103c00981d10502000c1128017002a243c0034021978254b458f4007978238dc70686130141000e2068017044a334a000c0010da2000c06680b30001000e00180050042001c65b402182560002001c003280a000200dc61b0029000e00080ab000601b4276800701fa0004055812b144a0084036801b02662c0c30a82c280370004095801b000e2c1200dc00101561d1c03586d1009d001e368800080072164000c00300021b3c003801988163512003c0070002105c00280270032300488b8c7c803301b400380190002000c05584170d9e00143ae889510da519c00d80d31936317c4a98883095e015432280c90ea20d0a00dc06d000e1d7444a886d28ce227c41680190002000c0558417222e24745f18c3b183626e43a8832e8033000400383a7081601b400c803d027e010200cc0010006102c3678d448007000c05a80008007001c00280190006006c06140038006001c0028027015601b40168c7d00662f541ac89170eba164c10f8c9b0ea200f2016c0070006445c000803308162fc2001c0190006351200cc005004e001c00c802d18f900660038001082e00140558019024a0a0401b835327262f5201bc001000e04941408074805b03cc0554027817e001a00dc4170001001e000840b1a95000e2058001800e00040018a3110ca02aa001c0c10006000400e80d900060004095801c8013127400a4001815e000408b80010eba225400180092c8a009c00080730eba2254004964500364b34140802d125200dc5f881f1187500de01b80010d160334039875d112a0024b22801b259a0a04016892908120a2c142880b10da01945b18d09131256e41ab83db05aa0ad400a8edb0926041a01bc0010eba2254004964500364b34140802d1252102444d84470e561bc41d98d46805b247407a83550fe2024a00dc007003600b44949417145500b6000875d112a0024b228003004f022c550401b80021d7444a80092c8a000c016801b08122a8200dc02d0002009c3458007019a001400d8409018500b6000875d112a0024b2280b08013001400181a112a6001c05d807108ad000600280cd0006002463e8cb703421b3c1658cbb05021d7444a889b0fee111c01680011246031c5ea402d800a03340048cb70d9e32ec00181a105960a044a9845701ce066c0a54009800600245438ba705960a043ae8895101603bc1cb400980121f040d24009800e0014066800300ca00dc6c98a25143e2c143ae889b113e111c41681a51252099c0198c371a8a006c72988a125864d1492d83db056a08cc1158009067e0f3c76d401b881203fc301816f0035000e03680330006032c0168e55007602a409b910f187d00b601d8003019a032c6cc822f015204dc3678e61005a0a041cb880b104a228414f8c3e805b033400180cb0076366411780a9026e00b40028181014a380443e8d4b03ce027c08540a5857612ec4f7918b2bf600cc05240cb80762804054c0050076033463e822f000632f430f80cd000a31f4003875f113e20b422a841b1de602ea016c003000a00b40578cbc805b00ec500802d091e060401d800502ee000c2768173123e3882016c03b000603340578d991c4208bc0868825005a39543678e61114230fc16e8e5c805b00ec00180af030213b40b9802d1c4100ee01d8003175a001430f875f112a202c4658b488077000c5d680050c3e2d2406793f31731000e07b8003234213b400281810d8e1d2442c844a800700ec09b80050302057c00186151d7d000e36b86d10006386a01dc0050dae00ea003c0070dae02a2059c12b1b2502be01180aa8153001c36780a91caa02bc0198c3e815f02a400290d9197902a60668007015e02a46a28045016300cc5f840af8d9e001a01bc0cd00ca01cc67a4007800e352400380cd1a1200dc0038b63046a02bc03681091a961b446a240af800608d403685970202352a01bc2b7000f001c01b80af0006001a01bc007006e001401dc003021d00de0598007015601b4001803700763de406c4007819a001405980b1000e33dc730812901960192003c0cd000a001c63e8d9919ce364456d806500fe06fa003c06d01ba33cc0038cf88213165c080c6192239037603680cd0212040403280dc8217102461f4109800a32f414c80078eba08d42cb8006820301b405580f301bb392c06e8597081220a41a08c3e81e701fc01140dd9c9608d420488a1187d02ce0668b71174a2eac0598bad0fea221c2048b3324c601b2059c003016502c605580dd016200dc73040b181ba03cc0588e4a81e70374079806d0b2e040411a810908124f0c61f410980da165c21c812b12f618c4332886b105a228420486d1186d04065d680f7825602ca079c0cd1b3204ac3688d9281bb00cc055806d0ea210e406680dd1b2e39245d5861904790376036875d113a219c06680dd180230d415c8b3281bb01b43a8875d113a219c44d844701ba364430c81b081bb01b43ae889f105a) (q (ReplayFast.packedGroup 6 0x8c32583990db9001e2058007005b000c0108017004e56f44d083d11e450086656800301da027200cc3830e89005e369840b002e008402286d3003100860108003005e044a010c00320a2008439e88f704aa3c8a010c0030232172c20586d3004246840018145037a1d3c003402188161b4c0504017808a2652006c4050042005c022802d001a357a016c0171ac9008e00281c48043000c01386d3002e001a001c03300de000c0238023004200b436980150816229c5e3402d8046011c001808500423d3400086790d9e1b040168042810b000c03786131805008600180470042008c00186cf1ad2008c0018085001a3592042c08500463442042c023134e01545fd406f8046350402380231866000c3678e41142e1014053805500433eb40104055874e1d7444d889f088e20b49a292c31142496c19f80f8805b102c17a40218da60082001c023008a000c71b4007808a357a001c045000e008c002804500de000c01693f28007011c09e802d00aa04bc00183db008a2cdc6ea82db05c24ea410e4003808a2d6c0018065010a29ba016c055008e0114309860f002a0214043812f027a00b4a928a6f00ca2d6a016c085008a00b4a9281b519fa0f9c03240879f8e011a02ac0450046284c022800528ee4fca023c023000a336c0028023008a06bc3ac80470d9e0fd2023c047000a008c0438cb316aa01140d780ab001a1d7c44a884d00aa2f7c08a8001091e1b4c17f801516ea3292055c047004601140d78679002200140438cb312e6321c05780ab17be0a7c16e81bb008610746ed40af800a01140d7875f015e2f7c02ac6d300a902be44d8447112a001402281af022a000424786d305fe0642023c023008a06bc00286d3008d02ae33c875d112a226c00087f7088e031c9a282810de2531c02140878046001404340a3a142009a050c0451ab10276092940f0139026e41f80008133479c00040458066011203ec1c30001018628c805b8c4e0002022c05b080a016c00b8bfb00b60014112875d112a5914280804480b7016c88b806080e711dc000406180b60114030807280b7001402d875d112a21b4405807d00462f3c00085cb0d1a46641c9407d80b62fea039c4c900b701f4039875d0d16011402d9475259a123c140840b0002055c12f801328ba040c7c88407239a579475a407d80e601f43ae889f105a227443383a70d16011402d840b02ae2ce45528c071256310c22a845b0c3a13f4873833304260282039c08b006e02ac02d8073022e479c0eb40738d46172c345801322f600140be85ec80d30aec85085cb03de035c17c405b80b600140348099081656540098073070623340d44099800a102c3ae889510da0264a2a80128133000404c90a1081601cc3458759281e3efc00f81930db902663458023035501a6011831e80b70014205805b00e62a2c000405b8bb6008c3458045075605d2016c05b00d200b454580aa80d300cc002802d00d218c4481800080df400466940698452028c016806900de005402d875d113a219ca92812f013638dc04c8fc70531026e03780150eba227443380450db205d41f186628133183c331406f830e530c14c83a90136011459a406980b600b40bc8757014600cc82d85c904364e14a07806907aa23640d4801280b700b43ab80a3000a005c01180330b921ad402d963b00260ed40d4402d80de01840378257014601cc016406f814602bc00190a100260a049c980730132000c850803300e60194037840d19a502be05180730046001466980a3004601cc80040ad80e6019467440a38146093403e931f000d028e98f8023015e028c30780ac815f102c12682b6814708a4a61863102f21d5c19380a2815304b400a40a3a63e02ba050c42901f501267428049003a001466880a1177e04dc0518da9045e029643e81e1036e01fe37b8000809301fc98f8e7d00923a047d780008093028c01b82a3177e39ac0528e0b0e4a165402485bd0066312c767809f2bea3aba024c07f177e02947058005006617246258fb1013e02e40008ea720ca012203fce3500fe10246ae407f815201fa050c0a1000102a60028cd1027a029470580371cd6028c6d48c4b10fa0412052ca5910ca296400080a1014a42842e583b1244e002c7f3814d0e9e4b7437d873309d5029671a80a301420a8c5df800519a205ac37b40a3880a3572050ce8525823572045d451000101fe5df8d5d00f34b04000407585fa2d8409d8b4080e311d415b406d88ae3a1c6288edf1b5d015614f8020807b4be435b85792301009e79180030d2e008601080d1140a009a010c001000619e411680230042010cb058529004e105c2058ed504f61744a6386a70649009e00180430042009c33c822d0046000436082f4804f000c013803b800a01fc22b402781a238f406880150c260014907845680431b3c001c0050042000c00a807900e600f49f0875d112a008c2058c672c8a308a010c2590007000c0108ce900ca102c68540218042009c35a803b004e000c00a8cfd00662f9c0208cff19c6102c01540418c3248aa01dc00300ca008498f80030042019401380db0e9e00ec8d0843d26d617f44e0403b8e9e17248d085eb087a0cb4302814508f61344ae3874529e20d7c13d95a0806f0d6c0004027800634040138064805b0194680402180060054002800700ca) (ReplayFast.packedGroup 6 0x4a0c0c6818b1f2a4bdc8d1407380e6102c039811b0032172403d81511e4612b406f95bd0cf200c43b180f105f64a1c84f82b30d9e116206fc00b002d01ee08d812326d64d9c20380df00f6056c26095fb060a1d0434c407380e64c7c2c480db801601fc022407382360064091888900e5020604080b101b6009c8b681d9234502be9438044815b53fcafb4065aba2172400280ad00ca17aa056c00b0066000c8d0812f015d01963a785c900221424300400ba3421b443a480190db6501421e8f2309a217242f580190e92501421e86db001618149b380e10d8e4e42005c00b00321d24a02843d0db612da011c4b31f29006600c86d1004500f6afd80168047008c00c89a1002d008e00c85c9002e56f41e885ea8033001442c91a1025e000c011803d028a055400c801700663c04101952100ca02b42478898803300f48d08155028a008c07d8f23094a006207dc0330046000c8d0812f0076069c07cc07d113200d207bc06f11320a62064c1a7007500f68d080c9007a3c8a064c0232342050c791906d08f6054400cc00704060062011c02301921b741c180f5919a005a064c40b23423c8c01e84e31f11008e01180490066468409780c881e70124205804480c301842a040ed806e013206dc0b10b7a409a05cc40d0019029e06e805d16b9018e002805100c655a400640638006018c14480a7081e01a2053d56900a1018e053946480a33b7400b84051dba01140288f5b051d0146031803700a23b7420784110e32036c05c80bb808e027c03440b9800a3b7420880cb0cbe02ea028c0cb00a2018c32f4051881e104476e80cb01b600dc33895f5000a029c0af80bb00a202e41c98f37008e14fc75e40e7801a01a402381a7113102be057800c81b73b7401b802481a300d404f803a8193000c057d10f00d1029e76e8005082203bc0579569014e104400280bf801a04f401240a781de010420880ef000a55a4057407580ea108a040c4b5189d01de1fc80d880430084028c0370019008e024800c8043039c0108299046a01f40288081089e008c056800d08ae012406d80d707ea0324068805b06b21cfc05f86ed0dce0d2c17d838b072a01dc018408180420a6411a80e70046029c8e287d11056003402480ec80a30a6422780e7004606dc006845700920fd41ac80db014e01442ca80811dd21c6475240db81ae036a076c8a107e9039e204807c802b165c00a40dd8c1a0052000c6290001036e315800081b318b400040d78a520002069c52b000103460e38000819f192400040cd8c9a0002065c637000103260e48000817f175c00040598ba2000201fc34d270500f602c803e805f00f46bd4029805200ba027c04f1c6d028eae382908103012473380050042014404282350ae602042e18ff88143029c05180bf008e0e4c024880b27960282024c6d700920002063c15f04be200ca3b90788187121427540499f5e005a017c02f05cd000e00180488183000c6164071800601c2046c00301190176001805c80a3000c028401d8006007205fc00309b5020e00180828177000c16340b980060f2a05ac003289102ce00183f08163000c14b40af800632c2056c00312d902ae0018d0e814f000c65140a3800635fa050c0031c2502760018b94812f000c5da409180062f22043c003167902160018c8480fb000c63a407980063152037c003188901b60018c0a80d3000c62c4065800624da02ac0031b6501360018e8c808f000c70b4045800635aa021c0031ced01060018e428077000c698403580062fe2016c0031acd00ae0018d3e804f000c5b5402580062f32011c00317b900860018b52802f000c00b8e8a803f506c09b8238802f000c00b80351b5d005e00180171cde0d6c72e40178006005c5e2800508ae008471d923110221f441fe8019089e08d40198c511f8a383c72e801f00d9008600186b51cde00cc001800508ae31440108003002e2f1411a8005089e1b3c72e920b00d9008600180490512430472e880f10c2140c34840198006358a00bc0031ac6000c9fb401380063a2a006c00319c1001e4d28003802e1b3c003800d0066001420c8045000e005c0018013003e00340158e568007005c3678021002e000c36c8026802f006401180170006141400c803b0005008e00186d3004d00660118019002e00340228001005a01046d280170032008c0168045004a39ea020c0170032008c0228001005a00cc624402d8006503c0518007000a01a40f88268804b000c00c80a321420054022804100aa28dc1ad8a5a8047000c00c8021014500660038013003200863ae889510160a040198003000a0114000839111b21d446694019800e004c01990c7001a011403280ad16b633fc5f38ced06b2027c0484017800e00340198414800f00b4022800710a500463258000800f000c00b80270eae000c00884170006005c0138007004212f4011807d0031008e003802d0eba226c223800d008a025c01289bf124e024c675858525861cbc5294021800e000c00b8027006646b42e4875702aa0514010952100310086001875d112a202c8d6812f0726102c0884019809a06f41c183a28023172c00040078006005c0138021000e1d440118417013a56f433c80110536181c00c874502ba1e5c29680008047001c03c80210006005c01380070ea21724019875905da))) (q (ReplayFast.packedGroup 6 0x4498292d51ffe12e41c640198006102401d8019001600aa00cc037056e01240168595287a127c439805900222144030401381a600e2006c4b323650006205800b001a0004009801f0b5e01241c78041003241142478023002d007e00086cf00060124006800b008e0e3c0348041003242a2009c40500020124006838f0016006400680010092002c1c988110fa201a4020802500aa010c08289fd00b2004c02381b701ae0362000c001001a01e4048801f01da0084026401f8002007c026402381ae1542000c02300d2008c006838f080a002c012802f0086006443e801300b2032c02d80d7000202ec4fd402f804a015490d80408047003420280370016008c04380b300de01b411a80a48047008c014c0110136005a011c00d080a00dc0118097013a1654005872521b2000c36980a70b7a3bea011c0370043002c02e813d071e21f402c801100fe016c00b81b701ae298c04f80a0803302fc020400d800a0064006801f80224bca00cc08500420044006400b80660064140800b005e000c00f8049000a00343478875047e01a200fc00500321724017842104e209cc005806523861b7200cc00b005e000c03285c9003e008c00280190d6a00cc1d780308033001400c801f0b0a00a40058023003e01940268015008500c601e90d7006100f603c801500dd00c614c801507e900a69dd80508033002c017800300ca006400b80330052468435a812f0132039a014c00b005e008c98f801f0b0a01942e480b11e4600a402f91a11fce0534049834706be00c402240198066002c017802300ca006400b91a112be056c36e949b023e3c3a00cd1a12ba6006400583ef005e008c205801d003e000c032812f007a03ec07b403d802a006c05a91de804717241d78049000a00cc011800b005e000c349887523de0032011c00b005e000c024803c803f0014011800b005e01942e4807300ae007c7918fe7029a152403b80170d6a168406a83e912521bb43cd875327a9007e02b801f007e008c005807b008a006400583ef00ca1ad4031407b80ae00fc005802f00ca46844af818301ea1b72031c24900c5015e005803f003e01cc01180190b5e015c12f83ef00c7020c76440578b4616bc024800b00520194791854f0a92005c37e95c300ae018cae380951ec1018e032802f1e4605342e48fe712520bec42e40578092015a00fc073007e00a4005802300ca007c79191a10a9e15240318405119216cc4d680170dfa0d1cae186e7110a1c0450582b080c7002c017806300ef019494f89290016468400b83470dda0bec13d80ae803f3c8c028802300e61524005801d007e172402d80d9002206dc01280c1003e003201fc4110b9201cc7d5931f0046019401f8511070100fe00c931f00160fbc032802f004600cc079801d0816000c02286b506ba092401f91891ebe06240c79367210501ce005802f00ca008c03985bd0066012400191a1025e039a039c00b005e00cc8d0812f00ca1ad4073800280af002c022403180321d8c05180f111620312011c031000a015c011805f801600bc019874f234204bc0328f23029a123c2e48fe70006005c0498929037a0e2407c402380ae019401780311e4605342e48fe7000a4c7c014800b2342005c0498929068e008c16680f10089008e9418045014603c41b082cf004649d202bc00b00be0114005802f00ae017c76c800301720a24204806880bf1d3c02f80110ee1017e02b845d1ddd015e005801d000a019400c83ef23ba015c20591a112be056c08d807a80af002c0178003006600fe01a828900f900c600280ef005e002c018840b0066000c07c802f001600c4205800300ca0322018c031007d012e2048044807f00bc03289f480633c8c002931f00624194777403d801a0a240344031805e01942e4803109961822018c00b002e00f423e8030807b00bc03295730402172406680d91fce059403b885c806300bc032890e805f468479186970d9e002c01784bb007900be017800b0096037c0398065003200c42de80b100ae0544791955d063212b42bf8011012a1d8c0224031805e01cc065955c805f002c01886b500e62b242e480651e4612b4a8c8013005e032c304403180e6019421b9287001601cc025801901be01942de80b100ae3c8c256814302a2001400985c900ca2b24a8c8437003256f401780310c1202f409a80f105f6017c066803f0805015e1f7825f0106468a025c00b01b600741f3800b01b60074791806501be01cc07e804b2aba015c97b84d500ca002c20282e90101015e039800b01b60074025955d063215fc2e480651e4612b439e951901fa10dc0a181510366090c12981e900ae101418689ad0a75015e2568095101a50ec01882bd015a4ce2025c00b00ca01cc06d801d01fa3c8c25684370286054406f9287009606cc1218253019e03fc04a80e500621014174943b267253fc02b40ff8b0615ec8c08012819f01942e484e700b5012e005807300ca036c00e8f23095a050c0a892f70096033c30484e91af6005a025c065086e4a1c07e8f23095a172425080950062019421b85c90e8a17ec02582cf19aa282c379827e81fb095c9dd9633027206ca06dc4050302103406f85c91fce056c08e80da81bf01cc98f86cf041a102c208800b003a019400c83ef01be03ee35a804481bf16f4058807ba226) (q (ReplayFast.packedGroup 5 0xa420b80328023004486c801d00160672008c00b1c663a0c01b806b1cd10006005800d001e000c00b80190002001c57e8b1b0012435c4ba8aa7082e2a3a006c00f0006005c003800d00160064027800700221964161801a8023002c0038019009e000402082c30002102c211400d801600040098035001a04cc00a839b003e08dc0088417153d007e768803f1df5003686c800c80270024346887310ae5224004868d10e6215c00f88751026004c1b4802080270004009400f802e0004003800f00a6037400d80090d1a21d44098021209e004e1c88013082e2a4a010c68d10ea204c000803724620adc2058a88803700640008b0f006e2c7a007c00b0032013c86c800b0006005c000800d09ea003c20b801a801b002c01b80b6800f002c00b80010342001c14c80371966014c016808b000e0a6401b8c76800f002c00180010342008c00380210072005c015865905ae08dc0218025005e030c639802f0cb2005401d803d004e171400640258016005c32c800105ae0064012840b00810096005804508160092022c0170151010e00580170032334c0548cb2805b002c243402b8056002c00c802d006a010c00b80088087002c01a8019005a005c1b4402b853200dc015403b80721e943b886f10c620eea00dc00b003500be01080e301c200bc01d402385c6008a010c0210045007609d801c803f0024523400d9eae00348df4011803e0042020c01f018d00fe00f8248807b007c2724001a80a000201dd3bd000100e63a48000806b007c0334033803e2dda018c01f1b4d00be00f8442805b007c640402b803e321a014c01f1811006e00d8a84804f007c0cb402580362d1a011c7e50001006e00d81330002007c3f2874900b2032c075402187ba000200dc005003e000400d8067046a1b6c00f802102be196412f8015111e3ad41ac807508125792010c001003e1c9432c83ed0db6005476486571ddd006e002801f00021d2403380031c8232bca0286db06422bf41c9801b01d1007e76e8000803b002457d40198da2000200bc6db0001004e1448aaa8023019c044842c800f1b1c00040038dae000600180010006012a000c0010089000e0148019000e02ac01b82b7009200b40088035007616541ac80130006005c77482df1ddd005e01b80490da616f2009c0ab009200b401b82b70b2a00d4002807d00264832003c41100920064016803b006e0adc2ca8011006a005c00280070e320f84863808d1db1001e00c8011004e034400b808f006e001c74f8071003a111466a858900fd006600880008027127cae9802a8023005c00280190cf21b4c36082dd0812004c9c8800b00b2) (ReplayFast.packedGroup 0 0x140058001001a003c0018017007200640038011006a00c400490d712ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39070 : (runProg 6 (evenMask 217) (s39070,get4 s39070 0) p39070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 30] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6267 := (m.poolC false [12, 34] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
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
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h84 h94 h107 h108 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s39070 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,Z6953,(R u1 Z4 1)⟩,⟨(R u7 Z707 7),(R Z4560 u45 45),(R Z7591 u28 28),(R u7 Z707 7)⟩,⟨Z1490,(R Z5239 u45 45),Z1490,Z1490⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z5730 u45 45),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩⟩,⟨⟨(R u84 Z184 84),Z3824,Z7084,(R u84 Z184 84)⟩,⟨Z864,Z4735,(R Z7758 u28 28),Z864⟩,⟨(R u65 Z1695 65),Z5346,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z5860,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4118 u63 63),Z7227,(R u71 Z363 71)⟩,⟨Z1073,(R Z4867 u63 63),Z1073,Z1073⟩,⟨Z1836,(R Z5498 u63 63),Z1836,Z1836⟩,⟨Z2854,Z6715,Z2854,Z2854⟩⟩,⟨⟨Z546,(R Z4376 u29 29),Z7383,Z546⟩,⟨(R u121 Z1271 121),(R Z4994 u45 45),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2022 71),(R Z5609 u45 45),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3323,(R Z6829 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3611,(R Z6993 u28 28),(R u65 Z26 65)⟩,⟨(R u71 Z746 71),(R Z4626 u45 45),Z7636,(R u71 Z746 71)⟩,⟨(R Z1574 u29 29),Z5266,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2332,(R Z5766 u45 45),Z2332,Z2332⟩⟩,⟨⟨Z268,Z3866,Z7112,Z268⟩,⟨(R u84 Z904 84),(R Z4776 u45 45),Z7798,(R u84 Z904 84)⟩,⟨Z1731,Z5370,Z1731,Z1731⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),(R u61 Z6047 61),(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u65 Z422 65),Z4227,Z7266,(R u65 Z422 65)⟩,⟨(R u94 Z1110 94),(R Z4898 u53 53),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1899,(R Z5530 u29 29),Z1899,Z1899⟩,⟨Z2876,Z6741,Z2876,Z2876⟩⟩,⟨⟨Z580,(R Z4414 u29 29),(R Z7447 u28 28),Z580⟩,⟨Z1328,Z5019,Z1328,Z1328⟩,⟨Z2058,Z5636,Z2058,Z2058⟩,⟨Z3375,(R Z6852 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3653,Z7024,(R u1 Z42 1)⟩,⟨Z788,Z4663,(R Z7682 u108 108),Z788⟩,⟨Z1598,(R (R Z5291 u45 45) u63 63),Z1598,Z1598⟩,⟨(R u107 Z2433 107),(R Z5787 u63 63),(R u107 Z2433 107),(R u107 Z2433 107)⟩⟩,⟨⟨(R u7 Z306 7),(R Z3994 u29 29),Z7145,(R u7 Z306 7)⟩,⟨(R u84 Z998 84),Z4796,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1758,Z5397,Z1758,Z1758⟩,⟨(R u116 (R u84 Z2696 84) 116),(R u61 Z6247 61),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z469,Z4266,Z7301,Z469⟩,⟨(R u71 Z1158 71),(R Z4938 u29 29),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5550 u29 29) u63 63),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),(R Z6769 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z629,Z4451,(R Z7491 u28 28),Z629⟩,⟨Z1381,(R Z5046 u63 63),Z1381,Z1381⟩,⟨Z2079,(R Z5668 u53 53),Z2079,Z2079⟩,⟨Z3441,Z6884,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3757,(R Z7058 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z808,Z4698,(R Z7719 u108 108),Z808⟩,⟨Z1637,Z5321,Z1637,Z1637⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5835 u45 45),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4059,Z7181,(R u71 Z331 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4837 u63 63),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u107 Z1796 107),(R Z5417 u63 63),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2758,(R u61 (R Z6455 u28 28) 61),Z2758,Z2758⟩⟩,⟨⟨Z490,(R Z4300 u53 53),(R Z7339 u108 108),Z490⟩,⟨(R Z1207 u20 20),(R Z4969 u29 29),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1986 7),(R (R Z5581 u29 29) u53 53),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6798,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4502,Z7532,(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 Z1431 84),Z5212,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),(R Z5697 u63 63),(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3498,Z6919,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3550,Z6965,(R u1 Z12 1)⟩,⟨(R u7 Z716 7),Z4568,Z7605,(R u7 Z716 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5244,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z5737 u63 63),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩⟩,⟨⟨Z194,Z3829,Z7089,Z194⟩,⟨Z882,Z4744,Z7769,Z882⟩,⟨(R u65 Z1703 65),Z5352,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2556,(R (R Z5870 u53 53) u63 63),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z367 71),(R Z4198 u29 29),Z7241,(R u71 Z367 71)⟩,⟨Z1077,(R Z4880 u45 45),Z1077,Z1077⟩,⟨(R u116 Z1847 116),(R (R Z5513 u29 29) u45 45),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2860,Z6720,Z2860,Z2860⟩⟩,⟨⟨Z551,(R (R Z4389 u29 29) u45 45),(R Z7401 u28 28),Z551⟩,⟨(R u121 Z1279 121),(R Z5001 u63 63),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2032,(R Z5613 u53 53),Z2032,Z2032⟩,⟨Z3328,Z6833,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3617,(R (R Z6997 u28 28) u108 108),(R u65 Z30 65)⟩,⟨Z758,(R Z4639 u45 45),(R (R Z7648 u28 28) u108 108),Z758⟩,⟨Z1583,Z5271,Z1583,Z1583⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5770 u53 53),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨Z286,Z3895,Z7122,Z286⟩,⟨Z915,Z4782,(R Z7812 u108 108),Z915⟩,⟨Z1743,Z5375,Z1743,Z1743⟩,⟨(R u116 Z2642 116),(R u61 Z6067 61),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4235,Z7275,(R u65 Z430 65)⟩,⟨(R u94 Z1119 94),Z4921,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1905,(R Z5535 u29 29),Z1905,Z1905⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6750,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z589,(R (R Z4418 u29 29) u63 63),(R Z7457 u108 108),Z589⟩,⟨Z1358,(R (R Z5032 u45 45) u53 53),Z1358,Z1358⟩,⟨Z2064,Z5641,Z2064,Z2064⟩,⟨Z3384,(R Z6859 u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,(R Z7033 u108 108),(R u65 Z62 65)⟩,⟨Z795,Z4675,(R Z7692 u28 28),Z795⟩,⟨Z1603,(R Z5299 u53 53),Z1603,Z1603⟩,⟨(R u107 Z2438 107),(R Z5820 u45 45),(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4018 u45 45),Z7152,(R u71 Z318 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4816 u29 29),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1762,(R Z5402 u63 63),Z1762,Z1762⟩,⟨(R u116 (R u84 Z2702 84) 116),(R u61 (R Z6311 u28 28) 61),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z477,Z4274,Z7314,Z477⟩,⟨(R u71 Z1169 71),(R Z4944 u45 45),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1951,(R (R Z5563 u29 29) u45 45),Z1951,Z1951⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6775 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z644,(R Z4466 u63 63),(R Z7502 u28 28),Z644⟩,⟨Z1389,Z5054,Z1389,Z1389⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5680 u45 45),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3447,(R Z6891 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,(R Z7064 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z814 1),(R Z4707 u63 63),(R (R Z7737 u28 28) u108 108),(R u1 Z814 1)⟩,⟨(R u94 Z1644 94),(R Z5330 u29 29),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5840,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4074,(R Z7192 u28 28),(R u7 Z335 7)⟩,⟨(R Z1044 u29 29),Z4843,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u107 Z1808 107),Z5437,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2767 u118 118) u125 125),(R u61 Z6515 61),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z499,Z4306,(R Z7349 u108 108),Z499⟩,⟨(R u84 Z1215 84),(R Z4976 u29 29),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1993 7),(R (R Z5585 u29 29) u63 63),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3256,Z6806,Z3256,Z3256⟩⟩,⟨⟨Z679,(R Z4510 u63 63),Z7546,Z679⟩,⟨(R u84 Z1438 84),Z5220,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2171,(R Z5706 u63 63),Z2171,Z2171⟩,⟨Z3505,Z6925,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3569,Z6975,(R u1 Z17 1)⟩,⟨(R u7 Z723 7),Z4579,(R Z7614 u108 108),(R u7 Z723 7)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z5250 u45 45),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨Z2255,(R (R Z5749 u53 53) u63 63),Z2255,Z2255⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3854,(R Z7097 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z887 u20 20),Z4749,Z7777,(R Z887 u20 20)⟩,⟨Z1713,Z5357,Z1713,Z1713⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R u61 Z5995 61),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩⟩,⟨⟨Z386,Z4211,(R Z7251 u28 28),Z386⟩,⟨(R Z1097 u30 30),Z4884,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1857,(R (R Z5520 u29 29) u63 63),Z1857,Z1857⟩,⟨Z2865,Z6725,Z2865,Z2865⟩⟩,⟨⟨Z559,(R Z4398 u29 29),Z7417,Z559⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z5008 u53 53),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2041,(R Z5625 u45 45),Z2041,Z2041⟩,⟨Z3351,(R Z6841 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3623,Z7009,(R u65 Z34 65)⟩,⟨Z771,(R Z4644 u45 45),Z7660,Z771⟩,⟨Z1588,Z5275,Z1588,Z1588⟩,⟨Z2401,(R Z5775 u53 53),Z2401,Z2401⟩⟩,⟨⟨Z294,Z3955,(R Z7129 u28 28),Z294⟩,⟨(R Z940 u20 20),Z4787,(R Z7827 u108 108),(R Z940 u20 20)⟩,⟨Z1750,Z5380,Z1750,Z1750⟩,⟨(R u116 Z2647 116),(R (R u61 Z6087 61) u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z441,Z4244,(R Z7283 u108 108),Z441⟩,⟨(R u7 Z1135 7),Z4927,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1920,(R Z5540 u29 29),Z1920,Z1920⟩,⟨(R u116 Z2911 116),Z6756,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z596 u108 108),Z4429,Z7468,(R Z596 u108 108)⟩,⟨Z1368,Z5036,Z1368,Z1368⟩,⟨Z2071,(R (R Z5649 u53 53) u63 63),Z2071,Z2071⟩,⟨Z3390,(R Z6865 u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,(R Z7043 u28 28),(R u65 Z66 65)⟩,⟨Z800,Z4683,(R Z7701 u108 108),Z800⟩,⟨Z1614,(R Z5308 u53 53),Z1614,Z1614⟩,⟨Z2443,(R (R Z5824 u45 45) u53 53),Z2443,Z2443⟩⟩,⟨⟨(R u71 Z322 71),Z4030,Z7158,(R u71 Z322 71)⟩,⟨(R u84 Z1007 84),(R (R Z4822 u29 29) u53 53),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1766,Z5406,Z1766,Z1766⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R u61 Z6335 61) u108 108),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z481,(R Z4283 u45 45),Z7326,Z481⟩,⟨(R u71 Z1175 71),Z4949,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5568 u29 29) u53 53),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u121 Z3057 121),Z6785,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z650,(R Z4481 u45 45),Z7515,Z650⟩,⟨Z1393,Z5197,Z1393,Z1393⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5685 u45 45),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3456,(R Z6897 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3780,(R Z7072 u28 28),Z141⟩,⟨(R u65 Z845 65),(R Z4715 u53 53),(R (R Z7744 u28 28) u108 108),(R u65 Z845 65)⟩,⟨Z1659,(R (R Z5336 u29 29) u53 53),Z1659,Z1659⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z5849 u53 53) u63 63),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4097,Z7204,(R u7 Z339 7)⟩,⟨Z1053,Z4857,Z1053,Z1053⟩,⟨Z1820,Z5468,Z1820,Z1820⟩,⟨Z2825,(R (R u61 (R Z6555 u28 28) 61) u108 108),Z2825,Z2825⟩⟩,⟨⟨(R Z519 u43 43),(R Z4311 u63 63),Z7364,(R Z519 u43 43)⟩,⟨(R u84 Z1225 84),(R Z4983 u45 45),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2007 71),Z5591,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6811,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u94 Z684 94),Z4530,(R Z7553 u108 108),(R u94 Z684 94)⟩,⟨(R u94 Z1474 94),(R (R Z5227 u29 29) u45 45),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5711,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3521,(R Z6936 u28 28),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,Z6985,(R u65 Z21 65)⟩,⟨(R u71 Z739 71),(R Z4586 u63 63),Z7620,(R u71 Z739 71)⟩,⟨(R u94 Z1547 94),Z5258,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2259,(R Z5761 u45 45),Z2259,Z2259⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3861,Z7106,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z892 84),Z4771,Z7784,(R u84 Z892 84)⟩,⟨Z1723,Z5363,Z1723,Z1723⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R u61 Z6015 61) u108 108),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4221 u45 45),Z7259,(R u1 Z398 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4888 u63 63),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1871,(R Z5525 u29 29),Z1871,Z1871⟩,⟨Z2872,Z6733,Z2872,Z2872⟩⟩,⟨⟨Z574,(R (R Z4407 u29 29) u53 53),Z7437,Z574⟩,⟨Z1317,(R Z5013 u45 45),Z1317,Z1317⟩,⟨Z2048,(R Z5630 u45 45),Z2048,Z2048⟩,⟨Z3357,(R Z6847 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,(R Z7018 u108 108),(R u1 Z38 1)⟩,⟨Z779,Z4650,(R Z7669 u108 108),Z779⟩,⟨Z1592,(R Z5287 u45 45),Z1592,Z1592⟩,⟨Z2429,(R Z5783 u53 53),Z2429,Z2429⟩⟩,⟨⟨Z298,Z3985,(R (R Z7133 u28 28) u108 108),Z298⟩,⟨(R u84 Z948 84),Z4792,(R Z7845 u108 108),(R u84 Z948 84)⟩,⟨Z1754,(R (R Z5393 u45 45) u53 53),Z1754,Z1754⟩,⟨Z2665,(R u61 (R Z6131 u28 28) 61),Z2665,Z2665⟩⟩,⟨⟨Z453,(R Z4250 u63 63),Z7295,Z453⟩,⟨(R u7 Z1143 7),(R Z4933 u53 53),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1925,(R Z5545 u29 29),Z1925,Z1925⟩,⟨(R u121 Z2955 121),(R Z6760 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4438 u45 45),(R Z7475 u108 108),(R Z620 u29 29)⟩,⟨Z1373,Z5042,Z1373,Z1373⟩,⟨Z2075,(R Z5662 u63 63),Z2075,Z2075⟩,⟨Z3425,Z6873,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,Z7052,(R u65 Z70 65)⟩,⟨Z804,Z4688,Z7712,Z804⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5312 u63 63),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2454,(R (R Z5831 u45 45) u63 63),Z2454,Z2454⟩⟩,⟨⟨(R u71 Z327 71),(R Z4046 u63 63),(R Z7163 u108 108),(R u71 Z327 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4830 u45 45),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1787 u43 43),(R Z5413 u53 53),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R u61 Z6383 61),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z486,Z4295,Z7335,Z486⟩,⟨Z1197,(R Z4958 u45 45),Z1197,Z1197⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5573 u29 29) u53 53),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3071,(R Z6789 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z654,Z4486,(R Z7524 u28 28),Z654⟩,⟨Z1426,Z5202,Z1426,Z1426⟩,⟨(R u121 Z2128 121),Z5690,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3472,Z6906,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3786,(R Z7078 u108 108),(R Z165 u20 20)⟩,⟨(R u65 Z853 65),(R Z4727 u63 63),(R Z7751 u28 28),(R u65 Z853 65)⟩,⟨(R (R Z1680 u41 41) u49 49),Z5341,(R (R Z1680 u41 41) u49 49),(R (R Z1680 u41 41) u49 49)⟩,⟨(R u121 Z2538 121),(R Z5856 u63 63),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4107 u53 53),(R Z7211 u108 108),(R u7 Z343 7)⟩,⟨Z1064,Z4863,Z1064,Z1064⟩,⟨Z1827,(R Z5486 u45 45),Z1827,Z1827⟩,⟨(R (R Z2849 u53 53) u63 63),(R u61 Z6655 61),(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨(R u107 Z529 107),Z4362,(R Z7373 u108 108),(R u107 Z529 107)⟩,⟨Z1232,Z4989,Z1232,Z1232⟩,⟨(R u71 Z2016 71),Z5598,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3318,(R Z6819 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u94 Z692 94),Z4547,(R Z7574 u108 108),(R u94 Z692 94)⟩,⟨(R u94 Z1481 94),(R Z5233 u29 29),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u107 Z2230 107),(R Z5716 u63 63),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3530,Z6941,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R Z6955 u108 108),(R u1 Z5 1)⟩,⟨(R u7 Z710 7),Z4562,(R (R Z7593 u28 28) u108 108),(R u7 Z710 7)⟩,⟨(R Z1499 u125 125),Z5240,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R u107 Z2237 107) u108 108),(R (R Z5731 u45 45) u63 63),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩⟩,⟨⟨(R u84 Z186 84),Z3825,(R Z7085 u28 28),(R u84 Z186 84)⟩,⟨Z869,(R Z4737 u29 29),(R (R Z7759 u28 28) u108 108),Z869⟩,⟨(R u65 Z1698 65),(R Z5348 u53 53),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),(R Z5861 u63 63),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4190,Z7231,(R u71 Z364 71)⟩,⟨Z1074,(R Z4876 u45 45),Z1074,Z1074⟩,⟨(R Z1839 u52 52),(R Z5509 u29 29),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2855,Z6716,Z2855,Z2855⟩⟩,⟨⟨Z547,(R Z4382 u29 29),(R Z7384 u108 108),Z547⟩,⟨(R u121 Z1274 121),Z4996,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2023 71),Z5610,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3325,Z6830,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,(R Z6994 u28 28),(R u65 Z27 65)⟩,⟨(R u71 Z748 71),(R Z4627 u45 45),Z7637,(R u71 Z748 71)⟩,⟨(R (R Z1577 u29 29) u63 63),(R Z5267 u63 63),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨Z2334,(R (R Z5767 u45 45) u63 63),Z2334,Z2334⟩⟩,⟨⟨Z269,Z3868,(R Z7114 u108 108),Z269⟩,⟨(R u84 Z905 84),Z4777,(R Z7799 u108 108),(R u84 Z905 84)⟩,⟨Z1734,Z5371,Z1734,Z1734⟩,⟨(R (R Z2636 u49 49) u52 52),(R u61 Z6055 61),(R (R Z2636 u49 49) u52 52),(R (R Z2636 u49 49) u52 52)⟩⟩,⟨⟨(R u65 Z424 65),Z4230,(R Z7268 u108 108),(R u65 Z424 65)⟩,⟨(R u94 Z1113 94),(R Z4899 u53 53),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z1900,(R (R Z5531 u29 29) u63 63),Z1900,Z1900⟩,⟨Z2877,Z6742,Z2877,Z2877⟩⟩,⟨⟨Z583,(R Z4415 u29 29),(R Z7448 u28 28),Z583⟩,⟨(R u94 Z1331 94),(R Z5020 u63 63),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2059,(R Z5637 u63 63),Z2059,Z2059⟩,⟨Z3376,Z6856,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,Z7026,(R u1 Z43 1)⟩,⟨Z790,Z4666,(R Z7689 u28 28),Z790⟩,⟨Z1600,(R Z5294 u53 53),Z1600,Z1600⟩,⟨(R u107 Z2434 107),(R Z5788 u63 63),(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨(R u7 Z308 7),Z4002,Z7146,(R u7 Z308 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4797,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1759,(R Z5399 u53 53),Z1759,Z1759⟩,⟨(R u116 Z2697 116),(R u61 Z6267 61),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z470,Z4267,(R Z7303 u108 108),Z470⟩,⟨(R u71 Z1163 71),Z4939,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5559 u29 29) u45 45),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),Z6771,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z632,(R Z4455 u53 53),Z7494,Z632⟩,⟨Z1384,(R Z5051 u53 53),Z1384,Z1384⟩,⟨Z2080,Z5669,Z2080,Z2080⟩,⟨Z3443,Z6886,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3759,Z7060,(R u7 (R u1 Z99 1) 7)⟩,⟨Z809,Z4699,(R Z7723 u108 108),Z809⟩,⟨Z1638,(R Z5327 u29 29),Z1638,Z1638⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5836 u45 45) u63 63),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4066 u29 29),Z7182,(R u71 Z332 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4839,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u107 Z1799 107),(R Z5425 u29 29),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2761,(R u61 Z6471 61),Z2761,Z2761⟩⟩,⟨⟨Z491,Z4302,Z7340,Z491⟩,⟨(R u84 Z1209 84),(R (R Z4971 u29 29) u45 45),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1987 7),(R (R Z5582 u29 29) u53 53),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z6799,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4506,Z7533,(R (R Z676 u30 30) u46 46)⟩,⟨(R u84 Z1434 84),(R Z5214 u45 45),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2160 u41 41) u58 58),(R Z5703 u53 53),(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,⟨Z3500,Z6920,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3564,Z6966,(R u1 Z13 1)⟩,⟨(R u7 Z719 7),Z4570,(R Z7608 u108 108),(R u7 Z719 7)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5245,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u107 Z2241 107),Z5741,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3830,(R Z7091 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z884,Z4745,Z7770,Z884⟩,⟨(R u65 Z1704 65),Z5353,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,(R (R Z5871 u53 53) u63 63),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z368 71),(R Z4199 u29 29),Z7242,(R u71 Z368 71)⟩,⟨Z1079,(R Z4881 u45 45),Z1079,Z1079⟩,⟨(R u116 Z1850 116),(R Z5515 u29 29),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2862,(R Z6721 u28 28),Z2862,Z2862⟩⟩,⟨⟨Z553,(R (R Z4391 u29 29) u45 45),Z7405,Z553⟩,⟨(R u121 Z1280 121),Z5002,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2035,Z5614,Z2035,Z2035⟩,⟨Z3333,(R Z6835 u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,Z7002,(R u65 Z31 65)⟩,⟨Z761,(R Z4640 u45 45),Z7653,Z761⟩,⟨Z1584,Z5272,Z1584,Z1584⟩,⟨(R (R Z2345 u110 110) u125 125),Z5771,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨Z288,Z3907,(R Z7124 u108 108),Z288⟩,⟨Z917,(R Z4783 u63 63),(R Z7814 u108 108),Z917⟩,⟨Z1744,Z5376,Z1744,Z1744⟩,⟨(R u116 Z2644 116),(R u61 Z6075 61),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4237 u53 53),Z7278,(R u65 Z431 65)⟩,⟨(R Z1125 u118 118),(R Z4923 u29 29),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1911,(R Z5536 u29 29),Z1911,Z1911⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6751,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z593,(R (R Z4419 u29 29) u63 63),Z7461,Z593⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5033 u45 45),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2067,(R Z5642 u63 63),Z2067,Z2067⟩,⟨Z3385,Z6862,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3668,Z7038,(R u65 Z63 65)⟩,⟨Z796,Z4676,(R (R Z7693 u28 28) u108 108),Z796⟩,⟨Z1604,Z5301,Z1604,Z1604⟩,⟨(R u107 Z2439 107),(R Z5821 u45 45),(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩,⟨⟨(R u71 Z319 71),Z4022,Z7153,(R u71 Z319 71)⟩,⟨(R u84 Z1004 84),(R (R Z4818 u29 29) u45 45),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1763,Z5403,Z1763,Z1763⟩,⟨(R u116 Z2703 116),(R u61 Z6323 61),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z478,Z4275,(R Z7316 u108 108),Z478⟩,⟨(R u71 Z1171 71),Z4945,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1954,(R (R Z5564 u29 29) u45 45),Z1954,Z1954⟩,⟨(R u121 Z3048 121),Z6779,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z646,Z4470,Z7505,Z646⟩,⟨Z1390,(R Z5055 u63 63),Z1390,Z1390⟩,⟨(R u121 Z2115 121),(R Z5681 u45 45),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3452,Z6893,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3764,Z7067,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z817 1),(R Z4710 u53 53),(R Z7741 u28 28),(R u1 Z817 1)⟩,⟨(R u94 Z1646 94),(R (R Z5332 u29 29) u45 45),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2489,Z5841,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z336 7),Z4079,Z7196,(R u7 Z336 7)⟩,⟨(R Z1046 u53 53),(R Z4845 u53 53),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1814,(R Z5446 u45 45),Z1814,Z1814⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R u61 Z6519 61) u108 108),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z514,Z4307,(R Z7356 u28 28),Z514⟩,⟨Z1217,(R Z4977 u29 29),Z1217,Z1217⟩,⟨(R u7 Z1995 7),(R (R Z5586 u29 29) u63 63),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3257,Z6807,Z3257,Z3257⟩⟩,⟨⟨Z680,(R Z4511 u63 63),Z7547,Z680⟩,⟨Z1439,(R Z5223 u29 29),Z1439,Z1439⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z5707 u63 63),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3506,Z6926,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3570,Z6976,(R u1 Z18 1)⟩,⟨(R u7 Z725 7),Z4582,Z7617,(R u7 Z725 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5251,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2256,Z5750,Z2256,Z2256⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3858,Z7099,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z888 u20 20),(R Z4750 u63 63),(R Z7778 u108 108),(R Z888 u20 20)⟩,⟨Z1715,(R Z5359 u53 53),Z1715,Z1715⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R u61 Z6003 61),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z387,Z4214,(R Z7252 u28 28),Z387⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4885 u53 53),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u116 Z1860 116),(R Z5521 u29 29),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2866,(R Z6727 u108 108),Z2866,Z2866⟩⟩,⟨⟨Z561,(R Z4399 u29 29),(R Z7419 u108 108),Z561⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z5009,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2042,(R Z5626 u45 45),Z2042,Z2042⟩,⟨Z3352,(R Z6842 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3632,Z7010,Z35⟩,⟨Z772,(R (R Z4645 u45 45) u63 63),Z7661,Z772⟩,⟨Z1589,(R Z5276 u63 63),Z1589,Z1589⟩,⟨(R (R Z2423 u43 43) u45 45),Z5776,(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩⟩,⟨⟨Z295,Z3974,(R Z7130 u28 28),Z295⟩,⟨(R u84 Z944 84),Z4788,(R Z7829 u108 108),(R u84 Z944 84)⟩,⟨Z1751,(R Z5381 u63 63),Z1751,Z1751⟩,⟨(R u116 Z2649 116),(R u61 Z6099 61),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z446,Z4246,(R Z7287 u108 108),Z446⟩,⟨(R u7 Z1137 7),(R Z4929 u45 45),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1921,(R (R Z5541 u29 29) u63 63),Z1921,Z1921⟩,⟨Z2914,Z6757,Z2914,Z2914⟩⟩,⟨⟨(R Z597 u108 108),Z4430,Z7469,(R Z597 u108 108)⟩,⟨Z1369,(R Z5038 u53 53),Z1369,Z1369⟩,⟨Z2072,(R Z5652 u63 63),Z2072,Z2072⟩,⟨Z3413,Z6869,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3691,Z7046,(R u65 Z67 65)⟩,⟨Z801,Z4684,Z7705,Z801⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5309 u53 53) u63 63),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2444 107),(R Z5825 u45 45),(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨(R u71 Z324 71),Z4038,(R Z7159 u108 108),(R u71 Z324 71)⟩,⟨(R u84 Z1008 84),(R Z4824 u29 29),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1768,(R Z5407 u63 63),Z1768,Z1768⟩,⟨(R u116 (R u84 Z2708 84) 116),(R u61 (R Z6363 u28 28) 61),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z482,(R Z4284 u45 45),(R Z7328 u108 108),Z482⟩,⟨Z1177,Z4950,Z1177,Z1177⟩,⟨(R Z1973 u118 118),(R Z5570 u29 29),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6786,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z651,(R Z4482 u45 45),Z7516,Z651⟩,⟨(R u84 Z1422 84),Z5198,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5686 u45 45) u63 63),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3469,Z6900,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3782,Z7074,(R Z162 u20 20)⟩,⟨(R u65 Z847 65),(R Z4716 u53 53),(R Z7748 u28 28),(R u65 Z847 65)⟩,⟨(R u1 Z1663 1),(R Z5337 u29 29),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2505 u108 108) u128 128),Z5850,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4098,(R Z7205 u28 28),(R u7 Z340 7)⟩,⟨Z1056,(R Z4860 u45 45),Z1056,Z1056⟩,⟨Z1822,(R Z5481 u45 45),Z1822,Z1822⟩,⟨Z2831,(R u61 Z6579 61),Z2831,Z2831⟩⟩,⟨⟨Z522,(R Z4312 u63 63),(R Z7366 u108 108),Z522⟩,⟨(R u84 Z1226 84),Z4985,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2010 71),(R Z5594 u53 53),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6812,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u94 Z686 94),Z4531,(R Z7557 u108 108),(R u94 Z686 94)⟩,⟨(R u94 Z1475 94),(R Z5228 u29 29),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z5713 u53 53),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3522,Z6938,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3608,Z6986,(R u65 Z22 65)⟩,⟨(R u71 Z740 71),(R Z4621 u45 45),(R Z7623 u108 108),(R u71 Z740 71)⟩,⟨Z1553,(R Z5260 u45 45),Z1553,Z1553⟩,⟨Z2260,(R Z5762 u45 45),Z2260,Z2260⟩⟩,⟨⟨Z247,Z3862,Z7107,Z247⟩,⟨(R u84 Z894 84),Z4772,(R Z7787 u108 108),(R u84 Z894 84)⟩,⟨Z1724,(R Z5365 u45 45),Z1724,Z1724⟩,⟨Z2613,(R u61 Z6031 61),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z415 65),(R Z4223 u45 45),(R Z7261 u108 108),(R u65 Z415 65)⟩,⟨(R u94 Z1104 94),Z4891,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R Z1893 u45 45),(R Z5526 u29 29),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2873,Z6734,Z2873,Z2873⟩⟩,⟨⟨Z575,(R (R Z4408 u29 29) u53 53),Z7438,Z575⟩,⟨(R u94 Z1319 94),Z5015,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2049,(R (R Z5631 u45 45) u63 63),Z2049,Z2049⟩,⟨Z3359,Z6848,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3647,Z7019,(R u1 Z39 1)⟩,⟨Z780,Z4654,Z7673,Z780⟩,⟨Z1594,(R (R Z5288 u45 45) u53 53),Z1594,Z1594⟩,⟨Z2430,(R Z5784 u53 53),Z2430,Z2430⟩⟩,⟨⟨(R u7 Z302 7),Z3986,(R Z7136 u28 28),(R u7 Z302 7)⟩,⟨(R u84 Z952 84),Z4793,(R Z7850 u108 108),(R u84 Z952 84)⟩,⟨Z1755,(R Z5394 u45 45),Z1755,Z1755⟩,⟨(R u116 Z2693 116),(R u61 Z6143 61),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z456,(R Z4251 u63 63),(R Z7297 u28 28),Z456⟩,⟨(R u7 Z1146 7),Z4934,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1928,(R (R Z5547 u29 29) u53 53),Z1928,Z1928⟩,⟨(R u121 Z2956 121),Z6764,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z621 u45 45),Z4443,Z7476,(R Z621 u45 45)⟩,⟨Z1375,(R Z5043 u53 53),Z1375,Z1375⟩,⟨Z2076,(R Z5664 u45 45),Z2076,Z2076⟩,⟨Z3427,(R Z6874 u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3753,Z7055,(R u65 Z71 65)⟩,⟨Z805,(R Z4689 u63 63),Z7713,Z805⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5314,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2461,(R (R Z5832 u45 45) u53 53),Z2461,Z2461⟩⟩,⟨⟨(R u71 Z328 71),Z4054,(R Z7167 u108 108),(R u71 Z328 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4832,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1788,(R (R Z5414 u53 53) u63 63),Z1788,Z1788⟩,⟨(R u116 (R u84 Z2712 84) 116),(R u61 (R Z6411 u28 28) 61),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z487,(R Z4297 u53 53),Z7336,Z487⟩,⟨Z1202,Z4960,Z1202,Z1202⟩,⟨Z1977,(R Z5574 u29 29),Z1977,Z1977⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),Z6794,(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z657,Z4490,(R Z7525 u28 28),Z657⟩,⟨(R u84 Z1428 84),Z5205,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2136,Z5691,Z2136,Z2136⟩,⟨Z3488,Z6910,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3789,Z7081,(R Z166 u20 20)⟩,⟨(R u65 Z854 65),(R Z4730 u63 63),(R Z7754 u28 28),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z5342,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),(R Z5857 u53 53),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4111,Z7220,(R u7 Z344 7)⟩,⟨Z1067,(R Z4864 u53 53),Z1067,Z1067⟩,⟨Z1829,(R (R Z5487 u45 45) u63 63),Z1829,Z1829⟩,⟨(R Z2850 u63 63),(R (R u61 Z6675 61) u108 108),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4370 u29 29),Z7377,(R u107 Z535 107)⟩,⟨(R u121 Z1265 121),(R Z4990 u63 63),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2018 71),Z5602,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,Z6822,Z3319,Z3319⟩⟩,⟨⟨(R u94 Z695 94),(R Z4550 u63 63),Z7581,(R u94 Z695 94)⟩,⟨Z1484,(R (R Z5234 u29 29) u63 63),Z1484,Z1484⟩,⟨(R u107 Z2232 107),(R Z5725 u45 45),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3531,(R Z6942 u108 108),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3547,Z6959,(R u1 Z6 1)⟩,⟨(R u7 Z713 7),Z4566,Z7599,(R u7 Z713 7)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5241,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z5734 u53 53),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩⟩,⟨⟨(R u84 Z187 84),Z3827,Z7087,(R u84 Z187 84)⟩,⟨Z873,Z4741,(R (R Z7763 u28 28) u108 108),Z873⟩,⟨(R u65 Z1700 65),Z5350,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),(R Z5862 u63 63),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4191,Z7232,(R u71 Z365 71)⟩,⟨Z1075,(R Z4877 u45 45),Z1075,Z1075⟩,⟨(R Z1844 u52 52),(R Z5510 u29 29),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2856,Z6717,Z2856,Z2856⟩⟩,⟨⟨Z548,(R Z4383 u29 29),Z7385,Z548⟩,⟨(R u121 Z1276 121),(R Z4998 u53 53),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2030,Z5611,Z2030,Z2030⟩,⟨Z3326,Z6831,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3615,(R Z6995 u28 28),(R u65 Z28 65)⟩,⟨(R u71 Z749 71),(R Z4628 u45 45),(R Z7639 u108 108),(R u71 Z749 71)⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z5269 u45 45),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2336,Z5768,Z2336,Z2336⟩⟩,⟨⟨Z270,Z3875,(R Z7118 u28 28),Z270⟩,⟨(R u84 Z906 84),(R Z4780 u53 53),Z7800,(R u84 Z906 84)⟩,⟨Z1740,(R Z5372 u63 63),Z1740,Z1740⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),(R u61 Z6059 61),(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u65 Z427 65),Z4231,Z7273,(R u65 Z427 65)⟩,⟨Z1114,(R (R Z4900 u53 53) u63 63),Z1114,Z1114⟩,⟨Z1902,(R Z5532 u29 29),Z1902,Z1902⟩,⟨Z2878,(R Z6744 u108 108),Z2878,Z2878⟩⟩,⟨⟨Z584,(R Z4416 u29 29),(R (R Z7449 u28 28) u108 108),Z584⟩,⟨(R Z1338 u122 122),(R Z5029 u45 45),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2061,(R Z5639 u53 53),Z2061,Z2061⟩,⟨Z3378,Z6857,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3658,(R Z7027 u108 108),(R u1 Z44 1)⟩,⟨Z791,Z4667,(R Z7690 u28 28),Z791⟩,⟨Z1601,Z5296,Z1601,Z1601⟩,⟨Z2435,(R Z5817 u45 45),Z2435,Z2435⟩⟩,⟨⟨(R u7 Z315 7),Z4006,(R Z7148 u108 108),(R u7 Z315 7)⟩,⟨(R u84 Z1001 84),(R Z4798 u63 63),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1760,Z5400,Z1760,Z1760⟩,⟨(R u116 (R u84 Z2699 84) 116),(R u61 Z6271 61),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z473,Z4271,Z7309,Z473⟩,⟨(R u71 Z1165 71),Z4941,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5560 u29 29) u45 45),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6772,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z635,Z4462,Z7495,Z635⟩,⟨Z1386,(R Z5052 u53 53),Z1386,Z1386⟩,⟨Z2081,Z5670,Z2081,Z2081⟩,⟨Z3445,Z6888,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3760,Z7061,(R u7 (R u1 Z100 1) 7)⟩,⟨Z810,Z4702,(R Z7727 u108 108),Z810⟩,⟨Z1640,(R Z5328 u29 29),Z1640,Z1640⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z5837 u45 45) u63 63),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4067 u29 29),(R Z7184 u108 108),(R u71 Z333 71)⟩,⟨(R u84 Z1017 84),(R Z4841 u45 45),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u107 Z1802 107),Z5433,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2764,(R u61 (R Z6495 u28 28) 61),Z2764,Z2764⟩⟩,⟨⟨Z492,Z4303,Z7346,Z492⟩,⟨Z1210,(R Z4973 u29 29),Z1210,Z1210⟩,⟨(R u7 Z1990 7),(R (R (R Z5583 u29 29) u53 53) u63 63),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3254,Z6800,Z3254,Z3254⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4507,(R Z7535 u108 108),(R (R Z677 u30 30) u46 46)⟩,⟨(R u84 Z1435 84),Z5215,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R Z5704 u53 53) u63 63),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3501,(R Z6922 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R Z6967 u108 108),(R u1 Z15 1)⟩,⟨(R u7 Z720 7),(R Z4575 u53 53),Z7612,(R u7 Z720 7)⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z5246 u63 63),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨Z2253,(R Z5742 u63 63),Z2253,Z2253⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3831,Z7095,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z885 u20 20),(R Z4747 u53 53),(R Z7772 u108 108),(R Z885 u20 20)⟩,⟨Z1706,(R Z5355 u45 45),Z1706,Z1706⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R Z5872 u63 63),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z369 71),Z4203,(R Z7244 u108 108),(R u71 Z369 71)⟩,⟨Z1082,(R (R Z4882 u45 45) u63 63),Z1082,Z1082⟩,⟨Z1851,(R (R Z5517 u29 29) u53 53),Z1851,Z1851⟩,⟨Z2863,Z6723,Z2863,Z2863⟩⟩,⟨⟨Z555,(R (R Z4392 u29 29) u45 45),(R Z7407 u108 108),Z555⟩,⟨Z1282,Z5005,Z1282,Z1282⟩,⟨Z2036,Z5615,Z2036,Z2036⟩,⟨Z3335,(R Z6839 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,Z7003,(R u65 Z32 65)⟩,⟨Z768,(R Z4642 u45 45),Z7654,Z768⟩,⟨Z1585,(R Z5273 u53 53),Z1585,Z1585⟩,⟨(R (R Z2346 u110 110) u125 125),Z5772,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨Z291,Z3915,Z7127,Z291⟩,⟨Z928,(R Z4785 u29 29),(R Z7819 u108 108),Z928⟩,⟨Z1746,(R Z5378 u53 53),Z1746,Z1746⟩,⟨(R u116 Z2645 116),(R u61 Z6079 61),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z436,(R Z4238 u53 53),(R Z7279 u108 108),Z436⟩,⟨Z1129,Z4924,Z1129,Z1129⟩,⟨Z1914,(R (R Z5538 u29 29) u53 53),Z1914,Z1914⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6753,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4420 u29 29) u63 63),Z7462,(R Z594 u108 108)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z5034 u45 45),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2068,(R Z5647 u53 53),Z2068,Z2068⟩,⟨Z3386,Z6863,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,Z7039,(R u65 Z64 65)⟩,⟨Z797,(R Z4679 u53 53),Z7698,Z797⟩,⟨Z1605,(R Z5302 u63 63),Z1605,Z1605⟩,⟨(R u107 Z2440 107),(R (R Z5822 u45 45) u63 63),(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R u71 Z320 71),Z4026,(R Z7154 u108 108),(R u71 Z320 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4819 u29 29),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1764,(R Z5404 u53 53),Z1764,Z1764⟩,⟨(R u116 Z2704 116),(R u61 Z6327 61),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z479,Z4276,Z7320,Z479⟩,⟨(R u71 Z1172 71),Z4946,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1957,(R (R (R Z5565 u29 29) u45 45) u63 63),Z1957,Z1957⟩,⟨(R u121 Z3055 121),Z6782,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z647,Z4472,Z7506,Z647⟩,⟨Z1391,(R Z5056 u63 63),Z1391,Z1391⟩,⟨(R u121 Z2117 121),(R (R Z5683 u45 45) u53 53),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3454,Z6894,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3776,Z7069,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z823 1),(R Z4711 u53 53),(R Z7742 u28 28),(R u1 Z823 1)⟩,⟨Z1649,(R Z5333 u29 29),Z1649,Z1649⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z5842 u63 63),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4082,(R Z7198 u108 108),(R u7 Z337 7)⟩,⟨(R (R Z1047 u29 29) u53 53),Z4847,(R (R Z1047 u29 29) u53 53),(R (R Z1047 u29 29) u53 53)⟩,⟨Z1818,Z5458,Z1818,Z1818⟩,⟨(R (R Z2770 u118 118) u125 125),(R u61 (R Z6547 u28 28) 61),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z515 u43 43),Z4308,(R Z7357 u28 28),(R Z515 u43 43)⟩,⟨(R u84 Z1219 84),(R (R Z4978 u29 29) u63 63),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1996 7),Z5588,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6808 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u94 Z681 94),(R Z4512 u63 63),(R Z7548 u108 108),(R u94 Z681 94)⟩,⟨(R u84 Z1440 84),(R Z5224 u29 29),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z5709 u45 45),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3517,(R Z6928 u108 108),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R Z6978 u108 108),(R u65 Z19 65)⟩,⟨(R u71 Z733 71),Z4583,Z7618,(R u71 Z733 71)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5256,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2257,(R Z5751 u63 63),Z2257,Z2257⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3859,Z7101,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z890 u20 20),Z4768,Z7782,(R Z890 u20 20)⟩,⟨Z1718,Z5361,Z1718,Z1718⟩,⟨(R u116 Z2589 116),(R u61 Z6007 61),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4215,(R (R Z7253 u28 28) u108 108),(R u1 Z389 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4886,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u116 Z1863 116),(R Z5522 u29 29),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2868,Z6731,Z2868,Z2868⟩⟩,⟨⟨Z564,(R Z4400 u29 29),Z7428,Z564⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z5010,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2044,(R (R Z5628 u45 45) u53 53),Z2044,Z2044⟩,⟨Z3353,(R Z6843 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,Z7016,(R u1 Z36 1)⟩,⟨Z774,(R (R Z4648 u45 45) u63 63),(R Z7663 u108 108),Z774⟩,⟨Z1590,(R Z5285 u45 45),Z1590,Z1590⟩,⟨(R (R Z2426 u43 43) u63 63),Z5777,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩⟩,⟨⟨Z296,Z3982,(R Z7131 u28 28),Z296⟩,⟨(R u84 Z945 84),Z4789,(R Z7837 u108 108),(R u84 Z945 84)⟩,⟨Z1752,(R Z5390 u45 45),Z1752,Z1752⟩,⟨Z2651,(R u61 Z6111 61),Z2651,Z2651⟩⟩,⟨⟨Z450,Z4247,(R Z7289 u108 108),Z450⟩,⟨(R u7 Z1139 7),Z4930,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1923,(R (R Z5543 u29 29) u45 45),Z1923,Z1923⟩,⟨(R u116 Z2923 116),Z6758,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z598 u108 108),Z4431,(R Z7470 u108 108),(R Z598 u108 108)⟩,⟨Z1370,Z5040,Z1370,Z1370⟩,⟨Z2073,(R Z5655 u45 45),Z2073,Z2073⟩,⟨Z3422,(R Z6870 u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,Z7047,(R u65 Z68 65)⟩,⟨Z802,Z4686,Z7706,Z802⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5310,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2446 107),(R Z5826 u45 45),(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨(R u71 Z325 71),Z4042,Z7160,(R u71 Z325 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z4825 u29 29) u63 63),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1771,(R Z5408 u53 53),Z1771,Z1771⟩,⟨(R u116 Z2709 116),(R u61 Z6375 61),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z484,Z4290,Z7332,Z484⟩,⟨Z1182,(R Z4951 u63 63),Z1182,Z1182⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5571 u29 29) u63 63),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z3059 121),Z6787,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z652,(R Z4483 u45 45),(R Z7518 u108 108),Z652⟩,⟨Z1423,(R Z5200 u45 45),Z1423,Z1423⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5687,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3470,Z6903,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z163,Z3783,Z7075,Z163⟩,⟨(R u65 Z849 65),Z4722,(R Z7749 u28 28),(R u65 Z849 65)⟩,⟨(R u1 Z1666 1),(R Z5338 u29 29),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z5851 u63 63),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4099,Z7208,(R u7 Z341 7)⟩,⟨Z1058,Z4861,Z1058,Z1058⟩,⟨Z1823,(R Z5482 u45 45),Z1823,Z1823⟩,⟨Z2832,(R u61 Z6611 61),Z2832,Z2832⟩⟩,⟨⟨(R u107 Z523 107),Z4342,Z7367,(R u107 Z523 107)⟩,⟨(R u84 Z1227 84),(R Z4987 u53 53),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2012 71),Z5596,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3263 u125 125),(R Z6814 u108 108),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z689,Z4542,(R Z7561 u108 108),Z689⟩,⟨(R u94 Z1476 94),(R Z5229 u29 29),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u107 Z2226 107),Z5714,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3524,Z6939,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3609,Z6987,(R u65 Z23 65)⟩,⟨(R u71 Z742 71),(R Z4622 u45 45),(R Z7627 u108 108),(R u71 Z742 71)⟩,⟨Z1558,Z5261,Z1558,Z1558⟩,⟨Z2261,(R (R Z5764 u45 45) u53 53),Z2261,Z2261⟩⟩,⟨⟨Z262,Z3863,(R Z7108 u28 28),Z262⟩,⟨Z897,Z4773,(R Z7791 u108 108),Z897⟩,⟨Z1726,Z5366,Z1726,Z1726⟩,⟨Z2632,(R u61 Z6039 61),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z418 65),(R Z4224 u45 45),Z7262,(R u65 Z418 65)⟩,⟨(R u94 Z1107 94),Z4892,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R (R Z1896 u45 45) u53 53),(R (R Z5528 u29 29) u53 53),(R (R Z1896 u45 45) u53 53),(R (R Z1896 u45 45) u53 53)⟩,⟨Z2874,Z6735,Z2874,Z2874⟩⟩,⟨⟨Z577,(R Z4410 u29 29),(R Z7440 u108 108),Z577⟩,⟨(R u94 Z1320 94),(R Z5017 u53 53),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2050,Z5632,Z2050,Z2050⟩,⟨Z3372,Z6849,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,Z7022,(R u1 Z40 1)⟩,⟨Z783,Z4655,(R Z7674 u108 108),Z783⟩,⟨Z1595,(R Z5289 u45 45),Z1595,Z1595⟩,⟨Z2431,(R (R Z5785 u53 53) u63 63),Z2431,Z2431⟩⟩,⟨⟨(R u7 Z304 7),Z3988,Z7139,(R u7 Z304 7)⟩,⟨Z956,Z4794,Z956,Z956⟩,⟨Z1756,(R Z5395 u45 45),Z1756,Z1756⟩,⟨(R u116 Z2694 116),(R u61 Z6151 61),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z459,(R Z4259 u29 29),Z7299,Z459⟩,⟨(R u7 Z1148 7),Z4935,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1931,(R Z5548 u29 29),Z1931,Z1931⟩,⟨(R u121 Z2957 121),Z6767,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z623 u29 29) u45 45),Z4447,Z7478,(R (R Z623 u29 29) u45 45)⟩,⟨Z1378,Z5044,Z1378,Z1378⟩,⟨Z2077,Z5665,Z2077,Z2077⟩,⟨Z3428,(R Z6878 u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z87,Z3754,Z7056,Z87⟩,⟨Z806,(R Z4690 u63 63),(R Z7714 u108 108),Z806⟩,⟨(R u94 Z1633 94),Z5317,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2463,(R (R Z5833 u45 45) u53 53),Z2463,Z2463⟩⟩,⟨⟨(R u71 Z329 71),Z4055,Z7176,(R u71 Z329 71)⟩,⟨(R u84 Z1013 84),(R Z4834 u53 53),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1791 u43 43),Z5415,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2713 116),(R u61 Z6427 61),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z488,(R Z4298 u53 53),Z7337,Z488⟩,⟨(R Z1203 u20 20),(R Z4967 u29 29),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1981 7),(R Z5575 u29 29),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),Z6795,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z663,Z4494,(R Z7526 u28 28),Z663⟩,⟨(R u84 Z1429 84),Z5206,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2151,(R Z5692 u63 63),Z2151,Z2151⟩,⟨Z3489,Z6911,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3818,Z7082,(R u84 Z179 84)⟩,⟨(R u65 Z856 65),(R Z4731 u63 63),(R (R Z7755 u28 28) u108 108),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),(R Z5344 u45 45),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),(R Z5858 u53 53),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4114,Z7221,(R u71 Z361 71)⟩,⟨Z1070,Z4865,Z1070,Z1070⟩,⟨Z1831,Z5488,Z1831,Z1831⟩,⟨Z2852,Z6713,Z2852,Z2852⟩⟩,⟨⟨(R u107 Z538 107),(R Z4371 u29 29),Z7378,(R u107 Z538 107)⟩,⟨(R u121 Z1268 121),Z4991,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2019 71),(R Z5604 u53 53),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3321,Z6823,Z3321,Z3321⟩⟩,⟨⟨(R Z700 u110 110),(R Z4558 u45 45),Z7582,(R Z700 u110 110)⟩,⟨Z1485,Z5236,Z1485,Z1485⟩,⟨(R u107 Z2233 107),(R (R Z5728 u45 45) u53 53),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3533,(R Z6949 u28 28),Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3548,Z6964,(R u1 Z7 1)⟩,⟨(R u7 Z714 7),Z4567,(R Z7601 u108 108),(R u7 Z714 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5243 u53 53),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R u107 Z2239 107) u108 108),Z5736,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩⟩,⟨⟨Z189,Z3828,Z7088,Z189⟩,⟨Z881,(R Z4743 u45 45),(R (R Z7765 u28 28) u108 108),Z881⟩,⟨(R u65 Z1701 65),(R Z5351 u63 63),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2551 121),(R Z5869 u53 53),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4197 u29 29),(R Z7234 u108 108),(R u71 Z366 71)⟩,⟨Z1076,(R (R Z4879 u45 45) u53 53),Z1076,Z1076⟩,⟨Z1845,(R Z5511 u29 29),Z1845,Z1845⟩,⟨Z2859,Z6719,Z2859,Z2859⟩⟩,⟨⟨Z550,(R Z4384 u29 29),(R Z7392 u108 108),Z550⟩,⟨(R u121 Z1277 121),Z4999,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2031,Z5612,Z2031,Z2031⟩,⟨Z3327,Z6832,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3616,(R Z6996 u28 28),(R u65 Z29 65)⟩,⟨(R u71 Z751 71),(R Z4631 u45 45),(R Z7646 u28 28),(R u71 Z751 71)⟩,⟨Z1580,Z5270,Z1580,Z1580⟩,⟨(R (R Z2342 u110 110) u125 125),Z5769,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨Z272,Z3881,Z7120,Z272⟩,⟨Z909,Z4781,(R Z7808 u108 108),Z909⟩,⟨Z1741,(R Z5374 u45 45),Z1741,Z1741⟩,⟨(R u116 Z2640 116),(R u61 (R Z6063 u28 28) 61),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4232,(R Z7274 u108 108),(R u65 Z428 65)⟩,⟨(R u94 Z1116 94),(R Z4903 u63 63),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1903,(R (R Z5534 u29 29) u45 45),Z1903,Z1903⟩,⟨Z2888,Z6749,Z2888,Z2888⟩⟩,⟨⟨Z586,(R (R Z4417 u29 29) u63 63),Z7455,Z586⟩,⟨Z1341,(R Z5030 u45 45),Z1341,Z1341⟩,⟨Z2062,Z5640,Z2062,Z2062⟩,⟨Z3382,Z6858,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,(R Z7031 u108 108),(R u1 Z45 1)⟩,⟨Z794,(R Z4670 u63 63),(R Z7691 u28 28),Z794⟩,⟨Z1602,(R Z5297 u63 63),Z1602,Z1602⟩,⟨Z2437,(R (R Z5819 u45 45) u53 53),Z2437,Z2437⟩⟩,⟨⟨(R u7 Z317 7),Z4010,Z7151,(R u7 Z317 7)⟩,⟨(R u84 Z1002 84),(R Z4814 u29 29),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1761,Z5401,Z1761,Z1761⟩,⟨(R u116 (R u84 Z2701 84) 116),(R u61 Z6307 61),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z476,Z4272,Z7313,Z476⟩,⟨(R u71 Z1167 71),Z4942,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R (R Z5562 u29 29) u45 45) u53 53),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z3045 121),Z6773,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z641,Z4463,(R Z7497 u108 108),Z641⟩,⟨Z1388,(R (R Z5053 u53 53) u63 63),Z1388,Z1388⟩,⟨Z2082,(R Z5671 u63 63),Z2082,Z2082⟩,⟨Z3446,Z6890,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3762,Z7062,(R u7 (R u1 Z101 1) 7)⟩,⟨Z811,(R Z4706 u63 63),(R Z7735 u28 28),Z811⟩,⟨(R u94 Z1643 94),(R Z5329 u29 29),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R Z2479 u64 64),(R Z5839 u53 53),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z334,Z4071,Z7185,Z334⟩,⟨Z1023,Z4842,Z1023,Z1023⟩,⟨(R u107 Z1805 107),(R Z5435 u45 45),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2766 u118 118) u125 125),(R u61 Z6511 61),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z493,Z4304,Z7347,Z493⟩,⟨(R u84 Z1213 84),(R (R Z4975 u29 29) u53 53),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1992 7),(R Z5584 u29 29),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3255,(R Z6802 u108 108),Z3255,Z3255⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4509 u63 63),Z7540,(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1437 84),Z5216,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5705,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3503,Z6924,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3568,(R Z6972 u28 28),(R u1 Z16 1)⟩,⟨(R u7 Z722 7),Z4578,Z7613,(R u7 Z722 7)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5248,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨Z2254,(R Z5748 u53 53),Z2254,Z2254⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3832,Z7096,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z886 u20 20),Z4748,Z7776,(R Z886 u20 20)⟩,⟨Z1712,Z5356,Z1712,Z1712⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R u61 Z5959 61),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z370 71),Z4206,(R Z7250 u28 28),(R u71 Z370 71)⟩,⟨Z1088,Z4883,Z1088,Z1088⟩,⟨(R u116 Z1856 116),(R Z5519 u29 29),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2864,Z6724,Z2864,Z2864⟩⟩,⟨⟨Z557,(R Z4396 u29 29),(R Z7413 u28 28),Z557⟩,⟨Z1288,Z5006,Z1288,Z1288⟩,⟨Z2038,(R Z5616 u63 63),Z2038,Z2038⟩,⟨Z3337,(R Z6840 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,(R Z7005 u108 108),(R u65 Z33 65)⟩,⟨Z770,(R Z4643 u45 45),(R Z7656 u108 108),Z770⟩,⟨Z1586,Z5274,Z1586,Z1586⟩,⟨(R Z2347 u125 125),(R Z5773 u63 63),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z293,Z3947,(R Z7128 u28 28),Z293⟩,⟨(R Z938 u20 20),Z4786,(R Z7823 u108 108),(R Z938 u20 20)⟩,⟨Z1749,Z5379,Z1749,Z1749⟩,⟨(R u116 Z2646 116),(R u61 Z6083 61),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z440,(R Z4239 u53 53),Z7280,Z440⟩,⟨(R u7 Z1132 7),Z4926,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1919,(R Z5539 u29 29),Z1919,Z1919⟩,⟨(R u116 Z2910 116),(R Z6754 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z595 u108 108),Z4422,(R Z7464 u108 108),(R Z595 u108 108)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z5035 u45 45) u63 63),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2070,(R Z5648 u53 53),Z2070,Z2070⟩,⟨Z3388,Z6864,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,Z7040,(R u65 Z65 65)⟩,⟨Z799,Z4682,Z7699,Z799⟩,⟨Z1606,Z5305,Z1606,Z1606⟩,⟨Z2441,(R Z5823 u45 45),Z2441,Z2441⟩⟩,⟨⟨(R u71 Z321 71),Z4027,Z7155,(R u71 Z321 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4820 u29 29),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1765,Z5405,Z1765,Z1765⟩,⟨(R u116 (R u84 Z2705 84) 116),(R u61 Z6331 61),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z480,(R Z4282 u45 45),Z7325,Z480⟩,⟨(R u71 Z1174 71),(R Z4948 u53 53),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1963,(R Z5566 u29 29),Z1963,Z1963⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6783 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z649,Z4474,(R Z7508 u108 108),Z649⟩,⟨Z1392,(R Z5194 u29 29),Z1392,Z1392⟩,⟨(R u121 Z2119 121),(R Z5684 u45 45),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3455,Z6895,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3778,Z7071,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z843 65),(R Z4714 u53 53),(R Z7743 u28 28),(R u65 Z843 65)⟩,⟨(R Z1657 u128 128),(R Z5334 u29 29),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z5848 u53 53),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4094,Z7203,(R u7 Z338 7)⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z4848 u63 63),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1819,Z5467,Z1819,Z1819⟩,⟨(R Z2771 u125 125),(R u61 (R Z6551 u28 28) 61),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4310 u63 63),(R (R Z7358 u28 28) u108 108),(R Z518 u43 43)⟩,⟨(R u84 Z1221 84),Z4981,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1997 7),(R Z5590 u45 45),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6810,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z683,Z4514,Z7552,Z683⟩,⟨Z1443,(R Z5225 u29 29),Z1443,Z1443⟩,⟨(R (R Z2186 u108 108) u122 122),Z5710,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3519,Z6931,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,(R Z6982 u28 28),(R u65 Z20 65)⟩,⟨(R u71 Z736 71),(R Z4585 u63 63),(R Z7619 u108 108),(R u71 Z736 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5257 u63 63),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2258,(R Z5752 u63 63),Z2258,Z2258⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3860,(R Z7103 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z891 84),(R Z4770 u29 29),(R Z7783 u108 108),(R u84 Z891 84)⟩,⟨Z1720,(R Z5362 u63 63),Z1720,Z1720⟩,⟨(R u116 Z2602 116),(R u61 Z6011 61),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4216,Z7258,(R u1 Z392 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4887,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1866 u108 108),(R (R Z5524 u29 29) u45 45),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2869,Z6732,Z2869,Z2869⟩⟩,⟨⟨Z573,(R Z4403 u29 29),(R Z7430 u108 108),Z573⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5011 u63 63),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2047,(R Z5629 u45 45),Z2047,Z2047⟩,⟨Z3355,(R (R Z6844 u28 28) u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,Z7017,(R u1 Z37 1)⟩,⟨Z777,Z4649,Z7668,Z777⟩,⟨Z1591,(R Z5286 u45 45),Z1591,Z1591⟩,⟨(R u107 Z2428 107),(R Z5778 u63 63),(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨Z297,Z3983,(R Z7132 u28 28),Z297⟩,⟨(R u84 Z947 84),(R Z4791 u45 45),(R Z7843 u108 108),(R u84 Z947 84)⟩,⟨Z1753,(R Z5391 u45 45),Z1753,Z1753⟩,⟨Z2656,(R u61 Z6127 61),Z2656,Z2656⟩⟩,⟨⟨Z452,Z4248,Z7294,Z452⟩,⟨(R u7 Z1141 7),Z4931,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1924,(R Z5544 u29 29),Z1924,Z1924⟩,⟨(R (R Z2928 u118 118) u128 128),Z6759,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z599,Z4432,Z7474,Z599⟩,⟨Z1372,(R Z5041 u63 63),Z1372,Z1372⟩,⟨Z2074,Z5661,Z2074,Z2074⟩,⟨Z3424,Z6871,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R Z7049 u108 108),(R u65 Z69 65)⟩,⟨Z803,Z4687,(R Z7708 u108 108),Z803⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5311 u63 63),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2451,(R (R Z5827 u45 45) u63 63),Z2451,Z2451⟩⟩,⟨⟨(R u71 Z326 71),Z4044,Z7162,(R u71 Z326 71)⟩,⟨(R u84 Z1010 84),Z4828,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1777,(R Z5412 u53 53),Z1777,Z1777⟩,⟨(R u116 (R u84 Z2710 84) 116),(R u61 Z6379 61),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z485,Z4291,(R Z7333 u28 28),Z485⟩,⟨Z1191,Z4956,Z1191,Z1191⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5572 u29 29),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6788,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z653,(R Z4484 u45 45),(R Z7522 u28 28),Z653⟩,⟨(R u84 Z1425 84),Z5201,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2126 121),(R Z5689 u53 53),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3471,Z6905,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3784,Z7076,(R Z164 u20 20)⟩,⟨(R u65 Z851 65),Z4723,(R (R Z7750 u28 28) u108 108),(R u65 Z851 65)⟩,⟨(R u1 Z1672 1),(R (R Z5339 u29 29) u63 63),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R Z5852 u63 63),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4103,Z7209,(R u7 Z342 7)⟩,⟨Z1062,Z4862,Z1062,Z1062⟩,⟨Z1825,(R Z5485 u45 45),Z1825,Z1825⟩,⟨(R Z2848 u53 53),(R (R u61 Z6639 61) u108 108),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u107 Z526 107),Z4358,Z7370,(R u107 Z526 107)⟩,⟨Z1228,Z4988,Z1228,Z1228⟩,⟨(R u71 Z2013 71),(R Z5597 u63 63),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3317,Z6818,Z3317,Z3317⟩⟩,⟨⟨(R u94 Z690 94),Z4546,Z7572,(R u94 Z690 94)⟩,⟨(R u94 Z1478 94),(R (R Z5231 u29 29) u53 53),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u107 Z2228 107),Z5715,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3528,Z6940,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3610,(R Z6988 u108 108),(R u65 Z25 65)⟩,⟨(R u71 Z745 71),(R Z4625 u45 45),(R Z7633 u28 28),(R u71 Z745 71)⟩,⟨Z1559,Z5263,Z1559,Z1559⟩,⟨Z2262,(R Z5765 u45 45),Z2262,Z2262⟩⟩,⟨⟨Z267,Z3864,Z7110,Z267⟩,⟨(R u84 Z903 84),Z4774,(R Z7793 u108 108),(R u84 Z903 84)⟩,⟨Z1729,Z5367,Z1729,Z1729⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),(R u61 Z6043 61),(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u65 Z421 65),Z4226,Z7265,(R u65 Z421 65)⟩,⟨Z1108,(R Z4893 u63 63),Z1108,Z1108⟩,⟨Z1898,(R Z5529 u29 29),Z1898,Z1898⟩,⟨Z2875,(R Z6738 u28 28),Z2875,Z2875⟩⟩,⟨⟨Z578,(R Z4411 u29 29),(R Z7446 u28 28),Z578⟩,⟨(R u94 Z1326 94),Z5018,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2052,(R Z5634 u53 53),Z2052,Z2052⟩,⟨Z3373,Z6850,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R Z7023 u108 108),(R u1 Z41 1)⟩,⟨Z785,Z4662,Z7675,Z785⟩,⟨Z1597,(R Z5290 u45 45),Z1597,Z1597⟩,⟨(R u107 Z2432 107),Z5786,(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨(R u7 Z305 7),Z3990,(R Z7141 u108 108),(R u7 Z305 7)⟩,⟨Z969,(R Z4795 u53 53),Z969,Z969⟩,⟨Z1757,(R (R Z5396 u45 45) u63 63),Z1757,Z1757⟩,⟨(R u116 Z2695 116),(R (R u61 Z6155 61) u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z462,Z4263,Z7300,Z462⟩,⟨(R u7 Z1149 7),(R Z4936 u63 63),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1937,(R Z5549 u29 29),Z1937,Z1937⟩,⟨(R u121 Z2961 121),Z6768,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4448,(R Z7479 u108 108),(R (R Z625 u29 29) u45 45)⟩,⟨Z1379,Z5045,Z1379,Z1379⟩,⟨Z2078,Z5666,Z2078,Z2078⟩,⟨Z3430,(R Z6880 u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z88,Z3756,Z7057,Z88⟩,⟨Z807,(R Z4691 u63 63),Z7718,Z807⟩,⟨(R u94 Z1635 94),(R Z5319 u45 45),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2472,(R (R (R Z5834 u45 45) u53 53) u63 63),Z2472,Z2472⟩⟩,⟨⟨(R u71 Z330 71),Z4058,Z7179,(R u71 Z330 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4836,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u107 Z1793 107),(R Z5416 u63 63),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2757,(R (R u61 Z6435 61) u108 108),Z2757,Z2757⟩⟩,⟨⟨Z489,(R Z4299 u53 53),Z7338,Z489⟩,⟨(R Z1205 u20 20),(R Z4968 u29 29),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1984 7),(R (R Z5576 u29 29) u63 63),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z6796 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4500 u53 53),(R (R Z7527 u28 28) u108 108),(R Z673 u30 30)⟩,⟨Z1430,(R Z5207 u63 63),Z1430,Z1430⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),Z5696,(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3491,(R Z6913 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3823,Z7083,(R u84 Z181 84)⟩,⟨Z859,Z4734,(R Z7756 u28 28),Z859⟩,⟨(R u65 Z1694 65),Z5345,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2544 121),(R (R Z5859 u53 53) u63 63),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4115,(R Z7223 u108 108),(R u71 Z362 71)⟩,⟨Z1072,Z4866,Z1072,Z1072⟩,⟨Z1833,Z5496,Z1833,Z1833⟩,⟨Z2853,Z6714,Z2853,Z2853⟩⟩,⟨⟨Z540,(R Z4374 u29 29),(R Z7379 u108 108),Z540⟩,⟨(R u121 Z1270 121),Z4992,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2021 71),Z5606,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3322,(R Z6825 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z705,(R Z4559 u45 45),(R Z7584 u108 108),Z705⟩,⟨Z1487,Z5237,Z1487,Z1487⟩,⟨(R u107 Z2235 107),(R Z5729 u45 45),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3534,Z6952,Z3534,Z3534⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39070 ok39070)
