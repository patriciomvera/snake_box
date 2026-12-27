import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s28378 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109955995058187) (lf 57349) (lf 57349)) (node (lf 1026919682631049348) (lf 9150449850652492824628) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 13490512069) (lf 128651317035104) (lf 13490512069) (lf 13490512069)) (node (lf 2040037) (lf 7305739405685070168100) (lf 2040037) (lf 2040037))) (node (node (lf 81000833945388945089052676) (lf 918820090991263772) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 109957605818422) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 8781478916191355863048) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 7674728341350577111096) (lf 2039929) (lf 2039929))) (node (node (lf 3556941843) (lf 1035926877187244072) (lf 3556941843) (lf 3556941843)) (node (lf 3825655849) (lf 7822338327135587500096) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415303) (lf 7231952416195958210572) (lf 135804250415303) (lf 135804250415303)) (lf 3522861)) (node (node (lf 10537312397) (lf 125352782102568) (lf 10537312397) (lf 10537312397)) (node (lf 14161584323) (lf 1026932871938179148) (lf 14161584323) (lf 14161584323)) (node (lf 105785658228184424395685918) (lf 7674755343157132083220) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3318163))) (node (node (node (lf 1597579) (lf 963886874261880843) (lf 1597579) (lf 1597579)) (node (lf 31338833174537) (lf 7896161325630509187124) (lf 31338833174537) (lf 31338833174537)) (node (lf 7969930299079227113608) (lf 5903624711100845686792) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 130857656139978) (lf 7969930278730879074340) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 385031) (lf 8043681221830785957916) (lf 385031) (lf 385031)) (node (lf 91880723694654925561987088) (lf 116556688949302) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12396644407632502259728) (lf 5903624713299868942348) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3187075) (lf 8191291221909447508030) (lf 3187075) (lf 3187075))) (node (node (lf 954862087519248516) (lf 981886979388424232) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16644513972) (lf 1116998268757999680) (lf 16644513972) (lf 16644513972)) (node (lf 66526426882121) (lf 6493974571253223391252) (lf 66526426882121) (lf 66526426882121)) (lf 3547567)) (node (node (lf 1564831) (lf 94564442882092) (lf 1564831) (lf 1564831)) (node (lf 117111478853827) (lf 981901273442500692) (lf 117111478853827) (lf 117111478853827)) (node (lf 6510223393) (lf 7305739400187512029210) (lf 6510223393) (lf 6510223393)) (lf 3391851))) (node (node (node (lf 10000375941) (lf 136348771008632) (lf 10000375941) (lf 10000375941)) (node (lf 129205167038635) (lf 981883683269722164) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058124478159274122) (lf 6789122469836043321352) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1958065) (lf 7969849215037097885734) (lf 1958065) (lf 1958065))) (node (node (lf 2214731789) (lf 8043744272225569259548) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 128651317035062) (lf 3959873587) (lf 3959873587)) (node (lf 14698586323) (lf 7010456379322219577356) (lf 14698586323) (lf 14698586323)) (node (lf 3326221) (lf 8781650096957661364312) (lf 3326221) (lf 3326221))) (node (node (lf 10330573028833030733832) (lf 1026930672914726952) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 1564735) (lf 954873080621727816) (lf 1564735) (lf 1564735)) (node (lf 136903762026697) (lf 7674584206371291693076) (lf 136903762026697) (lf 136903762026697)) (lf 3260747)) (node (node (lf 2885984291) (lf 918828890439909420) (lf 2885984291) (lf 2885984291)) (node (lf 56630151028807) (lf 981902372954128470) (lf 56630151028807) (lf 56630151028807)) (node (lf 195719848542276) (lf 7969822190140798730272) (lf 195719848542276) (lf 195719848542276)) (lf 3252619))) (node (node (node (lf 109960827576452) (lf 774704904257503260) (lf 109960827576452) (lf 109960827576452)) (node (lf 97318390292645) (lf 954865381221548086) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980237) (lf 7305658325498614562824) (lf 13758980237) (lf 13758980237)) (node (lf 135255098540210) (lf 7969822198936891752496) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 11879587985) (lf 94561624227880) (lf 11879587985) (lf 11879587985)) (node (lf 101716973625493) (lf 963872583295090746) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916741) (lf 7010501415318493364236) (lf 14295916741) (lf 14295916741)) (lf 3473693)) (node (node (lf 8043618172539877081226) (lf 981902372551442472) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691389089) (lf 9150611991234194735176) (lf 106115691389089) (lf 106115691389089)) (node (lf 999919527894007962) (lf 7969786154746709934100) (lf 999919527894007962) (lf 999919527894007962)) (lf 3473749)) (node (node (lf 55528894308389) (lf 9150611975841031946284) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646665) (lf 1035947767908532314) (lf 1646665) (lf 1646665)) (node (lf 15504007367) (lf 6789149506826970382372) (lf 15504007367) (lf 15504007367)) (lf 954848888546885643)))) (node (node (node (node (lf 286731) (lf 6442893323) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 7896107282434980642868) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270279) (lf 1117018060370149476) (lf 14564270279) (lf 14564270279)) (node (lf 136354878750920) (lf 8191183121224739258404) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 95118293082253) (lf 1035913683047727132) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702695) (lf 109959619084342) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 8191210127429340741640) (lf 16040730831) (lf 16040730831)) (node (lf 136905708208312) (lf 7453376419664914595896) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 5704687637) (lf 105557411676200) (lf 5704687637) (lf 5704687637)) (node (lf 4362543157) (lf 918839885556187200) (lf 4362543157) (lf 4362543157)) (node (lf 14430134471) (lf 7969849200743446724620) (lf 14430134471) (lf 14430134471)) (lf 3309873)) (node (node (lf 4228128799) (lf 136347898544168) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 112158642536524) (lf 15235342531) (lf 15235342531)) (node (lf 122610177982622) (lf 6125039693076896153626) (lf 122610177982622) (lf 122610177982622)) (lf 3514795))) (node (node (node (lf 873787397950750852) (lf 981902372551442443) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 31339370061833) (lf 8486457135990288580660) (lf 31339370061833) (lf 31339370061833)) (node (lf 99740291179273090748661770) (lf 6789068426640514777096) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 7969759143044550311974) (lf 1957999) (lf 1957999))) (node (node (lf 1187979) (lf 7822338307344378200092) (lf 1187979) (lf 1187979)) (node (lf 11215908654132681310224) (lf 1117010363385823286) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14027432137) (lf 6493920523659648335884) (lf 14027432137) (lf 14027432137)) (node (lf 3514795) (lf 7969885260326791331908) (lf 3514795) (lf 3514795))) (node (node (lf 1753234) (lf 102263037575208) (lf 1753234) (lf 1753234)) (node (lf 34638576050203) (lf 9150639008433912496192) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769429) (lf 7305631310497920057364) (lf 66526963769429) (lf 66526963769429)) (lf 3342661)) (node (node (lf 4362346525) (lf 7084387488397454164012) (lf 4362346525) (lf 4362346525)) (node (lf 125908377215173) (lf 1035944469373648980) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181492323) (lf 6789140497428692369440) (lf 7181492323) (lf 7181492323)) (lf 3539307))) (node (node (node (lf 13221666949) (lf 864776894657396764) (lf 13221666949) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 1116991671688233012) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 6272631650169745866760) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 7674737338654227218470) (lf 974931) (lf 974931))) (node (node (lf 3288473609) (lf 981870487116922908) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 7896071256936496496698) (lf 12550824099) (lf 12550824099)) (node (lf 14430134467) (lf 7969687071156861091852) (lf 14430134467) (lf 14430134467)) (lf 3260687)) (node (node (lf 85231410240267290920763402) (lf 963882476215304232) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705591) (lf 8486466154184659615816) (lf 69823216705591) (lf 69823216705591)) (node (lf 136354006204616) (lf 6789149498030877360148) (lf 136354006204616) (lf 136354006204616)) (lf 3440973)) (node (node (lf 11476967587) (lf 954857687458938924) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768226848774) (lf 981902374967394390) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 195719848296484) (lf 7674728328156437577760) (lf 195719848296484) (lf 195719848296484)) (lf 3449251))) (node (node (node (lf 109960827576452) (lf 810733698457960476) (lf 109960827576452) (lf 109960827576452)) (node (lf 792728653582860428) (lf 1035930175722176566) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13758931085) (lf 6494019600652427411464) (lf 13758931085) (lf 13758931085)) (node (lf 8121147479) (lf 7969876242132420296752) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 1026915279751708712) (lf 1204243) (lf 1204243)) (node (lf 101167217803412) (lf 102263037886522) (lf 101167217803412) (lf 101167217803412)) (node (lf 119311307415701) (lf 7969732107153134878732) (lf 119311307415701) (lf 119311307415701)) (lf 3162407)) (node (node (lf 15944730714125) (lf 117656200593448) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624272032) (lf 1053952272424058952) (lf 106115624272032) (lf 106115624272032)) (node (lf 1745101) (lf 7305739396888977145876) (lf 1745101) (lf 1745101)) (lf 3408215)) (node (node (lf 99517413499043) (lf 1116987274044571692) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933703852103) (lf 1026940570264436826) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 8191102056431446442020) (lf 16040911015) (lf 16040911015)) (lf 85770362912779)))) (node (node (node (node (lf 548899) (lf 105561572507659) (lf 548899) (lf 548899)) (node (lf 15436406946) (lf 8633977045384704884788) (lf 15436406946) (lf 15436406946)) (node (lf 14027399365) (lf 5460866824533992112136) (lf 14027399365) (lf 14027399365)) (node (lf 1630363545429098538) (lf 7674728330355460833316) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 6346382602072256233604) (lf 7084387479601361141788) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 1117004865827602486) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 7674737322161552801800) (lf 14966972615) (lf 14966972615)) (node (lf 69826438225983) (lf 7674755362948341383224) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 99516339626117) (lf 117653515976744) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120639541) (lf 963875881829974080) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571270) (lf 6125012668180596998164) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3473717)) (node (node (lf 6375858207) (lf 7896017206044386557996) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 9150621000632472748108) (lf 1613893) (lf 1613893)) (node (lf 53332690018385) (lf 7305631313796454940698) (lf 53332690018385) (lf 53332690018385)) (lf 3457381))) (node (node (node (lf 1409392645) (lf 126450683084811) (lf 1409392645) (lf 1409392645)) (node (lf 58827831877675) (lf 8043744285419708792884) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314784459) (lf 7969660047360073564168) (lf 129207314784459) (lf 129207314784459)) (node (lf 13503516619794991923246) (lf 7010591501604692099110) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302667) (lf 7896161312436369653788) (lf 1302667) (lf 1302667)) (node (lf 106114751766673) (lf 125351037239350) (lf 106114751766673) (lf 106114751766673)) (node (lf 941365585509941392) (lf 7305577262904345001996) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3227913) (lf 8781623064364780814404) (lf 3227913) (lf 3227913))) (node (node (lf 3825475605) (lf 1035933474257109032) (lf 3825475605) (lf 3825475605)) (node (lf 105015911276715) (lf 8486421118188385828936) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901717) (lf 6125057704176870785044) (lf 8120901717) (lf 8120901717)) (lf 3293511)) (node (node (lf 106113677910173) (lf 7822320301741961707564) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907840311429) (lf 8486529211176512684116) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789603) (lf 7969759139746015428640) (lf 15369789603) (lf 15369789603)) (lf 3342703))) (node (node (node (lf 319495) (lf 85768349745180) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 9150611980239078457396) (lf 1417261) (lf 1417261)) (node (lf 1495239061920104460) (lf 7305649318299359805448) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 679987) (lf 8191327237512327004198) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 1053928081825988636) (lf 5436219409) (lf 5436219409)) (node (lf 1387139475112869924) (lf 9150449853951027707962) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 8043744303020015894674) (lf 6789122472035066576908) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3490073)) (node (node (lf 102814874558611) (lf 112158642372648) (lf 102814874558611) (lf 102814874558611)) (node (lf 105565935583406) (lf 981894676372734024) (lf 105565935583406) (lf 105565935583406)) (node (lf 1558297154224275482) (lf 7453232284685629177876) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178833)) (node (node (lf 12013854883) (lf 981879283209945132) (lf 12013854883) (lf 12013854883)) (node (lf 118211393151171) (lf 1117010363385905238) (lf 118211393151171) (lf 118211393151171)) (node (lf 125909249589412) (lf 7969885240535582031904) (lf 125909249589412) (lf 125909249589412)) (lf 3416479))) (node (node (node (lf 614411) (lf 8412526031313100505116) (lf 614411) (lf 614411)) (node (lf 96768634421388) (lf 963875879145439286) (lf 96768634421388) (lf 96768634421388)) (node (lf 5436465223) (lf 7969786148149640167432) (lf 5436465223) (lf 5436465223)) (node (lf 8523800631) (lf 8191327243009885143088) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 98959670804520) (lf 12013707411) (lf 12013707411)) (node (lf 11437512781245968695334) (lf 9150639005135377612858) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 52232775721031) (lf 7231871351402665394188) (lf 52232775721031) (lf 52232775721031)) (lf 3326247)) (node (node (lf 1279038238836817932) (lf 1117012562409111592) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1597507) (lf 9150539935839179931724) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 7305766418486741418004) (lf 1826911) (lf 1826911)) (lf 3359067)) (node (node (lf 125906229502117) (lf 98962489393204) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 1035953265466703968) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805726941383) (lf 7969759141945038684196) (lf 135805726941383) (lf 135805726941383)) (lf 8456044555)))) (node (node (node (node (lf 1335429) (lf 109957605818375) (lf 1335429) (lf 1335429)) (node (lf 31338833174565) (lf 8412634130898297126964) (lf 31338833174565) (lf 31338833174565)) (node (lf 14564335817) (lf 6272523563778688778248) (lf 14564335817) (lf 14564335817)) (node (lf 131407411962059) (lf 7674737337554715590692) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7527046286980775231620) (lf 8486367050803601473564) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040583343) (lf 116554675683382) (lf 16040583343) (lf 16040583343)) (node (lf 53331750395977) (lf 7969930263337716285448) (lf 53331750395977) (lf 53331750395977)) (node (lf 991329) (lf 7305793463174249873470) (lf 991329) (lf 991329))) (node (node (lf 954848892909928580) (lf 128649974431784) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120639529) (lf 981890280339488832) (lf 8120639529) (lf 8120639529)) (node (lf 66526426882133) (lf 7674539170375017906196) (lf 66526426882133) (lf 66526426882133)) (lf 3408183)) (node (node (lf 14966595743) (lf 837764092583657516) (lf 14966595743) (lf 14966595743)) (node (lf 55530236715013) (lf 8043744303011894837332) (lf 55530236715013) (lf 55530236715013)) (node (lf 53332689952801) (lf 6789149501329412243482) (lf 53332689952801) (lf 53332689952801)) (lf 3408231))) (node (node (node (lf 9463472261) (lf 8456503307) (lf 9463472261) (lf 9463472261)) (node (lf 102816082665643) (lf 963869284760207412) (lf 102816082665643) (lf 102816082665643)) (node (lf 8043708269824413548682) (lf 7969687068957837836296) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943823) (lf 7674674288259443916838) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695919) (lf 8486457122796149047324) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 8456503350) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107619411) (lf 8191020978444014092300) (lf 6107619411) (lf 6107619411)) (node (lf 3195149) (lf 8191327257303536304202) (lf 3195149) (lf 3195149))) (node (node (lf 5972959241) (lf 918844280247222312) (lf 5972959241) (lf 5972959241)) (node (lf 104466155454618) (lf 7896161336625625464904) (lf 104466155454618) (lf 104466155454618)) (node (lf 8120901705) (lf 7010501419716539875348) (lf 8120901705) (lf 8120901705)) (lf 3490121)) (node (node (lf 105563922088080) (lf 9150485875051465343020) (lf 105563922088080) (lf 105563922088080)) (node (lf 8412634141899923931268) (lf 1035944470984310868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772442819) (lf 7231952427191074488352) (lf 15772442819) (lf 15772442819)) (lf 3424627))) (node (node (node (lf 4899086345) (lf 85770363011100) (lf 4899086345) (lf 4899086345)) (node (lf 26941055082509) (lf 9150639001836842729524) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432139) (lf 6494001586253917896712) (lf 14027432139) (lf 14027432139)) (node (lf 2023603) (lf 7969876238833885413418) (lf 2023603) (lf 2023603))) (node (node (lf 14026940557) (lf 1035913684658733084) (lf 14026940557) (lf 14026940557)) (node (lf 1387139475112755220) (lf 900822188511789114) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1531272257522515988) (lf 7674566187574735667212) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3277083)) (node (node (lf 6862900449933387776138) (lf 1026937269984591912) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015844126878) (lf 1035937872303882312) (lf 105015844126878) (lf 105015844126878)) (node (lf 14698569931) (lf 6494019607249497178132) (lf 14698569931) (lf 14698569931)) (lf 3342673)) (node (node (lf 8338730055520019054755) (lf 1035922479141093420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177416278210) (lf 1035945570495938646) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 13208400242012121219142) (lf 7969930276531855818784) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 810733698323546123))) (node (node (node (lf 1663115) (lf 810733703289798684) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 1116998268757737526) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 7453313342881852227592) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 7969849224932702535736) (lf 16712130791) (lf 16712130791))) (node (node (lf 1728659) (lf 963869282075574312) (lf 1728659) (lf 1728659)) (node (lf 31339772813353) (lf 8043681241621995257920) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441748167) (lf 7969759128750899150860) (lf 119311441748167) (lf 119311441748167)) (lf 3260715)) (node (node (lf 10537361549) (lf 128649974775848) (lf 10537361549) (lf 10537361549)) (node (lf 5033746499) (lf 963882478899740748) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701855) (lf 7969876226739257507860) (lf 69825498701855) (lf 69825498701855)) (lf 3490139)) (node (node (lf 1026919682631049378) (lf 98964502659124) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12101460469257547055112) (lf 1053968763756265568) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16711999717) (lf 7305703376888051138596) (lf 16711999717) (lf 16711999717)) (lf 963869282075574283))))) (node (node (node (node (node (lf 286725) (lf 116553870131211) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 864790092957876276) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 136347898544224) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876169) (lf 7453313358275015016484) (lf 1876169) (lf 1876169))) (node (node (lf 81000834017446539126980612) (lf 954848888547098652) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 1035937872303685686) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 7231979435594699227144) (lf 14027448523) (lf 14027448523)) (node (lf 1693419988264353848) (lf 7969876246530466807864) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 3557007381) (lf 1116991671687872552) (lf 3557007381) (lf 3557007381)) (node (lf 66524279136297) (lf 8043699256020504772672) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564384967) (lf 7453313345080875483148) (lf 14564384967) (lf 14564384967)) (lf 3178801)) (node (node (lf 720662262378037388) (lf 126452293746728) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235326147) (lf 1035940071327137868) (lf 15235326147) (lf 15235326147)) (node (lf 105785658223678075989245982) (lf 7969930269934786052116) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3342687))) (node (node (node (lf 1335443) (lf 981901273039798283) (lf 1335443) (lf 1335443)) (node (lf 31339370061861) (lf 8043735278220454035508) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663051) (lf 6051198663690790535176) (lf 1663051) (lf 1663051)) (node (lf 130857656139946) (lf 8191327236412815376420) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 385055) (lf 900805693824106524) (lf 385055) (lf 385055)) (node (lf 11215908654132681343016) (lf 117654187327542) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 114912858317001) (lf 6051198665889813790732) (lf 114912858317001) (lf 114912858317001)) (node (lf 3227907) (lf 8191327250706466537534) (lf 3227907) (lf 3227907))) (node (node (lf 14429708435) (lf 102261024309288) (lf 14429708435) (lf 14429708435)) (node (lf 16644571321) (lf 105561572769856) (lf 16644571321) (lf 16644571321)) (node (lf 5973401673) (lf 6789122476433113088020) (lf 5973401673) (lf 5973401673)) (lf 3178821)) (node (node (lf 1826975) (lf 1026915279751790636) (lf 1826975) (lf 1826975)) (node (lf 125907571876035) (lf 9150566961834990714964) (lf 125907571876035) (lf 125907571876035)) (node (lf 12986944728738332016672) (lf 7674674281662374150170) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3441003))) (node (node (node (lf 11074117765) (lf 774704900767809564) (lf 11074117765) (lf 11074117765)) (node (lf 129205167055019) (lf 1026919677798645812) (lf 129205167055019) (lf 129205167055019)) (node (lf 1679437) (lf 7453205256490795139080) (lf 1679437) (lf 1679437)) (node (lf 1712305) (lf 7305793449980110340134) (lf 1712305) (lf 1712305))) (node (node (lf 3288473613) (lf 963856088607408156) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 136347898544182) (lf 12550840499) (lf 12550840499)) (node (lf 14295916739) (lf 7231817308207136849932) (lf 14295916739) (lf 14295916739)) (lf 3162383)) (node (node (lf 1269787) (lf 1117002666804314152) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 8043744296414825070664) (lf 35738356244535) (lf 35738356244535)) (node (lf 119311374647496) (lf 7969732111551181389844) (lf 119311374647496) (lf 119311374647496)) (lf 3342667)) (node (node (lf 2886000675) (lf 954857685445673004) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 8412697199984778100822) (lf 56630687899719) (lf 56630687899719)) (node (lf 195719848542244) (lf 7674701306558673305632) (lf 195719848542244) (lf 195719848542244)) (lf 3375481))) (node (node (node (lf 109960827576452) (lf 8412490002516081475612) (lf 109960827576452) (lf 109960827576452)) (node (lf 97318390292621) (lf 963872580610506806) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432133) (lf 7674593206973476683784) (lf 14027432133) (lf 14027432133)) (node (lf 2023543) (lf 8781478938181588418608) (lf 2023543) (lf 2023543))) (node (node (lf 14027071633) (lf 837764092583575592) (lf 14027071633) (lf 14027071633)) (node (lf 101167217918116) (lf 1026922976333529146) (lf 101167217918116) (lf 101167217918116)) (node (lf 14295916693) (lf 7231862344203410636812) (lf 14295916693) (lf 14295916693)) (lf 3490077)) (node (node (lf 1286173) (lf 117654187327528) (lf 1286173) (lf 1286173)) (node (lf 106115691323553) (lf 1026930674659786824) (lf 106115691323553) (lf 106115691323553)) (node (lf 1794261) (lf 8191147083631627206676) (lf 1794261) (lf 1794261)) (lf 3490133)) (node (node (lf 55528894341157) (lf 1026915281496997932) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 1053962166686449754) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504007335) (lf 7231871364596804927524) (lf 15504007335) (lf 15504007335)) (lf 963856087935844363)))) (node (node (node (node (lf 548875) (lf 8456159243) (lf 548875) (lf 548875)) (node (lf 88859811084653856798556166) (lf 900818887963639860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502125705) (lf 1053968765098475622) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925227) (lf 8781478931584518651940) (lf 1925227) (lf 1925227))) (node (node (lf 112711552868493) (lf 1053928081825644572) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819243183) (lf 954875276826345526) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 7305793433487435923464) (lf 13893198023) (lf 13893198023)) (node (lf 8523735135) (lf 7674737348549831868472) (lf 8523735135) (lf 8523735135))) (node (node (lf 46732801187861) (lf 109955995058216) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023605) (lf 954868680561950784) (lf 66524816023605) (lf 66524816023605)) (node (lf 14967038151) (lf 7969876222341210996748) (lf 14967038151) (lf 14967038151)) (lf 3375413)) (node (node (lf 6375612447) (lf 810742494550982700) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 8486529206778466173004) (lf 14161633475) (lf 14161633475)) (node (lf 122610177917086) (lf 6493974574551758274586) (lf 122610177917086) (lf 122610177917086)) (lf 3375461))) (node (node (node (lf 872488965) (lf 117654187327499) (lf 872488965) (lf 872488965)) (node (lf 10920724719606218145828) (lf 8634031088580233429044) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 99740291233317385855918090) (lf 7010429355525432049672) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438324327) (lf 6789194543922755797030) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1302673) (lf 918820092333621276) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 117656200593462) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724066449) (lf 6789068428839538032652) (lf 114912724066449) (lf 114912724066449)) (node (lf 3547567) (lf 7674755369545411149892) (lf 3547567) (lf 3547567))) (node (node (lf 1753246) (lf 900825483422728232) (lf 1753246) (lf 1753246)) (node (lf 1414164371814629418) (lf 1053947874377547840) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510288981) (lf 7674566191972782178324) (lf 6510288981) (lf 6510288981)) (lf 3162439)) (node (node (lf 6509830173) (lf 837764097147093036) (lf 6509830173) (lf 6509830173)) (node (lf 117111478853765) (lf 1053958868151566420) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504023779) (lf 6494001599448057430048) (lf 15504023779) (lf 15504023779)) (lf 3260783))) (node (node (node (lf 13221798021) (lf 954848888546983964) (lf 13221798021) (lf 13221798021)) (node (lf 8633913991695816810634) (lf 98964503003188) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388872717) (lf 6493992579054663139336) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 7969885243834116915238) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 981870489130188828) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 864793389479493690) (lf 12550824083) (lf 12550824083)) (node (lf 14430134419) (lf 6051252709085342334988) (lf 14430134419) (lf 14430134419)) (lf 3293455)) (node (node (lf 85232590831888008332066826) (lf 112156629106728) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691405487) (lf 8634040106774604464200) (lf 106115691405487) (lf 106115691405487)) (node (lf 1794139) (lf 7010510426915794632724) (lf 1794139) (lf 1794139)) (lf 3457357)) (node (node (lf 12013838499) (lf 8412679162496524402732) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 1026938369496318038) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789637) (lf 7969876233336327274528) (lf 15369789637) (lf 15369789637)) (lf 3473785))) (node (node (node (lf 106507) (lf 7379508363183486566428) (lf 106507) (lf 106507)) (node (lf 96768634470564) (lf 1116994970222805046) (lf 96768634470564) (lf 96768634470564)) (node (lf 936861435992506508) (lf 7969759126551875895304) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147447) (lf 7969885249331675054128) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 1053936877918584872) (lf 1812111379) (lf 1812111379)) (node (lf 11437260579666835947558) (lf 1026922978078392378) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14295802005) (lf 8191093036038052151308) (lf 14295802005) (lf 14295802005)) (lf 3211559)) (node (node (lf 18143888187405) (lf 119853210615848) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115624206496) (lf 1117002667207360584) (lf 106115624206496) (lf 106115624206496)) (node (lf 1745053) (lf 7674674278363839266836) (lf 1745053) (lf 1745053)) (lf 3424599)) (node (node (lf 125905692565667) (lf 900818886352879668) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 1035947769519194202) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 8781397866791225835556) (lf 16577781959) (lf 16577781959)) (lf 116553870016519)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954873077803057163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15436464295) (lf 900818889976905780) (lf 15436464295) (lf 15436464295)) (node (lf 14564270277) (lf 5682227753418909384712) (lf 14564270277) (lf 14564270277)) (node (lf 1630363545428901930) (lf 7969876235535350530084) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 7526974222789667537028) (lf 9150422815860589019164) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 112158642372662) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 7969885227341442498568) (lf 16040714439) (lf 16040714439)) (node (lf 1040505) (lf 7969930289725995352120) (lf 1040505) (lf 1040505))) (node (node (lf 117110136348821) (lf 119852807667752) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543145) (lf 981890278326222912) (lf 4362543145) (lf 4362543145)) (node (lf 1777753) (lf 7010456383720266088468) (lf 1777753) (lf 1777753)) (lf 3506485)) (node (node (lf 10805829787) (lf 810742497369554988) (lf 10805829787) (lf 10805829787)) (node (lf 46734412161093) (lf 1035940072937799756) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338137) (lf 7674566195271317061658) (lf 6510338137) (lf 6510338137)) (lf 3506533))) (node (node (node (lf 2483134469) (lf 126453166162016) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 963869282746941492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206509461699) (lf 8191020976244990836744) (lf 129206509461699) (lf 129206509461699)) (node (lf 13503584176538449985582) (lf 7231952430489609371686) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1695883) (lf 8043735265026314502172) (lf 1695883) (lf 1695883)) (node (lf 12953460909) (lf 126450683084854) (lf 12953460909) (lf 12953460909)) (node (lf 1728595) (lf 7453151215494289850380) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 7969930297422576746566) (lf 3293449) (lf 3293449))) (node (node (lf 5972959253) (lf 1053947873035026472) (lf 5972959253) (lf 5972959253)) (node (lf 105015911211163) (lf 8633995070778330677320) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769417) (lf 6272631656766815633428) (lf 66526963769417) (lf 66526963769417)) (lf 3342663)) (node (node (lf 106113677893777) (lf 7896107278036934131756) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377182341) (lf 9150611997831264501844) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772475619) (lf 6789194540624220913696) (lf 15772475619) (lf 15772475619)) (lf 3482023))) (node (node (node (lf 581639) (lf 1026906483658653724) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 1026919679543509044) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495237412451287052) (lf 7674584199774221926408) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1666396739890462770) (lf 7010555475006696325162) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 9731940489) (lf 1116978477548699676) (lf 9731940489) (lf 9731940489)) (node (lf 1387139475112869908) (lf 7896107285733515526202) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1744981) (lf 7010483400919983849484) (lf 1744981) (lf 1744981)) (lf 3522841)) (node (node (lf 120409073885339) (lf 963886874261880872) (lf 120409073885339) (lf 120409073885339)) (node (lf 105565935583390) (lf 9150566955237920948296) (lf 105565935583390) (lf 105565935583390)) (node (lf 1558297154224209946) (lf 7674593213570546450452) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3211601)) (node (node (lf 15235080355) (lf 8634058105779951190060) (lf 15235080355) (lf 15235080355)) (node (lf 127008023044291) (lf 117656200675414) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 7674755349754201849888) (lf 1892455) (lf 1892455)) (lf 3383707))) (node (node (node (lf 1155211) (lf 8486313007608072929308) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 105559559241782) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 7010591485112017682440) (lf 6376005711) (lf 6376005711)) (node (lf 7986798679) (lf 7231979461982978293816) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 900818886352863272) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544570728486) (lf 1116994970625966138) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 103367511432038939215151174) (lf 7969741114352389636108) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3408169)) (node (node (lf 1279039888305586188) (lf 119855223881768) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4765294659) (lf 954875279644983372) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034775) (lf 7674701299961603538964) (lf 53332690034775) (lf 53332690034775)) (lf 3391835)) (node (node (lf 125905692565637) (lf 1026919677798301748) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166948361) (lf 1053967664244621408) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805726941351) (lf 6789194542823244169252) (lf 135805726941351) (lf 135805726941351)) (lf 900818886352863243)))) (node (node (node (node (lf 1597573) (lf 954875276826345483) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 8633995059783214399540) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311039013001) (lf 6493884492663606050824) (lf 119311039013001) (lf 119311039013001)) (node (lf 131407411962027) (lf 7969885242734605287460) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 253969) (lf 9150449837458353291292) (lf 253969) (lf 253969)) (node (lf 8781505959783715651750) (lf 1026937269984591926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553310987325458780586000) (lf 8191327221019652587528) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 991297) (lf 7969876249829001691198) (lf 991297) (lf 991297))) (node (node (lf 954862087519248530) (lf 136347495350312) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 136902151184565) (lf 1026926274868412480) (lf 136902151184565) (lf 136902151184565)) (node (lf 5973401685) (lf 7969687075554907602964) (lf 5973401685) (lf 5973401685)) (lf 3522871)) (node (node (lf 1302683) (lf 864785690750533676) (lf 1302683) (lf 1302683)) (node (lf 55531042086981) (lf 963886874932985940) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338081) (lf 7969741122048971030554) (lf 6510338081) (lf 6510338081)) (lf 3424615))) (node (node (node (lf 10000343173) (lf 9329164384) (lf 10000343173) (lf 10000343173)) (node (lf 129204361732267) (lf 981883681256456244) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634004080183119200394) (lf 6051252706886319079432) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943791) (lf 7969822193439333613606) (lf 16040943791) (lf 16040943791))) (node (node (lf 927837191354318986) (lf 8634031075386093895708) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1466419) (lf 125352782102582) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 8781316788803793485836) (lf 6107586627) (lf 6107586627)) (node (lf 3244301) (lf 8781623067663315697738) (lf 3244301) (lf 3244301))) (node (node (lf 5973155873) (lf 954873077803057192) (lf 5973155873) (lf 5973155873)) (node (lf 104466155389082) (lf 954873078608461896) (lf 104466155389082) (lf 104466155389082)) (node (lf 119311441764553) (lf 7231862348601457147924) (lf 119311441764553) (lf 119311441764553)) (lf 3162443)) (node (node (lf 105563922071696) (lf 900814491930394668) (lf 105563922071696) (lf 105563922071696)) (node (lf 8412670170696942895236) (lf 9150639019429028773972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772442787) (lf 7305739403486046912544) (lf 15772442787) (lf 15772442787)) (lf 3473779))) (node (node (node (lf 4899282953) (lf 6641602571436743295004) (lf 4899282953) (lf 4899282953)) (node (lf 1351106279510458404) (lf 1053941277307781172) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724082829) (lf 6789149491433807593480) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 7969903260431649685546) (lf 1859795) (lf 1859795))) (node (node (lf 10805715081) (lf 1053928083168247836) (lf 10805715081) (lf 10805715081)) (node (lf 101716973740197) (lf 918836585008037946) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531270608053633044) (lf 7969714092754625363980) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293467)) (node (node (lf 8043492070650799079562) (lf 1035944469373550632) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581121) (lf 1053952271081799752) (lf 1581121) (lf 1581121)) (node (lf 14698504347) (lf 7231889370199221420052) (lf 14698504347) (lf 14698504347)) (lf 3375445)) (node (node (lf 1351717) (lf 1053936877919010860) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789314) (lf 1053959969005453398) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13208400242012121219110) (lf 8191327234213792120864) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 85765531074571))) (node (node (node (lf 1155085) (lf 837755296490635292) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 105561572507702) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 7674674271766769500168) (lf 7449731147) (lf 7449731147)) (node (lf 16712130775) (lf 8781505964177399201848) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 981883680853491752) (lf 12013756563) (lf 12013756563)) (node (lf 3825655861) (lf 900825485033406528) (lf 3825655861) (lf 3825655861)) (node (lf 14564384979) (lf 7010555458514021908492) (lf 14564384979) (lf 14564384979)) (lf 3309867)) (node (node (lf 88521223348365) (lf 136347495694376) (lf 88521223348365) (lf 88521223348365)) (node (lf 6644392003) (lf 981896875395989580) (lf 6644392003) (lf 6644392003)) (node (lf 69825364451415) (lf 8191237155624174780436) (lf 69825364451415) (lf 69825364451415)) (lf 3539291)) (node (node (lf 1026915284114751620) (lf 837768493180338228) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101460473106039078920) (lf 1117019159478976608) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2040039) (lf 7969786163542802956324) (lf 2040039) (lf 2040039)) (lf 981883680853491723))))) (node (node (node (node (node (lf 548869) (lf 117653515976715) (lf 548869) (lf 548869)) (node (lf 56628540153895) (lf 7527172400960118521908) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399367) (lf 1035953267077333092) (lf 14027399367) (lf 14027399367)) (node (lf 16711983305) (lf 7674674287159932289060) (lf 16711983305) (lf 16711983305))) (node (node (lf 81000834017453136398098442) (lf 963856087936057372) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449600047) (lf 1053952271081603126) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 7305766411889671651336) (lf 14027448519) (lf 14027448519)) (node (lf 16712130745) (lf 8191237175415384080440) (lf 16712130745) (lf 16712130745))) (node (node (lf 5704491029) (lf 98964502642728) (lf 5704491029) (lf 5704491029)) (node (lf 8120639543) (lf 918839883542921280) (lf 8120639543) (lf 8120639543)) (node (lf 16577667287) (lf 7674674273965792755724) (lf 16577667287) (lf 16577667287)) (lf 3211569)) (node (node (lf 1302559) (lf 1117021358502264872) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 1053954470105055308) (lf 13624729795) (lf 13624729795)) (node (lf 122610245099679) (lf 8191327227616722354196) (lf 122610245099679) (lf 122610245099679)) (lf 3408225))) (node (node (node (lf 1597587) (lf 1026937269984591883) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 954862083492184116) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979623499) (lf 6124985639985762959368) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857655943338) (lf 8781623046772594769956) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 647215) (lf 9150485866255372320796) (lf 647215) (lf 647215)) (node (lf 11215841098488869093392) (lf 1026938369496236086) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027448525) (lf 6124985642184786214924) (lf 14027448525) (lf 14027448525)) (node (lf 3293443) (lf 8781623061066245931070) (lf 3293443) (lf 3293443))) (node (node (lf 1294482) (lf 1035930175722176552) (lf 1294482) (lf 1294482)) (node (lf 136352328261812) (lf 1026926276613275712) (lf 136352328261812) (lf 136352328261812)) (node (lf 8120901719) (lf 7010483405318030360596) (lf 8120901719) (lf 8120901719)) (lf 3195205)) (node (node (lf 14966841503) (lf 1116987273641377836) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 981901275455766612) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913040483) (lf 6125057710773940551712) (lf 6913040483) (lf 6913040483)) (lf 3457387))) (node (node (node (lf 13221601413) (lf 810733698323644444) (lf 13221601413) (lf 13221601413)) (node (lf 129205167022243) (lf 1035926877187604532) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921925) (lf 7969714090555602108424) (lf 44535388921925) (lf 44535388921925)) (node (lf 15973613744) (lf 7674728331454972461094) (lf 15973613744) (lf 15973613744))) (node (node (lf 5435957261) (lf 8486466129995403804700) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 7379562422871689527354) (lf 12148170915) (lf 12148170915)) (node (lf 14295916691) (lf 7305604284502109274124) (lf 14295916691) (lf 14295916691)) (lf 3211535)) (node (node (lf 50029859676187) (lf 109959619084328) (lf 50029859676187) (lf 50029859676187)) (node (lf 69823350956091) (lf 963880277863219272) (lf 69823350956091) (lf 69823350956091)) (node (lf 1117012018962530504) (lf 8191093040436098662420) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3375437)) (node (node (lf 6644097059) (lf 8486457131592242069548) (lf 6644097059) (lf 6644097059)) (node (lf 98530627489893313900199942) (lf 8486484176279750525014) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1603336999258325028) (lf 7969849211738563002400) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408249))) (node (node (node (lf 13422895236) (lf 9150359765465805717532) (lf 13422895236) (lf 13422895236)) (node (lf 95119232770189) (lf 102261024309302) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 7969741112153366380552) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523817079) (lf 7969849220534656024624) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027202705) (lf 954857684640038952) (lf 14027202705) (lf 14027202705)) (node (lf 101167217918100) (lf 1035930175722487866) (lf 101167217918100) (lf 101167217918100)) (node (lf 14564368581) (lf 7305649320498383061004) (lf 14564368581) (lf 14564368581)) (lf 3522845)) (node (node (lf 18143888236565) (lf 1026938369496236072) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288670369) (lf 9150620998433449492552) (lf 106115288670369) (lf 106115288670369)) (node (lf 1794253) (lf 7010591491709087449108) (lf 1794253) (lf 1794253)) (lf 3539285)) (node (node (lf 55528894275589) (lf 1035922480751755308) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933166964805) (lf 1117012562409160794) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 7305658340891777351716) (lf 16577847527) (lf 16577847527)) (lf 981870486713761803)))) (node (node (node (node (lf 286739) (lf 918836587893719098) (lf 286739) (lf 286739)) (node (lf 11678310562) (lf 8412616116499787612212) (lf 11678310562) (lf 11678310562)) (node (lf 13490512009) (lf 1117019159881777254) (lf 13490512009) (lf 13490512009)) (node (lf 61030076604459) (lf 7969849213937586257956) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293049477) (lf 1116978477548355612) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040468655) (lf 963882476215304246) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 7674728314962298044424) (lf 14966972619) (lf 14966972619)) (node (lf 8523735103) (lf 7969885253729721565240) (lf 8523735103) (lf 8523735103))) (node (node (lf 99516339626131) (lf 112155286749224) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825639465) (lf 954868682575216704) (lf 3825639465) (lf 3825639465)) (node (lf 16577716439) (lf 8191264172823892541452) (lf 16577716439) (lf 16577716439)) (lf 3391797)) (node (node (lf 4228112411) (lf 7379508371979579588652) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 9150611993433217990732) (lf 15235375299) (lf 15235375299)) (node (lf 122609909481630) (lf 7010483408616565243930) (lf 122609909481630) (lf 122609909481630)) (lf 3391845))) (node (node (node (lf 2483101701) (lf 117656200593419) (lf 2483101701) (lf 2483101701)) (node (lf 10920724715757726105608) (lf 9150539922645040398388) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 99740291233317385788735498) (lf 7453151213295266594824) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833839) (lf 7305703377987562766374) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1433745) (lf 9150503880653881835548) (lf 1433745) (lf 1433745)) (node (lf 11879702701) (lf 119853210615862) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 7010429357724455305228) (lf 14027432081) (lf 14027432081)) (node (lf 3178761) (lf 7969930296323065118788) (lf 3178761) (lf 3178761))) (node (node (lf 14362591378) (lf 981890277923356712) (lf 14362591378) (lf 14362591378)) (node (lf 1414164371814629402) (lf 1116998269160849472) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526426865737) (lf 7969714097152671875092) (lf 66526426865737) (lf 66526426865737)) (lf 3211591)) (node (node (lf 53328528777233) (lf 8043645201829859950636) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907571875973) (lf 1117009263874277460) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772459235) (lf 6789149504627947126816) (lf 15772459235) (lf 15772459235)) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 963856087935942684) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633913990596238000266) (lf 8486529193584326639668) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495239061920104516) (lf 6789140484234552836104) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 811091) (lf 7969903258232626429990) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 1026906483659112476) (lf 3288604689) (lf 3288604689)) (node (lf 837768498751226002) (lf 8412580091001303466042) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14698569923) (lf 6125039685380314759180) (lf 14698569923) (lf 14698569923)) (lf 3326223)) (node (node (lf 85232590957989897410068490) (lf 1026932871938015272) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691405471) (lf 9150548940839411433544) (lf 106115691405471) (lf 106115691405471)) (node (lf 52232909840411) (lf 7231871355800711905300) (lf 52232909840411) (lf 52232909840411)) (lf 3490125)) (node (node (lf 15235063971) (lf 8634040091381441675308) (lf 15235063971) (lf 15235063971)) (node (lf 118210990497987) (lf 1035945568885276758) (lf 118210990497987) (lf 118210990497987)) (node (lf 15369789605) (lf 8191237162221244547104) (lf 15369789605) (lf 15369789605)) (lf 3187075))) (node (node (node (lf 221195) (lf 8043591149838238384156) (lf 221195) (lf 221195)) (node (lf 96768634470540) (lf 900825483422728246) (lf 96768634470540) (lf 96768634470540)) (node (lf 1695823) (lf 6789194527430081380360) (lf 1695823) (lf 1695823)) (node (lf 8523800679) (lf 7969903263730184568880) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220755) (lf 1116987273641295912) (lf 1220755) (lf 1220755)) (node (lf 93696104730989123407855654) (lf 9150620990736868098106) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 972894631594852500) (lf 8781388846397831544844) (lf 972894631594852500) (lf 972894631594852500)) (lf 3227943)) (node (node (lf 10477894764999764770828) (lf 1026940568519524392) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 869299194036617376) (lf 954875277631717452) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1679517) (lf 7969822183543728963604) (lf 1679517) (lf 1679517)) (lf 3490135)) (node (node (lf 125906229436579) (lf 954862082686631988) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166964745) (lf 1053962168028708954) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 7010528450110397169700) (lf 15503777959) (lf 15503777959)) (lf 116553870016523)))) (node (node (node (node (lf 1138821) (lf 963880280748900424) (lf 1138821) (lf 1138821)) (node (lf 126455515504802) (lf 7822338320538517733428) (lf 126455515504802) (lf 126455515504802)) (node (lf 119310502109321) (lf 5903588682303826657288) (lf 119310502109321) (lf 119310502109321)) (node (lf 1630361895557480490) (lf 8191237164420267802660) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7527046280383705464964) (lf 837755301054070812) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 963886874261880886) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 7674755336560062316552) (lf 16040845519) (lf 16040845519)) (node (lf 1040481) (lf 8191291218610912624696) (lf 1040481) (lf 1040481))) (node (node (lf 117110136283269) (lf 6442893352) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524816023593) (lf 8412697187890150195264) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332287348821) (lf 7231817312605183361044) (lf 53332287348821) (lf 53332287348821)) (lf 3522869)) (node (node (lf 1319071) (lf 9150395803058917769260) (lf 1319071) (lf 1319071)) (node (lf 55530505183301) (lf 1053954471447314508) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690018337) (lf 7969714100451206758426) (lf 53332690018337) (lf 53332690018337)) (lf 3539301))) (node (node (node (lf 4630618117) (lf 136347495694347) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 8412679166894570913844) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 5903651732698609958920) (lf 129207314800843) (lf 129207314800843)) (node (lf 110621361574202983892762670) (lf 7305739406784581795878) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433759) (lf 954848889352650780) (lf 1433759) (lf 1433759)) (node (lf 11879686289) (lf 128649974775862) (lf 11879686289) (lf 11879686289)) (node (lf 5839167571) (lf 7674512144379207122956) (lf 5839167571) (lf 5839167571)) (node (lf 3326217) (lf 8191327255104513048646) (lf 3326217) (lf 3326217))) (node (node (lf 5972860937) (lf 1116998268757737512) (lf 5972860937) (lf 5972860937)) (node (lf 102816351084699) (lf 9150503904843137646664) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288969) (lf 6493992585651732906004) (lf 6510288969) (lf 6510288969)) (lf 3408201)) (node (node (lf 88521290514576) (lf 900814489917128748) (lf 88521290514576) (lf 88521290514576)) (node (lf 8412670172896167502018) (lf 1026937271729553492) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007363) (lf 7969786161343779700768) (lf 15504007363) (lf 15504007363)) (lf 3359091))) (node (node (node (lf 1122313) (lf 1035913683047612444) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 8634112153373526245428) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920055308) (lf 7969732104954111623176) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023651) (lf 7969786166841337839658) (lf 2023651) (lf 2023651))) (node (node (lf 10805715085) (lf 85770363469852) (lf 10805715085) (lf 10805715085)) (node (lf 11363446580124630417428) (lf 900822186498523194) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 48933972254741) (lf 7231844329804901122060) (lf 48933972254741) (lf 48933972254741)) (lf 3195163)) (node (node (lf 120409073901723) (lf 981901273039798312) (lf 120409073901723) (lf 120409073901723)) (node (lf 864796144299262110) (lf 981894678385999944) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1558295504352788506) (lf 7969741118750436147220) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244369)) (node (node (lf 12013887651) (lf 981879285223211052) (lf 12013887651) (lf 12013887651)) (node (lf 127008023109831) (lf 8486529212276024311894) (lf 127008023109831) (lf 127008023109831)) (node (lf 56631493189671) (lf 7969903254934091546656) (lf 56631493189671) (lf 56631493189671)) (lf 85764591550471))) (node (node (node (lf 1269899) (lf 8633886960198017777692) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 1026926274868150326) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 7231952413996934955016) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 7305766438277950718008) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269907) (lf 918833285130780712) (lf 1269907) (lf 1269907)) (node (lf 1515577) (lf 7527172407557188288576) (lf 1515577) (lf 1515577)) (node (lf 12618104422856315822162) (lf 8781397853597086302220) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3457321)) (node (node (lf 10805813403) (lf 125351037239336) (lf 10805813403) (lf 10805813403)) (node (lf 5033730115) (lf 963882476886474828) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701915) (lf 7969849205141493235732) (lf 69825498701915) (lf 69825498701915)) (lf 3440987)) (node (node (lf 125906229436549) (lf 1035926877187260468) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852041) (lf 1117018059967332448) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870067985174806694) (lf 7010555471708161441828) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 918833285130780683)))) (node (node (node (node (lf 1204363) (lf 981896874993221643) (lf 1204363) (lf 1204363)) (node (lf 31339370061863) (lf 9150503893848021368884) (lf 31339370061863) (lf 31339370061863)) (node (lf 14027399305) (lf 7969624018563054534664) (lf 14027399305) (lf 14027399305)) (node (lf 131407411765419) (lf 8191246171619522560036) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647185) (lf 864776898818342940) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 1035944469373550646) (lf 1450033) (lf 1450033)) (node (lf 12396576851988690042896) (lf 8781623031379431981064) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 794689) (lf 7969885257028256448574) (lf 794689) (lf 794689))) (node (node (lf 954862087049461892) (lf 8456159272) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12886417588) (lf 1035933474257371200) (lf 12886417588) (lf 12886417588)) (node (lf 53332287348809) (lf 6051252713483388846100) (lf 53332287348809) (lf 53332287348809)) (lf 3359035)) (node (node (lf 12819095707) (lf 900814488306368556) (lf 12819095707) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 8486466160781729382484) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510288977) (lf 7969786158045244817434) (lf 6510288977) (lf 6510288977)) (lf 3457383))) (node (node (node (lf 11074084997) (lf 126452293746699) (lf 11074084997) (lf 11074084997)) (node (lf 102815948431523) (lf 8412697181293080428596) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634058124478226456714) (lf 6125039683181291503624) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1076488969238724782) (lf 8191183122324250886182) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1187857) (lf 9150539909450900865052) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 126452293746742) (lf 3691421747) (lf 3691421747)) (node (lf 6107586579) (lf 6051225687487578062860) (lf 6107586579) (lf 6107586579)) (node (lf 3260685) (lf 8781623070961850581072) (lf 3260685) (lf 3260685))) (node (node (lf 1261056277933719572) (lf 963880277192015912) (lf 1261056277933719572) (lf 1261056277933719572)) (node (lf 102816283967642) (lf 8486457146985404858440) (lf 102816283967642) (lf 102816283967642)) (node (lf 136903762043093) (lf 7305649324896429572116) (lf 136903762043093) (lf 136903762043093)) (lf 3195211)) (node (node (lf 1335331) (lf 918828888426643500) (lf 1335331) (lf 1335331)) (node (lf 8412670172895966150788) (lf 1053958869493825620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8634112179769926238370) (lf 7453313356075991760928) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3506547))) (node (node (node (lf 79791760605864921497911300) (lf 774704901438930972) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1351104630041640972) (lf 1116991672091082804) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13758980293) (lf 7010510420318724866056) (lf 13758980293) (lf 13758980293)) (node (lf 1859763) (lf 7010591507102250238000) (lf 1859763) (lf 1859763))) (node (node (lf 11879456905) (lf 1116978477951549468) (lf 11879456905) (lf 11879456905)) (node (lf 101716973740181) (lf 918836587021303866) (lf 101716973740181) (lf 101716973740181)) (node (lf 1531272257522401300) (lf 6125057699778824273932) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3326235)) (node (node (lf 8043618172539944263818) (lf 1117009263874179112) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356162593) (lf 1117002666804510792) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245066955) (lf 7969759133148945661972) (lf 122610245066955) (lf 122610245066955)) (lf 3391829)) (node (node (lf 29140078370853) (lf 1116987273641721900) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575865450695) (lf 1117010363788755030) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 13208400238163494748198) (lf 8781623044573571514400) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 900805692213133323))) (node (node (node (lf 42334217805837) (lf 864776894657511452) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 954873077803057206) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 7969822176946659196936) (lf 6375989319) (lf 6375989319)) (node (lf 16577781975) (lf 7305793459875714990136) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 98962489376808) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136309) (lf 8633977051981774651456) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610110881991) (lf 7969786150348663422988) (lf 122610110881991) (lf 122610110881991)) (lf 3440941)) (node (node (lf 10805813397) (lf 8456503336) (lf 10805813397) (lf 10805813397)) (node (lf 13356277955) (lf 9150566957436944203852) (lf 13356277955) (lf 13356277955)) (node (lf 105784551419033653416149022) (lf 8781532965983954173972) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162463)) (node (node (lf 1026919682161262724) (lf 837768495193604148) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912455614661) (lf 126452293746784) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892553) (lf 7010591500505180471332) (lf 1892553) (lf 1892553)) (lf 98965375418420))))) (node (node (node (node (node (lf 548871) (lf 119852807667723) (lf 548871) (lf 548871)) (node (lf 56628540137507) (lf 7822320306140008218676) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912455614601) (lf 1053967665586847844) (lf 114912455614601) (lf 114912455614601)) (node (lf 2040009) (lf 7969822192339821985828) (lf 2040009) (lf 2040009))) (node (node (lf 95117487743109) (lf 85768349859868) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702699) (lf 1117002666804314166) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 7969849198544423469064) (lf 14966989007) (lf 14966989007)) (node (lf 16711884985) (lf 8781532985775163473976) (lf 16711884985) (lf 16711884985))) (node (node (lf 3556941829) (lf 102258474139688) (lf 3556941829) (lf 3556941829)) (node (lf 35737953542185) (lf 8633995066380284166208) (lf 35737953542185) (lf 35737953542185)) (node (lf 122609976631495) (lf 7969822179145682452492) (lf 122609976631495) (lf 122609976631495)) (lf 3260721)) (node (node (lf 2214846491) (lf 128651317035048) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 1117004865827766348) (lf 14161600707) (lf 14161600707)) (node (lf 122610177982670) (lf 6051252716781923729434) (lf 122610177982670) (lf 122610177982670)) (lf 3440993))) (node (node (node (lf 1597603) (lf 116556688949259) (lf 1597603) (lf 1597603)) (node (lf 31338833158153) (lf 8412670159695316156468) (lf 31338833158153) (lf 31338833158153)) (node (lf 99739700883462732043010058) (lf 6493920521460625080328) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129207784521898) (lf 6789167522324991524902) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 81605370723245044590002182) (lf 900805695837372444) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 1035945568885194806) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448521) (lf 6272559594774731063308) (lf 14027448521) (lf 14027448521)) (node (lf 3318163) (lf 7674737355146901635140) (lf 3318163) (lf 3318163))) (node (node (lf 14362591378) (lf 1116994970222805032) (lf 14362591378) (lf 14362591378)) (node (lf 1531963) (lf 1035933475868033088) (lf 1531963) (lf 1531963)) (node (lf 53332287332425) (lf 7231844334202947633172) (lf 53332287332425) (lf 53332287332425)) (lf 3227973)) (node (node (lf 1318945) (lf 94566456148012) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 1026937269984690260) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181475939) (lf 6493992592248802672672) (lf 7181475939) (lf 7181475939)) (lf 3506539))) (node (node (node (lf 11074183301) (lf 85765531172892) (lf 11074183301) (lf 11074183301)) (node (lf 6862972516324592599178) (lf 1053941275965521972) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 6125057697579801018376) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 7969876236634862157862) (lf 974947) (lf 974947))) (node (node (lf 2214731785) (lf 963856090620674076) (lf 2214731785) (lf 2214731785)) (node (lf 12148170899) (lf 7822284280641524072506) (lf 12148170899) (lf 12148170899)) (node (lf 14698602707) (lf 7674539165976971395084) (lf 14698602707) (lf 14698602707)) (lf 3244303)) (node (node (lf 50031738724379) (lf 954875276826345512) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956087) (lf 8412679177889687191624) (lf 69823350956087) (lf 69823350956087)) (node (lf 136354006221000) (lf 6494001592850987663380) (lf 136354006221000) (lf 136354006221000)) (lf 3391821)) (node (node (lf 11208532131) (lf 9150539918246993887276) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 9150566962934502342742) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603336999258325028) (lf 8191210140623480274976) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424633))) (node (node (node (lf 13422952585) (lf 774704906270769180) (lf 13422952585) (lf 13422952585)) (node (lf 97318390243469) (lf 1026922976333217846) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432077) (lf 8191102041038283653128) (lf 14027432077) (lf 14027432077)) (node (lf 8121147495) (lf 7305793455477668479024) (lf 8121147495) (lf 8121147495))) (node (node (lf 7674638256168252833928) (lf 94564442800168) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 99517749035156) (lf 1116994970223116346) (lf 99517749035156) (lf 99517749035156)) (node (lf 14564368533) (lf 7674584201973245181964) (lf 14564368533) (lf 14564368533)) (lf 3195173)) (node (node (lf 18143888236557) (lf 1035945568885194792) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115624272048) (lf 1035937873914544200) (lf 106115624272048) (lf 106115624272048)) (node (lf 1794205) (lf 7231952420594004721684) (lf 1794205) (lf 1794205)) (lf 3359063)) (node (node (lf 88253503491431971867082756) (lf 1053936879261270060) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 40136939708425) (lf 119855223930970) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 7969741127546529169444) (lf 16040911047) (lf 16040911047)) (lf 85768349646859)))) (node (node (node (node (lf 548883) (lf 105559559241739) (lf 548883) (lf 548883)) (node (lf 126455515504802) (lf 8486403092794760036404) (lf 126455515504802) (lf 126455515504802)) (node (lf 119311039013061) (lf 1117021358905032810) (lf 119311039013061) (lf 119311039013061)) (node (lf 1630363545429098570) (lf 7453367401470543560740) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112711552966797) (lf 85770363125788) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452199) (lf 112156629106742) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 7969876220142187741192) (lf 16040714443) (lf 16040714443)) (node (lf 8523604031) (lf 8191246182614638837816) (lf 8523604031) (lf 8523604031))) (node (node (lf 117110136283283) (lf 116553870131240) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279119913) (lf 963875879816708160) (lf 66524279119913) (lf 66524279119913)) (node (lf 16577650887) (lf 6051225691885624573972) (lf 16577650887) (lf 16577650887)) (lf 3424565)) (node (node (lf 6375596059) (lf 7822230229749414133804) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 1026932873683042380) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1004422578034032798) (lf 7231844337501482516506) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3424613))) (node (node (node (lf 4630585349) (lf 119853210615819) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 954862085505450036) (lf 1400875) (lf 1400875)) (node (lf 129206509478091) (lf 7674512142180183867400) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826438291503) (lf 7969786164642314584102) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695889) (lf 918820094346887196) (lf 1695889) (lf 1695889)) (node (lf 12953460911) (lf 119855223881782) (lf 12953460911) (lf 12953460911)) (node (lf 14027399313) (lf 7231790286609372577804) (lf 14027399313) (lf 14027399313)) (node (lf 3211529) (lf 8191327254005001420868) (lf 3211529) (lf 3211529))) (node (node (lf 2214764553) (lf 105559559241768) (lf 2214764553) (lf 2214764553)) (node (lf 1414162721943142426) (lf 918844281589432392) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 5973385289) (lf 8191075026037589147668) (lf 5973385289) (lf 5973385289)) (lf 3227975)) (node (node (lf 6510092321) (lf 864785694911365164) (lf 6510092321) (lf 6510092321)) (node (lf 125908377247941) (lf 116556689047636) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 7969741125347505913888) (lf 15369789635) (lf 15369789635)) (lf 3309935))) (node (node (node (lf 73735) (lf 981870486713860124) (lf 73735) (lf 73735)) (node (lf 8633913991695749628042) (lf 8634103146174271488052) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12248998395249496195084) (lf 7231862342004387381256) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 811059) (lf 7969930279830390702118) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 1035913683048071196) (lf 5436088337) (lf 5436088337)) (node (lf 1482805) (lf 8486367067296275890234) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 6493974566855176880140) (lf 14698569875) (lf 14698569875)) (lf 3408153)) (node (node (lf 102815008792731) (lf 1117004865827602472) (lf 102815008792731) (lf 102815008792731)) (node (lf 864796144299262110) (lf 963880279876485192) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1558297154224275530) (lf 7305658332095684329492) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3539277)) (node (node (lf 11476983971) (lf 963864886713696300) (lf 11476983971) (lf 11476983971)) (node (lf 127008023060679) (lf 1053959967663194198) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369543845) (lf 7674737335355692335136) (lf 15369543845) (lf 15369543845)) (lf 3219847))) (node (node (node (lf 352267) (lf 810733701276532764) (lf 352267) (lf 352267)) (node (lf 95119165653132) (lf 954868679756480566) (lf 95119165653132) (lf 95119165653132)) (node (lf 5436465227) (lf 7305703361494888349704) (lf 5436465227) (lf 5436465227)) (node (lf 8523800663) (lf 7969930285327948841008) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094675) (lf 94566456066088) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544570728498) (lf 1035930177333149754) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 1761367) (lf 6789149493632830849036) (lf 1761367) (lf 1761367)) (lf 3309863)) (node (node (lf 1279039888305635348) (lf 1053962166686400552) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115221553312) (lf 8486457149184428113996) (lf 106115221553312) (lf 106115221553312)) (node (lf 119860996178076) (lf 7231979442191768993812) (lf 119860996178076) (lf 119860996178076)) (lf 3539287)) (node (node (lf 99517413499013) (lf 963869282075590708) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852101) (lf 1117012562812010586) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407143526599) (lf 7231889378995314442276) (lf 131407143526599) (lf 131407143526599)) (lf 6442778635)))) (node (node (node (node (lf 1204357) (lf 981894675969933323) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 918833286473154612) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490495625) (lf 6051162634893771505672) (lf 13490495625) (lf 13490495625)) (node (lf 13355938164155175485482) (lf 8781532974780047196196) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7527046286980976582794) (lf 864776896805077020) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452263) (lf 981901273039798326) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 7969903241739952013320) (lf 1712209) (lf 1712209)) (node (lf 1040449) (lf 8191327247407931654200) (lf 1040449) (lf 1040449))) (node (node (lf 810733704834072708) (lf 125351036895272) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120705081) (lf 9150566950839874437184) (lf 8120705081) (lf 8120705081)) (node (lf 48934106603593) (lf 7305604288900155785236) (lf 48934106603593) (lf 48934106603593)) (lf 3359031)) (node (node (lf 12819112095) (lf 810742499382820908) (lf 12819112095) (lf 12819112095)) (node (lf 55531042054213) (lf 1117004866230616140) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338129) (lf 7969732114849716273178) (lf 6510338129) (lf 6510338129)) (lf 3359079))) (node (node (node (lf 4630683653) (lf 8456503303) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 8486466143189543338036) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314768067) (lf 6789095448238279049224) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943847) (lf 7453313359374526644262) (lf 16040943847) (lf 16040943847))) (node (node (lf 1695903) (lf 8412670146501176623132) (lf 1695903) (lf 1695903)) (node (lf 12953460881) (lf 136347495694390) (lf 12953460881) (lf 12953460881)) (node (lf 6107603027) (lf 7969660049559096819724) (lf 6107603027) (lf 6107603027)) (node (lf 3178765) (lf 8191291228506517274698) (lf 3178765) (lf 3178765))) (node (node (lf 3825475593) (lf 105561572507688) (lf 3825475593) (lf 3825475593)) (node (lf 104466155454634) (lf 918844283602698312) (lf 104466155454634) (lf 104466155454634)) (node (lf 8120967257) (lf 6789140490831622602772) (lf 8120967257) (lf 8120967257)) (lf 3457353)) (node (node (lf 105563922088092) (lf 8633977040986658373676) (lf 105563922088092) (lf 105563922088092)) (node (lf 7822338331541218279556) (lf 9150621005030519259220) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007331) (lf 7010591498306157215776) (lf 15504007331) (lf 15504007331)) (lf 3391859))) (node (node (node (lf 2751602697) (lf 1116978477548240924) (lf 2751602697) (lf 2751602697)) (node (lf 24741897609229) (lf 1035926878798266420) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 8191093033839028895752) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 8781505956480817807402) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 1026906485403975708) (lf 11879456909) (lf 11879456909)) (node (lf 1387137825643986964) (lf 8486403096093294919738) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522516036) (lf 7305631306099873546252) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3244315)) (node (node (lf 120409073868947) (lf 116554675683368) (lf 120409073868947) (lf 120409073868947)) (node (lf 105565935485086) (lf 1026930672914923592) (lf 105565935485086) (lf 105565935485086)) (node (lf 14967070875) (lf 8191102047635353419796) (lf 14967070875) (lf 14967070875)) (lf 3293521)) (node (node (lf 15235113123) (lf 1026915279752134700) (lf 15235113123) (lf 15235113123)) (node (lf 963883583378350274) (lf 1026938371241181270) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 61029808136231) (lf 8191264183819008819232) (lf 61029808136231) (lf 61029808136231)) (lf 85764591550475))) (node (node (node (lf 1400971) (lf 9150395794262824747036) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 1035933474257109046) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 7305739390291907379208) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 7674701319752812838968) (lf 7986667575) (lf 7986667575))) (node (node (lf 1466515) (lf 954862082686615592) (lf 1466515) (lf 1466515)) (node (lf 35737953558581) (lf 7896107289032050409536) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104419557713788998) (lf 7010528436916257636364) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3195179)) (node (node (lf 10537361557) (lf 126450683084840) (lf 10537361557) (lf 10537361557)) (node (lf 5570601027) (lf 8486466156383682871372) (lf 5570601027) (lf 5570601027)) (node (lf 69825498701911) (lf 8191210134026410508308) (lf 69825498701911) (lf 69825498701911)) (lf 3473755)) (node (node (lf 810742502000967812) (lf 1116991671687888948) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12101460473106039095364) (lf 125352782102624) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1892581) (lf 7231916400593078714404) (lf 1892581) (lf 1892581)) (lf 954862082686615563)))) (node (node (node (node (lf 1335435) (lf 1117004867103031372) (lf 1335435) (lf 1335435)) (node (lf 26940786663433) (lf 918833288486420532) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564270217) (lf 5682263782215928414216) (lf 14564270217) (lf 14564270217)) (node (lf 129207851638955) (lf 7969903257133114802212) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385035) (lf 7822320292945868685340) (lf 385035) (lf 385035)) (node (lf 26941189365801) (lf 1117009263874179126) (lf 26941189365801) (lf 26941189365801)) (node (lf 12396644407632502292496) (lf 5682263784414951669772) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3162371) (lf 7969930293024530235454) (lf 3162371) (lf 3162371))) (node (node (lf 7822230220957683957892) (lf 864793387331960872) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136352328261812) (lf 1053947873035288640) (lf 136352328261812) (lf 136352328261812)) (node (lf 6510288983) (lf 6125039689778361270292) (lf 6510288983) (lf 6510288983)) (lf 3350935)) (node (node (lf 14966579355) (lf 963864884029079596) (lf 14966579355) (lf 14966579355)) (node (lf 97926681079912863791333380) (lf 9150548947436481200212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332287299617) (lf 7231952423892539605018) (lf 53332287299617) (lf 53332287299617)) (lf 3359083))) (node (node (node (lf 13221568645) (lf 136347898544139) (lf 13221568645) (lf 13221568645)) (node (lf 129204227498147) (lf 8486484157588052852788) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058123378647646346) (lf 6493974564656153624584) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1958097) (lf 8781478932684030279718) (lf 1958097) (lf 1958097))) (node (node (lf 1140957193) (lf 954848891365916700) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 1117021358502264886) (lf 3959857203) (lf 3959857203)) (node (lf 14430150867) (lf 6125012663782550487052) (lf 14430150867) (lf 14430150867)) (node (lf 3293453) (lf 8781650092559614853200) (lf 3293453) (lf 3293453))) (node (node (lf 1261056277933621256) (lf 109957605818408) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 855786745484361882) (lf 9150539933640156676168) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136903762043081) (lf 7453223277486374420500) (lf 136903762043081) (lf 136903762043081)) (lf 3244363)) (node (node (lf 2617548835) (lf 8633995055385167888428) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167501956) (lf 1117009264277127252) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1876069) (lf 7674674284960909033504) (lf 1876069) (lf 1876069)) (lf 3539315))) (node (node (node (lf 9664798852) (lf 7822194192156302082076) (lf 9664798852) (lf 9664798852)) (node (lf 1351106279510409228) (lf 900822184887795766) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 112713566560397) (lf 7231871349203642138632) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 7305739412282139934768) (lf 1728691) (lf 1728691))) (node (node (lf 14026940553) (lf 810742494416699432) (lf 14026940553) (lf 14026940553)) (node (lf 99517816152213) (lf 954865384040333370) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564368595) (lf 6789140486433576091660) (lf 14564368595) (lf 14564368595)) (lf 3440925)) (node (node (lf 8043618171440365453450) (lf 116556688949288) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691389105) (lf 109959619280968) (lf 106115691389105) (lf 106115691389105)) (node (lf 122610245001371) (lf 7231916391796985692180) (lf 122610245001371) (lf 122610245001371)) (lf 3424597)) (node (node (lf 55528357437477) (lf 94566456492076) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035945575865442498) (lf 1026940568519573594) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911075) (lf 6494001601647080685604) (lf 16040911075) (lf 16040911075)) (lf 918820090991050763))) (node (node (node (lf 80999653353768227677749252) (lf 900805692213346332) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 963880277192015926) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 8191183105831576469512) (lf 7449731143) (lf 7449731143)) (node (lf 136356019618006) (lf 7453367412465659838520) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 1220629) (lf 1026919677798285352) (lf 1220629) (lf 1220629)) (node (lf 4362543159) (lf 900825487046672448) (lf 4362543159) (lf 4362543159)) (node (lf 14967054551) (lf 7010591487311040937996) (lf 14967054551) (lf 14967054551)) (lf 3457325)) (node (node (lf 10805813389) (lf 1117018059967332392) (lf 10805813389) (lf 10805813389)) (node (lf 13624713411) (lf 981896877409255500) (lf 13624713411) (lf 13624713411)) (node (lf 105785658228184424664121374) (lf 7969885233938512265236) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3277151)) (node (node (lf 8412526040113556504708) (lf 864790090944610356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502125765) (lf 1117021358502264928) (lf 119310502125765) (lf 119310502125765)) (node (lf 16711999689) (lf 7231952429390097743908) (lf 16711999689) (lf 16711999689)) (lf 1026919677798285323))))))
set_option maxRecDepth 524288 in
private def p28378 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cde3d987368f231ecc3c846a58fa61a923cfc7d30f3d1e5e3e987968e3f1c7c3d847838e3e1e0a3acc71f0eb11ca638f87288f031e043d7477f8f5a1dfa392c7cf0e491b9e3e786e68ca71efc32947bb8f7a194a3dac7bb0ca51a963da865280271a9400946a38d46004a0e9c67b03a51c8e03b87229dff011c77f443980f210e204cc073013102560398094887701e421d443f80f210fa127c077049d091e03b8246849301dc124424b80ee092a126c0770499024e0398092812301cc048409780e6025a07ec07501f9056e03a815a82b301d40ac415f80ea057a775c3851dd53b7601e8edc9dbf037c76f4ee1807e3b827b9c2991ee53fc60ca8f489fdf16e401446ff8f661bfa7f6c21f06b91b660ca8124829301bc0c683290db205227ecc1951fb13e3e0368f8e9fd7035476a4f8f829a1b6611b8f8f0db11d0e38f87429fd301ac0618259006601fa7f3c19501753f965f3869716251bde37b82369fc70a4c31e4fe1807a018a364c6951139029e36480a69e9700e47a54fdf807a3b8a782c03d1e093f76072848701753f6e2068062912321ec1a388909fb3049400b8ee280d300fc0344f5587d61272395c5e9041d1ab639586ac8d87029c7aa86c29faf13bc2c74fd58f6e1e627e9c7510b2e12827e8c3791f6d3f360728fcc9f9f1cb439ec7cf0e793f3603b8287017510f603c843c9f97013c05386c30f9a1ab402e80031e853f2615a80ba9f8f03840da45838d22160a220c07908813f161f8849a9f87125c3224fc18056020a7dec46f009e0de47de4fbf809e3ef61f583c68d8f1b1c0534fbb8d4e01fa7dcc0d904e11b1e36386b100b91b3636680a69f6f18342164f9b8b323e6a7dac6c3014d3d0e7a1820a8f6f1f443db86529f670d144834fb185660daa1aec35d05513ebe05a8f369f5b166425046fb8f021bea7abc0771ead3e762cc8f9c9f57068c27f81268e4f1f043934fa983fa3e9e0e4826c9f4b104c1db47338e3e1cca7d1c693114d3cae7958f7a8d4f1a9c0534fa1808609947cfc1c903ed1b1636280a69ea30ca40538f5102913b660538ed909353e762398f9b814e128476cced90d853e660768f349f2f1ac435d4233865208ca7cac69916bd3e4e25c85730aa13e462b98bf69f1f1eb437c4f8d8bee07f27aec7590e3e1b02515c6fb0f021afa45dc07301ae099c7ae4875917628ac08288749177040c08488ba9f170a2410646f58f661bd27bbcf77181d3e260558f629f0f0a2479b4f858d2a291a3b9c7d10ee53e0e34e8c008f8f1f243e346cb8d96029a3aec7d10eb93e0634a89789eff0afc169432d857e0cb27bec0dd1ec53dee15f82d09ef306741ac4f778d3230027bac69b181d3dce24480ba9ee312542c54f6f90ce1a4c4324f4f85c207da37bc0a71e9e1bda781c03d1e053db606f8f6b883a019a376c7c10dd91ac63e086b08e3b1f4c38e4f6981c606e27b3c0b706b12ca6594869316551ae63e786b89e833d041524f478ca63d1c3c54f5d80860242377c7cf0ded1ba60c38167014e0204353c6c30f9a1ada350c6e90dde1a8435386ad0e623d727b2c6c7014d3d767ae805c8e5f1f043974edf807a3b7a7b1c03b00bd018601d80609ec301e424180ba9ebf029c36582a70e131a9c3844f5d800a0f1a7adc29504193d663d686d88dab1f3c36a4f578392093a7aac6a10ea21272395c7cd0e553d4e0538f518daa3d3e3e786c482bb01d40ae4f4d81560ae27a5c0d300bd3d2607681249e8f1f4c3da420180ee0802774c0791dd13d1635386ee8f431f443d04f438dde029c35386ca84030a4412541f983f200641004415882a01920b0c07501ea05827a0c0a70e061f343614f3f91da1a4c4774f3d81563cee05683589e730a5479bc1c704193cd60d081249e670a54798c1c7041d3cbe34989ba8e37006c01381f686a701d40b0435186a602d41a846ab8d561c6a792cf250e39074e29e868883a307440e986609e5b051c0b74f2b8f8a1c363e8870c9e5319cc1e184f29e4f3bb401447178fa61c5a792c7d30e153c8e25b84d88f731ee43294f21895a19123afc6df0da31f243af46a98d521b4278fc75b0ee31f4c3b84f1d8eb61d9e3e987669e37040c1694f1986720cec16482489e2f0b4c78ac6df0e1f1f243874f1386d63c4615b82af01753c3e01180250b793c3633b851f09e91c8e14882468d3f12dc25e839d00261c8c3e6869e9e17145c25a84d69e13005c01283b69a17342c12c8e688397072c0e4833c9e0f0ce419e807703920a441244f0581ba017a781c41f00c93c060db81b5032e0d9a77fc2df01e2045a76bc3851dad3bf603c848b070a110277dc5e10cc13be608b802303f93bde05780b70369018606d80609deb0f64779c5e10bd61982778c2c305c53bbe05980289ddb072c0e686609dd7122c1eb4ee9891a1102773c49501753b960ca81b49dc7036c02f4ee181b61054030477d8f9a1df20ddc0ed023106de0dd80ab036d3b7e20e80629dbb03740314edb882e018a76cc7cd0ea13b5e03c848b08713b560cc81b488af01e41bf84569da712141fe858986fa0f622c3c589016e161a768c4870b15101e242840707b1115e22b848308713b3e0fa81ed00513b363e2878d8fa21e32765c4250aa903f607e815a9d93130c26280289d8f073c14782149d8b15cc25c854e9d87147424c83c307ed) (q (ReplayFast.packedGroup 6 0x414513512380760192327c39709ba1d843b287910e2a171c32782d4a2430e5c88fc5a70b811926324864b21c144761ca85c0a163065c858511b8b4a170422691198e9a1e4a88bc2c7021e0b9a88ac5750a9d444e2d3878b0f3e183a047c08f04d944460228098a21f316c71983e71c6944362d3910b8b86422e8458794a21301cc03b81f104dd441e08290e4a20b077c2e451038c860dba7eac2051fa9440629f8d12a1ff181c2a150fd8f7643ee3b184d6a1f31d8c3dd50f78b8643d63c887109e370af478d50f3857a0b4a878cd1d02ce328a6fac35906d533ee12b825319f5338667082551be943be212860ea1db169c1188610a1d710942a750e98a563c8a873c40507b10bbe33b82eea1cb12d428d84d8a1c712dc295810921c3136486fc2d321bb1c543b24f5580e6007400a80751eaa060a86dc07300ee09ba81ac0b1206943662ef8660a1af1e442e04d8d83be425a692c5a70b85334e0398077056609b2660ccc121ae34940b48cd2998333046c64d138cf61a22663c16b02ca331a660cd1302d6330286bc16502ce32b266dc16919b543560228094927725644a38395127507560ea81d70cc140e61be9038a1a7175c1e450d18876159422050cf80e211e439d4eaf8186033460a4dd78b2216026e6cdd70b22167c6e64dd79d5e16646e54dd59bae3ae42cc8dd49baf16442cf8dd6a19b06741998158a1970384864c1970175431e07081990175431674183f11d25430e24983dca1830a1c3108248a17f0a1c13090bd8392091a85dc5a70b8d42e685880bb00ea0cf285bc447088a32ba179c0e301aa32d2175c2eb0c960bca85ac54d084d42ce023811c8d7b3d6435e8080a16301dc14880baa15f188c77e50ad81f60d4a855c04b005142a6158808b04d908d613a81c104a608d2853c19b01ea04b2852c4fd214712441ee483d891620f2850c3330e45427e06b8094a13b05f41b4509b82fe09b284cc28b06b1425e2d285c2a12b12d428a84d8a1271e5c3c541218f1a170a08dc121002e046a848c29106ad20f61c283d8906320f434a8830877f1e243d143b5876a006c1df508f81b20252846c04508be0dfc1db508b8e2a0b42844c65d0ba1421e3a58452a10b0b0c19e50838eba1e342e0864d09ad420616182e6a0ff12fc27643af875e174283ec241067941ee2d686208aa715d42a9507980da01c47bc9077896e1dd436884d886ab0a441aa50758e4a1d4a839c5b10b5e00a27e4c2ad1f9141c61208622a0df090419b506d8e961dda835c2b30c8941a615f832ea0cf072412450658f8e1e8a831c5a70c293de625b85548e630a441998f788dc311443a586e080130144398872f1e8a3d94004820aa0c301cc06a80baa0bf005c0fb43ff86fa0ffc1eb4fd59faa176a82ec0450125416e35c872c8d5b0f1c356805ca0b305ac03f50578b661882733d0571cd60fcc733505787ce0fb473450558072024a829c19b01ea0562828c0dd1db700fc76d504f83360492826c5cf0ac60ef2825c1f903f60b141725049818a00d422580829ed703747b55043832a410a20dc41b00cd3fbe2dd8fee8be3009407880f307be17be2f785f10cc1411e2de8660a08b02d40dc504386c606e21c3c389070e1982820c06f04fe1bdc36680110e660f127a8c06f04fe3d4237bc06f04fe0ca437b503f88ce05fc049503d890a0f627e8c0d71fa140ee1938358a07310041ec503788e61cea81ac01d024940ce0d080baa063008c08b4fd19176099c0218fd0a05f068c092502d9e6a005c02f434f83420a2c1af834ea0570a3415c5029817212c2805c0412015409e1a680ba9dcf069477350258b3e126a811c3730789408631c80ba9ee706847b9501f824e00941eb501d87020eea773c2991dcd406e2d68626a0333aec2408eb8a02f1734330501588960202809c0df00bd404601381fca01f12141eb500d890a12c2805c0d90302119c04950098c0207e2803c027077140162b48548a0073bb40fd5001804607fa7ffc1cb03ed3ff63c086329ff713fc0954ff981560d627fbc6b100b93fd624985889fe7065c1b081b89fa315b404a4fc586fa10041dd4fc18ea2126a7dfc5cf07751ace06c846501290a9615286b29f6f038c0da438187060e043304fb5831e1cea7d6c7170e151f460b487d09eab15ac08e4f4f881a3f827a1c0e309613c06281840907b90a9638482a49df304742b581168fa702542b680908fa303ac0a446e980a23d0a34fc0c10dd112ee25d869e8f9f03447aa46a180a61a820a4c27f029108ce03782328f9b032c7e247c988e63eb21aec27906b91f060388fb68f7f01c47e845838902160a3dec56d1e011ee62b58f008f67011c77c47b188e23efa3d7c06b1f811eb60238f4e80bb013c02e408380d6020a11ac06f0469052e036814a829b01b40a643c780a60f1a03fc06b00fd10a60388428878b014c1e243cb80a60f2a1e4c0530791082e028820a884f01c4213442b80e210aa040c06b010102160358084846f01bc11b442d80e210b23cdc7c90f711e3e3e4879a8ed71f243b547898f921e3a3a3c7d10e8d1a8e3e086a28e771f347da47218f9a1cea38ac7210e291c0639087008dcb1c8437246d38e421b4a3bcc7890ef11db63c4876c8ec71e243b1474d8f121d3239cc7890e711b8e3c486e28f4b1ecc3d2479d8f661e723a5c7b30e95) (ReplayFast.packedGroup 6 0x18543d186d109b2145c3038b5e8c2f2c3c25a8d2f16462c4c2bd854f0eee1e942fd8617163934be34a889d1632042c78f4613823606dc92585130a7e184c34b869d02122d7c46a81a91a4e34a41f18d2a8c2706dc6978b231626042425b84d90ec21d6c3d287710c264936345854ea49719ec18e86889a5f1a5444e8109035634bc2cb8d2aa47702d405b923aa493009400d811ca48f006c0fe44ab895602ea922c67b0a21485e2d4866d242d490e26d92418ec61e4a91fc48f052648ea91ed23d01720a1c22c9202a47b093c0eb81c908ba174291dc24f004e110291cc65b0caa144291bc19b01ea056a91ac7c50e1a1d74169865109b13c7e7628f1f212946660a18338a0ef466426c478f8a4e41dc88a45d98f461b443c784db09b20f942ec52338d0e3102918c67b0a7e1442917c0250249445625b9114a45b00a4165922b899619821dfc5a7077e4482914c4b71ef23c7c26b52278b4e0efc2e052258af62f327eac66d0c563f52911c0d10d8543168628c7ca4430acc90f8441003611841388459056608f490181fca43f129490ec48f0c89486e1588270a40b28bc34a8a2496372c6c34b869d17ed2c6e5928695163547ce8f992050d2e292a792d0691e4a3dea1dfc3bf0c2948660e48fc904e1485e9068616a42b485434b869d175d485658586951619185e2d4862b0c2d2c3e5888695161d3e0e0e485d093ff4814525869713fd3c2e1cb8f0a96572cac34b8f8296572cac58f521385ee43ca595c6951655484617e90f2a41f0ec40f985d0a41b1e6c3d1520b97ee1a4c5fa520995d21a4c5735207a3321372902c69d0d2a280a28ac5270a5214545a652038c8a0a4c2fb863ca40307240fe51ff975a1a4c5d751fd91a647ee34988d4a3f329248fbc693149547d66968d830b3236128f9ca010d26280a7fbc0cb1fed4136025904c9ea306347a846f7831a1bda67dc0db00cd338667d8ce0a26b01ac89a511b872a446a6ebc4731bad17c624985f08f9f11d43e751b3832646ca821c0e12085466e019919a9be708846f951f185124542898c18f226144a618b9128a1a711fc8695015818a4052865c28b219547be0cc858ca0b300c482c423384fe08ca3e4c0cf0f910d76066835c8f8311ec3e047bf88ee1efa2c1c1910b0546de23791b690e3067c43851ed833e46928cfc031233d47ae0ca8126a29703d48a54eaf81923aba827c0f5209d40fe06a903ea05b037481647af817e1eba8f4c2c3066d46b62f191aca3cf477c04a91e58032006c8f1c249017210ea8f0c5d70005477e05680af0492009c21d474f84ba1d3c22951dd86660daa3a7c7010e9d476e0f1825ca3b3042487251d78f12170a8eac2890425474e0ef822d212e47463c686f2a39f008c00b81fca2df005c012916ea39b071c10851cb8192000a8e4c2c306711a8606c80968007000c35051c7892a06942c54d95808e047a66dc39b217533266648cdb1b29471619e82611e0d24e61cd839712712e465db839b172141560699054a38700ec0dd51c18b9e46fe0e481faa37b016c4c451bb8b6e00a28dcc37d201d46de1ba8445084d46d619e83589bf3179c89e4de59bca087c6fc518381b6454a438c48d2305218e07a8f349087210c438885b03c2218a438c1dd03be21c2421c84310a6078c42251b382ea06d28d8c1a106ad46be120826aa35b195432d81d10512083a8a3c045012141d61f7844b006a0314238837320ea451c396872f0e4a1d541ce852b093541d61f7844b006a031428d851f073a41d424d51ab8a36147c2928baca35303748a951458bae45128d3c4b709ad453e0df914ea34b157c0ad51a383ee17428d0c4d10cc133260b58165199137e610d8df8a33f05ac0608080a33b1f2c341519b84b2020a8ccc7650e2a0b628cbd19718ee0fcc73e519787da0f9463a519587d6360a8c9c3eb1d2546461fa8e8aa31f070c374518d83c6462e16c9189a1ea1722373c6e70e09453e10b914ea30f1a0c35287c2a30b070c0a451838abe162a8c0c4e70a911a7e036869ea2ff45fc10d82251c9e190c717517f9bce388410f86431bf5364638682d899af0f9c7404cc5998a36440b48cd6998b05ac0b28cc4a2fb05f40da4c3586f2109a60fc56d02b530566098c211822059c60f4c13982630540b48c34982705ac0b28c12a2f7078c2e446ada2ea31da001c01100061ab28bcc5a50b8145de159836ea2eb0fac1f88e7ca2e7416c0405171821213728b7c3bb1c5b15a41dc4de59bca0894716516d872e378a8b5c1e122c545a61699167a1ea17028b2c217043631c28b1d08b212d458615e81e10b4a425c33a8f46a2bf098415c515d82123dfc389876321c937ce10f821b1be5456e0f8908905c5397e10f8e5ea2b318040fe5157896a455c78e8f0ca2af042484a51558ab610e28a9c41f00cd454602f80190419453e13b86e88d431a84105514d8cb6197c0ec514b833645262818126a28f0dcc1f283c4a28b0a0c1054ff789363fdc3aa512b807244aa20ac03f0829450e00d8021004e3b2427651418e4e1cfa89fceef07b144f624983d8a27702bc056863ca273117c89bc37f087144d613d80c31ec944ce0e8820ca26315340a6512f86c20cda896c4c9071a1982895c0d300c544a618983091205449e1d980470ba144962478619071a10ea45bd1250206042445b512590e2))) (q (q (ReplayFast.packedGroup 6 0x33d25bacb6b1586262460185270726077417c9206937b27a434a89dc8b431a643498ab912fa277c5c48bfd05fa081403e8cee8ab33bbc085859d247a08f42119167137a168434a85590ab60cf415d8b7500fa3ee45fa8ab124620b4c38887a523ee17ec5f8523185f225d25bac695170e2e0454792770b4e078c33887110e161a943c884b521762dd41cb9231165d16864de8423047a16747779167021648f42ac855b067a0aec92a807d1f722fdc55d926105a61c44389874b0dc611442d08172a4c30be44c05255972e2e3c5c4927503c61c4438987910ec642ec84a839716f248c459b49bd884608f42ce8eef021626f42ad833d0576495434a89d71342498416987110f22336c473c1e111cd498617c88e6a4ab278c4ef89a70736494c16987110e261d2c3b19260a4a70be447749bd93821a544de516782161a64349916724a601f45fb8fb983c60e6c7dc5253971e169c0f190f724e9459e349810b13c627042d3839b134e459c9084eef9dde3f0c3009256a347009c00d91a2a3f702e40579252a3ef16a4315860e9ddf08f4211926524ce169c1cd926900fa3bba8f1c07d08a53f0e34c91f69ddf114c92a87488f530a747e1459d8b3a1ea42b388b5917e1a5445a47a98b3a08f48f18eef23f61ea492ecbbd0d2a2eaa3d4c22f0846497483187a90e0249ac0f1825d00fa2dcc34a8b6ca4d7272434a89c2a4bb2ed434a8ba6a3f7167490251e58d2628ba2cec23d23c63bbc11784230b3a159c8f291e791b6234634a88d0a3cb159c8ef90630f461e24455884319b522ae45786951155477e46b869511991d3e43c869510dd1b8634c91fa8b3b497411e91e31dde47948f391df045e108c0b1811f24d6042c2ce86e124f20e6c843869513b6078c03e874ea10f279c939807d210e1c4293ccb850d2a2e52939c9e724e62b022cec10b045e108c37090630f461e9c38787890da21d3493b839b19b6113426e81e103c616744735277a4ea1a545479273137949d64e08a9324e7078c938c2bd05ad49be5c38695172d1b8603c842317021b8434a89d700fa32e4347868b195a32ec1a5834d091e02ea370cbf713c601f465c859b0b2e1b840b9526d98121a545fa4b8197021a545c7526ba4d63e167c28a5aa4d7108c93290630f4e1d34933839b08a601f4934c9970d2a264a933ca1f0d2a285a932ca530d2a290a92ec23d0c2e477c92e843b004e092414382930c8a181c258525d8172494e15c921ca3c7008c01291e29ddf4794777802723470e341bf91a29ddf10ec77781d7039245662e88603076d3e360218092847b15942b3823d24ba156c19d833d059245649298f8d06ad456605580b70876006c049915904dd49762b2823d0ace49727d6c2ed1f5a43ca931d0f505ad49767c68616a4271e4c3ca87150ec6484c16b5253815a02e4156843b04da006c0494f8d85664874135826d0876010c0138093015a03648358f8d0c79484e32884daa407036404951ff8ec613727dcccdb16134464229423d8aca2c246bd823d242935ee8ff8b658d2a1a645df4b098aca159c5b28601047a2c24595423d847a1804159921d0bf610ec7f1801b20d6181c0fe8fb909612c26117842313fe2c6c83187a30f4e1b443a68b091af6235434b88969af7042c211822f1636418c3d1870f1af629cc879912d85f224ba6bdc69724262ae2584c69d0d2a2274584810b073649825b2c5650ace35ec2fb8b6516520acc90e8ec70876180c012801b06fe047c929925c96cb35ec2b285f7045e159c211861705664874763843b2406180c012801b071a0dfc258811f0ba2038c0ed836f05ea494c92b912d05b21c4438987a50ec6185432685a909b22fec2938b64a4a71a643498ab914962ff446a8b8912fa2d7c0859252a4c313742ce844c9af735ec92fd25924bb303c92dc69517fd496634c86931801489e349869b1612489c59252558f1217026bdc5650ace185c159921d0876009400d811f24aa495c6bd912d821635f646e869511a535ee21d837f045e108c92c8bf5170e300c2d3906307361e8c6bd868f0d1635bc6be83311fc62adc15e86710f3612d45e8867d2259496634a8c09172e418c1cd87a31af61b442c984dca4af297434a8a48a4ab08bc21186990d26292c46a8bf70216418c3d1870f24222ae2929c2050726353290ec4832439446e24c911aa4a3120c21d524f89321132913c39b244d48f61c2848b0875487e309923d243e492e3008616a43f184c2b2923d243e1184136826f055a492a90fd23d08c2185c1378601243d492e1ab80b7033a11040e59246a43f0cdc19d82c9243e07f291ec2b308c209b2309c5650c25204634e8695102148ee33e85f4a44302dc1ab4bc38aee2f0a90fc0170036056c05b8440a4331e8c3c4911e8c2715b43094b17a4321a5c3498b16a4332c6434d8bee8c27184c91e9219242a486430b822f0846181c90c83bf963627fc59585a720c60efc3d187890b860784495c93f0d3a24aa90cd23b247e01e4159906b243e116c2209219248e09c2309c613244248527bac67b1dfa144426484cb088234be05b81248c2708bc910861313fd2ca659486971ee9184e77e8b2b0c26185e30b8b0f8d321a6c3498b228c2f185c34b869d1805185e59686951641184e211845908ba184c30b86970d3a2f9c5e988d5096e042c2fd8bfd0b52) (ReplayFast.packedGroup 6 0x180411e83bf0b260e3450888d10ada33d2508c42311b615b42fd860713a528361cd8397166527965278a471436295488d8a1093a7301c6008b951816446c5b449cf821213624ddc5b11f05164e92f83bf8b260e3411e8423077e15b490f86011375273617c82d09377477c2d386071086170c3c9876313761a5484349bb91aa232c45384b7116b149c1cb84d6877f164c11e8423087a10fc05c80b70906123c90e802700360dfc30085fb0c0e22d410781fd077e47ec2b789cd0b4e26ec34a879b03c6170c3c5879f0c1e47dc3458b83073638524ddc43f003610f40578095004e02e41248079084626ec0f185c30f161e543b88715139e3de40a18f19067a0d8c15d818301fe0b5a4e7cbe716fe2d5488d8bea939b2e044e686950f3625d45f88b5703ba18ac1c98e16877f41ac2b783bf045e09bc0bc92769377277c4dd89e5223627024e6cbf716c62e3c4c08c0515760e4c24c82051c8926de2b6921e916b22d44db89cd0f16447c890839b140927363b8879f147d26de5218a19147a28345268575093218ac75f48b59496294c50f8a572236284a2c9c38d047a22d42c991a3087e15b443048b5871a08f42c988610ada22d24d0cb6b0d2a2d7245ac7b5087a10fc241848f004e006c1bf81ff116a26f4937926d0736078c7088e171c2a25e62cb868b180522d6349869917ee2f9c4be8ab913be2e242d3839b096e441415e866b1e8d1ed67e192568b27164c3c7c2b30c2d164e11e921d0b2610f23bcc04b0775184e3a4844c8bb30e6c84145a187362fd43b084d68b27487c309808e871b0e342d08eef071a08f43bc85930d2a1e3c523810b0bb22ad40f182bd12f20b5c38887911b1a17ec5fc478f8d2a2fca2c9c42317da301c52d84b7021649cc38587130ee21d8c2a784d90b2630023bcc38d0ef21a4c92d4779871a3dda2ecc42313a6276c78f878f139a26dc29f8f74871b08f4211877902160e3477787b52346110490e85f70c020a7430189bd116a1a545fd8be516ba16a4315866d23ee12dc2ec48b597de300c4c48b6b096e077429384d90ec21d6c3b286ff0ee21c5412d8f7905ae08bc93c47b5847a3bbc1c68779139e1a5408584231f721e6c3da85a703c6484c1cb88b5096e181c2fd8a81127e2d6415e8fd4916b181c5a847b592ea07742fd88b48f371a544e889a113ae12dc15e86710b4e1ed43cd87a50eea49343074fb98d2a26f493681e324260e5c5ae85a70bfa2fec7dc85c2939f08f4777838d0ef2042c2119115139e45b42d381e324260e5c3038b5f20ee2d528b6c42317ee2fa455d8f1f096e0af45eb8f750a26498487049cf884627544ef89e3134e12dc78f85a7057a273c7ba851324a6136432490f8a22b042c2118bef137a49b460181e30b4e41de2e184b70f161e4c3b887630a9e164c26c42b9815e02e415c4eef82c608f490f8cf5887a10fc05b922e871b1de4085823d0d261a641c689df17ce12dc67a860312fa2d7c0ee830f0a5a41da67ac6990d262fdc4ef81e31ddd0e360b1823d0846487c21e843f017202dc241848f243a00941c6837f20d6445411782610ba2489a3d3c0d501211de60b1823d1f8649f490f877908b233d23bcc4230c52123c220838b071a468c93285a70c1e1e8c3d386d10ef2495c8b6869513e228ec33884b70a9e1e6c2bd82bb146619ec330516d9482292c25b854f0b2637ae08284d899eb191493f85bf03f2495c30385fb08ba4754934916d0d2a23f45228cf513e2077c1028deaa2db241452b89f91426077c102916ca4ff495c3009264a4fb058c11e856ea4f71a64525527982860aec19e511582b649da51fd1f7147e4454522527786ae0cea8f8c0dd23e1418e1179062a4eb14bc32750dfa1be137245acab1116a2fc2938d14f194922d615e88b523ed484e08592132175495608491ffa3fe1e4a477c1e111dd17061cd85c0a4230b5c8f3c7110f22425a8b3c2bd0cea1a9211ec565047944662d385fb0b863ee45d4510b857a0b4244bd0f505b11b26364889690cf1a5c43350878b4e17ec2e188cf1f731e2c3cf91f6860f0c1c4c44f85a1be4762777c5a7021643dc90882d9061e2472369c7650da604f26bec25720c533d6525862b14892fd63c8911e916b1e8c38782d69157114c2acd119223d08f62b38559116a156492e8559047a1bf63008d7a847b156411e8423240a22ac34a8ba70b4e49ac0f18b6d00fa475c37e87490f46097c228860f053a125c5bac6290c892c26021809891571564211823d115648145b98bbf13922ed403e81e30c0e2d041ca8b09217522ae3498a2f13922ed455085a703c60af43a7c2fd221515662b3855923ce159c2ac874f0c0221863708d7c8e9f08f42b385590e9e108c5ba886111562fd434a91df0b4e078c1cd8cdb0f161e7c307868b03f238541da860711a52fd646b888f03c60af466d87950e2a042416b48678d3a2352430c8670d2a21825bac5670d26219c45788d7111e078c15e82fd13cf422c66d459d857a0bf416845598ab216742d0c60124bd167611e85591f0a042c21192790b3a01f42d0869517e6078c1cd84530e922ad438792708b43042c603839b210d16764f3869513b515660b1859d047a3bbc0858559234610ec057848f012e17dc30091fb243a180c8ea855b06760d7c2d0926f137a01f45ba8695156e2fec4bd862b040a)) (q (ReplayFast.packedGroup 6 0x26b64d68b028b431a7451e85a115e9279616989e509e943f62d38a17144a292c4f88a0b073612dc338852f21fa0aec8315257a1760e5459d5253814e1dfc2be524f821249d2926cbe71712418c5d75245857a0bec08482d2a45f1ce43c950fb85860c6c87d817705c94006023900091df23bc4cb4af983b60b9a4d6c9ad15f1489e29590628c23169c308511f8e1a1b3a255c2050bb507fe0ff84f48947128c255508389b6490488f4b07857a0bec8714afd83c6442a506c527072e042417d9226926728342958afd160e24cc24c805b21061cd41fd49ad89320e544d6892d0a6a171c02d87930e720fea831c4250736469c914876102861e94831833c947b149c51e522783c6481a7bbc31d2201274e25c89d2935b26b40ef892c93a715cc4e98f9293770e6c8d3838da48217220a9c56b0ada054c300838d1af6497c16185671376050c0bb82e70c06152490f85f70b9e47349138693170e2d747a38f76a44f300c4be8ab91eea2ff429882051c8d487e5f3869312f147ee8fd8b7aa1f70b0c18d90faa4272c1434b8b88a41b1a6c58251fb955a28ec5a882fb0a5e47ea902c2bd096e43828fdcaad14762d4415e81090726437a5e7cfd51511296e34a926714b63f54509415382a618041c641538ad61bf40a986990ada180493789790c062f3a0a9c2c30ada15ac0a989ba967314d428f8b38a3ef14bc28d8b44a3bf02bc2c651d18a6a2cfa8b6c0b70961446688c825a9377180c4dd51578a5e282a896c0f90251446611791e8a22b07fc7625105890610f287dcf0705c542463b88550a10f04440fa82e6939b0af40ee89cca0ef12e42b98f0c9f0b0cf484883389f0704247c2438d8ace0e32675c48d087526ee19e8339052226ea1c6c60307192fce0e48cea871b1ed42b68f83071a1a644bc89d1179f12dc34a869924be2dac2938393179e3ee426b49d18d3249ba1c6cf830ada15ac4e88ab71d7e2f945ff82bd170e109460186710bee2fec5f9838c93a341dc5a88aad13a214b415e866b05fa1a0c3e2870d05a207744b55077896e1a4c92f8ab916be3dd415e866b0a5a469c3ad86a50b5217dc5fe4fd5896e109429383930932135c2268fb98e961d824e7c6d1139d3b2e5c38ebf17ca3b2c5ff49bb9376092400c8027076d3e0e2b58d7a9eef109450d4f7597120e4c5af43a5874a17427a3c52b0a5e2d7278fcbaf0a662d0278bc537175d3bbe55b8527150d3afe5f284b717593a8626d8bac8a432a642968a808a3333b419b45158a32145429b91ab173d146629085191d413a8e2bb91568a432e6c5d685211675146628c852d16893a865ae851717a13876332866b0cce2af270ac5350a3e2822518ca31148215cc51c4a318aee15d4518431594060c544824e1186720cec03b8cec9b8701d403b833a9afb035c86a45258a4a14e45a245958b2a3a842cf8dc68b2b16542c88dc299eb371474f85991d4533b616482cb00510bde17b830914e533ae143824885ef0bdc8964ce785f62ad25f9c5a924192f3e5cb8b6b084a493a5d8c1b306d52d6e0ee82d0966716c42d5913e9653076c16c4a5989260f5a4f2c70d0ed1274e3ba876b1e1908f625f8ce683ff1dac3ba412d825a108c5d881ff13a608f409681ff16662ec421f84232346274e6758a590bf627920ffcb33176210f42478483025a07fc8358b2a847b2ccc5d8812d087a120c247860120d62ca20ffcb33176210fc1c5801b004e3bf4096823d0846468c0ff8ceb16b6497c2fd86070d2a274a5adcbe317fe276c5f98c0119ce17ec30381e3179e2fe45ad857b07863872675c12d24b1164e0d5816e825b164c11e8b331dfa15a421e843f016e00941c58ce702592f0e2ba8bc291cf078c4734ce78a7a491260fc69d12f5164e3da8b33176210f424784830b2641ac30b4593847a15ac2c9497997ca1a545f7459396662ec421f801b2346009c0ff843d015e025424784830b2649b49378861137a01f40f18ceb19da25e46734c07804a006c08b4bf58af615d45e845938b261ed25e5c05b02811d3e19e8339052209222c9cb33047a185c2b5856914aa10f4241848f20d610fc01380b90492009405b815b067a0aec34986990b26277c55c85a703c61d3a5d8c56904792e3e2bd8bca9703197419b4b338ac608f2527c2bd02060bec78b8170949b1a4c43c4a2780920ee24e2c9df03ba25f24dbc67d0cc1225e44b90ba8d1743dc16c438d980647dc5fd423d871a49745268601136e1a2c526838d047a271459985fb08b2108c513848f0c7a11040128a4e944f191414e926b144e1a545d381e32231289e5da8aa11772257c0f1909705f208148e8822a936f26dc34549c5871a4812345ca4d071a08f4211843d087e02e4241848f004e006c1bf85fb042a1804599860720d607fc513848f090641ac3008423171e1a545c08bb1138a2cf45b781e3072a1a2a5c0d1f70f461e245c04b8f976a2dcc4e48aa116822ee44af839503c608146f14b81974e270c6c6895696670e3490a4a27945e289c50a8a29140e47dc1ca9218937726ec1244a55887a10fc241848f20d6468a527c0b506960a4c60f833a949b0e346bd4a3f8c520a743224a3d872e448487d879294370e4c9144a19873648a2508c74b0f4a336c6be845293cb181c4f2468b9c2e1a2c70a48d18d3a2c622c9cc09077f1a645fb438d8b26) (ReplayFast.packedGroup 6 0x185c03981630a6617dc2b3856d030205fc0bc8d97008a42341db80270b5e37cc04482b304d649641b5829120f618e48194df38d6637cc86a86271c3f035c8454d978bee44ac2e885af0b6216b492c8d970a9246ec70f5259856609ac1b592578522093a6cbc43f225609346cb835f049a197492c864501b212c405c9256a4b3489c14c9257816e46d26cbc36b0c8246b46cb91bb94061a4c7a34d978a92365c6ae854923763e8434c90faa49b387434187c50eba1a648eb51bb8d261a54706518592ba46ec4c24e0d93ba25ec0ee8a489b2f37c46f38b6d1a86365c8c28e0c8a6717dc30b85670ada05fc9058532a48312c48354533808607dc2d88532a4170c848bb4fa192fa2d7c78f805b192d2a1e1c584388a673e8402181f7012a423c01380d70c8a482c313913a8a4314842998a8694372dac5df8b9714362fba918cc7d1cc2087c71d4db182a616b42e8804303ee05e40e54d5d98d635740978db0a44f0a6431e521989220f6287dd0fb13d1484e57983431585482e04a80af087147ee2d6907b0c4e0724870518581d646128ebcbe7175e3dd48d351d1a43a10f28ddc97112863f544a751b18d2a24fa543ca7d150214a45434ad192862574293897a81e703cc5685129868a297a87ec37d227d28460ee8a109f6724744948343126d247e48f8fb3121137ce12690e120f52b1e5638c4d1be63782292c5370a4943ee607823115e54386313863b048d42ee0868028a1230b141638028a11744ec32246b3808a1aca765c0b707b1280628284fb0cc10c1e1838693140126c64d88f46958f3b2c563506d890e12c248fc3470692247a831c297041d2b46568834914f12f1e2bb8bc69e8f3d1c8e88baca04f445c17382c500513c7e6008af1971210945f34aed95e218ac5764ecb844a085c62d4a03a04e0c567658f1e86172dac1c98bbe860f0c54185830714b90c56596831114050c2e185831494c70d141a38a629ddf3bbc54f502796d62efc2938c029d9714b42948b5e98db31cc6b2812f1b6d2ce62958b38958f38ac6f98c6c94df19fc3304a01940244a4186893485ff29bc17f8313123529be53c8301126929ae563834914dd03ce1a3834514d503c607880f30cc1276e33289da97470d4c0c14b7d857e0af45324b538aea2e8c5a98e0f16f93a863438e808def070c37b4e0f8932383a712c97b040a2fea685cd0b0b5a090431186410c7609b40bc91b10675387e63e8dc1025e35b2707c3930a4e3ab2685c2410b5a189c311848f00f2090466d8ce70676053c05d82ab02f209b2673c34b204d336e04482b104d926c6298853913612f8e83391e8979f46241684bbd860a27e25d5d02f0a212e9605680ab06ad2e860f181e111d92db66f88e1f0c1a38925adc37d07b52d06303832289eb15ec27a4b2f9c3a1a0a554c7c50d0513d625c84f48a9f0e6c2a7464f80b631522acc1090c9d11361ca85590899127e7ae849e941b342c70949db8cde19c455446538e7a1d4a0ffc57b097207fa2a7c3971669054e329815313b6153c90549e78ca22d6a329c54f24be15ac597865313b6283415d854f0d2635ec4ef8ab90ada078c17e89e717112cbe50682c30a9e1ed2595c6770ae612e43db87691e192c7e190836696170c344bd4b078cfa19842dac5b52375291e2988d7a941b291c3498a0c960b0c1448a4a0d8ad6291c4ed8baf0ada159c2988a0c95eb012c1dc8ab5804e07ea523c56b0ca50c1e1838b2c9423016c6264a01a25228024edc56b0d32194a3d1c56d12a1194e2a7815324da153c4ed89dd0f4629240f18bff0b4e300c2b38ebf156e0af433886530e2a0b4417c897a93b7153c34a8ac30a9e159c4bc87a30f6a2c1c4ed49c3853a096a3d1c54f13b6497c4de85a7142215b45c3839b0ace487c21287a30286270c7654a118586153c92f89db0d2a159c5f7856d244e2e5a4edc54f1af5270e3ba87770f1228423d1c2c31d7e2ffc19e8f07045e0b9c30a80ff0f461b447504613a482469a2d0c7210d6d154690c861083ff19dc0ff454f8ad615440a990fb0a9e49943098ab1174e0af4918856d0c0e159c5ab8b05096e1682309c1530aa243ec2a792650d2a2aec5da8567160e2fa22a7c56b0c26154487d856d0ace153c4ed8bab170a291c55a8ce717c6078c25b839b057a0424168879ba1ba136a2a7c1530aa243ec2b685670c26181c1da8b0521fa270c25b854f15ea2a3a2a7c4250a9e078c3cd89de95eb0af459782fb0b41270e5b689c31532078c17d82bd21162bd2582d1fb1741296e848870a941b493460046138ad6184a477c1e311dd27562a08b548c271a542a890fb0ace15b43038a5b13aa184c5838a93179e2b02309c69524d62ef45b98b4103c6169c2128499072a475c30949d5955e27545d28a0d16a9296e34a8a2f14b6290251ec2bd05f63e0a2a8c1530aa22c6a2d0c1090a5e43822a8c1530b4215b42a885671fca27fc30388e70ad6484c5959215076a153e25b839b084a42ec3c587710a9e15c40968a3c95eb336c92b4a3d873610940fc8e0e935b078c0ef88fc8aa315b42d082c3135a1a5c2b3856b1802485492686070a5e2d7a0ffc1ff0aa126b6161856d0b422c7c58285670ad62c4c58590630a5e181c57d45a18ad61682499d06d089916862b392150ada1a742d086071265168634e85a70c0e14ac4d684b70b41)))) (q (q (q (ReplayFast.packedGroup 6 0x4906245838507bd48fe00483c700160044374522ba4562c8c0d5889ca45706bc0d488d4a04b0fa4812521b86fe33aa90bc4810c69484e0768128a4170a5c10951ed834204aa8ebc10b21e50a9606482a500b9474608284dca397123421c51a3a43a18e4310519b9c2203d4014518584ee472a11cc2430472054a820c0d109391b1e02786c6825b187409682930c3a123c820824f004e159421d412da39204b28b6c1d10421092e23b83790789075e125824703ae188287dc0f523d913561b983e509aa0e7286ac5ad0c45431e064805ca173196419c4e7b9cf6175c73a508f8c3a10ea845cc5b0bae31da843d0930bb9417e3c687a1212e18440ed822f04d5416612091e8a08b41c41208b80a083187491f40c38186466a80ac0c120b13e8607691ea9eeb06348204f4d85920cda155c2b1055602ea7a3c0491e120462796c78d0b911d7e25b810509b21d7c7964f1f851a431a044c08924353bbe06980949d7f12dc26d4ebb890612c2290c5211ddd39b6056904497cb012408e4bc797ea2f1c5f24b2da4262cb2729c19703051f4e2d887d292130c6418289089be718ec6f986449bfb011c0fb4df18c6e188a3d1c1c90f4537b633e922a99fb01d403b833c99ef39cc74286911d0d33866708e5319ee09646f64a5580f2295267cc1a5067133a66748e5519fa095c6fd4ce999d2094c12c8cf899d333a412a8df093330d1c1a289989be70a1c14686229b2f0a1c123432b84620caa683c03f00c92e8e055916c8f87397467f82591bf910ce05a8f4c85d7185c2b582ea876f00d480a436383920932175c7c305d615b421981b303620d8c1db82b303d609b46838ba3049d341e05c829324812e8e1598cd3047639b21dbc3630f8610cc0d881b30ada159c1db8d0706ce2e8c1ac4d078b9e17dc2a482f506c240d468391bb1e3e1a4c34a908b156e2b9c1a48e9a9a0f341c25886450c7602ea1dbc4330f8605f40d88365076e0b94163812496172c2c5244a1b8d2627121dbcb5302490d8e3e184331fbe05d40be856d0ace0bac5ff8e0d06c6342c15991d104da0d9c11785f71e7246ec2a483b71b2e286c8c2923106020c344fb43b78a9237ca1b1c43302fa05d45ff8e0d0f86072c0d881b30ada159c0a981f7076e00541b182431cdb341c05d4e0d85860b92683c639243a41ea5ffc36123920c821b1c363165f0ce4165812488671f0c59791bb08652e8e05c82991bb510ce219856d0ace1f0c1758ba303ea0194706836f17fe341c6cb85490b9e1a548458b5d12f6016c6474d078a921a4c0fa80650b9e190c6838e4d8d320c644be4d079a0e3a4c74190c508962cda706c2e11c07413c0c14ddb896219125ffd0bf0b5a19043114bbd833a0d4a5d1c7c316a642cc3e18b530866159c175818303360d4a5a9c02320bd10ce3e18433165f07c49054a1b94922ffc55b82bd1c1921c67268c97043e39b2219d1bb02a61f0c1758871086641ec50d82e10c820dba219ca1b05c204341b4836f06960d3415b807905863b3c21990b89437060c0a78151024921c60a985ad0ada159c3e182eb076e3e7c0e4804b008e00f40c1814306660dac32186412182108c4388b2f16a61a6450d4b53975e2f9c7ba9228965f15243498b53175a2f94845922894ab0dfc01447c3965e05f43e182e7058e1b623e1c56d0ace0bac5d187c2938b0c445de47c386160c843e18a550bee27125d1c2eb061615b459781b102a616b42e88f0902492c1618c8b04965f0bac6ed8e03165e0da41b782af03420d62597c30b1c062cbc2fb82f5174615242b3856d1d7e17dc8dd8ebb1e3f49346cb4ebb8d2a1a4c5ff8b8717f62f94212862b1d753afe21f85af06fe1742597c56d0ace16b452a85d106fe3c248ac843902222cba701c2c305ce05dc7cc91c89bb715b42b382eb061617dc190836906de3afc3e18a55138b376c6cb8699149625f44e28f1f061e380a6edc6950d262ffc57389dd1bb6292252aca5520f53afe2b6856702a616b41db85d1048a0ccc32090c10306468c02491589bb73afc5c38bfb17ca08c415f8dda9b2f2efc7d08c02974719041b5922705323d9a597c0b7174529562d690e10fa7006401391588f8729548d185ad076e456421c80190f4702e4123453392ae08145d443b78b5a188c3138639234610e2185c2b304e10bae2b582eb0a66185c185817f03e2010c2b68095015a02ac06b8df4861714cc2b6818105ce197c32c865d058e17442a48045076e0df45d5812885d714cc30b912b058615b484385670ad606040bf81790a920b9c17291c903e20bd41a0834d0fa6423c057858b0bee173c6cb8a031b620bac597830b172d0bae3e287c30eba1c5c8eb8f4721aa0bac87d8e0f0f4608145c950fb96ce08144a250d59512383c5494f479772257c550820505d5365e2a486931e8e36c48458b53a3ea2d4c6cb508b975a2e1c1c98b5c9b63372c6478d7d825e35e2299c6170a6615b40bf832122ee0dbc6be8db09f43303c5b58b971faa2fba706cebf170e2fec5f28ddb884a485a6cbcc9b025e376a299c56b0a6535764828693120514ce30b912b0a660bd46cb85670ada06040bf917706de035c86a80950ba2006400d85ad0c82093421f8549237637cc706869521f63572706cbff1c1a2db26f9c6930d323e826cbc53305ea185c021856d02fe45dc84f836e8a67) (ReplayFast.packedGroup 6 0x32a40e78f9b0eaa3d940c581871972327c07a92c51f5632da278c4f11972414485b80dd019e11bc8d4805f196e005c81287550e5e092c2778fd78346049a278d051216e033c237859909361d54397824b09e246a465b4f9b88de033c0298071039e3f5c65c818b1f353f5e397824b09de3f5c0c390d89faf073c029807108de033c362873d0e761d443978fd7019e11bc65b9025216e43ee20b8d069faf11bc038841f1e06328c87d8cb1082a019c65780ab015e0f8c8db824b0a963f5a87dd0a50ba617b493841cf84e609d413b827b194e32940e78cba9e630f8c657803f1e6143668538c9ea05b0dcc65750138ad6150a02ec0cb00b93b8e01f8ee29dc30fac1f483e3182232dc7708cae80d30de41ba8cb1195e100c0344edf80de463a319c217043e328c60885978b2e3b7c65a45978506175c23f80d119d630447818fdf196e328496283e90eaa1d5c3978781078e0f24318837106f2165c278860b196632e4246863308753d062eb847f0e5e1bb41e3801122893cc61f0806499d70344141821f07d647820dec27700a21ba43658f41037a070c3c08251194e18c485087230c160cc43a7471f8806018a319c187193e15b487d459786f232cc1b98caf000a002c1b8827b01a211c402986cd0d961b0c3ac871f0df6110c25085970c6218cc2e985d7194a33ac65c872b209a328c11a8ec7194d33ae06884a104f616443e48691196e32846568ee1052a304479886c7044a328a2cbc44306f232cc1b8860b19d6165c65c4ff3834204ac09284ff002e32dc1f483ed196a404c6084d5f9abe328436c80f5193e06346568361174a3fca6afc187209e327a634cd8b081a32c48288caf01ba01bc14180510bae11fc1b98fd9194240b4656806707c210741e38c691969356e00d9012965b175c1b9847f07952c962f290d895df10046fc4acd959a323c1f58eac959b0f8c1f38c9894ef011c08c4a759af629a63da810b10c126b64d6897494cf34ec6ad82531abd26be53b8aef06862af24d5cabb164a0d0c57549a9935229d41a48acc93530d1c1a28a66934f29dc1a3834514d1266e28084f90cc126664cc899b13520d244d749999332269c1a189aa81e703cc59652d394e60d2456552d18b4a1772967c9bd259b1a4c965c69913bd4b26055805e931f143c330485b931e217c084885a931f040c082898ea58f4b1c6c0844919694b1e225844519654b16238859f07d21282961c01b07b14b06240873aa57f1a644ba43bd80960ef295ec49d0ea61cf421452bb8092047a68bc0731a2e09ba95cc1951ed14ade7ae849ca56b05548e448b9867a067419b48739172042443952b38212041443c52b181b2119c83652af8cba186c8da52ad8cc20cc431351298cba0b7416d82c5058e0e3c0268028a1e30d141a38a64909343c40d781ab109143c649781a910a143be34b897c96230d1c8944b0d95422b7c1a18b0c95c32b845558343162113ce25c84f295f72bec57f869d16bd2bee34b869515f537ae06e80689b1703740334d878b5243ba4dbc4bf136d346e25b8dea9993332468d4d2199a633f40a9865d24f1345e00a801f03f9343e12b82551a69115603e8454999f01cc03b826c999b348466781691b15332e8788d0e998b332c6c381691a39306e0b48ccc9833331468b4c1798324ab460b825318354ab612a8257189549e603c80770c4d421627483ba98d31ccc93c4c4980ee01d48424c199832312412c8c68a557131c2b042cd804e009416651dda3ba09b2954c5ad004a0904165907120360cf4247815708714a9e03b807920354a9612091af254709bc950c0d701254a467788e0d008e4a4294fc69314254a76782836ea5371a644f85299856607e294bc69312bd404647e8a4303be264a4ebc04b20220eea473c8e713ae07744ba52958d2a2b0a949c011041545ce045827088cb119482e4bad8216287245ec0c50496111c8b9487791a6042c5d644d5917a042443b4037806e1352197c2bf04620cba948c241048a07ea255c67509554a3e0f082f9251b0af4886528b8bea0a548994e1998a60fb470c50078032401a944c04101314a1e16282e2a50b036c0da4f1f892a3c7a67cc19f19f14a0e2638a868dcf081416082ec83cf032413a81c1005a094c11282a10dce079a940c67d228313ec8994eef86ea10a48a0839e807300e477749bf8892095c4df50eb897243aa93fc049022d37c62d98df0997f18dc82b4acf82d6059465f4a77964e2b3c1a48a76a3c311fc8f0527d817e017293cc189019e1b3293bc293049d363e24283dc99ab068c2c74cc3998605a40b28cd49987330c0b58d8e9a2f345c6585275a4d23292939c01b00c5346e65b8d1b02ce34b2935cd1502ce349a68bcd2902ce345a934cd1102ce347a3e8c1c30fa129464bf890303c623b24d1c1dd03be29424c5c98b13e607744d1498b83c2077c4c5526385c20dba8dcc2e10f653e8e0ea8246914b3e8c452472b891a44da0e7c1cf0e5545ee2a5815a87070e0c1dc45e38bc619821fec3fd2371233e00b88ce9da3068c09548cf804a0ee2451d26322f51ca639486c08837037c20d4899919e06bc44c48a1914e228c2ba88a099eb068c76845958b2a33d2933c88710a20814467428f839e0a3c106526181da3e24092516da2da084c07c925d816a049292dc213016a04aa926c03b0239)) (q (ReplayFast.packedGroup 6 0x27415884891eb215f42368493092a123c3668cb1197232cc3a1854d22620de419481ad085915f604e80f901ee2c9400e8137017612247ac809d056203d464f818d0682028c65280f901ee03a401280230afa178c2c18cb30b1a09cc7748ca70a9649c22c1c025013a178c2518cb1056203d464f806d013e06340518ca500a203dc07c801d026e02ec2be86cd0e860de431e8051026e182c216854b0b1e198430d85828b1f14342c745e3813a0ac407a8c9f00da027c0c680a3194a014401280f701f2007409b80bb0afa1b343a184891eb20d0407480231972178c659854d22620ca465382730c36182c330842d06f232c428792e28bc7327c868858d80a2182c30e85838dee329a2bec57d197211f423c8cb1196615fe9718619131d15f609b84a3196211c465a857d08ee32ca2bec4ad224a1984286858c8947142c9714489813a0ac407a8c9f031a028c652805100da03e407b809f004a029c2448cb9094611c42378cb11966142c2f792408947009407b80f9013a03d464f818d00da027c0518ca500a20ac4053801d026e11b405d848919721c1c65a82f31fba037c6508ca91fda3042244c47308fa32c42f7918f22790ac600e8137017a032c05d84891969027607a8c9f031a0d040518ca501ee027c074801d004604dc65d82b1017a032c05d8cb5090a121c2418cb1197232cc2eb86910a9a02743d58741242e1efc0d6c60b04e6329a04ec0cb196a121c65c84831966153404e8f590efe052c2bf8163035a3bdc65042b1997603d464f818d01463294028806d013e0ac41aa80a71eca1dfc397857d09de128c65885d7165a434c1e58caf07c200443748d0700b63042251c4ef01ea327c0c68025003a04dc2858503197232dc34885831bae152c2a68cb5196640f42518ed68afb04dc0954355890211fc23d8cb9196232cc2859240856304dc158867d02550ac62e98cbb01ea327c0c6834101463294028806d01f203dc04f80e9004a005c01186610b6616ac1398ca7067e070c19482b1046608dc128860d19660d540538edf1eb205340fd854b19463ba40ef8cb90d222baa1aac025003a04dc236848108ea11fc21d8cb9196a32c4251850b201d0ac6036809f01d21be43778f590d8a053423f847b0a9632c477e8cb284e70ce4127420d885a0c9c6ad40a5826e04ac33e85e2813f027c13980a380460832050c3eb1e62304204fc273003a008c09b8ca504ee09f46548ca7013e02847e482488143329413e8ca7050232b40508025003a005c04f82831976008c30d80a319724364286922c8147329413e8ca7050632ec30e8cb30c160a0465680a10666327c1938277195204dc00e8273013e42ac60890cb19423e6c65a80a5014603a42cc854d22621b743a18783085a10ac2be8379216e13bc65883ff027232da050cca504ee32a409b801d04e6027c1408cad017609f465380230e460ac41aa409f994a0a046568273026e0d641418cbb091e32cc2498cb106f2125465c8f9b196a09f4653827719520a0465680a50142027c0748025002e00741938ced0666327c2a691310dae1b743a1842d236e182c65791c5194606fc351802d20a230427cdc283197604dc2448f9aa4e740ec8984619891e186486846c3809e164423980cb026e1cec3a887cd0d86110c76b854b0be6494a7cec18b1f394546202900ea18f087c8634f0189fe3b42361c0cb092e32cc963846f093517ce277812a84d3037c0334137826e4a4c608413784d2454465a92eb196202dc1f88caf2072179c09b8cba84d3454465a826908e64b9a134d28122a232d406586c30be632841348ca500a2061414081a31f3a32e2361c06d0336327a2f9d151196a032c3618269194a06147ec8193032e304464f8cad00da0a047e5821f026e32a43208cba8197032c06785f28d87174c9758cb10d86304420692eb196202dc055927307b11b0e2e992eb1962454465a8269194a01440c280b725da3c041ec883d06fa32cc03890b70d854bb61348ca505024a02780d2ed1e014bbe81c8caea5db4bac2048cb0a5d7454465a8269194a01440c281a10336068c0ca8cad193e32e4650828100da033c9498c1107d63e7296fc02f195d4a4e96f9292a5d30f8c81152dfa2a232d40cd8c9f00da06141348ca500a2065465080cf034232b414081a319720f847ce5151a2a2304420e92938156019a940c1a11959454609b863f197545060648643195140b60ea824e91c7033406485f399423f64608426984d240b46084269816a04dc7808cbb04264b7c2f9914084a7329c6518ca904d2094c471502d815602d48a84137826e3c0665b81391e0104de09b8f01832a328209bc0b5026e3294109928125bd04de05b92e9026e32ac34392eb1962031c0c2804f034232b4142819b193e01b47b286ed0e5e3c0494984ef0a8e0f84209902d078d4a4e86983cb00b64a4a975c4090a06151a780c5d30bae3c0465852e989024b9e0d18cb8a5cb017c60852e389260f7a970c64319694b7e106802302514b760708fe6a5b711bc1ba8428a5b313f48f752d7853237e4249802101754b562c68cb8a4e30ca40a6518f880a32d286cc1a50b19356e305824e880f356c20350ab81ba02ea5fac69317e906260c482790e753f36037827f1ec93e6e13b827d19523f3465344f1870242aa0e7cf31019e014c237807109e2) (ReplayFast.packedGroup 6 0x329c0e1800900da027c1aa86c5013a32c48a28c6900ae304204ec003002232a41448ca500a2002407a8c9f00da027c04d83550d8a032c65a80b9004a439a04dc0f5193e000c0088ca9051632b41438ca706520a2465281c3001202e404f80e9004a1bbc36a8237029a182c30680698a96110465940118022329407b80f9004602941084011800602b400b8011043e18cc6088fdb196100464718009000602e407a8c9f00da00940348cb909020044608809b196202742e9840d07b1027604d8cb111c602b48a78f4f1945026e47185d7229e165c65140118012014407a8c9f00da027c7b2872f0d963d1409b809b1962175c8a280110be60f2a04dc00901ea327c036809f000602e407c80f7004a026c1f08ef481373f2c36385d3005e4bba034c02500d211d423f8cb5039e32c2034c05111c6002400180f5193e01b407c80f7013e009436587091e8a01a4656809b18223f641ae8ca08137002402880f5193e01b404f8f65000602e40128137013632c47a083ed1ff632da04dc50b07be0f5c2e983e11f9501a605c8291194e070c8a2809d1961002600180b9015a03d464f80f901ee027c012801d0136063c0c3818d197232846568ee71fb2432c14a8cbb182232a4652821f013a32c48f08ceb07c20fb465a8cb720da13fc2b28cd4800703d464f80f901ee009403480091962000c0c78cb9013b142c77983de8007007409b8069017606b465082f3041a32ec96e8ca908ea028405e809d195a028c65280f5193e01b400181bc835b0024658820d197600940d6848108ea32e465a81cf8a164542001c0091962000c659806901ea327c036809f004a174c92083d90a06142c1f09039080a103465b8cb9195e32d43618c10835b03d464f818700da027c00e813700d202ec05e80a3194a01443668759001232c40018cb3004a06b42e9924107b2142c1f0840519721f2465a41ad8146329402880f5193e01b404f801d026e01a405d80bd014e3d640048cb1000632cc050809d195a03e407b80e9004a3b7c6538359064e05342a584410c3e198428785eb07bd00260018cb3041a32ec050801d026e01a405d80bd013a32b40518ca500a203d464f806d013e03a401285d708fe06b46508187014e1b2c0e780090dd23d643c08cb921a2004430583cb0c6a15ec81d814c835b02f47ec82f31dc247846084003841a32ec23d801d026e01a405d80bd013a32b40518ca500a203d464f806d013e03a40018cb1035a142c1ac8cb9064e063c7a99130835b083465d847b003a04dc03480bb017a027465680a3194a03d464f809f01d206b496a4003841a32ec0518ca50bae000a106c137013a32b407a80f901ee083415492af0cc10aa6034813701ea03dc04e8cad041a0ac465980a1003a02ec05e8c9f013e03a41ac8357064e0d6c7888ca905521c1436a91311972143486c42b18c3a46d2106c069013a32b407c80f7164a489a001c0a1003a04dc03480bb017a027465680a3194a03d464f809f01d211dc0d68cb9039e061c6508fd905e63b840018c10839f3fcc91f41ad80a201b424440a1803a04dc03480bb013a32b40518ca501f203dc01280a119623bd42068c110442087c65581ad1951028600e813700d202ec04e8cad014632940508cbb0c6632a48558c11044232ac0d6c35f174902860518ca500d203e407b8b250142329c31e86410c7e18746548cb51966087c6088fd9039e3282050c0f501ee0274656822f026e46d2034c09d195a028c652805101ea327c07b809f003a02bc23683c7035a08340348cb1056232ec7b98495091e32d465c8cb3031e02848678fd28563329c3198ca918d230441108cab067a0d3a034c20d014632941e381ad194e070c23680af013a32b402880f5193e01b404f80e90922122c2498cb9196632ec0c7854d0c1a1b347c78743064e1f040348c110442087c655834f195108360518ca5078e06b465380f5193e03e41588cb10922122c2498cb90ac232cc65d818f0a9a1834106896e856310ac65a80a3194a0f1c0d68ca708da0274656805101ea327c036809f01d204dc1588cbb092a123c65c8cb30913063c0538f5924e50ac60e1846d01ea327c04f8017228a175c3788edf0e66063c1588cb906f21234659442b878e06b4653846d015e027465680a3194a03d464f809f003a12147b98487196232ec65c85d7031e3b7a1e3c0cb196a0f1c8a08c10878f032c65a8fd9194203347b58ca8835b11b40518ca501ea327c04f81ad031e061c65c8ca1092a12442438fd9197632c465a8c110bae3b8400182211abe32aa0d6c46d0146329402880f5193e01b404f8017014e1b2c7b286cd1eb21e043978743035a32ec215848b090632c465a85d705620dcc65783c70c1618c21e3c0e9004a008c1278327029a152c22e843e856311b405783c70f620ac2215c0f5193e01b404f846d0146329402880a71eb21b343a181ad19763d9439780af01d2005c0118cb3041a093c1939131197212442438cb1196a175c1bc8fbd078e0ac660883e100c508366598cbb08da01b404f80510d9a1d0c36587810c1641ec106854d1972124465885d70c6108362368025002e10b4215837906ea110c6588caf08020ee20d6c46d01d2008c2498495091e32c465c8cb30a9a44c41bc820c813b028c652805101ea327c03680f7013e03a40118341031a))) (q (q (ReplayFast.packedGroup 6 0x2cec2918b9a8e0b012484246f996a6365237bc2cd070d1bce0768baa8de30a3c1098295066d1bb612281d88dd70afc16b46dba3ce0b6236bc31b05c6196434446d58de608b2363c2c10f6d1b0e01a839d0e52020235ecfa903f11abe7f786268d4713fc85346918ace471a318c2bf179d17a62f4920a8c2b1854318894c8d170c4c1808a6c8c6b0e1c1eb46338032008c08c4631927618541c989408b6b044408685b48c3f0b84859461984b209546f74615927224ea307c873020a040c51445ef81aa025a2f1ced70b2e10822d1c34306922bfa2cbc4830871163e202900c88f311e485a45839fc6489c19b44f7a0e607c42e8445381de056a226c041240510f606a82378082024a03dc5630ad201ec226845309ee08dc2128bef0a7a2f2211bc56900f6114c27b823709ca139c2b1858317ba2104601853b16d612642c78ef7087a3d0c6c08eab02060e5452e8c09041e02748de8c948b1f300c0d58b6b0b2e163c21e4597980606ac5b58dd3237a106c621458f816e02bc77e843f0906009400d8d2b1b92373c0ad809300c60f9c60945838ad201ec22984f70a8214f45e98b4f0c0217ec5eb911b17b113de5cb853d16f1114e03d823709ce15a42b1851308a62dfc5cb8b8903562a4c4e98147027a2b7450f86871c19114e2b1844d00f6114c27b84250972160c60185731d8a1dd43b58f0d1585160e25c854116be15cc76287750ed63c3454444f793aa2fba229c44d09de08dc2b184e70a260f84229854709ee2f9c0d58aaf027a160c520458d974604aa2c1cbe70afe0c6c468457f85ca155e1638128827b040c17d813d223e43ca27bc4250972155c2b98bfd0b520f0c339857f0aaa050c0a38ae909ee1da43b687a10c2a08bc19e82bb0f7516061c383da8aff19cc1e187750ed613da2abc4b921d61dd43b9876b0f0a3ca45fe84990356168a229c3e109de17ec2a3444d80f608dc2b485630a2630045ca8bed181e150429e8b6917b612640d585730972168c3c3876b1e1a2b0203dc68124be158c2b4807b0d322bc203dc681046e139c2b1851300f61a6490f8b5f0a76114c2268a4b0622040c3018bf712fa0784345444d88a62f4c25c866915720c1422686830f8a1e343db8d2505762be2229c5a7089b180c5fb407b8ad201ec1e3c699171101ee27385130d321a0403d8497078e2fdc2d38395223a1e2c3c9879f0e9a183c229862900fa19143c789de878f01ec24b883b0d0217dc5fe86670b520f1c4ef85571496185c835897d0c520c3c30790650d050f1e333883b12fa1134525820f1572076c18183c723391136333830f03ba1a0c3e583c7157101ee3408617089a2fdc2fb8bfd00f6199c2d489df00fa11443a487450f8e1e7c341861505ea08c4574897d1c1a0c3c525407b889a2fdc41d855714960acc2fb8bfd0cce16a403d87c50d0615f6187897c80f71d1c3d084510c2a01ec117826c8aaf07c4107423791b621842b488af0ac6232c21288d50a26150429e88a7118e126425c85731d8a08dc3ba83950ed6235c2fb8f2911b1083e107908905cd128e84886608913298c538446d8c4e09bc247913888832f1c601432783c20c9c16c442b8856110461f821b1b5511061128217187910ae6d38c3b043e3692060c0350182059c35e814a87bf008c00b81fa8797090413742f38d320bcc34143c78f3a1bd410284ab147e08aa1e0c1f521010d567508eac869f18ec810412182421bca19fd09105cd0c9e87a85c485e719945f342b1820a042443742a9855222cc0818a2285530414084886c852f46ac14b85310a6e2e6a14bd1ab17a246ac2958b9e851b2f142bb8be085130acc1b34253959a0fc46494237884a24cc875420f874e0ecc2759026841b090431341d18862189a0e7c1ef022a0b9a0c8c47303221cea0e1c299219106f60ce8e52835b033c81b414d8b32160209bc02f07e20172065c5e72185029e2ab815a814b0a1c8af40a387d60172050c0bb00420f6204fc1d1041d027601e80648007000c09b8124813716b42e8406986fa2bba008c18b219d002630e92768007027c074802501ea03dc07c8c9f00da000c004801119760a3414c8293052e32a46568ca7194a238c1948051013601a465884a3197215fc659913108f23d4a034c1370256000c0088cbb052e32941498ca70386027c00b80ad051a32a404e805101ea327c14c8cad0652238c07b833f001201b407c80e90046094c034814d0db63d6437d80a7046611f41288cb903f6143480b4069802e000c056801119760a5c652828d195202741498ca700d2070c04f820b00be304402888e3001203d464f806d0a96028435786c508ee11c41e08cb3196a431c22b92de8143152c001801119760a3414c80f701ea0a4c19f8c9f195a329c1948017015a32a414b8ca5013a094c0e1809f00be304405c802500461bbc3928233046e094430581fb088216fc2e78cb3195e0de421283e7005e0e7a04ec21f25c901a6001801119760a5c652805101ea327c14c8cad0526329c19481c3051a32a44718009017201b404f80e9004a1bac37686ef0daa3d9411b814d08ee182c034409b802232ec07c80f716490046004800301ea327c03680f901ee027c0088ca90512026c04e80a11de632c2050cca500a211fc36280cb25c1027604d86eb000600446548289194a014407a8c9f050e) (ReplayFast.packedGroup 6 0x1dce1a487729e770f3c33e84bf0de641fa798cfdf253936260f68ca084cf099c84f4d3581ee19825e1c53b20fd2e565ca84ec95df2f0c5774239a39247a40a782390175306e2c38e96810f07bc0438270935f34d421e49a7934e26ba567d275159e306c6c44f2b86ce0da40d88f10851b0a342ba92249e4f2ee42948bfc97b7009c012801b03f62f6a790c2e51e330eac1d09090860b0c4418288f09e1b0094777c4c917553ba632f82c717553b9e55c852915413b8617182e902224242634cc6921220b9276fc1b103420daa761c0ad015602bc0d983591e2529de17182e507be29da75bc0b504923ada650c2c519413ade1a691e89d5b19342e34cdf80fa337a755c11b1a6d3a9e69a826a9d43042c86f4e5b81aa09b2729c3a7058a32d2711c0d91f19382e34b8b4e9bdf46c44a24be3816a0d345f14de98d26375e34c8ab89ba71a4c6e7c69912f9261e7c089869b931a4c48e4dab81da3f5a6d3c54709d9365602880109b03035c11b4d5f81e204625abd0a716ad356e0d488989a6b3e341364d2b895a129405d49318d3a24c2687c027003607ea682c0170129340e3498d018d322ff2577caef17bd33ae0eb862499b3159c82992aa99ab02ac8ef4ccb9e0e054c07e4cc5894e12bc05d4cbd87be134265dd0a7239132e6349869b126d32d608a8cb4996709ac659826c996f069405d4a5b94b63dfa65ac10f00512d5e0768cc8968b132458349a194da2682588c4b70f363dfa562c1971e7606d2536c6931f2915ee3d585750af62d124a0c69516ad168e4a08a6d1282168c562494192820d0c5888a88991b323482b4cb3808607f2658c3871de932be15b8f20995b0af48b1413d8356147c09e4a5b828e296a655c78b0f3e1842654c4bf160d329e0ca812a8557053c15549e58cee0bec4f24ca5994a329c22384451a01329e73f844b1a0532966828e9108923a02651cecb1e9126a632d865f1351328631982e6993f035c04b4c958f3212aa648c6a1012e035c3224c8d9dd617d2554c5d915512e0607b8f348dd704243754b6184822e041064b3f81324444021809a8a9f2cfc2a78b609457172c3304a239fde19824e9ca2313a5095e199815c806700cc12b81c100fe28ac1194c8b8522419c83d91be98d3044485d4c4b81da049a621c3e71c890e761b9839c987f07c41384c3b857e458a61ac2bd05a9309e7118c9b04363942609c227044237a2608cc4118fe166463d4bed8a6204144ea4be19a8e309c10d8d3497b70464173425f80fa097a4f2c2bd13c92f3e2a58438979715ac2a24bc9812a060a5dec21d18952e7e33c8688973738046f085d71c1513061128c6481fb130407e43358cc20cd47d14b958d2601ea59dc5a516752e3e22387ae877f1a4c1df4a8791ce4042519ca33199528ee51d816902ce34aa51dc00302ca3362461c8c9118615ec46a4a33998a05ac0b28cbc946328c45198a3a8917122c9418eea91b311d4240847b1d6d0d4e0c1815306a515763a1810b11b112362ae848d150d00462cc801097171a4c42c4b7988fe0f22332c6690cc92dbe237844709363d740414b6b8d2625f2267c661099b133c266802880df01bc0388e5a96d311d42504b5181da3e240934b439b2a4aec2e84b3b8f221cdc3ce85c507f2086c2ee4b39841a123c8384b3381fa1982449c1ab11252cb62dd823f0c452bfe120826c95f3123c8474af18f82416c824489580da3ed2008c46f019e00447e0487d96622dbc1cb8b8a90cf21f443388949467292c2bd8a3295df2e3c5fb4aeb8aea15cc5a74ad99e561a0a566c7bb120a077c0f08996958311d49114aab9a1e000a538cbbf0a56300a51fc35119da3e12219c1a1032a0da42194a299452060a516c1830ace2ef2514c56702c1288e27785250a3e2d724fec4771f9e092a4eac39b23fe17024e9c525169a14d45e849ab8b4a44724d4c6350be9263e3038ad48ebf06ac295875e92df25bc8ab8a2492df14d42958a06929b14d45e5494196222b6249dce071cc2085c71d493988de3bba499c48f087123be34b869b1585238e95988bf020628ba08fc0250036047a44ec9fd112a042c56f48918096173c7e2487d9122219e433887d113906fe0e081bf1c5121f61a4887c89ab135408281031459219e1a28343111d1b2643386c884ff0a0413f8e2691b7262434a897a8dd7137486e86ea91b3437416b48d1935226aa463c6590cbe40b207dc0fb02bd19963358665155521ce34a8bdc90df276c33b8ac290db2f1c5f748419b863c62399c66d0e6501ee2b5807a8373033c9624199833206e241dc475208111de23b8c348f8f111496d47c188e24ba23dfc49125b110f6159826a833700ac93e417b82f610f20b0c19b02c1119606c84648cdf014c7ba44f58cde13d23ddc2cf11dd1ede2d78b328f572d0c5aa857716a11e8606a905c833f011c79340a7833e03bc0bb80a68f1f0a4c30e906684a7094c3c3cacd07da0fa41f28c8c84a7094c3c383f307de32423c3cea707ea322a129c2531d511ab63568e8a8f0b0a541094783a45e3b0a3c0c6770786169410285dc8dcf19d4373477f85661af4185477385820bba3b6c5a509551da62978d788e931a1c8bb47478c020ed23a2d0d70ec1094e1298eb28e87042c26e474183c6425a399c5a90c56176a394c67b0e4b4a0c33047238c060baa383cb3923ee)) (q (ReplayFast.packedGroup 6 0x13b432b865b038e39141298a5920d615fc64e82e1014e0c6c2a384ed098a450c32b865b038e158c59b82db1be6057c72b41c79f5e071c6fd8fb71bbd395e2a38e4504a629641eb86451dee22ec8384e458c7e45442fa4df397c6332a59bc65b0cae37c41478b369b4f0c6c4d04c8d9b4e32326efcf8b0bd219126d3c5b10ba132760539117025132362e8865d0b5e32324dfc05b191e31ac3068c97183a26fc62a4a339466086c56744c38cbe130c646ccb505cd318e7648da698bf40948424b378c6e323259ac28f0bd24352599d07318b5246e6e4891a9663012c1dc4aeb8bae2cc24e9cef70ad23d0a292c52513a529de64e8aea8be342447f945258a4a40b22a2cb35166d14566478c1d08963262251cc6107ca317a1c5c09b14aa406a19fc33f18c60fcc722433f87ea0fbc62f40a7814e088604e912300ce420405680ab056e036c6fa41939c96391c1f18e4e814f128c0c98ca1014e08841c5831b0a8a14542f8863b0c6e17a4304867f098216b404d8e21067e420412390e1211a395a1c5c2e31de20d9c32e8a768443029c0c98ca109460acc1b286410a863bc436b8d972169029e6c484a303263284110831b0a2a15146fd82b30c82190c1af90b51b2e42048e480ef014e0464024809b0c1232fc775855b04a615ec6138944844345dc1b782e31de219046cb90aa8327128c6ef8221063640d416d83650be218ec31b86090cfe07c40fa85cd0cc20e2c85e8bff03262cca1c5c1f503e2423c1c580f91d9d17c632280e3187e3aec83d86088443377c25182211c1a0b9432e85f106ce29de0cb8fb71be60d622f8c2211c1a128c1598641217e150c53b90b48443377c2518633008e0464012909f06ce065c7db86450c6e418c2f8854304423efc129509f8566427a85acdf121aa1822855c65d0c45427e319804703f6046430085f70b9a19fc078508f8c4e406c2dd81fa987f18dc65f8ebb0c890cfe19f87a1187d42266188c4502d63072842ce8d232631f2839ce3507d638e2633c21918cd32ee8f68cba8c9b19344a742218e0e08827adc6230c4a01e47f74f2f840a2b3a717c2af06be092419b4dfb9f163d6c1b544c18982459462a821f1bf5130671784c11bcd38860248d5e97b7315471083eb1c3526e679789b88947128c55ad2130f7b155c17345e5a2fe086c1f88e1289a301241dd44a3813a41cc25184d11bbe191477b8fdb0c79134683984a30c8a2ad416d85430bca1ef42fb85e7164a0f7c5ed84d10aca26841da8252a0e7377c80ec1951f6d2cd63498b34956b377c2a185e50f7a128c1b381971f6e191414c8ab51e6738341ac4ab58a2a011c3198119156a07ec2f882530bee3ccc10e89448f7b0c6c53b45e58a86128c6ef81f103d207bc8398609096241ac2f285df0bce357c3de82db203a40fe12989a08f7b0d9c7068e48896340fc0718fb71dee3f6c13684b10326093c5ff87bca0e70c6c2bf4a778c021a2432c8a76a0e333244304ddf894636268f6836a9667182433f8d890b9a377c5994e499342495c724826d20ca094c2f3906aa0cb119c90144a38afe0c6c81a82b30946005c09444a3825203e401283df0bee173433f84a2a0af1a544c44ebb88b23aea81dc9770d2a260a5b1cb6318c9395e6748f3e928b2514621c69312852d8e72383f11c9d2ad62e78ab492831164928422992822d8a110cdef043b48c4114821d044231c2114cc65045238ba141d03b18c909f613e82830502395a3d5cc430f55414e0ef8c4e956b2ad41dd5049804a006c08c50418bd618d2733ce67043e40ee72383e71c953f6e05680b50369377e62482c3099d2fce1308bf298a708a411382211bbd2bae6288c5307c6313a3d5cfdb18c515ee2bd87ab15d62d7a81bd1131a493f6e62f83e318c139261da846904d932761108c4398860fc41f58e429887310c724460d98d632743068c9699af0f741294c0597e21a5460246ad8d5a3f6c66b8c7aa05b14d42918bd0a04b409463d83e918ed40961f69190a043448c04e82e8a023448c04e8d07201f0b9c32f84ec9ff719741c74ff3996a0b927f6c94f084a25c27e7cfcf1d051d6e3cb875a9fbf0e5c8ff91209fbb300c0d588dc9fb745d41f18c749ecf02e47b34fd385c60b9402381ba9f9f31f41f38e8c9f970e5c1c68f0a9a2f48cc622464d8d2625422d4c5d10cb613b21d2c64d09b50cfe0f882e7067e19741d2433f83e24424173833f0cba483a255c5a90c5612aa580c0771a2d0eb658091a716050e8e0f8910922b60b8c1d183ad21213f260f4833e9f8b190c22682709f7b0cf445c84529f6b07848854f9b8b5626da7cac54917553e3e108801900c936ce10f8db29f13087c72e461182060b62118c2310c561842363c4b70d8d3e0632c8ee89793196477483cd21212da6082810910d521be09590a7242602ac0ca8bc889ef445c27b85d10cba073a068c0d116d119a6334886e829b11cc0a64f59819e3d6278dc3bf24d9095e17d8f1a833b067412b419981c606627bac17d09ce046a236c46d0c453dce32f91289ed70a649574ac184f62b020c4c0cd031106b60c581ac829b062c0a64f5d850647827acc47120493d4e6e1919a9e9f087c8c244f7a21213da28ccdc30a3115fe909857e9353195c4d443d38cfa19741e990909e8319f41e784bf0a762eaa1e9c3d30be93bbe01283d31ddd) (ReplayFast.packedGroup 6 0xacc32083df01f615a42a4806f0cb6142491d40fb85660f7c32086090cfa3e1c45d836515ea03ec25685f50b6e16cc717854913422bd41ef856302be1c9207dd07f094a01be33e86610bc22eaa02cc31b00b201bc81a820f0a9201bc173805901f6029a089ca33182903ee32c8ee9058e17dc07d8d2f207101be02c90350636029c16e806f0226152407d83b10375044e053831b206a016416e806f0a92044a0b2cfed1309044e02c80a7063640d416e806f1e8e03ee2fb8ddf0ba101be7cd811280b305741af8365206a0c6c05386090ba619f415982af0c86190415b81f505ce420432f865d058e0b146cb89a1226617d46f883d307aa3c440c281fb0ad215942a491bb01f642bc0a48059008a41c202cc06f16c609f42f2898716da06fc02c902f0dd2406446c846f1d7905266188c39190e18346358c55188a03ac0e08165029107ee3048df10cfa19742fa8097247a01341da856309ca03ec0fd907100b6318a0fdcc1503f614d429c88d283f7183422c41f582ba0c6c3208609014e19f416e854503ea15a42a481fb0cb614242fa45459f1646b44db863283eb0c6c30480a7206a46040fa44ad8bc2266a0fac2dd03ea07ec252c4c70add07ee33e8efb0de507d616e9117022a32a20aec0a7206a323416d8b5d05c207ec2b485cf03e207b40fa831b0bbe05747ed8ef71a2a191431e860b1dca0d848e691bb200a13bc05e80d508d620f43c78253209e367422c89451372087c67982551c5111666188c3918ca31ac60e87d1190d05765ae81fb0636029c81a8c8d05b607d40f685df0aca473417085692376173c80281f10b7e0dac0ae864505321164252809108d6487481944a5a38e110c073913b08c2182c6d884a5005e12b44a2893910e112b66c1812f1bb112966388c65192e326c6228c9904ee365222cc2531bf2009479a415d86d647348028467095a1164252863f19ce322c6218f35004a40f40d0815d199222946648e67171615125aec31b0c12323416d80a7187e349c5ae8d2989961b62693cc3f03f634562568ee4987f0c6c3048c8d05b6029c1b58c3f16ba132c79a4c3f86360dac0fd85690a9218246469035095a129461f8ce71e6a008c00b8e4907bd250e2f386448cdf339c92b45df8b562d122a2c9430cde215a0fdc545191a0b6c81a80a703f63f6c77b8f430bbe07d40f685cd168a33322efcc8d05b640d418d80a70c1234540f481ef20d6177c5a24d1587be1b62666c63d0c892d76592864483f7151464682db206a029c0fd81f503da07c42e68b5d06d615bc267904f1e6a14343a7802525563d9c8684c4398e230748448c6b04aa3dba5aecc8d03f6173c2e682e105b6029c25f907f0707141433041fb991a0b8416d90350636029c304836b03f615248dd838303d207bc5a285df0bc248e48278645256241c21c1c3df1e6907ee053831b0c1219f464682db206a07ec467900709e107ee0538c8d06360dac79c854505c20b6c0fd80171e6907ee25f8609164a19144db85e10cfa3bb42b1838306d607ec832826d033a01ec3928861159e3054621821f199a1a4c0d58b5c8e4b2184337cc19182a0f9c66180031a4e059c68a438389da198402583828a8b32347098ef71e860d84694831b2376152430582db206a029c39281f503da07c42d685cf013215bc2678e45128a143c7ed8f371dee3d0c277904f1dca42e405e90bd0a8a367410f8d9b1c963904727866f1c5136767378e651cd636743378e548a8b14542a24e458a1e094a709cd29191a0b8416d831b014e1c940fa81f1013246ec2a48dfba09e41c25a2cded168a00a2392c6090cfa32fc2d991a30e4937ce41e913d20f534a605384bf191a0b6c6f985ad0cc20b842e7850520fd19be238866e9a4f349c1f38d289be7323405382db1be60c6c3044df38b6626da611cc23042e30920f3cc8f1cd2384c0f38e58915701f421288aa9bbf196c32e86550b5e0b9c65186f29b4f02dc7a443bb804a0eea5b5cb6b12f5323664682e7058e32f679a8c9d8db20daa646cff11f320daa631c5390a6a25ea089c60909d63232053c113014e0274891806500ce44ac8408017036603745e5ca2d06d52cde56188eb8d2a2ada0e3c153048a47a2089c11311d618040e38a59014d23ae5e580a68227071c053811311d529662b58a0d8ada0ed2089c31b0d12180432c856d05ca044c1da48eb838e029c2b5856d05d60ed20e3c0a70ad6150c0e380a70aff180417541c78afe071c05385670ad60c6c16d860911d6369c12985e10bd6179c330838720d632f2475c0a70ada16320e3c57f038e1ef236bc2e70cba196432f86d70c1218fc32188eb251623a45d88eba91d715b42b585ed0b1e13040d986151b6123a632e86590cbe40d47b9928b096305fc1b541c78dae182481a80a70ad6159c08685b505ba071c4d082530bd60e1c8d041c783020c2c0be80ff0c1215ac383856d0ace18fc321836b038e054c88289a1040233a44df88e511d23f7c47541c79be20a3c2608615141a3cfa053c0a70afe0c6c0e385472021071e2bf90350636029c64e82e1096214940e344b183da173c0fa8c62838f15fc64e82db05c20c6c05381c7009618242b4856309c213944678af5200e2c941598a5520d632fc2328ba30962056c83841c78afe0c6c4d0857f063618242bf8c9d05c20c6c05385472286))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a0455a82b3061641545644ab58d0227043498997943e265c52b807d040a0c8467748af937214b4301929e914f0acc531830b087a08ec82e87a1015637d218ac9b9061e180c18a86930cd61a0c3e2870d23ae1d7445388af07262ad23cdc10b0f36475a570c20503ba01f466e430f8c0617d418749b581ba09c2187c30f161e26e4340830b05662b8428989b515db0c841b74ae1961e0c3c21e828f061644ac159869913721a045708ac912292b8634089b9161e0c3c185912b087a0a3c1598ac90d3217dc57686830f8a1c3434089b9161e0c3c185912b15c2095c4284ae1887a0a3c15988fd15930c8456349b58f4205ec2d4430f936a2b2418782fd1b912b264dc8ac906064a6a4dacaf50d322b8429c89b495c329b4349869917122bd45708dd30d261a643408de903ba273438886f50e9621842fb8b07045a08145fe4b0787e60fd422a4af5a59a17dc6e98ae10d322bb434187c50e1a27346f44aed8cce19ac5594ae193723f0a564c69911f915f62be8a4a956b21e48b888be88db09042364a6b837a168c1e189a694c74a9402283ca94c31a0439143158d260c524e0c0972276324214ac6931c9a26e4587804d0d26374c14a8f1b14c227045498b730cd614c434187c50bfa1e346c68b9294c33c6c323c6930c8e19ac5308d7a8c8f223c5508bed0a62191c55449b795521a0c76689b6852b2ad44dc86930d322e246f48b0f009a153c349853b1ba61a6478d886113be2ff414a807d03be16941028de719ba048411685ef02723692530c531155128ce5b8807d138d28b66a58c2b043634e24dfcd8d138126e62ef8b0e936f2ee45da895f1b1a27224cdc63f04a515fe424857e930f4a9c767809a9213388c1364317862e2422476c857129e01f447649459bca318410b8c6e8147028c84049439956349249cc243017523a6776904684cf010c13345ed92ae14c42f648d987be445a460c675040a421c6c648b18846406a156c0ad055a0a44753826d08ce191236bc6d7116212e445948a58bfa013244dc5f50d0521c610891cd250d21b62d3905f19291f468f6812b032a3ec2374c69917051b5e25b84b51181073e0e782e303d217c2306ccc520d517d634c8b04852b475410982950bc117b64ba894b1552255a2f0cfdb06d5177e301804c8a9f445c7a0427d84fa153a2edc53b097e3c8427645b7998649ac00140a3a54a01041e5402d805a028a2dacaab1a65163e1a786228a8b16942ed43458a6212dc8c34221868a43c496941af844215140d788d28aff31146da8ddd1b5e37446e58eaf07ce3d722a2c2211135134605a8249117107662d681d9071512b61cd92430b8112968278f8503420ce2245c659079e3ba21abc33711720d5a244c4e90881116641e8ff50c41085605c821487a715ec1e9433f907a07ec013833e8883412426843d39aee371c0978c8883df11041e981ee88833a6464183ed1d350f4e1f983e519090ec605c9220871f2eec5db862b177d0e0e5768af286a7195c32a838e868f197c7fd434595d22c8c1a18ab8867f16e40fa41bd95c212241a48a63159101be0de806e851b4a8c135427d84fa0a345d942c7961a29ac1a2834714c10a361c98397171909f61ca839716e106fe0df8bb8844306ac0d48b20841f196c93c8ec88403197472985d083f70f6489e883d017233aa0fad0e10c4107be64383e71d39079e7c88be883af49bc0e3c693078d070634a8bfa837f1a545d4414f829e0d348e441bd851a2fac2b98bd880df0a345fe4059978e1104436857317b901361108059009a01bc1599177051205f40bf826d03620a4479941bb9dc207a40f78c6880df01642bf806f009a0d9c81a805906de06ec0d98f67038615b46ed41bb82fa3832037c059009a01bc1728f99213901be03783df009a016481a82df1a1e42440218d2f1e2206f4795406fa06a01640268ef105d201bc7b3909c8293374c46d4111834a0d62037c2b308663c4202cc06f009a044405b8ef706d2016484c411180de013415b82b3206a0abc21980ba821b0cfc5b140a78d322a3a037c04d06ce0dbc0cb8fdb06b201341b3836f032e01667a48e0c809b01342b68058809b016418d82eb00b229640378059009a0b841b28fd11c050136037831b014e01642b5854923760adc15782b306be0d9481a810d21020b9c4d0865f0cb244cc7748fa3201a2d8c3048641216a0f4c91e804d02f205242f286151afa372a086c2dd014e01642b5831b0a9201bc1af903505660abc088810d0c12190c32085b5160e2d140e389a104a6122c2f681d7229901be02c806f06360baa037c05914b20c6c02c806f02bb15ac2a4406f863601bc3048943063640fa037c059206a0c6c053806f17620dac806906d24721b640118017058e2d1430440fba15a060a037c36100de2e8c02c831b014e182431f8567197e03ec2c785e101b2057416d82e11bda060c51691dd06a5057602c856b063646ec5d18f490dad03ee65f836100b2029c47480fb05c23ce491d9239209e4ac40c140fb80b215ac18d91bb06b60b3c173900b04e2054c10089a103ce26fc30a406f80b20c6c0538483250618242b3867d08723b5c0128baa80b30c6c053805905b601bc07d85cd0a9212fc1c140fb80b20b84053806f0b9e057418d88bb06ca41fc8dd8dfa80df057402c8f8705c20b6c18d80a70c12) (ReplayFast.packedGroup 6 0x77c4c6430986122c8a376d25522f11ba67858b3b0ec11b1e0018aab04b23562341cc1318ad088e1118c53177a311a113c6951209088e1118219044e3162196c147065919a63da81091af5199634a88e28c931a5442846478f1a425a318c52f22e118361ca8783135517d62b483b909d915f62df887d073615f2146c1d5051907060e08c0c8bbb0c6447e4531869e1832155c0b5016e18f214ac56d014d08ae2bd8c1a81472c3c039c5f5014e15ac0398693028901ce039804d059e029c2b680a303b617f43498e1d11361f143c690971a0105162988f1680e7286c053856d00e504861908288811b009c9234089a09e2cba039c0a70ad601cc349808924f501ce2df80a702422c04159868100e62c7c33281450c12023431c869319ce0aac93d408da39e2c04159906b165a129c0fe8cb319ce023402390b117950516761824119b504862df81f900e5029e3498e4d161e1a4c053866b1bad029e0538121052a013434086930d3237a42b2897d17ce0acc254906b0c5217f45fe85a510da1db492f87990ad205146bd86c715d1051602684a920d618e46698241028a4162090c295009a1a4c05386991bd217f44ef897d17fa12a40ef85a51b1a0814090878b04561e5c14e8b750ed90a5605385691f861a4c05385650bba1a0434c8d7b052a487c50184b70bfa25f48b08f268bbb223c77386491541071e3908fc082df09048378b39028b42a467340a78b7e071c34080a70c2d032614485fd22ee334c06440a78bea029a064c1971fb63bdc662863d20d5029e053864704a201341ad868102f6076c2fe86931c3a18c42b186991bd2218490f883712fa20e45fe82050b4a425c090878b0f261e44115822d0f2e1b8c3e580c90eda177444d847f04f604d409c8f5f028a05ba323c0a7009a05ec58486930bfa1a0470e91cd03b61a646f4886112fa277c5fe807d0b4a425c10281210f2208b467787cb05c2226c09a80028c631a0432345bb804a056a17ece0d25220b0c7de40a78b761f4c31885bb02f6076c05382bd05fa458c37486650d3244345c246659be232fc31b81f9048208ec130921d20d617f47a18ba306b23ec2053c5bb014d18c62dd8693143d16ee34989c50d2605ec7e181db0d3237a415e910b22c61c445fe87910bfa17241ca8b5e8a5b0b2429644db8736136a0bdc17b161d15f61ca8b3c852b1a0434c88611af615f4324417b852a01cc17a830b22ee05ec1748a1a852b01cc50d86810529153e2d288c08a5b16ec376452980323f2227bc2f91f6907c60f884f689c713bc33444c38cbe332a067c0cf1f39113615989ae87970d6c6ad42a982c60aa2060c18701810f1e2968648868b0af415f89068113373c1e381e10d0235ec92f839b0212225a039c0730d26028c6e78305077e1a0434c925f251e2ae2039c693014614a443f808900e615ac155c3c71b9e0aac1a240898d2621fc0518529056610f48d7822f0112158c1a28dcf0d02078479286990dc2051c90f43458d322ba2044c3c70112373c155c68103c218c41cd8d7a81130b3c494889d15be07841cd918a80e746bc1e5808900e602341558ce7167219747f7815120f9028e7e1804d014615ac3498529060a1eec2b383bf089a14c43418a9315ba2dfc33582c1068a17f42d28b92889b1a645d740a39f8614a433280a30986334c185843d089a0a4c93b84e30032009c7e444c38a5219947e180a3009a153c43f8cd3061610f41598693114e08ec11f84c3111218a431b84e309da144c44d8d010f961e746f4876d1ba5138e0bd82371ff23ec2051c2c32102028c271466590fe1a0432381c68a9f38742a78664889b0c2c1598645089a22040c082e6889b0c2c06c843d089a024c84082e70032231c7ed925891131914805841909d90aae1208b610676411424782aa89c710f4185844d046e138c83580af164a3f8a440c7bb06160b140bf92588f770c2c0c090808a5314a44528dd3060a14a43dd83bf0d264b2c34c8a4b17122ae44e6928f0e22300437f8df1045e15ac8ed807d11a91eee340869310fe35ec29883c70d071a64554866b157117b61cd85c88a5314a418286810d2617b42b582948bdb0efc34086991bd21ed45fe87bb195914a670e83050d261a0c2f6898112be25442948aa88d071a045238693060a38743408f1b0d061f143c689b7137e2e4a43fc305077d21760628b6e8fa71a6490647439bca2514628464b8a7229b218acfdb1dee3d0c666430f9dca3ec2182ca61061e26e41828319061f0c3c18a864b0d262a82325c315061e4a5c58787430616415415985f7061e1f4c10889b90c951d0e43f8315061e1d0c2fb87d304221a4c4e0885c90ff1d0c18a85f7061e1f4c1088b0f0136229c888869310bb257c5b988bf13922b845dc474393720c3c18a91e48c971a0456443158c9614b418a86930c062a22325c8af061e0c542fb87d304222c3c4dc86810c960acc18590550c922b24423464982161922325c8af062a17dc32586030c92042c440839310fd192632492350d05192e3a187c50d06192c3338ea111111d0e386875d0e86135c42389e710b922be4dc929b062b26e418a8a4d061e26e418a85f70fa608445878681115e026c45391110d26265c48248af93720c5433588af0d061f143ae8603156a23d4479839323a12ad64dc8b0f062a0c3c3e985f70422)) (q (ReplayFast.packedGroup 6 0x1ac62d804f0e761c0c36286b91c56088c0668de08d47038c6d6818b030e38f43518d988e0b0ee43828443233e35221fec3fd0a06037c62d80e31b5a24f609c8e3a926f36b462d892b825e3d246a4491f8bfe0132485c84b020623da479cef70b051f2e081825703561f2a2e3c5c7074b1d8c1d248b184ea033a2aac22f1162155244fc90505f6247244ecd290a21226633a866d15850d5e161835690d722644358105140d22665b48103113d223e2e783b4902b22340858a9e8f9b148c79447c386020bec47c47bd8abe472a2d0c375089211e42d08080890f121c65b478d89d22f92363c6870ca613c46539213192637440978d7e8ca70f8431dc3db004a04a22dac6c70b6918d600c90308c5b18b421446338a96161a2f5c549237635b21e4d02307923a1c2eb8e328b671e344ca45959e2606cc05d44ab94a212ac4d18ba11329162e3018546895725fc4d189e088db0c3417d890a83a316b46858241013611b40e88a62839b0734504804d1c162bda245c2a1051107365a7848b039a18045a341cd839a078449e41cd8b16073456985b318762d220e6c58b0b662d3c5a485a5039a2d2c49e81e10b861e2c3cb84ab14fd07365a78595127a16fc16785b3169220540b789b31b1a1e5438a8afd14fd05be12082b3087a2bfc65991cf011a010c0e682c903961abc59c816f22a9162e2c5893c8b672d3c34985fb1699165634b8af68b170be453f448b8d262d3223dcbdb1c320fd41f48c50881746546bf42779ce638c473a8c731cba00bc13b83e7043e0a9218bc1f303d600a20a2c14514e10a86191804d064106a634a8968827721f47d840cd819a09647f481a9054104c61c0819e80bf04c423d81a706460dac098847b06420c8c0268f4b034e3df406e8f0523e2017c17380170276162c2d9904f09e240bc6608f810916101c2ca9266827704c423d83210646107c026413188f6069c2f5813b02620bfc1b680dd00be00ec2058d7485ff0c5c17f440b84b6102c20a841b1e9635bc0018d731ae2413c2788cc109de0edc82d87c08bd73d2c67f85eb0836105473b8e73083e019c032809d0156037400b87c30c6517ae7a58e79026635948918f6301be43ec20685ea8c67049c8a484ef15e239d22f5ce7919fe39dc73990751ce916ce72081331a9503ee04e80fa8b17069c70143cb91320f2c0d58b1c8a0f13c429f825a88f7181c12dc06700ca02ac00b81248473140c094422384462b1a0facc7918fe153461b40598ada159c11c8507014a181c2fe8ec7237e00f400d83e10392096c12390bf0ad602d405c82930872162c32281f5080a106491c8617052e11ec02c807303cd11ee7608eb91ca23ad47388c9b08f6175c7a7425b8472141c05281f90c0e46fc02180472522096c0c191c906c2185a12dc507014a181c2fe81c903b608bc850856b02ea16cc1b5829d1e3601cc2f587950e02096c4de45eba12e2e442e445b38c0e185a0f3c1e715de2f5a283c603014b159c05282390ada0bac3048d0f03f216cc65f804d08720ae48d1436387b217ac77a85070c6908e60a98362814b18040fc91bf002e18cc05280ab0249029602681c900ee029411c824706c618ec322423982a6191431c834f034208e2319d1bf002e15b45d181248b4741f432e820c88b70acc136843d20d6189422d8e22879f0f3c33e86f28b1b160432991b68b0311bc22287cc83cf2bbc0f344f1825204ac00b92c88883146c28f895687a7247c7d942678d3a24da0f7c129225a005c01285f482bf013419185fb02be0074094415f82be15ac65d804d06461a1c220804d0646057c2b68945076a0b6c04e81ef0b1a24a20f7c04d128a0d442d184410646057c2b683b505b602748e686850b021c1c4958e9b190e390474e821f1cca099c32186411a123a7c752844b15d5057e65d804d06461a1c22082db009a0c8c4a2815f03de15a446790070d0a13c20f7c3bb0251057e22082e105b6027402683230c6615a42b184ed228613141ed81b702be0f4c4948e23111e0d4443381ee87a7168c1a883d28c67110417082db013a013419187070c6624a46c788f28c6706dc2d183511b8a321c0978d748883013419186870882484c80789450aff15a42abc8cf025111064c68945088215b407d83b50a86163402683230aae24a2220c7bd131a2514026832305ba448c22090490c660f6c10889af036e1c1c2a189291336227480584c10afd26be89182dd0a8624a44da8467135d26d67e28928935f190c13843d3836e161c1e9499789d6110207dd1231e96019c84082e70156036c2b380fa8777005c1dd498d809a2bea4a8cf4b136a019a4a2c04d0c020c8a268c4d102b61d3a49ac0ad205123ce1a888f29253094c342858091e707bc43389a7058e06f41e181050a5e35fa460d1971f9d22fe1ed8e8c8f731ee41b7447d9c6a11f471e463d8c3a18f2457c6031e35229e0268616913b0ae43218cd6912f28ec6c98a3b198e3462447c5b719920f9460c4889a0c209c22eec5dd0621086610c8a76910316c40f585d090ff301c8a1431186222c2a43ece5b1d4d177634a86990bb901ee34a807a851b3bb414645dd93120c3452e431186221772432cf1d1e451eae21a8cea843308643d546838d06304c6334837983e24d23e9c4251a191f2e78a81728f77042c4ae478d938e042c432478383c2) (ReplayFast.packedGroup 6 0x2b4057906119de036c62d847306da0de42238007171e1aec35b872f0e42092c2b98426800f020c71c844706da02f4056825104b209546f08e2720ce182c95e4001810638e471e847306da000471a800b19de02146d680db01c2316c715802b008a38dc223800710ba0a7c7fb404581b6316c01580e11c5601140418e3908e60db405e802d09363fdc3a982230d721ebc1288255080900b60708e2b00d6014c0418e3908e602f405780ab0886112c0688e331c4e0dfc89b82750876182c06786ef0d8a063c01640cf86fe08d48268de0810b01140358053010638e4239836d017a02bc0c58085035a1b143a880cf0dde126c62d8443088e112c06e8e371c6638ac01f84170d45021602280831c7211cc0678c5b01ba38ac13c82751c62389c21487530e7a1ae40428e3706f2111c23c84271b32152c1998160810b020c71c80bd015a187406880c31bc20724833800904a20ccc1ff808481a3110c2258af906fe38ca067c055034e02ac49b404580a6020c71c847306da02f471f80451c56038406e8dad18b6033c71b8379088e126c00887550ea603d439e862c819f38fc0228e2b01ba316c0708dad00a60db40418e390156033c3e487550ea203d43be862f01a2053209bc54b226d03d61b680ab0e5e2de4068c4ef025e1c12067cc5b1b5a062c03580831c7211cc1b680bd015606b47b287510e5e04e424d812f1c76110c6a483c9009213a41bf8fa4808b014c0418e3908e60db405e80ab04f603443a88895005b366407a81248017000471a80531c7a0db40418e3901ae03547158dad001638dc038802d1c7e09ec067402d9c6e0de406a8dad01ae38ac0698c5b00a6020c71c8e3d06da18a4022802d1c650116239802f0b0211147fb87550ea6004411287270e7a09d41cf89430f8d00b671b807101aa36b406b8e2b00a6020c71c836d005a22c4713402d808a035c06980831c7204dc0168265238100b662d8223005a3782005c00b026f1ad43ac81368017020c71c847306da02f400584a0826f0db40418e3908e60ff2005c0d51b5a014c0418e3908e60db405e87550ea21cbc09b81ad112a002c6cc83c509de429a09bc0d71c56034c62d80831c7202bc13d82751c7e389c30e81370876009c1b880090f62174c2c1413781ae38ac13a8e2704f638fc0698c5b010604dc71c4001810638e471e84730002064471b8385033633bc06980d718b638ac13d8275085238fc713875515f21ac409bc08b08be1e3c7198223026d066e71e80831c7211cc0cd86c10eb210a20cdce3d0002064471b83850336316c06e8e2b04f609d471f8e2715f218742b28efc8337064471b80831c7211cc0cd8e2b01c236b41ba812f1a91066e1c2836d04f609d42148e3f1c4e1d5457c86b10886066c14f87ae87ff059c6cc43759b5a02ac1ba4191810638e423980ab07fe1d543a986b10e4e1cf435c81911c56035c07080dd19de36b462d8447233e35241bac1391c76140c6254191810638e413c827b04ea38c471f8e2706ea33bc0c891b7076e152c2a68163033a36621bac0d318b638fc1b680831c7201a4719802f088a04dc1ba87c7073e08944a143ff86da020c71c80bd0936111c2228cef1c66035c715827b07fd00060418e391c7a11cc0008cef01a603542148c5b009e36b40418e3908e602f43a88895027236648a58e3a88530db40418e3907fb02f42504001810638e471e8473017a02bc05680a9000236b406d92dd18b638ac02783fd112a413c6cc43ff80d238fa1fec36d010638e405e8751093603442258e3f032301a4719400798b600ac0278e2b00d6020c71c847306da02f4056844710ba126c7fb825104aa1d441118e27112a064485e8d99066638c2000c06b010638e471e847306da02b424f84ef07fa1c840d6804f0002001c62d80dd1c560ffc71b844710ba10a4128825904aa182c6f090671c4d0ffe0278c5b081a3baa1fec36d010638e405e80af0ea2126c22584471c6638dc1ff8eeb1c76100c1fe449f9c7a062c03580831c7211cc1b680bd093e1cec92987510a96126c2218447111d127e1b6804f18b6103440c436d810638e405783e1093e38ec1f783e91c6638d41be83d706da142477a493d9a9211fc71b436d810638e424f8e3b07de38cc1fa8c5b007e0fa471a837d015233b406d8dad0b3e037449e836d044238c2447ced71c6d127e44783e1093e140c065449f911e02bc71f849f1c66140c1ff493d815602b40548ced06b1127e49e8e3d010638e423a80bd07e2316c06e80d301b638ac6778dad089612042cc849e927b223c1f080af015613f41eb80252291223e1f080831c722ccc71a83e31a0e38ca351c37f15f210ec1dc8e270c16173c11a8de08903030c7818de088ff058c0b38d9901de4692202c78f1c4d020e041863f1c7d020e06f8c5b01c636b42028e3b010638f4207c12f09fe36ac6a44083880a38ec04180e51c5618a406f8c5b009e036467780e31b5a02ac240818b226a1cbc20c83c9221e02bc0558503203d0f2662d8dad025e352462584ef0a060f2471a440581be038c6d683fd8272316a066c4051de9020e06f8c5b01c636b449e83fd1c6a11fc0728e2b04f6037c62d804f01b233bc03580e31b5a02f420786a30d8a1ae404180cc8e0b312c6a44083809600ac2e787051a1e0944041901508863524274888e819b))) (q (q (ReplayFast.packedGroup 6 0x106471c4007805e001c005817f1b59001e0058dad194e002c6d68195000e38cc00081251e92005c6a480090a0638ec09a871f18b50026677800b1b5a06547a48d490062413c6cc8169001e049400e800d002e13bc0628497000238d402980091c6e22f41f08063166500260058dad032a3d246a48031209e36640b4812501d2009400b8023208638c40c68f511c4e0a1c7088008801f001c719800b1b5a000476d8c5b001e38ec09a802c801f00040038e331db6125c0058dad032a003c59985030255003e017816319de00040038e331db6316c0158e2b001e37841118fe91f2e0172007c035005e001c719800f1c6e01e41bf804b0826173c82583b903764804047400f805e058c6778001000e38cc76d8c5b0056111c237800e806b002c7f88dac806703b43c6402f8002002c7728dac801f031495b8080800f000400383e107e2019c62d400799de112c1c88497001636b400780070066410c0174033801636b4006844b018a00cc0b192b7076d00ce0058dad001a112c062849d0eb2002c6d690431c62316c027806b1f8e061436682850c8238fa017ce3100ea01dc03c8dc31b32389c23583291019001e0078c5b1c5633bc003844b0d761cfc3aa87af018620ec12882551bc238fc71381c90f1e0a4c1248e370c164b6a003cc5b001636b43978007005b3fc46a44007801636b409a8e3b005a38d420480070a0647ac01280f91de60f6a016c1950be61f02007ccef0002019c20f840d1c7641d471a400d88ea11cc71f8f1f1c79002e0058c5b001a35240998e3b083e0004033400d8016316c0008f62801704bc09c8d491c7603b411c800d00aa069c09c8e3b005a38f40978d4901da031c71a847d209e3664495800b001e134c27485631c66443c01783730066045c603804119de059c2d086c3089638dc22185971c7100ce01781a11c623664036818b01da031c02791c905c600cc45d8433217e33bc128827f02ce3eea019c37300da062c063804f1c5609e47b2872f078a13bc094400b834202d40588e3d031603b4063816300660b8c09484fb0a0a04c400540338342058c05a80b11c7a062c07680c70f1a04a4005c055221e38cc7188d9908fa38d4076804f09de13ec282803519de01040058a2303aa09ca007cfd30235002603582470012094471f807f050a1a9a006c00d19de01540d381391c7600b471e818b025e352407680c7126e3e648279213047202c405a8e311b3213bc71a847d02ce003c2b3803307c2016c599910f08ae01242748e37023a1534161804d122624841a1892c806736647188e3d006a38cc02484e9023a0b7c16190911bc20dc41bf8033078a38dc713872d0a9a231c39e860b085900d66cc8e31005601ac71e804f0b42408c71b872f1f9a3d947138285025a38fa007ce3500aa3bfc6f0800f1c66443c1b983c50e5a1ae47f483b71c56190c71c400f8cba19642748e20801b197432c8055034e04e471d802d025e35240768041242608e40c08d5f09d214ec11e910f1341002e71a806d1c4e09fc7a88fcd0d96003c006872f0df608cc1e2825116661acc887400781ee140c8f54001800202ac07b81248003000462d80071c7604d46a4800581563d22000c0071c7600041b680831c7202f405580d301b633bc6d6859f001638cc225800502c605ac0b38d491b3211fc2298e370a9611bc0e391b6800b034c67780831c72002c719844b000a38d406e8e2b00020db41db86c10eb220ec71f840d0a16032a005c0051c6a0004057837d08060d8a002c0d319de036c6d680071c7600040418e390152002c719803f000a110c2238e3706fe123490d872b0f7a152c6cc8167030e00d40a580e9144614347eb40358dba1d640dc4005810638e423880db1b5a034c67780071c7600041b680ab1eb21d543a9872f0e7a1ae48cf8d49006a00141e284ef189500d60698cef01b636b48cf8d49017a02ac040808502c6059c2a584531b31002e06d8dad01a633bc1b680831c7202f422580351eb21d543a987270d720e7401b808109a635240b191c2800f00040038e35008a33bc00580d11c66020c71c844b01ba38ac1b6803b1c7e20ec3a986b9090100ee02980831c7211c422580c11c6200ec8e340c181b636b406e8e2b00d6062435b84808077020c71c844b06e611c4029836d0a9600ec6cc855f1c6e27f42778cd4807700d40418e390896036c6d680dd1c560db405e81670d3e0304361827901d203ac2698e311a921a4401d811881a3105400540cf9c5a1de2005c001015e002c6d684ff23dd021605e80ab233e020423b893c808b000406980d5005b36b4005c40f18b5001e00080af09fa102482090a28003020c71c80af1c7a00042c88e3b000e38d4204800b01960f744d48ef28017102428084f91961001e05580ad015e020c71c8e3d0b3236b48308cef01b6316c01580e11c56164471d836d000e38dc0058443089600b47198e3f06fe09ec02282a50446173c2098b30808b38e42258e331c56094412c82551bc2389c02591c08017001c71b80ab015a02bc0418e390b3236b48308cef00d6036c62d804f01c238ac239836d0016094412c82551bc2389c3c790671c7e182c13d8ac10f9e15e47fe8756801702ac05680af010638e42cc8dad20c233bc06d8c5b08e60db405e92b70f5d001e0418e390b3236b40708e2b0156) (ReplayFast.packedGroup 6 0x181c300855686e30d0c0b1835d066e1a2432c80ff05ca2e7c1b18001040a242a1a1cb9f06c60dc41a1864900fe0cda1a1c35d066e1a2432c80ff05ca2e7c689856b007615dc1b1834305f601fc47b43438a3e0d0a1b8c35d066e1a2432c80ff05ca0dc42b5895f06e628ba1b8c3370d12196407f82e5173e21e41b8885886bb04241ae4373973e0dc21aec35d066e1a2432c80ff05ca344c51c818f120a12d430386011426294c3c0875b11690dc610282f906db00041b1c78523aa0d9a1aec6890cb203fc172810906650d0e7688e96866f1a2432c80ff05ca198c5cf8d130c0e18041a189ef13ea23c44f589f307860d1c19b89ec868f180430386890cae344c1a343438c02181c07f86890cae344c1a183478ad2155c276434382120d0c2b6810311050d0e30081091536181c53e8b9f153a344c54a8a8b0c1a00ea19bc517072e1ba2199c695031d029e05388d08657450c276865f098a33f418b84d10986072445c43298ae6232a10fcbe11846089410f8d30864f42fc9488bf280ff0c0403f4315840a0a1a17bc4bf0de50ab65f888cd1e5e2ac2153c04b20050a9602d896a83130b3c547860115620a9454082a7072a17243ca87150312221c156861083130bdc0c48d13154615ac303803b1f962a020c4c56d151e15ac01d839b0b921e4c3b18315156617fc0c48a80862b2a3c1cd85c90f2a1c5417a85a502120b5432884ac85ef0bdc54082ad0a260c5480982f785ee0b3c152853f00762a8c08490e50ec215b43c885ed151d0c5629e855900750bde17b831505b21c443c890970bf62aca18ac109056315ac01d42ad861a2452153c1e112290a960cd8073156e24542ff830d03c22acc2b5888702061b6a14fc2bd1f59005600f801503ed0a562d284f703c243da143c87100010a160f082d9064e0e94389427f83c23cb213dc5350a5e00ea13cc90b020a042442242759eda18fc42d88b703f2125c350817b09aa17ec30790970f261ce413a8c4f1bee385c67186191d8e378c2eb813507ed09d645b8395072e22a40818a14800f01246038117000e289a139c6071bdd09963028dee81034a9c04040c199fa030212ad2790b1d092e07b81288493038c83640d38cce034a11cc01f0a5108d610185e484670a64156420185be080210ec53b1e7508360548ec283ab040c2c941d18a5617041cd8612838f194c74641bb896e43e475f41b99b162ec403341ad8eea12dc29589ce8333389455b415d8c0618042fb815d16162adc0e0897b040a0a840cc41a7878e00ea0aecb050d020acc0cd8321051217dc3018785033201540d38ab316b225dc3358539113608743e2815d0e1a095c93341a78cce180c2fb81a7122a24fc29c889b0f8a1c3412b80f124cd069e3408205150214e402d821d0a92139c0ae8c290206221a0cdd1f9031f17ec30380b113fe065402a818e832b4734763843c831f02c44ff85fb0c0e282c47e805b032a063c52289f1040a06640cd8fb10c02292c15987fd18ba31941a4896f02c215a42b5816f0629066e1b08785187a31940998f991849066614487850001065618089f0831f27fc058860114861d248c186870c0e282c47e805b1eea30a40c78a17072a31d40c8c4e50769063e2b4856d056200ea058c18f1f8629243038601016223f45058a43148a264c0c8805b23a506460c788fd148a08144f840b1816227c20c7cfc30bf629220c6c2bf03c63dec388870b0f4a1c74876868d0655020604081d0831707842e490f505a905860b086072411059e6b586871b050586904860102c2059a0c4c03b072e18c20b0c16115c5059e491816713f6299456a8ae315b6061e1ca81e1231213da0b5c7170f15058614a8ae7131e0f840b0816713f50586491829515ce17ec0b08ae482d3445c5d54167809a2b2c34b8ae882c329945be82f922d505360f086468297445483b413180fa1f2a096c10311a5049e1d78304823b1db4849917882330a3c79c826a81f3329c6c440f5946601f45d640f18c021c8a075c2ff009a1772074d0e522e20e4c0e640e18b9e0d1c18b40db81b61c6c81e40dba07a3b4c1c485d081a719b43398bdc81a316bc2e840cd9f1231ca063c0410086420203ac075123903164c588f111c2078c48b40c3959a26044f181dd14a503066738336817f24c44bb40a591b60c0447580a50602262205ec1db128502c618088fc814b3934561408f8d2a27e4186889e810b29ec189891c8107041408189ec810316b410681eb03e64aa421b802880ff081400040799a8a355c10d8c3280134a0c00440758d2a245202ecc81043e398a027d08b190100ee4ab8a990076289417c82bd009e2ea437e916b174d00ee54c8957009e14cc90a8d7b063621c401d4055813a2542027c5fb1af5011638b82f080770c040004037832e4a1201ac607009900c6625812701f213b2017c40116b500b6333889880571254913400f86ba0624381400d80e211bc2228ed88017121406640099dae1442003c5cb01e10006000800b1b5a003c62d8007032a38ec09a917d1a91001e0058dad00023b940048163001a33bc0078c5b005602fc027806b000e38e40058dad0c7e190c71f8e2b04f600b403f86b70d7e1c24153835b1ed206640c292c11c7900b6128825504b2389c0528de0801f00040338007083a38e2006c00b1b5a05fc0174009800e)) (q (ReplayFast.packedGroup 6 0x2532074c1cd01d2018418d8a37154e062c5bb40e980c20bd418d8009154e15a451b88c504ae1c4c3b18103039a2e74297920501d22f142b28b768013018418d80090bf605f451b8aa70ada2ddc30381cd031718040c5419383c20e6c16a87110e261e442e3418b830e2f520bec5fb0012018418d86010c0e15b42b583b50112062c0dc817d037e094c3218192837f283c1148b3d15ae06fc0f0857d0dd505f60c5860700c206e4300856b0bf6025418d80a107b207e405c80af016e084c0be84c1037f09ec5ac852b167905f60be8060831702242fd8607012a062c7b383d88113181c2fd8088831701841af86070bf602240c94183898204cc10f4151837e19440c54045857a19d402240759aa6000c6a78af11a99002630380090ada01d42e980950cf618042b583b500c20c6c2b381c70112060c0c9836505660adc15786410c86054412980b7024608a421c8bab0f06425c67584b30f1645843cf8a89133a2a141188a5e8327159c33d8edf1e920494265851103c60dac0c98a2883c709247b886448327471c95886448307174c04a80611bf240f41ec80a10c8a02bc05b817d86ca05468278f49024a34140c14089812a01840a88df9207a0f6432280b706be02220a8c17d02a634842b380950cf601840c98023002e05442658e11245a1444091835f1ed633d432241938cf62eac32d81930c42190476f8124832719ec5d5865f0cb634bc394417d9a42025433d860100c20c6c159816f1dbe049401180171e1e48b2050cdf9207a41aa04ac67b0c02018418d8021004a006c2648f0d07a202341c48387059a02540a982b3087a0c2c19884b0812b20f43578621255a090c320836b176206c405040758ba601d40be806100ea006c03285d3004e08440e6856d06360f748618b5b1b1e02bc2b5906b021a1804383809503f2081411a8515151905f62b681cd00c2006c032802704220c6c2b587070e8e094c3008643011a130203ac07500c2174c0e683db0ad61c1c6c58d07225601540dc80672246019404e80df06c21e1400c8193030608148508ce9133d01d630085d3039a0f6c52c82530c8603e2004c56d00c20c6c03a818f0c0e18042e980c50cf615ac1da896f038e078c10c924902fa0dac32186410ace03b47a4902f016e00241ec82e504a637546e6844514090866030831b0ba6031430086070ad625bc0e381e3031e08641b281b10982473c0924219876a018418d85d306d63ec415b86430c82413c0c18095002e006c092902f016e0f6417282531b9a281c502839b0451078e030831b06be13048e78f34838f181c0308f4b0372448c1b08e0282c709c401e86bc818b08443c291d50046327203ac061063627bc10285d305ea181c30081cd146a016c8e98991032a01546328e15033501866898b9f03c60184303804d00ea27bc47c836300fd01d6303804d00c2066c34a8607009a01840f18163173e344c50983c30a46194c9098d7e80c3031416786890cae2e7c68986070c0201d40e3870709da158c030856b0f66301c2c383db06c6088c1a386430af6086462f41c7838e01d43008607018a058c5cf8d1303c20b3c19b846d045635b47038563239e42ca19bc30d066d01d630380c502c62e7c6898def06860cdc17d80748687148c29a8962866f35b489188c11b1e43120e3c6010c0e078c5cf8d1304520cdc48b896507860bec29181c6866f1804303822903c62e7c6898337154a2aec55883c30aee148c1868e8d21463a5a19bc37303c50be610282f9000104661b88a86818b180408c86070452344c5cf8b5b06860b3c0f180c5051245dc580819714b22b140da8fb702de44ec83540c5859e07e40628aa512ca272c3e18a10818b0b3c1e1833703f203142918e1a82330db42df82cf0c0e0d0c1ba82890566046403a82230096033e04680ce86eb2e7c1a1836d0b7e0b3c0fc836306ea088c03a43759a26078c2d2836d0c0e0d0c5cf8b5b059e16fc0fc80c5072217140b187950e2a190c23d846d05b10db617d836c86e31a54061436d857a078c2d2839102c645a21aed0f522f10cde17d85231d190b967598ebd0bae393a030cd8b00c10a0e14184a307e60fb4721421587b60f74013821480c313b4030836e83c7180417282cf02c62e7c689833704a207e40f18bd9157a2ff44c180c305f2381c28e860716cd078e167825103f21a54559897711ce078c17c8e070c0e2d641f783e507e63814700840718990cde19b8b9f20750cde5cf8337157a1a54559433785ca0b3c0b18b9f1a260be41ae81e11b220cdc38c87110f2234941b68bcd10662ff44ec8bf902de1dcc0b0436d85ca0be41ae81e102c60cdc38887911a4a1c4c3b1836d0a3e2e7c689837086db0b941678163173e344c6b68e0703f2011c04681fd06da0dc634a8bd886db07240b186890caa2e7c84a869518162ee459686270ad2158c499435d973e30120f1cab317e2276415e81e311450d1e34180011c12086c63f433785f230d2172cb9f006a0cda0dfc39b071a136a0b1cb9f037e1a2432c80ff05ca058c19bc33314ad06fe1a38163173e04240df4163866e1a2432c80ff05ca2e7c689835d02c60d1c4a9820506da0be45104343a0a23b8c1b7416386ba1a2432c80ff05ca0d0c0b1834706e2242a1a3c0ff068d0dc61b88301066d0dc634480ff0cae344c1b8856909da) (ReplayFast.packedGroup 6 0xbd425b8b110f36245c483918d21060044470824112310226423884b10a6215415e86750b4a15940dd884e80d301a4044853504e502262fd860100c219ec18d80890c0e01d2044c67b0c0e022413c83b50c2a35e2044c07520fe01de04888cf200e01da03ac219038d01a603a806105ea00ec42881891296040c87987110f2201a2041c35d21e501d6030831b09a6042408d86010c0e37bc1da86150ed101a62fd86010c0e25dc4ba89ab1bdd01460068061000e0bd4028856d0ad60ac408486010112181c1a28def0c2a09ec86f40518c0e001c028856d0c0201846f7853505ea15ac1da8615128e12641aa863f126a17ec04a8eb10426256c81e8e470bae3aa2028c007001a15b402880610212134c6f7853505ea243415e86010c2a437a028c0610212134c6f7853505ea110c24c839322e21d843b287370e2a0fdc7bf87471bde0e4c22185351c1e18fc49a85fb01123ac410989250bae391a006c061000e0c6c006805111ea063c2fd8601120215ac47f88f70b4a07442b388fa80a3001c2b6800d8c0e018418d867b001a071c2fd8218801b01846f7800d06362114028808300ea23dc13c852f1862102c034837d1122350c2fd860120d6191490c88df06ca47d44d640759bde19ec2b488f5031e12640d585351bb201d436c408380a211940308def0636211433d8083209e024447b852f1992038c12c4091897e01d45d540838bf63b4a028c0611bde0c6c83f88f704f214bc6bc83970c0223fa006c25b00c219ec7b690fb1e960c6c422840d209e071c83f827900063f6400640078bf6001a025c5690235010e09480f9002e4a82006cc19199216dc83a88968013000c0fc80091a86350469d90751a790026421898b040a49a2003c6070012018418d8007001a03fc0628051013a010c025907f0c1e21ac02b8205021a05f4141404b8b9e012c3bf81f880870144030831b0086020c2e780ce8107018418d8051013a031407f907f0c1e21ac02b8205021a03642338f8c80af020c441810910d1014602b82b300a101d607b807480a303140288f4b0982035c06a8ee480af01447a580c500ae130404880d7826610aa048c7a7002e1b6202bc0611e960c6c06b8c9f0122451c2b4886b03c6119c12940518616018402b835f0cf6413c028833b0672197c32e80f705922eac41e864121810146030805706ca03fc6c580c5209e044c185867b06360bd402886011086190c074916f070240bc09280b707b208f423d886a81d303fc83f860f10b621ac45b88e308f61e1c2a7833f10f621a40c6888a80ef078c87e4057861632f4030831b0cf603140748057209e01dc07f8023002e009407b812300ea1d3c0328f53245a21ac7b5824306c216b4089916f10861914695827480af03fc02880570046005c01284cb00ea091c126806510b621ac05c84c107b219843a185ad07da0f9445b916f20a503a6062867b00c20c6c827801100a232f407f867b002e0194260807510b604d460b40758996009400b80e920fd015e36c81250156019c0c1842a80a3197c07b82cd037e2eaa008c33d17020cea006c00d0422084c011925c801b001c33d800900c20c6c03a81b9022200340088bab01ee07ea008c8bb0461003608880610cf60c6c0e3825b00a2087c1af8a2d0502068c5d584bf043e035c0308365063640bc0928079030a0acc30086430c8232448a3844308c2094c11480110f06015c68e8d3b1a8234fc2cd800c8347035c00b82b301210446030831b0cf6071c12d8f0d02220d941af9035046a18041598643055e19040d18023002e132c11585f51ea6048c2de8d971e2218943d5842f0add068e5d58125098e12fc0d192370225068e0d180791142499c13d91f4846b018418d8601253108ae2658d348223018418d867b038e096c10f822b04b20444288865f04690446030831b04d204445a9902e822319ec2e685cf1e1a333c44081f304da0dac9168291022109a6030831b239e40ba12cc67b1daa227211ac67b00c20c6c0fd8231899632f20fdc1fb175508ae0e3821f0156049426580f703f7405c8e741b98012018418d8219037207ea10ccc07194507ee003867b0a1201840fd8219004a028210cc6d91e6a3ec20fdc1e3209e20f418d81fb024a1b6479a80b5016e0f641c486f706d62104320862083f70c6c011802516a603dc10f866106be18047a981fb0b79078e00b801b037f3b2c0924011986230b46108c2f04f600420bed03d0c02023203ac00900c20c6c03a817d01da49fa0bec0611a0e30946aa81391a3e0d9436c821f0b9e45ba03ac0070cf60024030831b02fa01d40e38c251aaa06fc09c901d1a3d071e17b811a837f19ec6a68c251aaa354c6a7813920ea347c0018feb113901d66c5912b224602741348d47000601d412c8d3082fb05f40dcc06700ca02bc961417d907a05f481e83d9243202dc7a48d4d184a35546a98d511aae16442c6904f0a9a34420bec025180e30946aa81390db2347a074c6610b9617d2003c1cd01d20024030831b00b6001c0be820509e2496c0c5cc650266329c61e417d93de040c4424007839a016c074800900c20c6c17a84f10316301c1ed86350422001c10289ef110a2a8c29a81ab02fa311436783650e1a2ca426040078236073414186850ad2001a0c5c05b186214d43428aa3040a45b4612417d8356)))) (q (q (q (ReplayFast.packedGroup 6 0x417422681b5045e035c8ee80d901ca05944c2903712fd039603992be81b303640398693055a235c29b8cc881b3070478d8551023a2afa06bc26124ae178412740cf800a07a405383a1196a176c5a080c520d614ec277800d019e001405384bf1e32076c1d483910c52186c330866301ca49b40e085a50b8a1e2c3cb854503324a541029056819f00140f480a7074232d42ed83ab0052158c2b5856900d2033c19180d701b202ac22640d9a09e3dac04440d78ad6116a067c3a10ad2100411e812323963dc43124005814e0eac1d090db204e436c05383a1196a15ac2b48005003e033c88b80a70a7612fc2008bab0cf60c2c19140c58822029e29d8569097e09445e1856b0ac608740628eff01b2333c07480d705fe0c8c07c81f110e2073c1e686f306a64984210900b220a2bfc1a88277014e03ca07cc56b018a2f0c30187b281d32f0c062856b0c061ecc06c8ccf0ad62f0c0628eff0a760b8493181cf1e621ee41e680e3084103960398f1a81b30acc5e180c5008e03640768ef881b32f0c06280d706460bfc782804703d2190c2b48bc30ad6360429d856308423b5c1e68ca50be22c3c40f40d79eee0b8488040c58c0e08742b48bc30ad6035c6c0826f1d8e036486d853b0ac60c8c06280cf8a7604545e482e2818b301c0678439018a178a067c2ff1b0205ec067806101ca3d8a06cc2b301af15ac2b48bc304e200160028236819f0c1c18f81c1194a253c50e82f9152103160578f6281130acc09d40838ad606da03cc1fd21b501a631189330c4d01860bd81b7064a06bc0008db91b5231046de8cd1043611244a7405792e225744938b111205010e0d8836a806f0d9c01b836e802705fc1b740118cfa3bba004c9db09c62f72003c5fb000e13bc278860100de010c0348043000e13bc004812b0c0e2e8a004c06f0086004c00384ef00c20c6c30390a72426092c0948ca700221f444948023002e009402b809910d608441ed800880df15ac30080610636001c277806f0c0e1ecc0f7406f80de001c2778079225a13b203cc00709de484a037c04300c201bc2b18013000e43ec0448365018a17ec04183ab254213bc8539213022601e427788c30aee0ca203cc4ef184e01e428f813524ce062a041c061000e13bc3428082818b47547c585f90bfe401a044c00709de03e2041d12d2426092c51581ee80df001c27785630b0d015e08d860f00ae283c59e8a3d1505015e02d85231861014667383388087018418d8043000e15942b6856900a2159400384ef0b0d014608d819b0a3e13bc51886651b09010e30380510ada010c2b48013000e13bc030831b0e0e020c03785fb0112350c02b860f10d60f0c1028e1b042a379a044c1dd10b63584112821718623e3c6aa406f8bf6014400384ef0ad21c1c04191d51b16001c27785650b0e01ba041c06106364022028c60100a2018400384ef0636473c0944051800e13bc27885650ada010c2b4800709de161c00384ef00a217e4302870700de0a3c8ea826a80df004c00384ef184e01bc2bd83c300b6194c649405180a2004c00384ef00c20c6c044808303c2079c6c280790e0e17a42ff8b2d0421022627788b700ae078404491610c1e17fc383864f10d5022627784b905521b5a028c013000e13bc030831b05ea014404181e103ce361461980790e0e08942ff91d51ac5020e0038d430a36147c01d4051916e015c43a81e12519010e2b48061063615b408d4013800e020c009808900a215a4021401380a201844288007108e004c18d80ff108a031442784b90ae62792062c5630111004e03080510636211442382bd000e02242b1884f018a041c08088510cee1f5c3ea84ef05ea41dc595814b0ede0dec35582ef05e20a040e280131e8a082c2e985a50baa214c3638264818b158c42784ef1da236142b9885081130144030800706360224423884510a2212c75188588113001c03084410636014413c811b05ea022404a890f122a47648ae8f8303561d9448382bb1a5a1b941b0919903a9025609e8a3d00750226277819b0356329c6964043800e13bc0948ca700862d5a041c52304e501a630383b480a3001c277804b8ada004609487d1002e21ba003c06105ea001c18d800d11f200444a9891100960af44b190e30aca2582025c00700c20c6c00688f90022254c48882f51292012c4b282bd00a218140e6405182120e4c29790de809700340038061129200444a9831b11f217ec4b385a5021227542958962802315ac00840458352258a008c00d0022181c0e6401180c20034003860112ca24442fd896705ea0c6c47c884d020643cc3888791135615a44a4400d800e0034028860100c20c6c034804b0ad209e417a80110bf6020c4ad890f12b243cc388870b0f2201143a088e4808b15a4030890f057a25644ad85a50fda1fac22182f506b609442b2895522ce01141bb84bd040e08240448def07320acc009870904f60a8c6b0408987c212ec0f2921081070044030831b00d215a413c860700c20bd46f7852f072e245c902856512d900460088061063601a4025856904f235e404185ff04f637ba041c061063601a4025856904f200446bc82f5010614bc13940838ad2020a008c061063601a42b4827905ea0e442fd80890aca0044041c95b121e020c4ac401185ea004448982bd1d4214ac4b54011a09e) (ReplayFast.packedGroup 6 0x6b403f41b98d2a2f0206bc69501ad06b60d78607035906be0d28978835b013408041a9834a18044bc41a58d2601ca0d1c2c3067a218c8f4419d809a20da0c6c03b0212066a0c5c3ef0305062607190b0830b086c000413d827a12aa079c0850306408402d80f306a231ca0c1c9a10bf606140c18b66830b2684300898d134206141998a12830b08a46f7829515021a5454441838d2a2d620bec93904a905ee026924a825b04b40cd416d9312077c604416584ce25f20b1cdb3188103a631f80e881c327dc102890280f70ad48b9402ba496007e300860309160384835801f0c0600ac120907b1e7a3aea015c01f052200ac07880e120d601ec30086030566334c7ab834d1a5615bc0a8c15101c60a848bb415d8d2a1a644c44151809a0c843dc407b81c241ac0a880f10c0601340ae802b0616026c2e8865b08ce402c2b7807b09d9054607885cf08ca0c2a070c6010c060a84159801f0bee020414980f100560a248bb819d032e0d6419885a311e50366895830a81030a4c90e863c803f180c30080f1003e0a8406c401f887a180c07885f7056609b40f9804d0056334c85484670c8a118480d82ab01020c5c07090c325ae007c28786f6829b37a459b40e180560acc301826d08ce19142fb846120360aac078808102b610f43008cd30916038414c91b481030acc301826d08ce191401585f708c2406c15580f10c02122c14c8359059648dc19e402b8c06159c0a882330aca0acc015826d089a05342fb80ab0102387a015c5650ace05940b191770bee05b4015830b0cb61e842e8416d82ca334c0f981eb099a17dc015c1510e62159c1198565056600ac2b0921d0c3a489a015c02b034a0206040835882cb18040b291770bbe0c820b2c56520d62e8c2b38fb682c7177c300832082a3180c300848a829b0acc484843c8283040c0a0414b874e0342053c3210d5901ae0538ad900d504f634980c280d71a640b0400f80d6003a09dccb9106d04ae28183da8027098c0094123873607840428150823b1c743b881470aaa41a2089d1770566070c858906b095221f2086c10d06cd0216180808506320292042c60700de0214026868a821b3bc419391e8810b01bc08683e1009a0212086c10d0d2a044a086c3e10219044e1898a7282231a54039410d809a01ba083c69700e5040603986951fc903e6895816281cb074c29e80070639035e51e8aac812b2a5c4598095173101ce06b8bef00e6181c5aa407381ca2fbc07c8be900e62c5a07cc0e517de03e408082f30f8a1c34557810d03b6041c2ce8a40821b2abc0728bef01f2040417987c50e1a26e41828a410ada095c465410781ca2fbc1f0804d0d362c62080c0e517de25cc1818aae81cb17ec4b9805b0c022fa44b98beb07c22abc1808101148201340728b18820308140a681e10da903e629a8be681d3187423540e58d3a2f9a06bc69917cd031e27d912c818b187c170900081631eec48140a78d3202c203fc695033501e66c681c11be218dc11789c30c8901c6063809880d701ac349806b0d3220e2036cbf300f2419a035c06b1022203c34b883880d7029c06b80c500d60c6c48f887110621a5403f406b81ca03a407c807100da01ac7628553105a001c29e882680d7001c036807100d61dd43bb877b0ed61d2c37281d5020220c40868111020e14f43f088130ada206c24c8450822301c425c857302961f34400410d800e01c42a0853f02222082080c10d0bfe0402088c14b100504060038813020214f40e6410d800e01c403583e10202041c29e87e10ada206c24c844f072a17e44124107904215ac3f14101800e01c4277814b0a8615ac3ed40f9800e01b43fb853d0a821fe43f984b90ae63e4c3ba876b0f9a17ec41840e9800e144c83c80e9020a1f6407c856d0fe903e6003851300e201b4914839314321fcc30287fe81d301c403681ad1ef10396003851300d61fec07288290a7a14fc41188170212201c07487cb103a15b43f240e980e201ac08040e58ff603944118807027a15ac3f240e5a3b21d9438a9245100d035e0538835105e20e4003851301ae20240c780e5105614f401d810920f10396003851300da07fa053c0a701ae001c289806d00d601bc07285670aca03a407c853f020e06ac082816d0dbe1c3c36891d109b2194416987f307261fd2083c07100d61f643ee87df0212040624c839309ba3ee422740f981f21fa43ec87e31d461f6a07cc06d00d606ac082816d0dbe1b4484a87f90f962012074c06d00d6063c4048a4f0fcd039607285630075039606b856300d61fdc40187cb0ace1f8206bc31b123e21c406b407f901601fc3f840d79062039403f80d681cb202c34a880881af1fc434a87ee818b1a5441f40a7907e1a5441a408f9a060702021c0430b2901e61a585e080df01e417d806f044e01e417d819a80f301bc48a8695113d01be186819b0602023a00fc5190b760cea002c01f0ad601bc06280a7000a0eac1d0856901ae01e401481c906420366159887d22ed035e03780c50ad600140538569056609c43d08aec80f3008c05383a9000a0eac0fe401f800a029c1d583a9003e01e2067cfa704e1031630b806f800a14ec0378f76800b40d42fe800503d2029c1d08cb50bb612fc78c853b0ac6076c062856b07520e442b491cd019e23a433d832305661914314913b0556)) (q (ReplayFast.packedGroup 6 0x16e0f481d50382048c0e140578c8a124c06d4055804e185a00fc04d003e069c06c40278082009c0268183003e3c6c07585492376015402b8a75023630c402d8d5d035a493c1cb81db1af20c2c23483b480af010401391bb0a920154075804d0306007c78d82b30ace15b452c80730432323c02d8d5d16d606b4326924f02123f540ed8057235e497a020c0270566007c02086450c12179c02680f90087060c07582a118be13943564041804e0acc0a84027804e497c0218041047601ec669853080d31a540344043808601ee05b80b50082334c8198fe71f61010e020802724be334c1a7825508b641ac31285b90ace15b425384388083009c92f80410086336c044807b03463cf203dccdb0112334c00f816f1e79010e05680ab004e497c120804306b20482021c02724be334c15984af0c8a021c2fe80810c3608fc1208041015602b40218359041a3ec406a830b05b601ec2b784cf0cfe143466c407b800a083c5374043804e497c1208f3d0511010615984af0c8a18a4013925f003e3c6c2fe808f0b4a110c2b290a9011601ec03980e903b60e442e2878b0f261e5c3b1808f005a15140cc82310a56469a013c01f1e360acc01384a90c8a18a402090a9017a01ea020c01f1e360acc01385fd011e12a4322862920be1e64020836f0642023c01680a70a8a1a540cc4041804e01042b68ef6808317f401384a90ada0acc322860b244e3ec415581b4804f182c66982b3008241ac25384af01920c840218ea7004e158c088866f1f6206d47ed92b5049d009e020906b095e010c2fe84a701920c840398149004e0c3a021c04101920c842fe808f056641ac25384af032a007c78d85a70c16334c2b5856700e605240138fb1008605fc14d830b045e076c0498942804f0bd4047801f1e36182c66982b30682339c1b080cf0f16425c0ed830b24b2402c01340cf811e182c38b879f019e18ac10a86e70389033e4368d870411032683584af094e334c159828922ee044c0c4909a812718ac10b81c703a20752020c5fd0c160acc31480cf053203241b782ab2276007c78d832106b20b0c0d1822f1286076c173830b0082060404940c9819e0d84159860b0c52007c78d80c902fe09b418580bd845e02f2067c60b0bfa44ec1448fb10566182c2fe8237017202dc0da817f02ea09b40678bff049d08de7d88cd3056608dc021817f052609b211bcfe31d4d08d634a81c4846327442b48b6480d301a443b413f80d204fa053c069014d030603480c080db01a4036419d80d20672079c06901e508ae034887281c301a4070416d80d205b2114c06915a104b6034812c80f301a403c40b180d202c2004c0690011015e0348056833301a40cc40f580d203d2052c0690149089e03485b2844b01a440a421d80d223b210cc06904f9085e034838e842b01a41c1421180d22f42105c06916e108260348a90840f01a45c341ff80d2215a0fdc069115907ce03489f683df01a453c41eb80d22a7a0f4c0691311079e03489c683cb01a44ee41e380d227a20f0c069156d07560348b96839f01a457941cd80d22f720e3c069180507160348ac2838701a45df41c180d229720dfc069134906ee03488dc837301a44ca41af80d222320d6c06912b906a614782110f0a3d320d3d12b1dba00f47d441a58c06343a054c56505f9028e05c80a880d3028c3018068833f159c03941878ac601ca0bdc197219622220adc1830f7e092435641458726060a09fc085062a0702013c027047104ae08291070a361b4a093c53f000d029e2b68565014e0bd403988dd0ad205145df81051fba1b4c68d40a780e6300c46e804d0ad22efc1d18c09028a1d7c68d8af30ec23bc417e879103b6029a088c1e91941041e02d818281bf3a1473f854d1b3d036e12984210305030652e82bf15e502a612180c0814f3494607406d91260582034c111020e028c340818300d20bac34086990f6a069c370406b8aca01ca034c0a30222041c3408183027e17dc03585ad024e1c6c6f985690b9e1c6c2d6856300d23e7c01e80a70c7e165c83d406b8ad2192c0518681027e0bac0838b0f060a076c2fb8e1d022201ac03680a3161e041c088813f0d020bac2fb8e1d060a076c2b1806b246e0cec1a58b0f020e0444051813f0d020bac2fb8e1d060a076c2b1806b0b9e1c6c0548fe10b9a0cec7ff834d224e036c1958643030604ac05340db814602a434082eb036a028c340813f05d6041c1828b530ac6173c38d8015030e05ec32f819f172902a658780a3027e17dc34082eb020e060c05480ad01560adc89d8645195e1a8406d80e301be0c1438d8b530b9e419c2b1815b030e05ec32f819f0e49061e32c817b961e056c8da836a827f00ac05141119436041e0bd80a381460efa04ac0230be22d4a039c1af0c0202540398107034a060c09f8b0309322c4a04ac073020e2c5404a892d0ad606940c1805b00e6041c04a9215072e14bc1fd87350eba17642b683ac80e706940d7804d00e60ccc0d281ad0306044455681a917be061c4b541ad827e04445bd4013887a004c18541a58c0e06ba0c7c535030504fe2b6809482030e5c0c14095812a040206bc39b1d5a136a04ac1a512f201cc34a80950306001c28981ad031e2324556810300de095c38986a9054a04fa04ac0070a8214fc0dd809500e6035c0dc41bb80e6) (ReplayFast.packedGroup 6 0x185a005c7b5000a185c026800b0c06023c0a48f1b259e36343c986e310c20b0c00e9081194203fc3a78eb7028603bc8bd859302e201ac03e8206803b023c0a48f1b259e36343ca87010f261d343c5879700ae21846bd82c30de2343c1ef8f0717c645ec035807103ae0ef403e839b005633c4314801c80171ed40478005009a180c00586291e3601340a48d7b259e218402b8d8d0f261e543a687010056075c25480a90c8a0d7c14e911880570e6c12f87a908a9002e0478f1b0b4a00b4005878b0f2e151400ec08f029206643b682348017015c2e1400580160014453801c805336dc639812f1e92359200ec569005215ac00580a5003a3c6c00288610056040c3da402ba59e1ed408f81d68053002c05d401d803a173c002800b05d600a468380eb054200ac1748149020e31f4614818f025900ae00580050ad217dc00e904f01d60a842e58a010a0a13fc07b916d030e049400080b71746066409b80d900f6274200ec02920fe17dc2b4800500161414281916d003a02ac5d191530085007615080eb00560bac0928023003a005c01285f10132019404a80430136190c4a08fb706de0182014c0050ad613ac27380290ba2034432a85b10b5640d465a8074805315ac0c38005005201640368dfd009a0b7c252406d808e03b427581f11df100a6015856b000a002c01481ed0c69016601182c90396072445c917a805337f43d6804d01e60672002c6030bfa00a4002800b1e36015e0a481df259d00a600580290ad6023c2b480051e36236481a8149259e075c4308d8d00fa1e4c3ca86e30e9a1c0412e822f00ae478c211805907561abc040925e80b3002c29d907f030e045445586af24bd015e005853b0ad6031407f8115030e05cc0b88bc90286051c19e806c8053002c010c08f1e361ed4008c0590d2a052414a81e0801b0b6416b8085057a246a005c0e50c0e004429e867b00ee0bdc0058da70b11002e29e800d0cf601dc17b9123021e04542b58021097e15a40e991b905ba0e1c77a800b00520ae402b40118a7a19ec03b82f7097e0f3c00883d503a60b7477a4077812217ec03b40918a7a41fc010867b097e001420082a702d101de29e856920fe008433d8076804319ec29e86050bf20394010907f012240e41d983a70b9e02cc813402181ca17e4302867b0a7a12fc08a810f05ee1edc33082c50402008489f4029a1b60a3401440e79d0231ec10a8e8a81c305b40f140c587222f0c06440a3865e497a02dc39b1e35015639180550c2d01660e2829503d101562b6805500b60a84190856b029e054c0cf80591e92420202cc2c3014631240a78cc507be069402c80c523d244bc8da80f902f2191431c834f179e039c01e86ae80b7029402a81530ad635ec08681f9027a016c2fe8a59043237fa02dc0a51e36023c0d4800103320384084869500b50436161814f1c1a4a4408680a302ee46d209dc029048a3d6c3138121891e2f3a06cc0d91d21047e064918c822730a410a8d688223070408581ba81f342641af8e0c81b33a542a68da28177010430b40b184560842044c483179d01465fa81c70ae60732024c601011e16b401587230c06014400b801b1be601240c3806b16862cfc04481ff043a02c40014089967e16b400b8b43166a02ec04d81db007a1ed40448093041608240fd82050216309410a8d4e812705146bd4089810a02241028d4d012633c205dc0850722173c05d80d91ede06e40f389b11d420af40df40d983ba1ed205dc085011208146988cdd0127089c06c8860811307cc1128521240e07aa024c01b002e0f04024898680a3180c2d68b350c024a9c015808f00a202b40558093017605bc0a880f902763e140888029048a0d5c8f9831f05f2022207cc04d030e04847ff91588177024c02880ab0c0600ac0c3806b01763c24088809b1f0a01345a940bb8c024a9c015872320f6406c0358b3f030e0914320863f0c062cd40478029249601347cf811f01362c7c866814901763b8c1b08222817702ec10481af03c201ec44b40bb840a2b3c43040938c0616b407c8601254e00ac32c82c9059633b416181f701a2052c22c8f9480a34a9c2d680f90056014432c82c9059633b416181f702a20e2c83d8243066a044c1a7405182ae4a9c04980a300a2055405d41578c72055c83d40938b5a2cd49538093034207640aa817c83b303e419e81c9048600a405d815119f201ca0d0c0f9254e026c29681d914aa090c05d81550227044c03940938c06018c09d8b35254e00ac300808f004a37cc0d08b53060e47cc18f8093044640ac5cd413b8c0204ea0d0c111004a47240d08a3e83070fe40c1422d87c6060a10bc3e9030508561f38182841f0fac0c1420d87da060a0f7c3f1030507461f98182836b14bc0c141ad87ca060a0d3c3f50305068e2918182832b0f0c0c141938a3a060a0c4c527030506062a5856e82eb152c21f40738ac201ca0b7c43100e5055e21a807282ab05540394151886e01ca090c55b00e5044e2c280728223055c03940f9898e01ca07ac085032503a6042822c814702b4051400d89de003206cc25101e9033604280cc81ab021449d40cf8376280c2ae40c9872a060a05ecdbb0d0e3742053c06f023609e46b3409383ba0be40df408b80de0c842a385251c0d022647781ee810f17f40474081884a061a03dc4990305))) (q (q (ReplayFast.packedGroup 6 0x401c8e7303de39dc32180cd017d00e6018803d002e31cc0248e7500723b4c73b81a70a0639e2024c0290426000401e8031002e31cc023820f1cee190c0668977009a24c2023c0290062174c1098001004e005c01e8c73008e00e40248e7a80732d6c6c780391ce5011e0018031004e00f42e98029042600040238e7b0a06344a023c031002e31cc2e980491fea39cc0f78046809300c400b8c731cea083c023c63f1ced00a600180290c0e00f6026802106a100a605a8031004e013400b8e6d005100e60f78e768063000c01a80030c02000c01c80310bf6269a018c003004e005c01c88d107a602141108031000a344c1638101020e31d41da856d10ce12240db81ab020a3082018c5d3004e005c01c88d107a60214110803d0062041c1ee8d8f214630442b58ef6807b06f433982210326174c53585a5058e040425a84d70ec21e4439b879d0b8a060c10d92d08073000c30380208063005c02683d314d602140838c76802f4084001912b009a00841a8815f013a03ec891806500ce33ec6c580050cf6005c05680ab02b20b9c32f82711f4600c46608ce110be017c0da86871b8900c61638867133204142da402d8e8e000a010c2c3009a129200ac0030bf6344c1ee400b8006181c0018601000600e400586890cae00b2005c0390ad600140af887f001600541eb80b70061002e001856b007200140af887f0ad217ec1ed912300150056001803909da15ac00381b70ad2005482a8067015603f401e8020802b00142768015006101062fd8002807b16dc66481ad183100e6002857e805b13b40029212804f181c00140218006001c36440198c02000a00ac56909c22e8c06d400b81b62e8c62540038006185a004cc7d1d0608547464003801617f400a80030082002409e81f9000a022a00ac5f70017009c0058009002a00645a9804701e2045a00cc0030ad2002c001860305d600140a583db002a023c94480b1032a002496781490f6a07740308ce4802b000c0c380150016000c00c85a90032000c002800b0c66014430181491a0e14940838c9a8033000c002858b00150056004800b0c06000c047800503b61c6c00a8b530b9e17341ed8187003200842b4813b0cfe00f401c80db005a1ed201cc63f011241ea016c003000a0144069851309be198415d802d05a21c2c3b380b1032a13ca016c0090bb9008600c80030016061c30180090e3647ec2b48121179e1e8c85a40198006002c0c380090e3603c42b481751612497c00180050c66014403087d303ad002e0108009800600140948003009a180c01388d8800735ec0048109005a1ed40018d7b0292002c0eb812300ad002e2b68003805a046c0014009805a1ed2001c02d14ea218401687b51af6185c01392cf00960bd40a481dd05b21c4c3b180031a3600240058296801335ec00184b7005a1ed4025886105ea00242b8805914b60582001c06b000500264308d7b0096185c01687b505ea009c967814903ba0b64385871d0006006434a800902c235140fc804900d5006606081c721c601aa004c6950d1e0584196806a80070064034806d005a185c013804b05ea1ed403080030072327c584836b068200240a6829f0406087c0a44019805a29d430b80270016185c01392cf1af6075c03080032222327c04c809716120064056824714ce015402d406d8c2e009c2f7806900c2000a034c02d14e90186967886100fa075a025c02d0c2e009c02581f9005a185c013806100961be453a806f0c0617aa030c617004e012c01680f103f1016687186950181012e016804b0f69015630181448097052430b802700960774967404b809615b40a48085005a35ec5348eaa80970524042802d009619a469b404b810a185c01380ff259e35ec0eb81231e361c8c9448cdf10c100b601680a50c2e01342fe82870332057409f8234805b35ec30b8055005a071c108806900c2012c02c4069805a071c10881e105ea32ec0b087730e321d740cf910710c1018628d886509e900b60e38617009a17f4047802d004e002c17a86031e36023c0f2816103c206645b5834905820bb40b58d8c80b304148fe40558a56015408286950c2e06ec013856d01e2067c0ea8f1b01c226ea02ac617009a17f417a805500b206ac34a812b0399016630b8059011d0156047861700aa016634a80270376078c0f4819f21d21d843c88d8d00af03c478d40558c2e009c005808f009a06ac34a81e303d2073c3af806b03aa01f40b986df0f12363445740498e3a12dc0a3811d0145010e06c80df03de07d2015c01101cd007606c81f5041e3a3c6d0854d1d1100460088c75041e39f2008c22d03de31da006c1131acd002e02a8011000a002c0a6802b00d2002c1678011000a060400e8d7b0c063c6c09e800d0e221c4c3c8876301ae075a015c1e30376071c09881d4803b00146bd8011001600140a682bd259e21840a481d7021602140ee89cd012603d43889207019e3c6c3ce81890bee023c02481990e66497a008c00b000a0534035801d005600445b28189014a4812008c6031e360044043402b857a0b3c0f281c723fa00ec1888b6b0ce212dc87992050f360774388870b0f221bd437f86a50056180c2548f1b00f2169c92f401d859e01a400e402b820226c40c4822903a23c6c0ee80e90bee066200ec1110385002e3da800b114a) (ReplayFast.packedGroup 5 0x1c4244057800e2e9202acd130005014633d8002809b19e4001404b800e2c72024c007036d011e003892e808b1a1c00140438d12000a01dc007164d00e60038b1a806700a4037402b804e00a4037802b000a00cc74981b5031e00ea019c02900de00ac00280430072009c28180e700322832015c007005201bc0158dbf007231ec7d08d6b026a3a4c04180270a8500ae013802900de00e463d8139025e3a4c6b5803301da00ac7d585031dd6429c62580d9016e061c92483d68087001c014806f007231ec0db811b1b7e04bc6b54039805201bc7ec8dbf00723a4c0998d6b01da2d44002924c8073107c001802900de3f646df91231ad604cc2838e92806f000c2898687017a345c10a8db8806b001c0b240318d3a007e001860117ee007c0648b890ad200d200fc003000e00d4002803103360c243008bf7003e25f413f81070d9e15ac46a922b028100d60018031033618045fb803b12fa042401c4031800e000c0148017004200f44be815f0442041c002803b0d0e06d46434025834e31da00fc1a3031e2f4a009d215000f000c003868700060094003801309de43fa009c0030c0e000c01280070a86007c0188025002600d4332818c806b000c003803100de004c012811b0a2600dc01a8166806f000c0098031004a046c03780070082010c614867b03de00dc6b384f92072224405c8d37013e0612021cd070836019c0328d671ad602bc00d822d07b235a200fc003003e049c022401f800600c4300801f00de004c0128279023607e408c8d36803f000c300803100de004c012811b04f245dc00f82b30512333c614819704663bdc7db817b1ad6275c0f780a6807302140808284806b440c0718ee5002715b400180270bf618040188025000e0ed40378013008633ec0d881b302b600d40fc808d02fe0acc14480a1236609b40cf802b05223d840fa803901bd00d61da80348087000c018806f0c0200941da917706de07e46c580359bfe00e46264013800600c40378601004a009c1da85fb000e076c00980c3006a0da41b78f551b160a2c15b819f008e010c2ba8a86808f4294243802a806b000c300803103b6004c061806f004a009c1da800719f6056c543803500870ed47428c7f0073041c30a40379852083c6b440358aea067a012c003000e13940018007004a46a4343856b006d009600181870bf6001c343856b0a820134002806f0c6600d40158eeb07ba0f6c05b802522f6010a01ac003000e15042b589d30006001c3439102805300d401480310d2a021413340358052021401890ef125d00c601a80028053000c30380030bf600f4018801718e6013402380290426)) (q (ReplayFast.packedGroup 4 0x24001804122da0014019805f1e02006c00c802901da473c1dd8223001a00dc01a8279025e06340cf857518fd007600480030066004402f904f00820064014921323da04a492d80f7239e190c111833900390046014806f00120104008801b8a0618ea008c009000600ac8278f01018e0064008801b08ba064200ec06918d9006e00e8072802b00a408d804904f201646914009804e01540198008801f000402e804f0bae397a004c00f00123db4015801b042e062c73e801500ce007a00dd0fb001f002402080250056363c030802d00120104012802b1b1e118c030400980120134021400980520064013801b1cc2002431f80cb0bd200ac7468471004a014c1168e831db600fc771802300ae07f46e08e7901aa003a00dc0270c8600ac01280dd1bd6018c741801b045a22fa004c027005e00940158d8f0012118c013802f004a00ac6c78009005b002c016402f9eda1912012c06d00d600bc0128e8c80db01b40c581a718e901b674181ef18f9007e10b8e7d092612447428cf70b22007a035c217041e31f2030c06118ee074473e4061835a083463a40238156008c092405b80b604040304047806a1a5c34a8046800f001c1e540038a0e000a034c00707a5019e00383b080cb001c4334061800e234202fc0072571016e00382c680b3) (ReplayFast.packedGroup 3 0x4e00240008005008d000600c80030042005c0348007036a041c006800b0ada01944cb8105000230c2006c001191d0016001803d002e0012003c00700b5002e00383b48007000c34b80308007000c00580410095002e02080030d2a00ea001c0030012002c0138101036a1bb2005c01924ca001c020802700fe28bc52b81010b4a06d43a28007145e469c8e8819f10f1002600980078002002a002c107036a321c000c0450001000e00c80388003009c00480410036004402f803300060074002805122da18fc321800d024a2e8c00a80010082058c007856d000d00562b68014801b004400e80510c86))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28378 : (runProg 6 (evenMask 217) (s28378,get4 s28378 0) p28378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h64 h75 h76 h84 h91 h94 h110 h112 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s28378 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4323 u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z916 u84 84),Z5350,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u116 Z1847 116),(R (R Z5849 u112 112) u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7524,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨Z269,(R Z4955 u91 91),Z269,Z269⟩,⟨(R u7 Z1146 7),(R (R Z5447 u91 91) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),Z6847,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,Z7743,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z443 12),(R Z5083 u84 84),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u12 Z1402 12),Z5598,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2223,Z6993,Z2223,Z2223⟩,Z3534⟩,⟨⟨(R u110 Z696 110),(R (R Z5182 u84 84) u127 127),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u65 Z1694 65),(R Z5732 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2426,Z7158,Z2426,Z2426⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4555,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z978,Z5373,Z978,Z978⟩,⟨Z1866,Z6733,Z1866,Z1866⟩,⟨(R (R Z2766 u118 118) u125 125),Z7557,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z312 7),Z4994,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1203,(R (R Z5472 u91 91) u127 127),Z1203,Z1203⟩,⟨(R Z2055 u56 56),Z6886,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3318,Z7788,Z3318,Z3318⟩⟩,⟨⟨(R Z492 u76 76),(R Z5107 u84 84),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R Z5636 u112 112),(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨Z2250,Z7071,Z2250,Z2250⟩,Z3620⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R Z5215 u91 91) u112 112),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1740,(R Z5761 u112 112),Z1740,Z1740⟩,⟨(R u64 Z2474 64),Z7355,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4732 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1058,(R Z5396 u127 127),Z1058,Z1058⟩,⟨Z1923,Z6783,Z1923,Z1923⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7601,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z336 7),Z5021,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R (R Z5505 u91 91) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2115 121),Z6923,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3380,Z7850,Z3380,Z3380⟩⟩,⟨⟨(R u12 Z572 12),(R Z5132 u84 84),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1553,(R Z5671 u127 127),Z1553,Z1553⟩,⟨Z2282,Z7090,Z2282,Z2282⟩,Z3666⟩,⟨⟨(R u1 Z817 1),(R Z5267 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1771,(R Z5789 u112 112),Z1771,Z1771⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7449,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z4930 u112 112),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1103,(R Z5421 u91 91),Z1103,Z1103⟩,⟨(R u110 Z1959 110),Z6811,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7693,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5058 u84 84) u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1328,(R Z5558 u127 127),Z1328,Z1328⟩,⟨(R u110 Z2167 110),Z6950,(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3455⟩,⟨⟨Z651,(R Z5157 u84 84),Z651,Z651⟩,⟨Z1638,Z5696,Z1638,Z1638⟩,⟨(R Z2347 u125 125),Z7124,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3712⟩,⟨⟨Z879,Z5301,Z879,Z879⟩,⟨Z1818,(R Z5818 u112 112),Z1818,Z1818⟩,⟨(R u116 Z2642 116),Z7491,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4343 u91 91) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,Z5354,Z935,Z935⟩,⟨(R u116 Z1852 116),(R Z5862 u127 127),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7528,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z287,(R Z4961 u91 91),Z287,Z287⟩,⟨(R u71 Z1161 71),(R (R Z5453 u91 91) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),Z6853,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7748,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z5089 u84 84) u91 91),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u12 Z1406 12),(R Z5607 u127 127),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u75 Z2230 75),Z7005,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3550⟩,⟨⟨(R u7 Z713 7),(R (R Z5192 u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),(R (R Z5737 u112 112) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2450 u112 112) u127 127),Z7294,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3763⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4591,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z987,Z5377,Z987,Z987⟩,⟨Z1894,Z6738,Z1894,Z1894⟩,⟨Z2825,Z7574,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z318 71),Z5002,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1207 u56 56),(R Z5479 u91 91),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u120 Z2068 120),Z6890,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3337,Z7799,Z3337,Z3337⟩⟩,⟨⟨(R (R (R u75 (R Z543 u67 67) 75) u76 76) u91 91),(R (R Z5114 u84 84) u127 127),(R (R (R u75 (R Z543 u67 67) 75) u76 76) u91 91),(R (R (R u75 (R Z543 u67 67) 75) u76 76) u91 91)⟩,⟨Z1461,Z5648,Z1461,Z1461⟩,⟨Z2254,Z7075,Z2254,Z2254⟩,Z3641⟩,⟨⟨(R u12 Z770 12),Z5222,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1752,(R Z5769 u112 112),Z1752,Z1752⟩,⟨(R u57 Z2518 57),Z7401,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4908 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1072,(R Z5401 u112 112),Z1072,Z1072⟩,⟨Z1931,Z6794,Z1931,Z1931⟩,⟨(R u57 Z2940 57),Z7613,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5029 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),Z5512,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2123 121),Z6928,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3386⟩,⟨⟨Z620,(R Z5139 u84 84),Z620,Z620⟩,⟨Z1566,Z5675,Z1566,Z1566⟩,⟨(R (R Z2294 u76 76) u112 112),Z7097,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3674⟩,⟨⟨(R u65 Z843 65),(R Z5276 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1790,(R Z5795 u127 127),Z1790,Z1790⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7463,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4937 u91 91),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1123 u94 94),(R Z5426 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u110 Z1968 110),Z6818,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z3021 57),Z7708,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z387,(R Z5067 u84 84),Z387,Z387⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z5571 u112 112) u127 127),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2177,Z6955,Z2177,Z2177⟩,Z3498⟩,⟨⟨Z657,(R (R Z5164 u84 84) u127 127),Z657,Z657⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5704 u127 127),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7130,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3718⟩,⟨⟨Z895,(R Z5312 u127 127),Z895,Z895⟩,⟨Z1823,(R Z5827 u127 127),Z1823,Z1823⟩,⟨(R u116 Z2646 116),Z7498,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4467 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z5359,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u116 Z1856 116),Z6713,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7541,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z294,Z4966,Z294,Z294⟩,⟨(R u71 Z1169 71),(R Z5462 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),Z6864,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3231,Z7754,Z3231,Z3231⟩⟩,⟨⟨Z483,(R (R Z5093 u84 84) u91 91),Z483,Z483⟩,⟨(R u12 Z1410 12),(R Z5624 u127 127),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2236,Z7055,Z2236,Z2236⟩,Z3568⟩,⟨⟨(R u7 Z725 7),Z5199,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,Z5745,Z1712,Z1712⟩,⟨Z2459,Z7300,Z2459,Z2459⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4655 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,Z5382,Z1032,Z1032⟩,⟨Z1905,Z6744,Z1905,Z1905⟩,⟨(R Z2848 u56 56),Z7588,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),Z5012,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1222,(R (R Z5488 u91 91) u112 112),Z1222,Z1222⟩,⟨(R Z2078 u112 112),Z6894,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3353,Z7814,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z558 12),(R Z5122 u84 84),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1484,Z5658,Z1484,Z1484⟩,⟨(R u12 Z2258 12),Z7082,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3649⟩,⟨⟨Z787,Z5248,Z787,Z787⟩,⟨Z1757,Z5774,Z1757,Z1757⟩,⟨(R u121 Z2542 121),Z7430,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4914 u84 84) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,Z5406,Z1076,Z1076⟩,⟨(R (R Z1948 u46 46) u54 54),Z6799,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),Z7627,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z5038 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5519,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2131,Z6936,Z2131,Z2131⟩,Z3437⟩,⟨⟨Z631,(R (R Z5147 u84 84) u127 127),Z631,Z631⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5680 u112 112),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7101,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3689⟩,⟨⟨(R u65 Z851 65),(R Z5285 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1802,(R Z5800 u112 112),Z1802,Z1802⟩,⟨(R (R Z2611 u118 118) u122 122),Z7470,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4946,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5434 u91 91),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1984 7),Z6835,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3031 57),Z7727,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5073 u84 84) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1365 u11 11),Z5582,(R Z1365 u11 11),(R Z1365 u11 11)⟩,⟨Z2194,Z6963,Z2194,Z2194⟩,Z3506⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5170 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1659,Z5715,Z1659,Z1659⟩,⟨Z2401,Z7138,Z2401,Z2401⟩,Z3733⟩,⟨⟨Z908,(R (R Z5320 u91 91) u112 112),Z908,Z908⟩,⟨Z1831,(R Z5838 u112 112),Z1831,Z1831⟩,⟨Z2656,Z7508,Z2656,Z2656⟩,(R (R Z4187 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4485 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z972,Z5367,Z972,Z972⟩,⟨(R u116 Z1861 116),Z6719,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2757,Z7547,Z2757,Z2757⟩⟩,⟨⟨Z298,Z4986,Z298,Z298⟩,⟨(R u71 Z1175 71),(R (R Z5466 u91 91) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2041,Z6874,Z2041,Z2041⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7769,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5098 u84 84) u91 91),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u12 Z1414 12),(R Z5631 u127 127),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2245,Z7063,Z2245,Z2245⟩,Z3574⟩,⟨⟨(R u71 Z740 71),(R Z5208 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1728,Z5753,Z1728,Z1728⟩,⟨Z2463,Z7322,Z2463,Z2463⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4671 u112 112) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1051,(R Z5389 u127 127),Z1051,Z1051⟩,⟨Z1919,Z6775,Z1919,Z1919⟩,⟨(R u120 Z2854 120),Z7592,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z332 71),Z5016,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5493 u91 91) u112 112) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2095 57),Z6898,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3373,Z7837,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z564 12),(R Z5127 u84 84),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5663,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u12 Z2262 12),Z7086,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3658⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z5256,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1761,(R Z5782 u127 127),Z1761,Z1761⟩,⟨(R u121 Z2550 121),Z7445,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3837⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4920 u84 84) u127 127),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1088,Z5413,Z1088,Z1088⟩,⟨(R u110 Z1952 110),Z6807,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u121 Z2957 121),Z7663,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z5050 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5531 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6941,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3446⟩,⟨⟨Z646,(R Z5151 u84 84),Z646,Z646⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5688 u112 112),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u110 Z2326 110),Z7107,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3696⟩,⟨⟨Z859,(R Z5293 u112 112),Z859,Z859⟩,⟨(R Z1814 u67 67),(R Z5810 u127 127),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R Z2634 u52 52),Z7479,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z4059⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4951 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5441 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z6842,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),Z7737,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z5079 u84 84),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1396,Z5590,Z1396,Z1396⟩,⟨Z2217,Z6978,Z2217,Z2217⟩,Z3522⟩,⟨⟨(R u110 Z687 110),(R (R Z5174 u84 84) u112 112),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R u1 Z1672 1),(R Z5724 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2411,Z7148,Z2411,Z2411⟩,Z3739⟩,⟨⟨(R Z912 u84 84),(R (R Z5326 u91 91) u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1842 u52 52),(R Z5843 u112 112),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2694 116),Z7515,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4279⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4331 u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R Z5351 u127 127),Z917,Z917⟩,⟨Z1848,(R (R Z5852 u112 112) u127 127),Z1848,Z1848⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7525,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨Z270,(R Z4956 u91 91),Z270,Z270⟩,⟨(R u7 Z1148 7),(R Z5449 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),Z6848,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3095 u52 52) u58 58),Z7744,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u12 Z452 12),(R Z5086 u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1403,Z5600,Z1403,Z1403⟩,⟨(R u75 Z2224 75),Z6995,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3545⟩,⟨⟨(R Z699 u94 94),(R (R Z5186 u84 84) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1695 65),(R Z5733 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2427,Z7163,Z2427,Z2427⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4559,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z981,Z5374,Z981,Z981⟩,⟨Z1871,Z6734,Z1871,Z1871⟩,⟨(R (R Z2767 u118 118) u125 125),Z7561,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4995 u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1204 u56 56),(R (R Z5474 u91 91) u112 112),(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨Z2057,Z6887,Z2057,Z2057⟩,⟨Z3321,Z7791,Z3321,Z3321⟩⟩,⟨⟨(R u75 Z532 75),(R (R Z5108 u84 84) u112 112),(R u75 Z532 75),(R u75 Z532 75)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5637 u112 112) u127 127),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u12 Z2251 12),Z7072,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3632⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z5216 u91 91),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1741,Z5766,Z1741,Z1741⟩,⟨(R Z2476 u46 46),Z7357,(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4904 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1064,(R Z5397 u112 112),Z1064,Z1064⟩,⟨Z1924,Z6787,Z1924,Z1924⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7605,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z5022 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1268 121),(R (R Z5508 u91 91) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2117 121),Z6924,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3382⟩,⟨⟨Z599,(R Z5136 u84 84),Z599,Z599⟩,⟨Z1554,Z5672,Z1554,Z1554⟩,⟨(R (R Z2290 u76 76) u112 112),Z7091,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3670⟩,⟨⟨(R u1 Z823 1),(R Z5270 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,Z5790,Z1773,Z1773⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7456,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4931,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1105,(R Z5422 u91 91),Z1105,Z1105⟩,⟨(R u110 Z1961 110),Z6813,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z3018,Z7696,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z369 71),(R Z5059 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5566 u112 112),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u110 Z2169 110),Z6951,(R u110 Z2169 110),(R u110 Z2169 110)⟩,Z3456⟩,⟨⟨Z652,(R (R Z5158 u84 84) u112 112),Z652,Z652⟩,⟨Z1640,(R Z5697 u127 127),Z1640,Z1640⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7125,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3713⟩,⟨⟨Z882,(R Z5302 u127 127),Z882,Z882⟩,⟨Z1819,(R Z5819 u112 112),Z1819,Z1819⟩,⟨(R u116 Z2643 116),Z7493,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4367 u91 91) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z940,(R Z5356 u112 112),Z940,Z940⟩,⟨Z1853,(R Z5865 u127 127),Z1853,Z1853⟩,⟨Z2719,Z7530,Z2719,Z2719⟩⟩,⟨⟨Z289,(R Z4962 u91 91),Z289,Z289⟩,⟨(R u71 Z1163 71),(R Z5454 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),Z6856,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u64 Z3219 64),Z7749,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z459,(R (R Z5090 u84 84) u91 91),Z459,Z459⟩,⟨Z1407,(R Z5610 u112 112),Z1407,Z1407⟩,⟨(R u75 Z2233 75),Z7012,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3563⟩,⟨⟨(R u7 Z714 7),(R Z5193 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),Z5738,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7296,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4595 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z992 u52 52),Z5378,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1895,Z6739,Z1895,Z1895⟩,⟨Z2836,Z7578,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z320 71),(R Z5005 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1210,(R (R Z5480 u91 91) u127 127),Z1210,Z1210⟩,⟨Z2069,Z6891,Z2069,Z2069⟩,⟨Z3339,Z7803,Z3339,Z3339⟩⟩,⟨⟨(R (R (R u75 (R Z544 u67 67) 75) u76 76) u91 91),(R Z5115 u84 84),(R (R (R u75 (R Z544 u67 67) 75) u76 76) u91 91),(R (R (R u75 (R Z544 u67 67) 75) u76 76) u91 91)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5649 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u12 Z2255 12),Z7077,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3642⟩,⟨⟨(R u12 Z771 12),(R Z5234 u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1753,(R Z5770 u112 112),Z1753,Z1753⟩,⟨(R u121 Z2535 121),Z7412,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4911 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1073,(R (R Z5402 u112 112) u127 127),Z1073,Z1073⟩,⟨Z1937,Z6795,Z1937,Z1937⟩,⟨(R u57 Z2941 57),Z7614,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z5035 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),(R Z5514 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2125 121),Z6932,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3388⟩,⟨⟨Z621,(R (R Z5141 u84 84) u112 112),Z621,Z621⟩,⟨Z1581,Z5676,Z1581,Z1581⟩,⟨Z2295,Z7098,Z2295,Z2295⟩,Z3675⟩,⟨⟨(R u65 Z845 65),Z5279,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,(R Z5796 u112 112),Z1791,Z1791⟩,⟨(R u116 Z2589 116),Z7464,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4940,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5429 u91 91),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z1973 u118 118),Z6825,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3022 57),Z7714,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5069 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1362 u11 11),(R Z5576 u127 127),(R Z1362 u11 11),(R Z1362 u11 11)⟩,⟨(R u110 Z2180 110),Z6956,(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3500⟩,⟨⟨Z663,(R (R Z5165 u84 84) u112 112),Z663,Z663⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5707 u127 127),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7132,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3719⟩,⟨⟨Z897,(R Z5315 u91 91),Z897,Z897⟩,⟨Z1825,(R Z5831 u127 127),Z1825,Z1825⟩,⟨(R u116 Z2647 116),Z7500,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4149 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4475,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z5362 u127 127),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u116 Z1858 116),Z6715,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7542,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z295,Z4977,Z295,Z295⟩,⟨(R u71 Z1171 71),(R (R Z5463 u91 91) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),Z6865,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7759,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z485,(R (R Z5094 u84 84) u91 91),Z485,Z485⟩,⟨(R u12 Z1411 12),(R Z5625 u112 112),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2242,Z7059,Z2242,Z2242⟩,Z3569⟩,⟨⟨(R u71 Z733 71),(R Z5201 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1723,(R Z5746 u127 127),Z1723,Z1723⟩,⟨(R u64 Z2460 64),Z7302,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4656 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R Z5383 u112 112),Z1044,Z1044⟩,⟨Z1909,Z6745,Z1909,Z1909⟩,⟨(R Z2849 u56 56),Z7589,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z326 71),Z5013,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1223 120),(R (R Z5489 u91 91) u112 112),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2083,Z6895,Z2083,Z2083⟩,⟨Z3357,Z7823,Z3357,Z3357⟩⟩,⟨⟨(R u12 Z559 12),(R Z5123 u84 84),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1487,Z5659,Z1487,Z1487⟩,⟨Z2259,Z7083,Z2259,Z2259⟩,Z3651⟩,⟨⟨Z798,Z5249,Z798,Z798⟩,⟨Z1758,Z5777,Z1758,Z1758⟩,⟨(R u121 Z2544 121),Z7434,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4915 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,(R Z5407 u127 127),Z1077,Z1077⟩,⟨(R (R Z1949 u46 46) u54 54),Z6801,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7634,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R Z5040 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5523,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2136,Z6937,Z2136,Z2136⟩,Z3439⟩,⟨⟨Z635,(R Z5148 u84 84),Z635,Z635⟩,⟨(R (R Z1602 u91 91) u127 127),Z5685,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7102,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3690⟩,⟨⟨(R u65 Z853 65),Z5288,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1805,(R (R Z5801 u112 112) u127 127),Z1805,Z1805⟩,⟨Z2613,Z7474,Z2613,Z2613⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4947,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R (R Z5436 u91 91) u112 112),Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z6839,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3032 57),Z7733,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5076 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1366 u11 11),(R Z5586 u127 127),(R Z1366 u11 11),(R Z1366 u11 11)⟩,⟨Z2210,Z6967,Z2210,Z2210⟩,Z3509⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5171 u84 84) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z5716 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2402,Z7140,Z2402,Z2402⟩,Z3735⟩,⟨⟨Z909,(R Z5321 u91 91),Z909,Z909⟩,⟨Z1833,(R Z5839 u112 112),Z1833,Z1833⟩,⟨Z2657,Z7512,Z2657,Z2657⟩,Z4267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4515,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,Z5369,Z973,Z973⟩,⟨Z1862,Z6720,Z1862,Z1862⟩,⟨Z2758,Z7548,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z304 7),Z4989,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1177,(R Z5467 u91 91),Z1177,Z1177⟩,⟨Z2052,Z6878,Z2052,Z2052⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7772,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z5100 u84 84) u91 91),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1433,(R Z5632 u112 112),Z1433,Z1433⟩,⟨(R u12 Z2246 12),Z7064,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3579⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z5209 u91 91),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1729,(R Z5754 u112 112),Z1729,Z1729⟩,⟨(R u64 Z2464 64),Z7328,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4672 u112 112) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1053,(R Z5390 u112 112),Z1053,Z1053⟩,⟨Z1920,Z6779,Z1920,Z1920⟩,⟨(R u120 Z2855 120),Z7593,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z5017,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1235,(R (R Z5498 u91 91) u127 127),Z1235,Z1235⟩,⟨(R u57 Z2100 57),Z6900,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3375,Z7839,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z565 12),(R Z5128 u84 84),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5665 u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2270,Z7087,Z2270,Z2270⟩,Z3661⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5257 u127 127),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1762,Z5784,Z1762,Z1762⟩,⟨(R u121 Z2551 121),Z7446,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3839⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4921,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5414 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1954,Z6808,Z1954,Z1954⟩,⟨(R u121 Z2961 121),Z7674,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z5053 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1316,(R Z5535 u112 112),Z1316,Z1316⟩,⟨(R (R Z2161 u46 46) u58 58),Z6942,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3447⟩,⟨⟨Z647,(R Z5152 u84 84),Z647,Z647⟩,⟨Z1606,(R Z5689 u112 112),Z1606,Z1606⟩,⟨(R u110 Z2330 110),Z7110,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3707⟩,⟨⟨Z864,(R Z5294 u112 112),Z864,Z864⟩,⟨(R Z1815 u67 67),(R Z5813 u127 127),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R Z2635 u52 52),Z7483,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4063 u91 91)⟩⟩,⟨⟨⟨Z247,(R Z4952 u91 91),Z247,Z247⟩,⟨(R u7 Z1139 7),(R (R Z5442 u91 91) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z6843,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3047 121),Z7740,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5080 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u12 Z1397 12),(R Z5591 u112 112),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u75 Z2219 75),Z6983,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3524⟩,⟨⟨Z689,(R (R Z5176 u84 84) u112 112),Z689,Z689⟩,⟨(R u1 Z1678 1),(R Z5725 u112 112),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2413,Z7149,Z2413,Z2413⟩,Z3741⟩,⟨⟨(R Z913 u84 84),(R Z5333 u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1844 u52 52),(R Z5845 u112 112),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7518,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z4283⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4335 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z926,Z5352,Z926,Z926⟩,⟨(R u116 Z1850 116),(R Z5856 u127 127),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2706 116),Z7526,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z271,(R Z4957 u91 91),Z271,Z271⟩,⟨(R u7 Z1149 7),(R Z5450 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),Z6849,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z3106 116),Z7745,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z5087 u84 84) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u12 Z1404 12),(R Z5601 u112 112),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u75 Z2225 75),Z6996,(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3546⟩,⟨⟨Z705,(R Z5188 u84 84),Z705,Z705⟩,⟨(R u65 Z1698 65),(R Z5734 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2440,Z7167,Z2440,Z2440⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4567,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,(R Z5375 u112 112),Z982,Z982⟩,⟨Z1879,Z6735,Z1879,Z1879⟩,⟨(R (R Z2769 u118 118) u125 125),Z7563,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z5000,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1205 u56 56),(R Z5475 u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2059 120),Z6888,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3325,Z7793,Z3325,Z3325⟩⟩,⟨⟨(R (R (R u75 (R Z540 u67 67) 75) u76 76) u91 91),(R Z5110 u84 84),(R (R (R u75 (R Z540 u67 67) 75) u76 76) u91 91),(R (R (R u75 (R Z540 u67 67) 75) u76 76) u91 91)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5642 u127 127),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u12 Z2252 12),Z7073,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3633⟩,⟨⟨(R u71 Z751 71),(R Z5220 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,(R Z5767 u127 127),Z1744,Z1744⟩,⟨(R u57 Z2509 57),Z7398,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4905 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1067,(R Z5398 u112 112),Z1067,Z1067⟩,⟨Z1925,Z6789,Z1925,Z1925⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7607,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z5024,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1270 121),Z5509,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2119 121),Z6925,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3384⟩,⟨⟨Z603,(R (R Z5137 u84 84) u127 127),Z603,Z603⟩,⟨Z1557,(R Z5673 u112 112),Z1557,Z1557⟩,⟨(R Z2292 u76 76),Z7092,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3671⟩,⟨⟨(R u1 Z827 1),Z5272,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1787,Z5791,Z1787,Z1787⟩,⟨(R (R Z2584 u52 52) u58 58),Z7457,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3859⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4935,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1108,(R (R Z5424 u91 91) u112 112),Z1108,Z1108⟩,⟨Z1963,Z6814,Z1963,Z1963⟩,⟨(R u57 Z3019 57),Z7701,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z5063 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5567 u112 112),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u110 Z2173 110),Z6952,(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3458⟩,⟨⟨Z653,(R Z5159 u84 84),Z653,Z653⟩,⟨Z1649,Z5700,Z1649,Z1649⟩,⟨(R u126 (R u110 Z2382 110) 126),Z7128,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3715⟩,⟨⟨Z884,(R Z5306 u127 127),Z884,Z884⟩,⟨Z1820,(R Z5821 u112 112),Z1820,Z1820⟩,⟨(R u116 Z2644 116),Z7494,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4380,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z5357,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u116 Z1854 116),(R Z5868 u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2735,Z7535,Z2735,Z2735⟩⟩,⟨⟨Z290,(R Z4964 u91 91),Z290,Z290⟩,⟨(R u71 Z1165 71),(R Z5455 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),Z6858,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u64 Z3220 64),Z7750,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z472,(R (R Z5091 u84 84) u91 91),Z472,Z472⟩,⟨(R u12 Z1408 12),(R Z5616 u127 127),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u75 Z2234 75),Z7024,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3564⟩,⟨⟨(R u7 Z719 7),Z5196,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),Z5741,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2452 u112 112) u127 127),Z7298,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4619 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z994 u52 52),Z5380,(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1897,Z6742,Z1897,Z1897⟩,⟨Z2838,Z7581,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z321 71),Z5010,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1212 120),(R (R Z5481 u91 91) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2072 120),Z6892,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3351,Z7808,Z3351,Z3351⟩⟩,⟨⟨(R (R u75 (R Z545 u67 67) 75) u91 91),(R Z5119 u84 84),(R (R u75 (R Z545 u67 67) 75) u91 91),(R (R u75 (R Z545 u67 67) 75) u91 91)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5652 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2256,Z7078,Z2256,Z2256⟩,Z3644⟩,⟨⟨Z773,Z5239,Z773,Z773⟩,⟨Z1754,(R Z5772 u112 112),Z1754,Z1754⟩,⟨(R u121 Z2538 121),Z7413,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3823⟩⟩,⟨⟨⟨Z87,(R Z4912 u84 84),Z87,Z87⟩,⟨Z1074,Z5403,Z1074,Z1074⟩,⟨(R (R Z1945 u46 46) u54 54),Z6796,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z7619,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z5036 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1282 u91 91),Z5515,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2126 121),Z6933,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3390⟩,⟨⟨Z625,(R Z5142 u84 84),Z625,Z625⟩,⟨Z1582,Z5678,Z1582,Z1582⟩,⟨Z2310,Z7099,Z2310,Z2310⟩,Z3677⟩,⟨⟨(R u65 Z847 65),Z5281,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1793,(R Z5797 u112 112),Z1793,Z1793⟩,⟨(R u116 Z2590 116),Z7465,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4944,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5431 u91 91),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1977,Z6829,Z1977,Z1977⟩,⟨(R u57 Z3029 57),Z7719,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z5071 u84 84),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1363,Z5579,Z1363,Z1363⟩,⟨(R Z2186 u122 122),Z6958,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3501⟩,⟨⟨(R Z674 u46 46),(R Z5166 u84 84),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1657 u128 128),(R Z5710 u112 112),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z7133,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3722⟩,⟨⟨Z899,(R Z5317 u91 91),Z899,Z899⟩,⟨Z1827,(R Z5834 u127 127),Z1827,Z1827⟩,⟨(R u116 Z2649 116),Z7503,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4151 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4480,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z969 u67 67) u91 91),Z5363,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1859,Z6716,Z1859,Z1859⟩,⟨(R (R Z2744 u54 54) u61 61),Z7543,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z296,(R Z4978 u127 127),Z296,Z296⟩,⟨(R u71 Z1172 71),(R Z5464 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),Z6869,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7760,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z486,(R (R (R Z5095 u84 84) u91 91) u112 112),Z486,Z486⟩,⟨Z1412,Z5626,Z1412,Z1412⟩,⟨Z2243,Z7060,Z2243,Z2243⟩,Z3570⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z5206,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1724,(R Z5749 u127 127),Z1724,Z1724⟩,⟨Z2461,Z7303,Z2461,Z2461⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4667 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,Z5384,Z1046,Z1046⟩,⟨Z1911,Z6764,Z1911,Z1911⟩,⟨Z2851,Z7590,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z330 71),(R Z5014 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1224 120),(R (R Z5490 u91 91) u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2086 57),Z6896,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3359,Z7827,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z561 12),(R Z5125 u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1490,Z5661,Z1490,Z1490⟩,⟨(R u12 Z2260 12),Z7084,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3653⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5251 u112 112),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1759,(R Z5778 u127 127),Z1759,Z1759⟩,⟨(R u121 Z2547 121),Z7440,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3833⟩⟩,⟨⟨⟨Z141,(R Z4916 u84 84),Z141,Z141⟩,⟨Z1079,Z5408,Z1079,Z1079⟩,⟨(R (R Z1950 u46 46) u54 54),Z6802,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z7639,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z5041 u112 112) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1312 u58 58),(R Z5525 u112 112),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2151,Z6938,Z2151,Z2151⟩,Z3443⟩,⟨⟨Z641,(R Z5149 u84 84),Z641,Z641⟩,⟨(R Z1603 u127 127),(R Z5686 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7103,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3691⟩,⟨⟨(R u65 Z854 65),(R Z5291 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1808,Z5802,Z1808,Z1808⟩,⟨Z2629,Z7475,Z2629,Z2629⟩,(R Z4049 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4948,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5437 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z6840,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),Z7734,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z5077 u84 84),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1394,Z5587,Z1394,Z1394⟩,⟨(R Z2212 u11 11),Z6970,(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3512⟩,⟨⟨(R u110 Z682 110),(R (R Z5172 u84 84) u112 112),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R u1 Z1666 1),(R Z5718 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2404,Z7141,Z2404,Z2404⟩,Z3737⟩,⟨⟨Z910,(R Z5322 u91 91),Z910,Z910⟩,⟨Z1836,(R Z5841 u112 112),Z1836,Z1836⟩,⟨Z2665,Z7513,Z2665,Z2665⟩,Z4271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4523,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z975,Z5371,Z975,Z975⟩,⟨(R u116 Z1863 116),Z6727,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2761,Z7549,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z306 7),(R Z4990 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,(R Z5468 u91 91),Z1182,Z1182⟩,⟨(R Z2053 u56 56),Z6880,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7778,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z5101 u84 84) u91 91) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u91 91),(R Z5633 u112 112),(R (R (R Z1441 u76 76) u84 84) u91 91),(R (R (R Z1441 u76 76) u84 84) u91 91)⟩,⟨Z2247,Z7068,Z2247,Z2247⟩,Z3589⟩,⟨⟨(R u71 Z745 71),(R Z5210 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1734,Z5756,Z1734,Z1734⟩,⟨(R u64 Z2471 64),Z7349,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4707 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1054,Z5391,Z1054,Z1054⟩,⟨Z1921,Z6780,Z1921,Z1921⟩,⟨(R Z2877 u127 127),Z7594,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z334,Z5019,Z334,Z334⟩,⟨(R u57 Z1239 57),(R (R Z5502 u91 91) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2102 57),Z6918,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3376,Z7845,Z3376,Z3376⟩⟩,⟨⟨(R u12 (R Z569 u11 11) 12),(R Z5129 u84 84),(R u12 (R Z569 u11 11) 12),(R u12 (R Z569 u11 11) 12)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5667,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2271,Z7088,Z2271,Z2271⟩,Z3663⟩,⟨⟨Z811,(R Z5261 u112 112),Z811,Z811⟩,⟨Z1763,(R Z5785 u127 127),Z1763,Z1763⟩,⟨Z2556,Z7447,Z2556,Z2556⟩,Z3840⟩⟩,⟨⟨⟨Z164,(R Z4922 u91 91),Z164,Z164⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5417 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u110 Z1955 110),Z6809,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u121 Z2962 121),Z7688,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5056 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1317,(R Z5541 u127 127),Z1317,Z1317⟩,⟨(R (R Z2162 u46 46) u58 58),Z6946,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3449⟩,⟨⟨Z649,(R Z5155 u84 84),Z649,Z649⟩,⟨Z1614,(R Z5691 u112 112),Z1614,Z1614⟩,⟨Z2332,Z7114,Z2332,Z2332⟩,Z3708⟩,⟨⟨Z875,(R Z5296 u112 112),Z875,Z875⟩,⟨(R Z1816 u67 67),(R Z5816 u127 127),(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨(R Z2637 u52 52),Z7485,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4075⟩⟩,⟨⟨⟨Z267,(R Z4953 u91 91),Z267,Z267⟩,⟨(R u7 Z1141 7),(R Z5444 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z6844,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3058 121),Z7741,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5081 u84 84) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1398,Z5594,Z1398,Z1398⟩,⟨Z2220,Z6988,Z2220,Z2220⟩,Z3530⟩,⟨⟨(R u110 Z691 110),(R (R (R Z5177 u84 84) u112 112) u127 127),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u65 Z1689 65),Z5730,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2423,Z7151,Z2423,Z2423⟩,Z3750⟩,⟨⟨(R Z914 u84 84),(R Z5339 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1845,(R (R Z5846 u112 112) u127 127),Z1845,Z1845⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7522,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,(R Z4288 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4339 u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z932,Z5353,Z932,Z932⟩,⟨Z1851,(R Z5859 u127 127),Z1851,Z1851⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7527,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z285,(R (R Z4959 u91 91) u112 112),Z285,Z285⟩,⟨(R u71 Z1158 71),(R Z5452 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),Z6852,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u116 Z3117 116),Z7747,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u12 Z454 12),(R (R Z5088 u84 84) u91 91),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1405,Z5604,Z1405,Z1405⟩,⟨Z2226,Z6997,Z2226,Z2226⟩,Z3548⟩,⟨⟨(R u7 Z707 7),(R (R Z5189 u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R Z5736 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2448 u112 112) u127 127),Z7293,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4587 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z984,Z5376,Z984,Z984⟩,⟨Z1893,Z6737,Z1893,Z1893⟩,⟨(R (R Z2770 u118 118) u125 125),Z7568,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5001 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1206 u56 56),(R Z5476 u91 91),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u120 Z2062 120),Z6889,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3326,Z7798,Z3326,Z3326⟩⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u76 76),(R Z5113 u84 84),(R (R u75 (R Z541 u67 67) 75) u76 76),(R (R u75 (R Z541 u67 67) 75) u76 76)⟩,⟨Z1447,(R Z5646 u127 127),Z1447,Z1447⟩,⟨Z2253,Z7074,Z2253,Z2253⟩,Z3635⟩,⟨⟨Z758,(R (R Z5221 u91 91) u127 127),Z758,Z758⟩,⟨Z1746,(R Z5768 u112 112),Z1746,Z1746⟩,⟨(R u57 Z2512 57),Z7400,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4906 u84 84) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1070,(R Z5399 u112 112),Z1070,Z1070⟩,⟨Z1928,Z6793,Z1928,Z1928⟩,⟨(R u57 Z2939 57),Z7608,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z5028 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1271 121),Z5511,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2121 121),Z6927,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3385⟩,⟨⟨Z609,(R Z5138 u84 84),Z609,Z609⟩,⟨Z1560,Z5674,Z1560,Z1560⟩,⟨(R (R Z2293 u76 76) u112 112),Z7096,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3672⟩,⟨⟨(R u65 Z840 65),Z5275,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z5794,Z1788,Z1788⟩,⟨(R (R Z2585 u54 54) u58 58),Z7458,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3860⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z4936 u127 127),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1114,(R Z5425 u91 91),Z1114,Z1114⟩,⟨(R u110 Z1965 110),Z6815,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u57 Z3020 57),Z7705,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z386,(R (R Z5066 u84 84) u112 112),Z386,Z386⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5570 u112 112),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u110 Z2175 110),Z6954,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3489⟩,⟨⟨Z654,(R Z5160 u84 84),Z654,Z654⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5701 u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7129,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3716⟩,⟨⟨Z885,(R Z5309 u127 127),Z885,Z885⟩,⟨Z1822,(R (R Z5822 u112 112) u127 127),Z1822,Z1822⟩,⟨(R u116 Z2645 116),Z7497,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4095 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4443 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z5358,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1855,(R Z5871 u127 127),Z1855,Z1855⟩,⟨(R (R Z2740 u54 54) u61 61),Z7540,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z293,(R (R Z4965 u91 91) u127 127),Z293,Z293⟩,⟨(R u71 Z1167 71),(R (R Z5457 u91 91) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),Z6859,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u64 Z3221 64),Z7751,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z476,(R (R Z5092 u84 84) u91 91),Z476,Z476⟩,⟨Z1409,(R Z5618 u112 112),Z1409,Z1409⟩,⟨(R u75 Z2235 75),Z7054,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3566⟩,⟨⟨(R u7 Z720 7),Z5198,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,(R Z5742 u127 127),Z1706,Z1706⟩,⟨(R Z2453 u127 127),Z7299,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4623 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R Z5381 u127 127),Z1023,Z1023⟩,⟨Z1900,Z6743,Z1900,Z1900⟩,⟨Z2843,Z7584,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z322 71),(R Z5011 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1217 120),(R (R Z5487 u91 91) u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2075 120),Z6893,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3352,Z7812,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z5120 u84 84) u112 112),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5656 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u12 Z2257 12),Z7079,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3645⟩,⟨⟨(R u12 Z777 12),(R Z5246 u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1755,(R (R Z5773 u112 112) u127 127),Z1755,Z1755⟩,⟨(R u121 Z2541 121),Z7419,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4913 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1075,Z5404,Z1075,Z1075⟩,⟨(R Z1946 u46 46),Z6798,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2946 57),Z7623,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z5037 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1288,Z5516,Z1288,Z1288⟩,⟨(R u121 Z2128 121),Z6935,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3433⟩,⟨⟨Z628,(R Z5146 u84 84),Z628,Z628⟩,⟨(R Z1600 u91 91),(R Z5679 u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7100,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3679⟩,⟨⟨(R u65 Z849 65),(R Z5284 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1799,(R Z5798 u112 112),Z1799,Z1799⟩,⟨(R u116 Z2602 116),Z7469,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4945 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5433 u91 91),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1981 7),Z6832,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3030 57),Z7723,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5072 u84 84) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u11 11),(R Z5580 u127 127),(R Z1364 u11 11),(R Z1364 u11 11)⟩,⟨Z2189,Z6961,Z2189,Z2189⟩,Z3505⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5168 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5712,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R u110 Z2396 110) u112 112),Z7137,(R (R u110 Z2396 110) u112 112),(R (R u110 Z2396 110) u112 112)⟩,Z3724⟩,⟨⟨Z907,(R Z5318 u91 91),Z907,Z907⟩,⟨Z1829,(R Z5837 u127 127),Z1829,Z1829⟩,⟨Z2651,Z7504,Z2651,Z2651⟩,(R (R Z4163 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4483,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,(R Z5366 u112 112),Z971,Z971⟩,⟨(R u116 Z1860 116),Z6717,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2745 u61 61),Z7545,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z297,(R Z4984 u112 112),Z297,Z297⟩,⟨(R u71 Z1174 71),(R Z5465 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,Z6870,Z2030,Z2030⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7763,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z5096 u84 84) u91 91),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u12 Z1413 12),Z5630,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2244,Z7061,Z2244,Z2244⟩,Z3572⟩,⟨⟨(R u71 Z739 71),(R Z5207 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1726,(R Z5752 u127 127),Z1726,Z1726⟩,⟨(R u64 Z2462 64),Z7316,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4669 u112 112) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1049,Z5385,Z1049,Z1049⟩,⟨Z1914,Z6769,Z1914,Z1914⟩,⟨(R u120 Z2852 120),Z7591,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z331 71),Z5015,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1228 120),(R (R Z5492 u91 91) u112 112),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2089 57),Z6897,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3372,Z7834,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z563 12),(R (R Z5126 u84 84) u127 127),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5662 u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u12 Z2261 12),Z7085,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3656⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z5254,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1760,Z5781,Z1760,Z1760⟩,⟨(R u121 Z2548 121),Z7444,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3835⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4919 u84 84),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1082,(R Z5411 u127 127),Z1082,Z1082⟩,⟨Z1951,Z6803,Z1951,Z1951⟩,⟨(R u121 Z2956 121),Z7659,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z5046 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5527,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6939,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3445⟩,⟨⟨Z644,(R (R Z5150 u84 84) u112 112),Z644,Z644⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5687 u112 112),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u110 Z2325 110),Z7104,(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3694⟩,⟨⟨(R u65 Z856 65),(R Z5292 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1813 u67 67),(R Z5806 u127 127),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2632,Z7476,Z2632,Z2632⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4950,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5438 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z6841,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),Z7736,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z5078 u84 84),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1395,Z5589,Z1395,Z1395⟩,⟨(R Z2213 u11 11),Z6973,(R Z2213 u11 11),(R Z2213 u11 11)⟩,Z3519⟩,⟨⟨(R u110 Z685 110),(R (R Z5173 u84 84) u112 112),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u1 Z1668 1),Z5720,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2407,Z7142,Z2407,Z2407⟩,Z3738⟩,⟨⟨(R Z911 u84 84),(R Z5325 u91 91),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1839 u52 52),(R (R Z5842 u112 112) u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7514,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z4275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4548,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z976,(R Z5372 u127 127),Z976,Z976⟩,⟨(R u116 Z1864 116),Z6732,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2764,Z7553,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z309 7),Z4992,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1183,(R Z5471 u91 91),Z1183,Z1183⟩,⟨(R Z2054 u56 56),Z6885,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3317,Z7787,Z3317,Z3317⟩⟩,⟨⟨Z491,(R Z5102 u84 84),Z491,Z491⟩,⟨(R (R Z1442 u84 84) u91 91),(R Z5634 u112 112),(R (R Z1442 u84 84) u91 91),(R (R Z1442 u84 84) u91 91)⟩,⟨(R u12 Z2249 12),Z7069,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3613⟩,⟨⟨(R u71 Z746 71),(R Z5213 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1735,Z5759,Z1735,Z1735⟩,⟨Z2472,Z7354,Z2472,Z2472⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4731 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1056,Z5392,Z1056,Z1056⟩,⟨Z1922,Z6782,Z1922,Z1922⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7596,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5020 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R Z5504 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2112 121),Z6919,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3378,Z7847,Z3378,Z3378⟩⟩,⟨⟨(R u12 (R Z570 u11 11) 12),(R (R Z5131 u84 84) u112 112),(R u12 (R Z570 u11 11) 12),(R u12 (R Z570 u11 11) 12)⟩,⟨(R Z1499 u125 125),Z5670,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2276,Z7089,Z2276,Z2276⟩,Z3665⟩,⟨⟨(R u1 Z814 1),Z5264,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1764,(R Z5788 u127 127),Z1764,Z1764⟩,⟨Z2560,Z7448,Z2560,Z2560⟩,Z3841⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z4927,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5419 u91 91),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1957,Z6810,Z1957,Z1957⟩,⟨(R u121 Z2963 121),Z7690,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z5057 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1322,(R Z5550 u127 127),Z1322,Z1322⟩,⟨(R u110 Z2163 110),Z6949,(R u110 Z2163 110),(R u110 Z2163 110)⟩,Z3454⟩,⟨⟨Z650,(R (R Z5156 u84 84) u127 127),Z650,Z650⟩,⟨Z1637,(R (R Z5692 u112 112) u127 127),Z1637,Z1637⟩,⟨Z2336,Z7120,Z2336,Z2336⟩,Z3710⟩,⟨⟨Z877,(R (R Z5297 u112 112) u127 127),Z877,Z877⟩,⟨(R Z1817 u67 67),(R Z5817 u112 112),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u116 Z2640 116),Z7490,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z4079⟩⟩,⟨⟨⟨Z268,(R Z4954 u91 91),Z268,Z268⟩,⟨(R u7 Z1143 7),(R Z5445 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),Z6845,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3069 u91 91) u127 127),Z7742,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z440,(R Z5082 u84 84),Z440,Z440⟩,⟨(R u12 Z1400 12),(R Z5597 u127 127),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u75 Z2222 75),Z6992,(R u75 Z2222 75),(R u75 Z2222 75)⟩,Z3531⟩,⟨⟨(R u110 Z693 110),(R Z5181 u84 84),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R u65 Z1692 65),(R Z5731 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2425,Z7154,Z2425,Z2425⟩,Z3754⟩,⟨⟨Z915,(R Z5345 u112 112),Z915,Z915⟩,⟨Z1846,(R Z5848 u112 112),Z1846,Z1846⟩,⟨(R u116 Z2700 116),Z7523,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z4291⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28378 ok28378)
