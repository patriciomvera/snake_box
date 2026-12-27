import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s30650 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15704612970) (lf 57349) (lf 57349)) (node (lf 8633859947400709554314) (lf 16644784218) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 6789140484234552836104) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130775) (lf 8191147092427720228900) (lf 16712130775) (lf 16712130775))) (node (node (lf 221195) (lf 1116992774689177644) (lf 221195) (lf 221195)) (node (lf 12282388643) (lf 1103472078591655956) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834406084) (lf 8781650052977196253192) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162395) (lf 7453313361573549899818) (lf 3162395) (lf 3162395))) (node (node (lf 14295670933) (lf 7527109351664846848054) (lf 14295670933) (lf 14295670933)) (node (lf 1548475) (lf 1130534359360454692) (lf 1548475) (lf 1548475)) (node (lf 9224362949183415074970) (lf 909804095912099852) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490133) (lf 7969885260326791331908) (lf 3490133) (lf 3490133))) (node (node (lf 11208532131) (lf 136351924928570) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 1103500669115629636) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411765419) (lf 8781442895090918227990) (lf 131407411765419) (lf 131407411765419)) (lf 136350985707564))) (node (node (node (lf 1204357) (lf 11543085084) (lf 1204357) (lf 1204357)) (node (lf 103915460059277) (lf 1117021365750022244) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465227) (lf 8191102041038283653128) (lf 5436465227) (lf 5436465227)) (node (lf 1941725) (lf 7969885242734605287460) (lf 1941725) (lf 1941725))) (node (node (lf 112159649513604) (lf 11543560236) (lf 112159649513604) (lf 112159649513604)) (node (lf 9002857885867424645268) (lf 1130494776001740822) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 6124994649384040972300) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244331) (lf 7305739412282139934768) (lf 3244331) (lf 3244331))) (node (node (lf 12416376981) (lf 918834386387435574) (lf 12416376981) (lf 12416376981)) (node (lf 1564849) (lf 1103500667102363686) (lf 1564849) (lf 1564849)) (node (lf 1859683) (lf 6494019607249497178132) (lf 1859683) (lf 1859683)) (lf 3375461)) (node (node (lf 125905692565667) (lf 119860189937736) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453701) (lf 134705073340496) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906480301) (lf 882787995705966614) (lf 15906480301) (lf 15906480301)) (lf 981884783653765174))) (node (node (node (lf 1409359877) (lf 136351924568092) (lf 1409359877) (lf 1409359877)) (node (lf 7449485359) (lf 1130500272620437512) (lf 7449485359) (lf 7449485359)) (node (lf 1071978770998051014) (lf 8781442887394336833544) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3318163) (lf 7010591501604692099110) (lf 3318163) (lf 3318163))) (node (node (lf 5435957261) (lf 102266661453876) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 1103472078994309146) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 189121973370952) (lf 7305649320498383061004) (lf 189121973370952) (lf 189121973370952)) (node (lf 3309881) (lf 8191327243009885143088) (lf 3309881) (lf 3309881))) (node (node (lf 1777849) (lf 16107618358) (lf 1777849) (lf 1777849)) (node (lf 14161633475) (lf 1130511270421233712) (lf 14161633475) (lf 14161633475)) (node (lf 1603336999258325028) (lf 891794095449096212) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3285391)) (node (node (lf 819750800901554310) (lf 125358016593996) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490512009) (lf 8781280757807751200776) (lf 13490512009) (lf 13490512009)) (node (lf 974899) (lf 7010591495007622332442) (lf 974899) (lf 974899)) (lf 13422362635))) (node (node (node (lf 11074183301) (lf 1966108) (lf 11074183301) (lf 11074183301)) (node (lf 16040583343) (lf 1103463281961631756) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 7453367386077380771848) (lf 14430134467) (lf 14430134467)) (node (lf 3211535) (lf 7969876236634862157862) (lf 3211535) (lf 3211535))) (node (node (lf 14161207443) (lf 1117010367412355124) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 1130496975964553252) (lf 16711622837) (lf 16711622837)) (node (lf 1558297154224275482) (lf 7453250294686092181516) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260743) (lf 8781541992974418231352) (lf 3260743) (lf 3260743))) (node (node (lf 981886983751221386) (lf 1117009268303364154) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 117111747322053) (lf 1130514569493037112) (lf 117111747322053) (lf 117111747322053)) (node (lf 136355549839560) (lf 6494001593950499291158) (lf 136355549839560) (lf 136355549839560)) (lf 112159246352395)) (node (node (lf 1333096278577676296) (lf 16107864148) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 120410282221763) (lf 7231799291609604079624) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056371) (lf 7453232293481722200100) (lf 2056371) (lf 2056371)) (lf 131955623551060)))) (node (node (node (node (lf 548869) (lf 2031751) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 1080992568059969626) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 738665111048454152) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130777) (lf 7453313358275015016484) (lf 16712130777) (lf 16712130777))) (node (node (lf 1269899) (lf 1116994973712465964) (lf 1269899) (lf 1269899)) (node (lf 1482805) (lf 1103483073708097556) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834291348) (lf 6124985642184786214924) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293467) (lf 7453340383171314171946) (lf 3293467) (lf 3293467))) (node (node (lf 10256632915856606773254) (lf 102266795671606) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1548461) (lf 1103483074916057126) (lf 1548461) (lf 1548461)) (node (lf 14832804045) (lf 7453178241490100633620) (lf 14832804045) (lf 14832804045)) (node (lf 3178841) (lf 972886377069412422) (lf 3178841) (lf 3178841))) (node (node (lf 11476983971) (lf 7822338331533634011208) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 134703462613062) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023324234301610) (lf 828744800177422358) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 1026919677798285323))) (node (node (node (lf 1204359) (lf 1026919677798285340) (lf 1204359) (lf 1204359)) (node (lf 103915460010125) (lf 1130480481410842632) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 7231889363602151653384) (lf 5302214727) (lf 5302214727)) (node (lf 909407) (lf 6789167522324991524902) (lf 909407) (lf 909407))) (node (node (lf 139271) (lf 131952938893356) (lf 139271) (lf 139271)) (node (lf 34638441930775) (lf 1103483073842315286) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804653068439) (lf 7453160222693544607756) (lf 135804653068439) (lf 135804653068439)) (node (lf 3440941) (lf 8191183127821809025072) (lf 3440941) (lf 3440941))) (node (node (lf 1777815) (lf 1117009268034928694) (lf 1777815) (lf 1777815)) (node (lf 104466222612656) (lf 1130500274902138922) (lf 104466222612656) (lf 104466222612656)) (node (lf 6913024067) (lf 7453277320681902964756) (lf 6913024067) (lf 6913024067)) (lf 3506533)) (node (node (lf 125905692565637) (lf 128656283091016) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453641) (lf 1130534362850115672) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192090831) (lf 6789140494130157486106) (lf 132507192090831) (lf 132507192090831)) (lf 1053942377691824182))) (node (node (node (lf 2483134469) (lf 981896874993221660) (lf 2483134469) (lf 2483134469)) (node (lf 4228243495) (lf 1130507969201946632) (lf 4228243495) (lf 4228243495)) (node (lf 1513254010252492816) (lf 7453313342881852227592) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3178761) (lf 828753596270444582) (lf 3178761) (lf 3178761))) (node (node (lf 1204243) (lf 109963242962996) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 1130500273828397082) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384981) (lf 6272640659568023879692) (lf 14564384981) (lf 14564384981)) (node (lf 3522875) (lf 855785089639366712) (lf 3522875) (lf 3522875))) (node (node (lf 32437673631771) (lf 1053942375477198902) (lf 32437673631771) (lf 32437673631771)) (node (lf 46734412161093) (lf 1130514568956166192) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 6125012669280108625942) (lf 15906676933) (lf 15906676933)) (lf 3424627)) (node (node (lf 819750800901554310) (lf 16644669516) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 972888033719779464) (lf 6493920521460625080328) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1666396739890462770) (lf 8781478926086960513050) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 131954818244680))) (node (node (node (lf 73735) (lf 16106962972) (lf 73735) (lf 73735)) (node (lf 16174686383) (lf 1130493675819008012) (lf 16174686383) (lf 16174686383)) (node (lf 8043744303020015894674) (lf 8781532959386884407304) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3326223) (lf 7969885243834116915238) (lf 3326223) (lf 3326223))) (node (node (lf 1220629) (lf 125356405981236) (lf 1220629) (lf 1220629)) (node (lf 1414164371814629418) (lf 1130504672546062372) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610379350219) (lf 7010591487311040937996) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195211) (lf 972878680488017976) (lf 3195211) (lf 3195211))) (node (node (lf 156132597514252) (lf 119859250413626) (lf 156132597514252) (lf 156132597514252)) (node (lf 125907571875973) (lf 1103503966845255736) (lf 125907571875973) (lf 125907571875973)) (node (lf 16644964552) (lf 7305658333195195957270) (lf 16644964552) (lf 16644964552)) (lf 117656804573212)) (node (node (lf 90067113590792198824411146) (lf 136355549708372) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206509461699) (lf 7969669054559328321544) (lf 129206509461699) (lf 129206509461699)) (node (lf 9224480056518695862450) (lf 8781397866791225835556) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 14362435670)))) (node (node (node (node (lf 286731) (lf 131956697292900) (lf 286731) (lf 286731)) (node (lf 26941055082509) (lf 16107995236) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 6494001586253917896712) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056411) (lf 8781478931584518651940) (lf 2056411) (lf 2056411))) (node (node (lf 24740152582149) (lf 112161729380396) (lf 24740152582149) (lf 24740152582149)) (node (lf 11363446580124630417428) (lf 1103490770289606676) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 48934106488855) (lf 7010429357724455305228) (lf 48934106488855) (lf 48934106488855)) (node (lf 3490077) (lf 8781532978078582079530) (lf 3490077) (lf 3490077))) (node (node (lf 84023517546408279781031942) (lf 1116994974383554614) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11732412989545260630046) (lf 1103489671985922086) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6376087639) (lf 6272640663966070390804) (lf 6376087639) (lf 6376087639)) (node (lf 3359067) (lf 999917870841004112) (lf 3359067) (lf 3359067))) (node (node (lf 15235113123) (lf 8633995070778330677320) (lf 15235113123) (lf 15235113123)) (node (lf 118211393167559) (lf 1130525565549002822) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726117) (lf 7231979443291280621590) (lf 15906726117) (lf 15906726117)) (lf 131953476067380))) (node (node (node (lf 1335435) (lf 900819985864507420) (lf 1335435) (lf 1335435)) (node (lf 8707655931444491223180) (lf 1130485978969063432) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731143) (lf 8781415865796572561416) (lf 7449731143) (lf 7449731143)) (node (lf 1720439936224313406) (lf 6789194543922755797030) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1433739) (lf 7379517383576880857140) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 1130512368188047382) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571222) (lf 6272586616372495335436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3309873) (lf 7453367408067613327408) (lf 3309873) (lf 3309873))) (node (node (lf 1220745) (lf 1117010367546572854) (lf 1220745) (lf 1220745)) (node (lf 5033746499) (lf 1130514568553513002) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 7305739396888977145876) (lf 15369789603) (lf 15369789603)) (lf 3424615)) (node (node (lf 1026915284114751620) (lf 131954817941576) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 6124949611188743929864) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080995317913600174) (lf 7010510430214329516058) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 12483387450))) (node (node (node (lf 4630814725) (lf 14362001436) (lf 4630814725) (lf 4630814725)) (node (lf 11879702695) (lf 1130512367248523272) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 8781478916191355863048) (lf 6107619411) (lf 6107619411)) (node (lf 3326217) (lf 7305766428382346068006) (lf 3326217) (lf 3326217))) (node (node (lf 3422773267) (lf 112162266251316) (lf 3422773267) (lf 3422773267)) (node (lf 12416639157) (lf 1130512368456482842) (lf 12416639157) (lf 12416639157)) (node (lf 136903762026697) (lf 7231871351402665394188) (lf 136903762026697) (lf 136903762026697)) (node (lf 3350935) (lf 7305793459875714990136) (lf 3350935) (lf 3350935))) (node (node (lf 85231410240267290920763402) (lf 8412616119798322495546) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97926090784102505085681668) (lf 1103503966308384816) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808136231) (lf 7453178242589612261398) (lf 61029808136231) (lf 61029808136231)) (lf 3449251)) (node (node (lf 3825606695) (lf 8412679184486756958292) (lf 3825606695) (lf 3825606695)) (node (lf 58829979639883) (lf 666607517010395144) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007251) (lf 8191210137324945391642) (lf 2007251) (lf 2007251)) (lf 1026932871938015243))) (node (node (node (lf 1122439) (lf 7379508371979579588652) (lf 1122439) (lf 1122439)) (node (lf 3691421747) (lf 1130507969470382092) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522515988) (lf 8781541966586139164680) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3277077) (lf 7969903258232626429990) (lf 3277077) (lf 3277077))) (node (node (lf 10182836931262867980292) (lf 16644472884) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015911276715) (lf 1103490771363348516) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733373595) (lf 828739302619283468) (lf 121510733373595) (lf 121510733373595)) (node (lf 3539277) (lf 8781623057767711047736) (lf 3539277) (lf 3539277))) (node (node (lf 6375596059) (lf 125356808634426) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 1130512370872401982) (lf 125908377182341) (lf 125908377182341)) (node (lf 58830516477995) (lf 8191102048734865047574) (lf 58830516477995) (lf 58830516477995)) (lf 16644136988)) (node (node (lf 102816082665643) (lf 125358687682646) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634004080183119200394) (lf 6493947543058389352456) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007221) (lf 7453250307880231714852) (lf 2007221) (lf 2007221)) (lf 14630871130)))) (node (node (node (node (lf 548899) (lf 131957099946090) (lf 548899) (lf 548899)) (node (lf 97318390292645) (lf 2031718) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062970472097464460) (lf 7305658325498614562824) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056381) (lf 7305793448880598712356) (lf 2056381) (lf 2056381))) (node (node (lf 81000833945388945089052676) (lf 8412679162496524402732) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 99517816152213) (lf 1130488178931875862) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 666609716033650700) (lf 119311441748167) (lf 119311441748167)) (node (lf 3309863) (lf 7969903260431649685546) (lf 3309863) (lf 3309863))) (node (node (lf 118209782145171) (lf 1117002670965063734) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015844192430) (lf 1103492970520854566) (lf 105015844192430) (lf 105015844192430)) (node (lf 14967062742) (lf 7305658332095684329492) (lf 14967062742) (lf 14967062742)) (lf 3244383)) (node (node (lf 6778363941) (lf 8043744296414825070664) (lf 6778363941) (lf 6778363941)) (node (lf 963880284776317062) (lf 1103500669518282826) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16175177933) (lf 8191210135125922136086) (lf 16175177933) (lf 16175177933)) (lf 837769595577647158))) (node (node (node (lf 1597603) (lf 100062403674140) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 1103473177297993736) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 7453277314084833198088) (lf 16040714443) (lf 16040714443)) (node (lf 3227907) (lf 792724799251415078) (lf 3227907) (lf 3227907))) (node (node (lf 1695919) (lf 8412535051706494795828) (lf 1695919) (lf 1695919)) (node (lf 105015642841239) (lf 1103500666028621846) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 8781343810401557757964) (lf 1777753) (lf 1777753)) (node (lf 3506485) (lf 891809488611885104) (lf 3506485) (lf 3506485))) (node (node (lf 14563844233) (lf 1117012566569861174) (lf 14563844233) (lf 14563844233)) (node (lf 15235326147) (lf 1130504673351368752) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 8781478922788425629716) (lf 1876069) (lf 1876069)) (lf 3441003)) (node (node (lf 1368103) (lf 8043744298613848326220) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 7305541231908302716936) (lf 13490512069) (lf 13490512069)) (node (lf 16175194349) (lf 7453250302382673575962) (lf 16175194349) (lf 16175194349)) (lf 136351925231674))) (node (node (node (lf 13221568645) (lf 1053962166686400540) (lf 13221568645) (lf 13221568645)) (node (lf 12819226795) (lf 1103500665089097736) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 855758701360300040) (lf 14698586323) (lf 14698586323)) (node (lf 3260685) (lf 8781505954281794551846) (lf 3260685) (lf 3260685))) (node (node (lf 12013707411) (lf 954862083894837300) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 1130534358689366042) (lf 16711622839) (lf 16711622839)) (node (lf 1117012018962530504) (lf 8191102043237306908684) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3342661) (lf 7453376419664914595896) (lf 3342661) (lf 3342661))) (node (node (lf 102264984453258) (lf 918836585410691130) (lf 102264984453258) (lf 102264984453258)) (node (lf 125907571876035) (lf 1103489673193881656) (lf 125907571876035) (lf 125907571876035)) (node (lf 16712081637) (lf 7010501420816051503126) (lf 16712081637) (lf 16712081637)) (lf 3383707)) (node (node (lf 3288637449) (lf 1117012568583127124) (lf 3288637449) (lf 3288637449)) (node (lf 99740291233317385855918090) (lf 6124994647185017716744) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023635) (lf 6789149506826970382372) (lf 2023635) (lf 2023635)) (lf 136353133191244))) (node (node (node (lf 9740205138888510980100) (lf 1116991675177533484) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12550840499) (lf 1130525561656688652) (lf 12550840499) (lf 12550840499)) (node (lf 121510599237829) (lf 999873890375827464) (lf 121510599237829) (lf 121510599237829)) (node (lf 3227927) (lf 999890383050244134) (lf 3227927) (lf 3227927))) (node (node (lf 14295408787) (lf 131953475764276) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150620029082) (lf 137999715794980) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 120410684874907) (lf 7231979437793722482700) (lf 120410684874907) (lf 120410684874907)) (node (lf 3342673) (lf 891817185193279550) (lf 3342673) (lf 3342673))) (node (node (lf 1335331) (lf 1026922976467779642) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 1130534361105285182) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1630361895557480490) (lf 6789194535126662774806) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 981879286095626284)) (node (node (lf 129205167038635) (lf 16644751446) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 7969687068957837836296) (lf 1679437) (lf 1679437)) (node (lf 974903) (lf 7305703376888051138596) (lf 974903) (lf 974903)) (lf 1106022))))) (node (node (node (node (node (lf 90117) (lf 1966215) (lf 90117) (lf 90117)) (node (lf 8633913991695816810634) (lf 1117018066544001114) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1495237412451287052) (lf 7231862342004387381256) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712130743) (lf 7010591500505180471332) (lf 16712130743) (lf 16712130743))) (node (node (lf 352267) (lf 7527109346167288709164) (lf 352267) (lf 352267)) (node (lf 12282388627) (lf 1103473178103300116) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 5534689831825006821388) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195163) (lf 828755795293700138) (lf 3195163) (lf 3195163))) (node (node (lf 117110136283269) (lf 7822257256844736544822) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685107381) (lf 1130496976098770982) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956382669815962) (lf 8191264172823892541452) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3539285) (lf 8191246189211708604484) (lf 3539285) (lf 3539285))) (node (node (lf 11476967587) (lf 1080992565912485946) (lf 11476967587) (lf 11476967587)) (node (lf 56630151012419) (lf 1130525565414785092) (lf 56630151012419) (lf 56630151012419)) (node (lf 129207851638955) (lf 7231952421693516349462) (lf 129207851638955) (lf 129207851638955)) (lf 900818890580885556))) (node (node (node (lf 1335429) (lf 1026915279751708700) (lf 1335429) (lf 1335429)) (node (lf 103915728511141) (lf 16644964454) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465223) (lf 8781397851398063046664) (lf 5436465223) (lf 5436465223)) (node (lf 1941693) (lf 8191246171619522560036) (lf 1941693) (lf 1941693))) (node (node (lf 918828891447050372) (lf 128654404042796) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1499191) (lf 1130496975025029142) (lf 1499191) (lf 1499191)) (node (lf 122609976631495) (lf 6272568601973985820684) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260715) (lf 7453313364872084783152) (lf 3260715) (lf 3260715))) (node (node (lf 14563860629) (lf 8633995060882726027318) (lf 14563860629) (lf 14563860629)) (node (lf 12685090993) (lf 1103503965637296166) (lf 12685090993) (lf 12685090993)) (node (lf 6913040483) (lf 6789167512429386874900) (lf 6913040483) (lf 6913040483)) (lf 3391845)) (node (node (lf 125906229436579) (lf 1117012567777820744) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166964805) (lf 138003608223824) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 909809593470238742) (lf 1957999) (lf 1957999)) (lf 12214919222))) (node (node (node (lf 2483101701) (lf 13422362652) (lf 2483101701) (lf 2483101701)) (node (lf 3154468903) (lf 1103483072902791176) (lf 3154468903) (lf 3154468903)) (node (lf 12396576851988690042896) (lf 7010591485112017682440) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3350935) (lf 7231952430489609371686) (lf 3350935) (lf 3350935))) (node (node (lf 3288473609) (lf 8633913994989921583156) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925142) (lf 1130493676758532122) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 189121973354568) (lf 7453223273088327909388) (lf 189121973354568) (lf 189121973354568)) (node (lf 3359035) (lf 7231979461982978293816) (lf 3359035) (lf 3359035))) (node (node (lf 14564139145) (lf 16644489270) (lf 14564139145) (lf 14564139145)) (node (lf 15235375299) (lf 1103490772168654896) (lf 15235375299) (lf 15235375299)) (node (lf 195719848296484) (lf 7969885233938512265236) (lf 195719848296484) (lf 195719848296484)) (lf 3482023)) (node (node (lf 95668720124038) (lf 13691043916) (lf 95668720124038) (lf 95668720124038)) (node (lf 14564270277) (lf 5534689829625983565832) (lf 14564270277) (lf 14564270277)) (node (lf 811091) (lf 7453313352777456877594) (lf 811091) (lf 811091)) (lf 13422911560))) (node (node (node (lf 13221666949) (lf 2031644) (lf 13221666949) (lf 13221666949)) (node (lf 1450033) (lf 1130484879725854732) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 882780299124572168) (lf 14430134419) (lf 14430134419)) (node (lf 3244303) (lf 8191237165519779430438) (lf 3244303) (lf 3244303))) (node (node (lf 12013756563) (lf 119858847760436) (lf 12013756563) (lf 12013756563)) (node (lf 2039993) (lf 1103478676735262756) (lf 2039993) (lf 2039993)) (node (lf 1558295504352788506) (lf 6789194529629104635916) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3342663) (lf 909828285167910968) (lf 3342663) (lf 3342663))) (node (node (lf 15944730714125) (lf 8043744288718243676218) (lf 15944730714125) (lf 15944730714125)) (node (lf 112713432342661) (lf 134702523088952) (lf 112713432342661) (lf 112713432342661)) (node (lf 16644964580) (lf 6789149499130388987926) (lf 16644964580) (lf 16644964580)) (lf 117656804573195)) (node (node (lf 1400875) (lf 16644735060) (lf 1400875) (lf 1400875)) (node (lf 129206375243971) (lf 7305586267904576503816) (lf 129206375243971) (lf 129206375243971)) (node (lf 1859795) (lf 747687703466000420) (lf 1859795) (lf 1859795)) (lf 136353670062164)))) (node (node (node (node (lf 155655) (lf 2031627) (lf 155655) (lf 155655)) (node (lf 26941055131685) (lf 136355549757530) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849485) (lf 7969732104954111623176) (lf 121509793849485) (lf 121509793849485)) (node (lf 16711884985) (lf 828752496758816804) (lf 16711884985) (lf 16711884985))) (node (node (lf 1400971) (lf 7527172396562072010796) (lf 1400971) (lf 1400971)) (node (lf 31339638464533) (lf 1130504671472320532) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 6272559594774731063308) (lf 1761367) (lf 1761367)) (node (lf 3375389) (lf 8781505956480817807402) (lf 3375389) (lf 3375389))) (node (node (lf 10256777031044682629126) (lf 837769593094619190) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12685058221) (lf 1130504672680280102) (lf 12685058221) (lf 12685058221)) (node (lf 121510666338508) (lf 6125057704176870785044) (lf 121510666338508) (lf 121510666338508)) (node (lf 3227993) (lf 999907975236288582) (lf 3227993) (lf 3227993))) (node (node (lf 12013854883) (lf 7896125307828606435400) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 138001997496390) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224435015574619766954) (lf 7969822184643240591382) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 98965375467572))) (node (node (node (lf 1335431) (lf 98962892029980) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 1103463281693196296) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 7453250292487068925960) (lf 6375989323) (lf 6375989323)) (node (lf 909375) (lf 7010528451209908797478) (lf 909375) (lf 909375))) (node (node (lf 385041) (lf 1080992564972961836) (lf 385041) (lf 385041)) (node (lf 31339772698647) (lf 1130504671606538262) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 675616915288408076) (lf 135804116066455) (lf 135804116066455)) (node (lf 3457325) (lf 8781478938181588418608) (lf 3457325) (lf 3457325))) (node (node (lf 12416376969) (lf 8043744286519220420662) (lf 12416376969) (lf 12416376969)) (node (lf 1597507) (lf 1130504672948715562) (lf 1597507) (lf 1597507)) (node (lf 6913024035) (lf 8781442893991406600212) (lf 6913024035) (lf 6913024035)) (lf 3539301)) (node (node (lf 125906229436549) (lf 16107765832) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964745) (lf 1130534363252768862) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192090799) (lf 7453223280784909303834) (lf 132507192090799) (lf 132507192090799)) (lf 131953610285110))) (node (node (node (lf 4630618117) (lf 13690830876) (lf 4630618117) (lf 4630618117)) (node (lf 7449468967) (lf 1103489669972656136) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 828737103596027912) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 7969822193439333613606) (lf 3211529) (lf 3211529))) (node (node (lf 1543675923) (lf 900818888366293044) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 1130504671874973722) (lf 1515577) (lf 1515577)) (node (lf 136903762043081) (lf 6494001588452941152268) (lf 136903762043081) (lf 136903762043081)) (node (lf 3162431) (lf 7969849224932702535736) (lf 3162431) (lf 3162431))) (node (node (lf 50029725442067) (lf 1117021362663014454) (lf 50029725442067) (lf 50029725442067)) (node (lf 55530505183301) (lf 134701986218032) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676901) (lf 6493947550754970746902) (lf 15906676901) (lf 15906676901)) (lf 3473779)) (node (node (lf 3288653861) (lf 1026932872072429644) (lf 3288653861) (lf 3288653861)) (node (lf 1663051) (lf 6789068426640514777096) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 7231979445490303877146) (lf 2023669) (lf 2023669)) (lf 981896878281670732))) (node (node (node (lf 188423) (lf 136355146186780) (lf 188423) (lf 188423)) (node (lf 16174686381) (lf 1130494775330652172) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 891787498379329544) (lf 1744981) (lf 1744981)) (node (lf 3178773) (lf 8191246172719034187814) (lf 3178773) (lf 3178773))) (node (node (lf 29139004465171) (lf 12080431156) (lf 29139004465171) (lf 29139004465171)) (node (lf 1414164371814629402) (lf 1103486373316771876) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610379350171) (lf 7231952416195958210572) (lf 122610379350171) (lf 122610379350171)) (node (lf 3342667) (lf 999900278654894136) (lf 3342667) (lf 3342667))) (node (node (lf 1279038238836817932) (lf 981886980193992762) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377247941) (lf 1130525564609478712) (lf 125908377247941) (lf 125908377247941)) (node (lf 136355549839560) (lf 7453232285785140805654) (lf 136355549839560) (lf 136355549839560)) (lf 229387)) (node (node (lf 90068884478223274941366282) (lf 119861129461846) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 8191029983444245594120) (lf 129207314800843) (lf 129207314800843)) (node (lf 2040053) (lf 6494019616045590200356) (lf 2040053) (lf 2040053)) (lf 117656804704342)))) (node (node (node (node (lf 548875) (lf 136354743804004) (lf 548875) (lf 548875)) (node (lf 1351106279510458404) (lf 16644866148) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1062970472097464516) (lf 6789149491433807593480) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056379) (lf 7231979450987862016036) (lf 2056379) (lf 2056379))) (node (node (lf 24740957921293) (lf 116559775957036) (lf 24740957921293) (lf 24740957921293)) (node (lf 1387137825643986964) (lf 134700107169812) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641372183) (lf 7231790286609372577804) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522845) (lf 7453376411968333201450) (lf 3522845) (lf 3522845))) (node (node (lf 12282159251) (lf 7527172402059630149686) (lf 12282159251) (lf 12282159251)) (node (lf 12819325111) (lf 1130511269750145062) (lf 12819325111) (lf 12819325111)) (node (lf 12913148743045081579550) (lf 6494001592850987663380) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3440987)) (node (node (lf 8338730055520019054755) (lf 116561655005256) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393151171) (lf 1130534361642156102) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906726093) (lf 7305766419586253045782) (lf 15906726093) (lf 15906726093)) (lf 136351522545716))) (node (node (node (lf 1597579) (lf 963870381587218460) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486540) (lf 1130488177992351752) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449862223) (lf 6789194527430081380360) (lf 7449862223) (lf 7449862223)) (node (lf 3162371) (lf 7231916401692590342182) (lf 3162371) (lf 3162371))) (node (node (lf 1695883) (lf 7822239241346715402292) (lf 1695883) (lf 1695883)) (node (lf 105015777091735) (lf 1130514567211335702) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076770979996205891734) (lf 6789095450437302304780) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3375413) (lf 882802289357127728) (lf 3375413) (lf 3375413))) (node (node (lf 1515669) (lf 119858981978166) (lf 1515669) (lf 1515669)) (node (lf 13356277955) (lf 138000118448170) (lf 13356277955) (lf 13356277955)) (node (lf 15772442819) (lf 7453313349478921994260) (lf 15772442819) (lf 15772442819)) (lf 3457383)) (node (node (lf 1026919682161262724) (lf 116561923440716) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933703852041) (lf 6493884492663606050824) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080995317913600174) (lf 7453232287984164061210) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 1053944576715079738))) (node (node (node (lf 9463472261) (lf 1026938369496236060) (lf 9463472261) (lf 9463472261)) (node (lf 12819243183) (lf 1130514566271811592) (lf 12819243183) (lf 12819243183)) (node (lf 6107586627) (lf 7231979435594699227144) (lf 6107586627) (lf 6107586627)) (node (lf 3178765) (lf 7453340380972290916390) (lf 3178765) (lf 3178765))) (node (node (lf 5570256915) (lf 1117004869854134324) (lf 5570256915) (lf 5570256915)) (node (lf 12416639157) (lf 1130514567479771162) (lf 12416639157) (lf 12416639157)) (node (lf 14564368585) (lf 7453232280287582666764) (lf 14564368585) (lf 14564368585)) (node (lf 3547567) (lf 7453367412465659838520) (lf 3547567) (lf 3547567))) (node (node (lf 85232590831888008332066826) (lf 8633977048683239768122) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926681115943860034904068) (lf 1130525564072607792) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13208400242012121219142) (lf 8191048005539336503318) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3187075)) (node (node (lf 3288653833) (lf 963886875335639124) (lf 3288653833) (lf 3288653833)) (node (lf 58829979607107) (lf 7969660047360073564168) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007219) (lf 7453376403172240179226) (lf 2007219) (lf 2007219)) (lf 1053954470104891403))) (node (node (node (lf 1237127) (lf 7896017206044386557996) (lf 1237127) (lf 1237127)) (node (lf 3959857203) (lf 1130512367516958732) (lf 3959857203) (lf 3959857203)) (node (lf 1531270608053633044) (lf 909801896888844296) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326229) (lf 8191264187117543702566) (lf 3326229) (lf 3326229))) (node (node (lf 10182981046450943836164) (lf 1026919677932896308) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015911276699) (lf 1130512369127571492) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 7969822179145682452492) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178833) (lf 8781650079365475319864) (lf 3178833) (lf 3178833))) (node (node (lf 4228112407) (lf 12483084346) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172896167502018) (lf 1130514569895690302) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1630363545429098570) (lf 8781397859094644441110) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 810742494416699403)) (node (node (lf 129204361732267) (lf 14362132566) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478226456714) (lf 6789095448238279049224) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2023543) (lf 6789194542823244169252) (lf 2023543) (lf 2023543)) (lf 136354072715354)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136355146457194) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 16108044394) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 7453232278088559411208) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007277) (lf 8191237164420267802660) (lf 2007277) (lf 2007277))) (node (node (lf 81000834017446539126980612) (lf 1117010366875484204) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857885867424759972) (lf 1103472078725873686) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881991) (lf 7969660049559096819724) (lf 122610110881991) (lf 122610110881991)) (node (lf 3457321) (lf 8191264189316566958122) (lf 3457321) (lf 3457321))) (node (node (lf 963870385950048390) (lf 7896125297933001785398) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564861) (lf 1130514568285077542) (lf 1564861) (lf 1564861)) (node (lf 14967062734) (lf 7453232284685629177876) (lf 14967062734) (lf 14967062734)) (lf 3318163)) (node (node (lf 6778429477) (lf 117661166649416) (lf 6778429477) (lf 6778429477)) (node (lf 963883583378350214) (lf 1130525565817438282) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16175177901) (lf 8781505945485701529622) (lf 16175177901) (lf 16175177901)) (lf 900819990092513334))) (node (node (node (lf 7158066364012550996100) (lf 1053942375476805660) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719403) (lf 1130494775062216712) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 792708306576998408) (lf 14966972615) (lf 14966972615)) (node (lf 3252619) (lf 7969786164642314584102) (lf 3252619) (lf 3252619))) (node (node (lf 113261375733894) (lf 819754095073476660) (lf 113261375733894) (lf 113261375733894)) (node (lf 105015642742935) (lf 1103503964563554326) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603593) (lf 6125057699778824273932) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522869) (lf 7969885249331675054128) (lf 3522869) (lf 3522869))) (node (node (lf 14564139157) (lf 125356540198966) (lf 14564139157) (lf 14564139157)) (node (lf 13624729795) (lf 1103486374122078256) (lf 13624729795) (lf 13624729795)) (node (lf 195719848542276) (lf 7231979442191768993812) (lf 195719848542276) (lf 195719848542276)) (lf 3457387)) (node (node (lf 6912663591) (lf 117661435084876) (lf 6912663591) (lf 6912663591)) (node (lf 110514274869385) (lf 7453115184498247565320) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194289) (lf 7305703371390492999706) (lf 16175194289) (lf 16175194289)) (lf 954873081225707592))) (node (node (node (lf 10000375941) (lf 15301640220) (lf 10000375941) (lf 10000375941)) (node (lf 16040452267) (lf 1103503963624030216) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 7969849198544423469064) (lf 14295916739) (lf 14295916739)) (node (lf 3293453) (lf 7305793449980110340134) (lf 3293453) (lf 3293453))) (node (node (lf 14161191059) (lf 117659824472116) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 1103473179177041956) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 8781397853597086302220) (lf 1794139) (lf 1794139)) (node (lf 3162439) (lf 891813886658396216) (lf 3162439) (lf 3162439))) (node (node (lf 119857170497674) (lf 8633995063081749282874) (lf 119857170497674) (lf 119857170497674)) (node (lf 117111747289283) (lf 1103490772705525816) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175112393) (lf 7231862349700968775702) (lf 16175112393) (lf 16175112393)) (lf 3473791)) (node (node (lf 3825508361) (lf 125358553464916) (lf 3825508361) (lf 3825508361)) (node (lf 99740291233317385788735498) (lf 6493929528659879837704) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 7010510435711887654948) (lf 2023603) (lf 2023603)) (lf 963886877550231636))) (node (node (node (lf 13490004101) (lf 7379517379178834346028) (lf 13490004101) (lf 13490004101)) (node (lf 12148170915) (lf 1130534357749841932) (lf 12148170915) (lf 12148170915)) (node (lf 121510599237781) (lf 1071931485487497224) (lf 121510599237781) (lf 121510599237781)) (node (lf 3277079) (lf 8191327237512327004198) (lf 3277079) (lf 3277079))) (node (node (lf 117110136283283) (lf 1117021362528796724) (lf 117110136283283) (lf 117110136283283)) (node (lf 9224227824150619963546) (lf 1103500666968145956) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675210) (lf 7453340366678639755276) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375445) (lf 909831583702794302) (lf 3375445) (lf 3375445))) (node (node (lf 2617548835) (lf 1117018064396517434) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 1103490773510832196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13355938164155175485482) (lf 7305703369191469744150) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 11543863340)) (node (node (lf 129205167055019) (lf 125358956118106) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388921925) (lf 8781343808202534502408) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798679) (lf 7453277329477995986980) (lf 7986798679) (lf 7986798679)) (lf 835595))))) (node (node (node (node (node (lf 155653) (lf 1966091) (lf 155653) (lf 155653)) (node (lf 8633913990596238000266) (lf 1053962166686498906) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121509793849541) (lf 7305649318299359805448) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577650871) (lf 7231952429390097743908) (lf 16577650871) (lf 16577650871))) (node (node (lf 614411) (lf 8043618180232095678508) (lf 614411) (lf 614411)) (node (lf 12550824099) (lf 1130494775867523092) (lf 12550824099) (lf 12550824099)) (node (lf 9002984002601856041108) (lf 5682263784414951669772) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244315) (lf 7969822195638356869162) (lf 3244315) (lf 3244315))) (node (node (lf 954862087049461892) (lf 7896044233139708969014) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685107373) (lf 1103478676869480486) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 6124994653782087483412) (lf 14832853205) (lf 14832853205)) (node (lf 3359063) (lf 972885277557784644) (lf 3359063) (lf 3359063))) (node (node (lf 12013838499) (lf 1117021362931449914) (lf 12013838499) (lf 12013838499)) (node (lf 56630687883331) (lf 1130534361507938372) (lf 56630687883331) (lf 56630687883331)) (node (lf 9224444023324234498250) (lf 7305739397988488773654) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 963869285364187188))) (node (node (node (lf 1597573) (lf 136350984929308) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 136355549888618) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 6494019600652427411464) (lf 6376005711) (lf 6376005711)) (node (lf 1810621) (lf 972867685371740196) (lf 1810621) (lf 1810621))) (node (node (lf 112161729912970) (lf 16644407340) (lf 112161729912970) (lf 112161729912970)) (node (lf 31339772796951) (lf 1103478675795738646) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804653068487) (lf 6789077436038792790028) (lf 135804653068487) (lf 135804653068487)) (node (lf 3309867) (lf 828759093828583472) (lf 3309867) (lf 3309867))) (node (node (lf 1237129) (lf 1117004869988352054) (lf 1237129) (lf 1237129)) (node (lf 1548465) (lf 1130525563401519142) (lf 1548465) (lf 1548465)) (node (lf 7181475939) (lf 7453250299084138692628) (lf 7181475939) (lf 7181475939)) (lf 3424613)) (node (node (lf 99517413499013) (lf 125357748158536) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 138004682096720) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960551) (lf 972859988790345750) (lf 7449960551) (lf 7449960551)) (lf 12214255627))) (node (node (node (lf 4630585349) (lf 131954817695772) (lf 4630585349) (lf 4630585349)) (node (lf 4228243499) (lf 1130504670667014152) (lf 4228243499) (lf 4228243499)) (node (lf 12396576851988690042896) (lf 7231952413996934955016) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3449251) (lf 7305739406784581795878) (lf 3449251) (lf 3449251))) (node (node (lf 5435957257) (lf 1116994974249336884) (lf 5435957257) (lf 5435957257)) (node (lf 9076626847213796245654) (lf 1130494776270176282) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441764553) (lf 8191093036038052151308) (lf 119311441764553) (lf 119311441764553)) (node (lf 3473723) (lf 7305766438277950718008) (lf 3473723) (lf 3473723))) (node (node (lf 972878684649324680) (lf 8634103147273783115830) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 8338874188302428700867) (lf 1130512369932877872) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789637) (lf 909808493958610964) (lf 15369789637) (lf 15369789637)) (lf 3359091)) (node (node (lf 100066766635142) (lf 128656551526476) (lf 100066766635142) (lf 100066766635142)) (node (lf 13490495625) (lf 6051198663690790535176) (lf 13490495625) (lf 13490495625)) (node (lf 811059) (lf 828746999200677914) (lf 811059) (lf 811059)) (lf 1026930675532202056))) (node (node (node (lf 13221798021) (lf 125351171489820) (lf 13221798021) (lf 13221798021)) (node (lf 1369121227842879504) (lf 1130485979237498892) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698569923) (lf 7969876220142187741192) (lf 14698569923) (lf 14698569923)) (node (lf 3260687) (lf 7453376409769309945894) (lf 3260687) (lf 3260687))) (node (node (lf 14161240211) (lf 8634058110177997701172) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1130500274499485732) (lf 1531963) (lf 1531963)) (node (lf 12765570287405265141786) (lf 7453277316283856453644) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3457353) (lf 7969903268128231079992) (lf 3457353) (lf 3457353))) (node (node (lf 1279038238836817932) (lf 117660227125306) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377215173) (lf 138001057972280) (lf 125908377215173) (lf 125908377215173)) (node (lf 16107995336) (lf 7010510428015306260502) (lf 16107995336) (lf 16107995336)) (lf 94567328481308)) (node (node (lf 58827831877675) (lf 1026937270118940756) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314784459) (lf 7453160220494521352200) (lf 129207314784459) (lf 129207314784459)) (node (lf 1859763) (lf 7969741127546529169444) (lf 1859763) (lf 1859763)) (lf 14362402902)))) (node (node (node (node (lf 548871) (lf 2031755) (lf 548871) (lf 548871)) (node (lf 26941055131661) (lf 15301656676) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871693) (lf 8191093033839028895752) (lf 130305886871693) (lf 130305886871693)) (node (lf 1121531563521802424) (lf 7969822192339821985828) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1663115) (lf 109962706092076) (lf 1663115) (lf 1663115)) (node (lf 1387139475112869924) (lf 1130507970007253012) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 52232775721031) (lf 6493920523659648335884) (lf 52232775721031) (lf 52232775721031)) (node (lf 3440925) (lf 7453367404769078444074) (lf 3440925) (lf 3440925))) (node (node (lf 10256777044238822162438) (lf 8633913996089433210934) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564735) (lf 1103486373450989606) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 6493992585651732906004) (lf 1826911) (lf 1826911)) (node (lf 3277145) (lf 8781650087062056714310) (lf 3277145) (lf 3277145))) (node (node (lf 15235080355) (lf 112163608428616) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 1103500669249847366) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224444022773874507946) (lf 8191183113528157863958) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 1053941275965161483))) (node (node (node (lf 1597575) (lf 136351521865756) (lf 1597575) (lf 1597575)) (node (lf 6936768500368374268044) (lf 1130484879457419272) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731147) (lf 765686708812726280) (lf 7449731147) (lf 7449731147)) (node (lf 778303) (lf 7453250308979743342630) (lf 778303) (lf 778303))) (node (node (lf 647199) (lf 136355549380652) (lf 647199) (lf 647199)) (node (lf 34638307581975) (lf 1130507970141470742) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 6051225687487578062860) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3506477) (lf 7453340386469849055280) (lf 3506477) (lf 3506477))) (node (node (lf 14563860617) (lf 117659958689846) (lf 14563860617) (lf 14563860617)) (node (lf 4765294659) (lf 1130507971483648042) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 7010591491709087449108) (lf 15772459235) (lf 15772459235)) (lf 3359079)) (node (node (lf 810742502000967812) (lf 16644636744) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933703852101) (lf 5460866824533992112136) (lf 48933703852101) (lf 48933703852101)) (node (lf 131957436268750) (lf 6494001596149522546714) (lf 131957436268750) (lf 131957436268750)) (lf 918836587893719098))) (node (node (node (lf 2483200005) (lf 136353132675100) (lf 2483200005) (lf 2483200005)) (node (lf 7449600047) (lf 1130511267736879112) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 7969822176946659196936) (lf 5839167571) (lf 5839167571)) (node (lf 3227913) (lf 8191183122324250886182) (lf 3227913) (lf 3227913))) (node (node (lf 1812111379) (lf 1117002670830846004) (lf 1812111379) (lf 1812111379)) (node (lf 3825655861) (lf 1130507970409906202) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 6789149493632830849036) (lf 14564384969) (lf 14564384969)) (node (lf 3211583) (lf 8191210153817619808312) (lf 3211583) (lf 3211583))) (node (node (lf 50031738724379) (lf 8043681238323460374586) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042054213) (lf 138000521101360) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369543845) (lf 6789095455934860443670) (lf 15369543845) (lf 15369543845)) (lf 3506547)) (node (node (lf 3825524773) (lf 1117018065604477004) (lf 3825524773) (lf 3825524773)) (node (lf 50032947060803) (lf 7305577260705321746440) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056437) (lf 7453340374375221149722) (lf 2056437) (lf 2056437)) (lf 13690830859))) (node (node (node (lf 319495) (lf 16644964380) (lf 319495) (lf 319495)) (node (lf 131953275027628) (lf 1130496974353940492) (lf 131953275027628) (lf 131953275027628)) (node (lf 48933972254741) (lf 7969885227341442498568) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195157) (lf 8781541983078813581350) (lf 3195157) (lf 3195157))) (node (node (lf 29139004465157) (lf 128654940913716) (lf 29139004465157) (lf 29139004465157)) (node (lf 1414162721943142426) (lf 1130507971080994852) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 121510733439179) (lf 7305739392490930634764) (lf 121510733439179) (lf 121510733439179)) (node (lf 3440973) (lf 1071957873766563896) (lf 3440973) (lf 3440973))) (node (node (lf 2080595991) (lf 8634058113476532584506) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 1130534360702631992) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925227) (lf 747680006884605974) (lf 1925227) (lf 1925227)) (lf 1138716)) (node (node (lf 90068884532267570048622602) (lf 8634058128869695373398) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129207314768067) (lf 8781325793804024987656) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007269) (lf 6789167521225479897124) (lf 2007269) (lf 2007269)) (lf 131955757768790)))) (node (node (node (node (lf 286739) (lf 16107266150) (lf 286739) (lf 286739)) (node (lf 1351104630041640972) (lf 15704342630) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 990904631520952460) (lf 7010510420318724866056) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056429) (lf 7453340379872779288612) (lf 2056429) (lf 2056429))) (node (node (lf 42334217805837) (lf 954857685848326188) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387139475112755220) (lf 137998642053140) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 103367511432038939215151174) (lf 7305577262904345001996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227943) (lf 891806190077001770) (lf 3227943) (lf 3227943))) (node (node (lf 14429642899) (lf 109963377180726) (lf 14429642899) (lf 14429642899)) (node (lf 12819325103) (lf 1103490771497566246) (lf 12819325103) (lf 12819325103)) (node (lf 122610245099727) (lf 6789149498030877360148) (lf 122610245099727) (lf 122610245099727)) (lf 3490139)) (node (node (lf 1351717) (lf 954873079011115080) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 134703731048522) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726061) (lf 7453340372176197894166) (lf 15906726061) (lf 15906726061)) (lf 136351522578484))) (node (node (node (lf 1335443) (lf 12214255644) (lf 1335443) (lf 1335443)) (node (lf 8707709974640019669132) (lf 1103472077786349576) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198023) (lf 7231916385199915925512) (lf 13893198023) (lf 13893198023)) (node (lf 3187075) (lf 7305703377987562766374) (lf 3187075) (lf 3187075))) (node (node (lf 1433735) (lf 7896026217641687826484) (lf 1433735) (lf 1433735)) (node (lf 101717107859607) (lf 134700241387542) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 7305604284502109274124) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3424565) (lf 7969876242132420296752) (lf 3424565) (lf 3424565))) (node (node (lf 1777813) (lf 981884781170737206) (lf 1777813) (lf 1777813)) (node (lf 13624713411) (lf 1130525563669954602) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 828743700665794580) (lf 15772442787) (lf 15772442787)) (lf 3359083)) (node (node (lf 8412526040113556504708) (lf 954875278034370636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101460469257547055112) (lf 6789032397843495747592) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 131957436039342) (lf 8191102050933888303130) (lf 131957436039342) (lf 131957436039342)) (lf 131953878056971))) (node (node (node (lf 10000343173) (lf 136353803845660) (lf 10000343173) (lf 10000343173)) (node (lf 16040468655) (lf 134699301863432) (lf 16040468655) (lf 16040468655)) (node (lf 6107586579) (lf 7305766411889671651336) (lf 6107586579) (lf 6107586579)) (node (lf 3195149) (lf 7969849215037097885734) (lf 3195149) (lf 3195149))) (node (node (lf 10134659219) (lf 116560312827956) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297269) (lf 137999044706330) (lf 136901614297269) (lf 136901614297269)) (node (lf 16711885013) (lf 747674509326467084) (lf 16711885013) (lf 16711885013)) (node (lf 3178821) (lf 882806687403638840) (lf 3178821) (lf 3178821))) (node (node (lf 85232590957989897410068490) (lf 1117002671233499194) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 112713432342723) (lf 1130534360165761072) (lf 112713432342723) (lf 112713432342723)) (node (lf 13208400242012121219110) (lf 6125057705276382412822) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3219847)) (node (node (lf 3825524745) (lf 1117010369559838804) (lf 3825524745) (lf 3825524745)) (node (lf 99739700883462732043010058) (lf 8781316786604770230280) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056439) (lf 909811792493494298) (lf 2056439) (lf 2056439)) (lf 131955086163979))) (node (node (node (lf 1368199) (lf 98967589650476) (lf 1368199) (lf 1368199)) (node (lf 3959873587) (lf 1130514566540247052) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522401300) (lf 7969903241739952013320) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3162391) (lf 8781559997477323096102) (lf 3162391) (lf 3162391))) (node (node (lf 10182981059645083369476) (lf 1080989266974900276) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015911211163) (lf 1130514568150859812) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 8191183108030599725068) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211601) (lf 7305793463174249873470) (lf 3211601) (lf 3211601))) (node (node (lf 6375596055) (lf 16107651130) (lf 6375596055) (lf 6375596055)) (node (lf 7822338331541218279556) (lf 138001460625470) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1630363545429098538) (lf 6494019608349008805910) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 837764098019508268)) (node (node (lf 102815948431523) (lf 128657222615126) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634058123378647646346) (lf 7453178234893030866952) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974951) (lf 7010555471708161441828) (lf 974951) (lf 974951)) (lf 15301927012)))) (node (node (node (node (lf 1106053) (lf 16644964491) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 16644915306) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097415308) (lf 747672310303211528) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007261) (lf 8781532974780047196196) (lf 2007261) (lf 2007261))) (node (node (lf 112711552835717) (lf 119858310889516) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759956) (lf 1130493676490096662) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881943) (lf 8191020978444014092300) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162411) (lf 8781559999676346351658) (lf 3162411) (lf 3162411))) (node (node (lf 1237141) (lf 8043699250522946633782) (lf 1237141) (lf 1237141)) (node (lf 12819308721) (lf 134701315129382) (lf 12819308721) (lf 12819308721)) (node (lf 14967029966) (lf 7969741118750436147220) (lf 14967029966) (lf 14967029966)) (lf 3342687)) (node (node (lf 55528894341157) (lf 8412679177889687191624) (lf 55528894341157) (lf 55528894341157)) (node (lf 963883583311200390) (lf 1130534361910591562) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906676941) (lf 7305793441184017317910) (lf 15906676941) (lf 15906676941)) (lf 918834388870463542))) (node (node (node (lf 1089541) (lf 136351656099868) (lf 1089541) (lf 1089541)) (node (lf 3288719399) (lf 1130496974085505032) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 7969786148149640167432) (lf 16040714439) (lf 16040714439)) (node (lf 3260675) (lf 8191147093527231856678) (lf 3260675) (lf 3260675))) (node (node (lf 1140957193) (lf 1080963978207084596) (lf 1140957193) (lf 1140957193)) (node (lf 135802505322663) (lf 1130525562327777302) (lf 135802505322663) (lf 135802505322663)) (node (lf 1549287205854937160) (lf 6272631652368769122316) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3359031) (lf 8191246178216592326704) (lf 3359031) (lf 3359031))) (node (node (lf 1515657) (lf 12214648886) (lf 1515657) (lf 1515657)) (node (lf 14161600707) (lf 1130507971886301232) (lf 14161600707) (lf 14161600707)) (node (lf 195719848542244) (lf 7453340371076686266388) (lf 195719848542244) (lf 195719848542244)) (lf 3506539)) (node (node (lf 56628540137507) (lf 1117010369022967884) (lf 56628540137507) (lf 56628540137507)) (node (lf 14564270279) (lf 630578719991365640) (lf 14564270279) (lf 14564270279)) (node (lf 16175177905) (lf 7453277323980437848090) (lf 16175177905) (lf 16175177905)) (lf 963880280480464968))) (node (node (node (lf 11074117765) (lf 835612) (lf 11074117765) (lf 11074117765)) (node (lf 12819226791) (lf 1130525561388253192) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 8781505937789120135176) (lf 14295916691) (lf 14295916691)) (node (lf 3326221) (lf 7453367402570055188518) (lf 3326221) (lf 3326221))) (node (node (lf 10403111059) (lf 8412679166894570913844) (lf 10403111059) (lf 10403111059)) (node (lf 1515701) (lf 1130494776941264932) (lf 1515701) (lf 1515701)) (node (lf 52232909840411) (lf 6789167508031340363788) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211591) (lf 7969885253729721565240) (lf 3211591) (lf 3211591))) (node (node (lf 119859250946186) (lf 1117004870256787514) (lf 119859250946186) (lf 119859250946186)) (node (lf 125907840311491) (lf 1130512370469748792) (lf 125907840311491) (lf 125907840311491)) (node (lf 16711983305) (lf 7453223278585886048278) (lf 16711983305) (lf 16711983305)) (lf 100064618266635)) (node (node (lf 3825606665) (lf 14227914836) (lf 3825606665) (lf 3825606665)) (node (lf 113813212455107) (lf 6789077433839769534472) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056419) (lf 7231871364596804927524) (lf 2056419) (lf 2056419)) (lf 14228185172))) (node (node (node (lf 109960357789828) (lf 100067101294636) (lf 109960357789828) (lf 109960357789828)) (node (lf 12148170899) (lf 1103464382010146836) (lf 12148170899) (lf 12148170899)) (node (lf 119311307415701) (lf 8191327221019652587528) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293463) (lf 6789194546121779052586) (lf 3293463) (lf 3293463))) (node (node (lf 12147925125) (lf 136355549446196) (lf 12147925125) (lf 12147925125)) (node (lf 9224218816401005428890) (lf 1103503965503078436) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029675162) (lf 855760900383555596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3424597) (lf 8781560010671462629438) (lf 3424597) (lf 3424597))) (node (node (lf 2885984291) (lf 1053944574500454458) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167501956) (lf 1130512371275055172) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407411962059) (lf 7453277321781414592534) (lf 131407411962059) (lf 131407411962059)) (lf 1026915279751708683)) (node (node (lf 129205167022243) (lf 128657491050586) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921869) (lf 6125057697579801018376) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798647) (lf 792723699739787300) (lf 7986798647) (lf 7986798647)) (lf 1138790))))) (node (node (node (node (node (lf 286725) (lf 2031623) (lf 286725) (lf 286725)) (node (lf 8633913991695749628042) (lf 131956025901146) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130305886871749) (lf 7453223270889304653832) (lf 130305886871749) (lf 130305886871749)) (node (lf 136356019486902) (lf 7305739405685070168100) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 1155211) (lf 8633913990591875072044) (lf 1155211) (lf 1155211)) (node (lf 12550824083) (lf 1103478675661520916) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 6051198665889813790732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3277083) (lf 8191183124523274141738) (lf 3277083) (lf 3277083))) (node (node (lf 1237015) (lf 8043618185729653817398) (lf 1237015) (lf 1237015)) (node (lf 1548469) (lf 1130500274633703462) (lf 1548469) (lf 1548469)) (node (lf 14832853197) (lf 7453160227091591118868) (lf 14832853197) (lf 14832853197)) (node (lf 3424599) (lf 999906875724660804) (lf 3424599) (lf 3424599))) (node (node (lf 15235063971) (lf 136355549495354) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 1130514570432561222) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023324234498218) (lf 7453313350578433622038) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 12080701492))) (node (node (node (lf 1138823) (lf 12080021532) (lf 1138823) (lf 1138823)) (node (lf 130304007577765) (lf 1103458883646619656) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747535) (lf 6789167505832317108232) (lf 7449747535) (lf 7449747535)) (node (lf 1126034063100707004) (lf 6494019617145101828134) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 139275) (lf 1117018063456993324) (lf 139275) (lf 139275)) (node (lf 34638441930791) (lf 1130500273559961622) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976533143) (lf 7231799293808627335180) (lf 122609976533143) (lf 122609976533143)) (node (lf 3375405) (lf 7969822198936891752496) (lf 3375405) (lf 3375405))) (node (node (lf 1515671) (lf 116560447045686) (lf 1515671) (lf 1515671)) (node (lf 1515697) (lf 1130534359494672422) (lf 1515697) (lf 1515697)) (node (lf 7181492323) (lf 6789194534027151147028) (lf 7181492323) (lf 7181492323)) (lf 3457381)) (node (node (lf 125906229502117) (lf 13422608456) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852103) (lf 1130525566756962392) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449960527) (lf 999881586957221910) (lf 7449960527) (lf 7449960527)) (lf 12214951990))) (node (node (node (lf 1409392645) (lf 136352864206876) (lf 1409392645) (lf 1409392645)) (node (lf 7449468971) (lf 1103486371437723656) (lf 7449468971) (lf 7449468971)) (node (lf 1513254010252525584) (lf 7305739390291907379208) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3383707) (lf 7453313359374526644262) (lf 3383707) (lf 3383707))) (node (node (lf 5436219409) (lf 7822320306140008218676) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651826838) (lf 1130496975293464602) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762043093) (lf 8781388846397831544844) (lf 136903762043093) (lf 136903762043093)) (node (lf 3506491) (lf 7453340390867895566392) (lf 3506491) (lf 3506491))) (node (node (lf 1269787) (lf 1080989267109118006) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1103492971191943216) (lf 1613893) (lf 1613893)) (node (lf 15369789605) (lf 972858889278717972) (lf 15369789605) (lf 15369789605)) (lf 3391859)) (node (node (lf 100067236438150) (lf 16107798604) (lf 100067236438150) (lf 100067236438150)) (node (lf 14564270217) (lf 6124985639985762959368) (lf 14564270217) (lf 14564270217)) (node (lf 679987) (lf 7969822186842263846938) (lf 679987) (lf 679987)) (lf 109960223309896))) (node (node (node (lf 1105927) (lf 136354743484444) (lf 1105927) (lf 1105927)) (node (lf 11879702701) (lf 1130488178260787212) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 8191237149027105013768) (lf 14698569875) (lf 14698569875)) (node (lf 3293455) (lf 891803991053746214) (lf 3293455) (lf 3293455))) (node (node (lf 7748434236364146507923) (lf 1117012566435643444) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 1103483074781839396) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350227) (lf 792710505600253964) (lf 122610379350227) (lf 122610379350227)) (node (lf 3162443) (lf 8191264197013148352568) (lf 3162443) (lf 3162443))) (node (node (lf 156132597514260) (lf 8412679170193105797178) (lf 156132597514260) (lf 156132597514260)) (node (lf 117111478853765) (lf 1103500668310323256) (lf 117111478853765) (lf 117111478853765)) (node (lf 16644866248) (lf 7231871356900223533078) (lf 16644866248) (lf 16644866248)) (lf 109960223064092)) (node (node (lf 58827831894059) (lf 1117021364676280404) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416439491) (lf 675614716265152520) (lf 120410416439491) (lf 120410416439491)) (node (lf 1728691) (lf 8191102056431446442020) (lf 1728691) (lf 1728691)) (lf 14362001419)))) (node (node (node (node (lf 155659) (lf 131956696973323) (lf 155659) (lf 155659)) (node (lf 24741897609229) (lf 128658162139236) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 6272640657369000624136) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056427) (lf 8191183121224739258404) (lf 2056427) (lf 2056427))) (node (node (lf 1155085) (lf 8412616112101741101100) (lf 1155085) (lf 1155085)) (node (lf 1387139475112869908) (lf 1103489670777962516) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 52232775720983) (lf 6789068428839538032652) (lf 52232775720983) (lf 52232775720983)) (node (lf 3473693) (lf 882798990822244394) (lf 3473693) (lf 3473693))) (node (node (lf 10256777044239291965446) (lf 1080966177364590646) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228341815) (lf 1130507971215212582) (lf 4228341815) (lf 4228341815)) (node (lf 52232909938767) (lf 6789140490831622602772) (lf 52232909938767) (lf 52232909938767)) (node (lf 3342681) (lf 1071967769371213898) (lf 3342681) (lf 3342681))) (node (node (lf 12013887651) (lf 918844281992085576) (lf 12013887651) (lf 12013887651)) (node (lf 118210990497987) (lf 1103503967784779846) (lf 118210990497987) (lf 118210990497987)) (node (lf 16175177963) (lf 8781478923887937257494) (lf 16175177963) (lf 16175177963)) (lf 131953475354635))) (node (node (node (lf 1204363) (lf 837769590141796380) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486564) (lf 1103464381204840456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989319) (lf 7969759126551875895304) (lf 6375989319) (lf 6375989319)) (node (lf 7449862207) (lf 8191120071929467584550) (lf 7449862207) (lf 7449862207))) (node (node (lf 81605370723245044590002182) (lf 6863008549512073887796) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 93696104730989123407855654) (lf 1103489670912180246) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191327264458147414166) (lf 6125012663782550487052) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3522861) (lf 7305793455477668479024) (lf 3522861) (lf 3522861))) (node (node (lf 14564139159) (lf 8412679167994082541622) (lf 14564139159) (lf 14564139159)) (node (lf 5033730115) (lf 1130512369530224682) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 7231952420594004721684) (lf 15369789635) (lf 15369789635)) (lf 3408231)) (node (node (lf 1026919682631049378) (lf 1026930673049174088) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120437257) (lf 5534653800828964536328) (lf 44535120437257) (lf 44535120437257)) (node (lf 131957436268718) (lf 6789149501329412243482) (lf 131957436268718) (lf 131957436268718)) (lf 981886982677020730))) (node (node (node (lf 4630683653) (lf 14227767324) (lf 4630683653) (lf 4630683653)) (node (lf 11879702699) (lf 1103490769484300296) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 8191183105831576469512) (lf 6107603027) (lf 6107603027)) (node (lf 3260681) (lf 8781478932684030279718) (lf 3260681) (lf 3260681))) (node (node (lf 1812127763) (lf 7822338320538517733428) (lf 1812127763) (lf 1812127763)) (node (lf 171527639580724) (lf 1130511268944838682) (lf 171527639580724) (lf 171527639580724)) (node (lf 16711885015) (lf 7010510422517748121612) (lf 16711885015) (lf 16711885015)) (node (lf 3277119) (lf 8781505964177399201848) (lf 3277119) (lf 3277119))) (node (node (lf 50031738740763) (lf 109963645616186) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042086981) (lf 1103500667773452336) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074083391570215076) (lf 7010456384819777716246) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3252619)) (node (node (lf 2617548809) (lf 117661971955796) (lf 2617548809) (lf 2617548809)) (node (lf 58829979623499) (lf 7453151213295266594824) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007267) (lf 855768596964950042) (lf 2007267) (lf 2007267)) (lf 13691347020))) (node (node (node (lf 581639) (lf 6715425585324827770924) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 1130500272888872972) (lf 1466419) (lf 1466419)) (node (lf 1531272257522516036) (lf 8191246156226359771144) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227925) (lf 909818389563260966) (lf 3227925) (lf 3227925))) (node (node (lf 46732801187861) (lf 16107601972) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399583387) (lf 1103489671851704356) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439131) (lf 7453313345080875483148) (lf 121510733439131) (lf 121510733439131)) (node (lf 3490125) (lf 8191327247407931654200) (lf 3490125) (lf 3490125))) (node (node (lf 4228112411) (lf 1080983769819332666) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311429) (lf 1130511271360757822) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076604459) (lf 7969741119849947774998) (lf 61030076604459) (lf 61030076604459)) (lf 16106356747)) (node (node (lf 90068884532267569981440010) (lf 1117012568717344854) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8043708269824413548682) (lf 6125012661583527231496) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007253) (lf 7010528450110397169700) (lf 2007253) (lf 2007253)) (lf 14630469643)))) (node (node (node (node (lf 548883) (lf 131957099675659) (lf 548883) (lf 548883)) (node (lf 1351106279510409228) (lf 1966182) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1062962225558880396) (lf 7231871349203642138632) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056413) (lf 855774094523088932) (lf 2056413) (lf 2056413))) (node (node (lf 80999653353768227677749252) (lf 1117009267363840044) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716973740197) (lf 1130534358286712852) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038389123694614) (lf 7453151215494289850380) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3260711) (lf 909820588586516522) (lf 3260711) (lf 3260711))) (node (node (lf 14429905047) (lf 8412616117599299239990) (lf 14429905047) (lf 14429905047)) (node (lf 12819292335) (lf 1130512369261789222) (lf 12819292335) (lf 12819292335)) (node (lf 122610177982670) (lf 7231871355800711905300) (lf 122610177982670) (lf 122610177982670)) (lf 3539291)) (node (node (lf 3557138469) (lf 1117009269242888264) (lf 3557138469) (lf 3557138469)) (node (lf 927851487757353094) (lf 138002265931850) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16175177957) (lf 7969849206241004863510) (lf 16175177957) (lf 16175177957)) (lf 837769590141796359))) (node (node (node (lf 1597587) (lf 1026920777309929500) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488437388) (lf 1130493675550572552) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972619) (lf 7305703361494888349704) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 7453277330577507614758) (lf 3195139) (lf 3195139))) (node (node (lf 1695879) (lf 100067638165556) (lf 1695879) (lf 1695879)) (node (lf 135802102669479) (lf 137998776270870) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 7453178237092054122508) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3473717) (lf 7453376415266868084784) (lf 3473717) (lf 3473717))) (node (node (lf 12416360585) (lf 8634058111277509328950) (lf 12416360585) (lf 12416360585)) (node (lf 14161584323) (lf 1130534359763107882) (lf 14161584323) (lf 14161584323)) (node (lf 1053967672365564066) (lf 8191183112428646236180) (lf 1053967672365564066) (lf 1053967672365564066)) (lf 3391851)) (node (node (lf 1026919682631049348) (lf 1117009269511323724) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 119310502125765) (lf 7231754255613330292744) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407344681134) (lf 6789167515727921758234) (lf 131407344681134) (lf 131407344681134)) (lf 131953878720570))) (node (node (node (lf 11074084997) (lf 14630469660) (lf 11074084997) (lf 11074084997)) (node (lf 11745452199) (lf 137997836746760) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 7453340364479616499720) (lf 14430150867) (lf 14430150867)) (node (lf 3244301) (lf 8191210143922015158310) (lf 3244301) (lf 3244301))) (node (node (lf 10403094675) (lf 8412670159695316156468) (lf 10403094675) (lf 10403094675)) (node (lf 1515703) (lf 1130525562596212762) (lf 1515703) (lf 1515703)) (node (lf 16711885001) (lf 7969741114352389636108) (lf 16711885001) (lf 16711885001)) (node (lf 3195205) (lf 7969876246530466807864) (lf 3195205) (lf 3195205))) (node (node (lf 120409073868947) (lf 8043699252721969889338) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111478853827) (lf 1130507972423172152) (lf 117111478853827) (lf 117111478853827)) (node (lf 13208400238163494748198) (lf 6789140491931134230550) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3416479)) (node (node (lf 3825606693) (lf 119860995244116) (lf 3825606693) (lf 3825606693)) (node (lf 99740291179273090748661770) (lf 5682272789415183171592) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 6494001601647080685604) (lf 2023651) (lf 2023651)) (lf 131955086680140))) (node (node (node (lf 1630343) (lf 810742497772208172) (lf 1630343) (lf 1630343)) (node (lf 12282405043) (lf 137998105182220) (lf 12282405043) (lf 12282405043)) (node (lf 121510599237843) (lf 972852292208951304) (lf 121510599237843) (lf 121510599237843)) (node (lf 3211543) (lf 972868784883367974) (lf 3211543) (lf 3211543))) (node (node (lf 12147925139) (lf 1117018063993864244) (lf 12147925139) (lf 12147925139)) (node (lf 9224227824150620029098) (lf 134701180911652) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245001371) (lf 8781478918390379118604) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244369) (lf 882809985938522174) (lf 3244369) (lf 3244369))) (node (node (lf 6375858207) (lf 16644522042) (lf 6375858207) (lf 6375858207)) (node (lf 8412634141899923931268) (lf 1130525565012131902) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1630363545428901930) (lf 7453250300183650320406) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 918828887084204043)) (node (node (lf 129204227498147) (lf 16107880534) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478159274122) (lf 693629114774667272) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974935) (lf 7231916400593078714404) (lf 974935) (lf 974935)) (lf 15301959780)))) (node (node (node (node (lf 1138821) (lf 810742494416699420) (lf 1138821) (lf 1138821)) (node (lf 130303739125925) (lf 2031856) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 7969741112153366380552) (lf 1695823) (lf 1695823)) (node (lf 2007229) (lf 891802891542118436) (lf 2007229) (lf 2007229))) (node (node (lf 94567463469188) (lf 125355869110316) (lf 94567463469188) (lf 94567463469188)) (node (lf 9002857884217955877012) (lf 1103473178237517846) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 8781316788803793485836) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195179) (lf 7231952435987167510576) (lf 3195179) (lf 3195179))) (node (node (lf 10134659209) (lf 112162400469046) (lf 10134659209) (lf 10134659209)) (node (lf 1564857) (lf 137999850012710) (lf 1564857) (lf 1564857)) (node (lf 122610177982670) (lf 8191102047635353419796) (lf 122610177982670) (lf 122610177982670)) (lf 3514795)) (node (node (lf 99517413499043) (lf 963880278265872456) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646665) (lf 134704670638160) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 7453367393773962166294) (lf 15906676909) (lf 15906676909)) (lf 963870384875814966))) (node (node (node (lf 872488965) (lf 12482723868) (lf 872488965) (lf 872488965)) (node (lf 4228259887) (lf 1103478674856214536) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 8191147077034557440008) (lf 16040845519) (lf 16040845519)) (node (lf 3285391) (lf 8781442903887011250214) (lf 3285391) (lf 3285391))) (node (node (lf 3288473613) (lf 1116992775226048564) (lf 3288473613) (lf 3288473613)) (node (lf 7010591510958326464662) (lf 1130534358420930582) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549287205854937160) (lf 6789140486433576091660) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3178809) (lf 972874282441506864) (lf 3178809) (lf 3178809))) (node (node (lf 1777801) (lf 128655075131446) (lf 1777801) (lf 1777801)) (node (lf 15235342531) (lf 1103489672657010736) (lf 15235342531) (lf 15235342531)) (node (lf 1603336999258325028) (lf 855765298430066708) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539307)) (node (node (lf 88859811120685952352403462) (lf 119860458373196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125705) (lf 7969624018563054534664) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507124990128) (lf 8191147086930162090010) (lf 132507124990128) (lf 132507124990128)) (lf 13422878792))) (node (node (node (lf 13221601413) (lf 15704342556) (lf 13221601413) (lf 13221601413)) (node (lf 16040452263) (lf 1130534357481406472) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 7305793433487435923464) (lf 14698602707) (lf 14698602707)) (node (lf 3162383) (lf 882796791798988838) (lf 3162383) (lf 3162383))) (node (node (lf 12013723795) (lf 8634040095779488186420) (lf 12013723795) (lf 12013723795)) (node (lf 16711622837) (lf 1103475378200330276) (lf 16711622837) (lf 16711622837)) (node (lf 1558297154224275530) (lf 7231889365801174908940) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227975) (lf 8191246182614638837816) (lf 3227975) (lf 3227975))) (node (node (lf 981886983751221386) (lf 116560715481146) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 125908377182403) (lf 1103492971728814136) (lf 125908377182403) (lf 125908377182403)) (node (lf 16712081609) (lf 6272640665065582018582) (lf 16712081609) (lf 16712081609)) (lf 109960223064075)) (node (node (lf 1333096279248781348) (lf 128657088397396) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 120410416455883) (lf 7010438362724686807048) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056403) (lf 7305658340891777351716) (lf 2056403) (lf 2056403)) (lf 14228217940))) (node (node (node (lf 106507) (lf 8412535047308448284716) (lf 106507) (lf 106507)) (node (lf 12550856883) (lf 1130488178797658132) (lf 12550856883) (lf 12550856883)) (node (lf 121510330671253) (lf 8781623031379431981064) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326231) (lf 7453277332776530870314) (lf 3326231) (lf 3326231))) (node (node (lf 14295408773) (lf 7379535399074901999670) (lf 14295408773) (lf 14295408773)) (node (lf 9224227823600260169882) (lf 1130525563267301412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029609626) (lf 8781532961585907662860) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3473749) (lf 891820483728162884) (lf 3473749) (lf 3473749))) (node (node (lf 2886000675) (lf 131953878417466) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 134703328395332) (lf 1630279) (lf 1630279)) (node (lf 131407411962027) (lf 7969786155846221561878) (lf 131407411962027) (lf 131407411962027)) (lf 131952938418187)) (node (node (lf 6862972516324592599178) (lf 16107913306) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336231399437) (lf 6493992579054663139336) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986667575) (lf 7969786163542802956324) (lf 7986667575) (lf 7986667575)) (lf 15704342539))))))
set_option maxRecDepth 524288 in
private def p30650 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1de40ba8fbc8567184c1598318a00f05347b150058c1e16dc20f82649ec709cc7b15003815e3e8c34f469d8ea61a72800c6110c1e2cc47a18b2e9fff05fc2a881be9ffb1d3c34a4ffb8396074c51b464d8e9e19327fcc6110c1e294c7a18a509fef109c58f4ff580d602bc7e881109fe7031c0574f63851a3d8c17546c38eb21b0a7f8c13d14793fbe58d8551170d19563aa86549fdb2e2c7da8ba29fd714f47cfc5c91f3e1c827f4c7550d3d3ed621d8fb49fcf053c4bf4fe58cbe1d4c3294fe380be028a7f0c08700a6027a434c6130c22281c4bf814d10d13f7e2168431170d3f763718643815e190c334463b8c763f6e33180ae9fb302bc1c486631f9f1d3c36f4fc180da01bc58b4fbf8662124c1c64fb58c223cfa7ccc035040d22ae0448f989153183c45485a5115529be7a18b908ecb3f3c7d881b704ba22b43098765165229b4120807f017e0c6415182bb15461de45378f871f363ed27c3c06b0c7d29be2138b328ef303240678f7f158d1d9653788ad1f9e0c7c7d8825d00ea184c18c82a305761d94532877904163e1c534477980d6091c041877914ee031c21382648ef305b47cd8a668ecb1d943bacaab00ea075c7c38a9c8ecb01d43b28fbe8c8319042138a568ecb02fc10682470106184c3088fc101761de43ba814d0ec93f06067816d00d6107c31f4fbf80ea3e6c7df8f87158529be4568fcf04ba184c537831905460aec553806b048e020c5a680c1084e3e6c5648fc11faf033c31f4fd580d6042231fc63f015d3f4e3a786789fa319e43a786628c7f18fc3324fcf84ba2db47e6c1810d6301d40e1464184823f0c132c0af0cce099432086b09f972b2c0ee8a329f933f1c56b817515313f1e0b6817115793f160408083158d3f0e06380c314ad3f06564816d154d3ed6563816d15453e560438f948ceb1d4c33a4b6d84ba184c18c82b116da014c7da4fbf9596075c5644f979f2e19227dec49302213eee12e8075056207027dcc7410d0d3ed67da8ae515d2077451b4fb59f6a29040ed8b389f6b07640eb8a4496db186430a825d010e2db47d2c22f013d2db6309860f1f4922b630c86150c26183c4568fb5010e2db47c4825d064208bc7d2c189040d3e265b68b01164e072c7d2463f8c7e19ec0844b6d9f6a22b41128b551f122c9c0e981d114be04f45b64f899f6a22b41128b5500ea09740c081c105622db40ee8f8914bd3ede0b681089f1301c47c44fb5915a0c847d84fb38eaa1a0a7d8c6190c2a184c3078233046e022c12c8faf8306081a456c8ad036e2cdc1908b55041a29ec043820b16023eb602e809e9f570fe4308860f1e8610245c98b85174a0e847d38bab1f5310dc28d46db8ea61b6a7d3c42300de05c431ac0af0cbe18d437984429f471d543304f858bc217540398075058a3e1234bc67b0e821a5a7d0c7550cd922b63098fa3115a0b447d08318915b3e8c18e8b55115a184c0d78b0103962c9c7d082b106313e8e4568b6d1f4606bc58081d71f4b0c845aa4fa396da22b430c86130bc217542e6829b053a01840d881811f422c9c18c82c503aa047c52f4fa1915a09741298b2716aa07440e58b6d16020b740d74f9f8eb21d120dbc6130c1e022c0db4f2f811a3cba7cec6410d311cde3ab87369f33184c3088f98836f096410141af835e008c0db4f9b8c2618447b5c08902b922b67b58f8511593e6606e81609f2f1d4c32f4f9580b6027a7c9c6110c1e10bc2158f9197263d0c5ce4f858c2602d418c48ad9f2209741298b2716aa074c52f8f85115a01f27c8cf6b0c260c627c7c07504ba3e360c081c09ed73dac7c68a5f00e23e141e3807c9f1b22947b5860b16da07540ed8b2716023e2e03a8f8984ba3e1e0c081c29f0b18542ee85cd00ae01642a74f8387522e927b5c8a50baa17347b54f81804a00e40d648ad8aba156c4564f7f8c2618447bec08902c13dee25884b31ef310ec28d4f778bde0d8428484809ec73d8c3614f758bde131c3064f73831606342f44f71822e0b127b7c5f104ee0a727b6c6030bd63dae16c860c9ed33cd401d4f6780ba06c235ec7590d793d962f5827905c20a727b1c7590d653d862f7827902020a723a4c44f08e11c463a485c88d1b1a3437ec7510df91a2e38887590d15191e323871109bd3d7e03081b08d8f1c5438f86c69ebb1d643884645892a0f3c38384df0c8a1c4a382c7590e093d6e30982f905f60a141004f559eaa17a27acc68d0d6b1d4435a4f5784d202ea2dcc5b90c4d3d5601a80370a6d3d4e12c81fe9ea3095c1004f4f8a1216741b5841288ab113c22a835100361b543a986329e9b12ec226846e9e9706140c18f409e930be47a08f478116060c12c82009e8b129c25180e6896b0cec25a4f43811a10d419d83f685fb184c18282fc9e83184c17e4f3f894e145a365c7530d953cf6184862680030024002800108460e9c248838702161b8479dc7410cf53ce6181827905353cde05980b700753cd60c281870bd13cce03b843507293cc6046860f14ba3cbe21b83f69e5b0954795c43f01753ca62eb85e309613c9e01b83370672041414c85e89e4b01c403e4f2380e23c861e2807c9e3f03dc0cf803a896b023421a83ee895f12d42ec84ae9e3b294c26e8a5c9e3706ac0d1803a9e3306240ff47238eae1c8a78bc45b08ba00ea78ac18904ae0722789c45109bd) (ReplayFast.packedGroup 6 0x1d54379869f088a0fe41e783fb07fa07b45c18a7904123f8a847c60f0c2629fc8514b4180d210bc31d80690dbe0e241d28b1303a62d027d3cfa704be095411c80b901621374308860f20023d0c1f983f9211e428658f909983a62d32847d091211b2c5c832c1d3168940068008b489f4f183c7d385b6a003074c58d4fa7804e3e9c26e85d50c26177c21e8439170e426425b907f092625927d3c6110c1e3e9c04690649f4f3e9c12290a109ba05c4013808100d2183c83f8b97019e031421280af0cbe19843a987550de61a0c34f81510b6e2e5c06280b3016e10f45c383a9211e42340f44fa789ba18443078fa72002023421c802d07ed4286039802720020914850860f214a16da856c425018a42ae1d48448a14b020426e8b97018a05c40348425015e19843aa869f0d06197c3a986f30c9201cc059843d170e0ea484781e9211a0544849c00500f1423e0bc817f03862c6a846c6170c2a0824846809f014a017c209508d972e109453a80950885400626e8fa7212e423c8004fa78c1e184c5988b6b811629fc8464027804e42945bb8321063e2d4c05ac1dd16d5009e01380810c22183c05a808d08720fcc1fc9093047209845ba8fa720f5424e30780b5011a1844832c43907ee00b405d40b5804e13745b98321063e2d240ee8b60804f1374308860f0c260b9c849802b004e00b405a80b7040e4192854c2bb164a07545b550a786422d4a852c60f0c260b9c59a808b14fe096c851c207164a060c0e78afea143023484fc4390175427621c909b80e602ea84cc61316e60984159831916c20aec0ea8b1aa12b098405d509389ba183c30982e7212641e40458a7f04b6081c0c19095212f184c045860f04b6081c01c861108720fda84ad08b1635424e173908f89ba18443079093011a10e41f983f9211e424405d825b1665424e30786131662022c53f825b211942460408fa7818a0ea47d3508f847202ea846c2071636060c845c1cf15e94226245810aa10f408459950858c522dda841cabf16f2033c1738154a103002403c46698cd202ba83fcabd09ba2aca83ecabf085a2aca83bc74f0c7140fe81f90769f2318443078f90a0f718443078b7116ee3d0c26e8b72a0f3400426e8b34a0ef2cb41238b78a0db41b41fb50139f8a41dc0aa80cf202541de81582e70c5e2cd283ac1c705460c42839c493156541c60ae88a915b141be2b783daa07f091481f506d8072070a835cacf008a0e9403c50698916419e067810aa0cb0fdc59850638c9a1bda830c60f0b6d417e12282e7002e00640aa83d303dd41767a18b9aa0b7124c7fa4fdf9fbe2e4c2148b9ca0b3197c0575057a08208fc5965055a0aa092c1268b0ea0ab2c9c1248b7894df29bc5cd503d8aa240f2829c551163d41462b7896ca09f2cac80f8ae8a09b1d5c3a3c7470b91412e0bf82e7041207a2824c74f0cf24062823c2e7062141162458518a0872cdc80f8b00a083091411d8b3ca07f093459b503d874a0e227c9c4331f2540ee3a086cea0732cf41568aa6a06f094c18c5035819e05b404182e7055a054480c90339fa61a12818c32d08463e8e00d80af1f4618da817c71b0d4940b62dd85ae95cb183c3098ae516523ebe0458faea05740ac56c501f8306407a815c2e7166d40a60c182328dc71b443715027810e183c309821b04053f967f280aea04b1984057502396520b9c59e5021811629fa80fc60f0c26022c10c82049f7706047dd501d80d202f404b80792037193432b5019819e042280ac2e703d13e3603a8f8c9f97020c0f4415d9f36057253fc60f0c26405246fc7410d4505760ae8ac911be29fc09981311f950576190815d0bc2175480c82d70585406646f811d14fd23ee37c86d10cb92396352871b0cb5237e0ae82d702ba237c47d88e4a02f021c1128fac91f72b2c2f085d5027e04a451982c303ba0c8456448e581d2185c2e685d50c1e177c241860d13ce03bc43548df81d2178430c85cd053a183c47d86110c1e23942e685d50c1a133c46f85190a222b5a321c6430df140560c48257040d404e55e862f157d070612881c0a01f3f4c0854b6d83be1adc34dc7430d350576807815d061e2db27cbc4b7025212b2461c0af1f2e01e20aed01502ba2a6408e88c282bb183c30987b30c220572461c6130c1e18642e685e12026230c16e829ca02740543078613121a0b348098aaaa02b183c309890d0f662db415490130c22184c0ae8aca9f1b09447c6501385c626125b6cb6d201f183c49f4b6d8c32173430885e10c26404c5b68acd16ae0224807816101ae0a725b6c61306420c6412e8f9b16da2b22809c31f20233e6c566500f8c1e0b34476500d9fa61a82333c667015d402e56688ab15592aae55588ab15953e16139828e85d709cc1754f1d84e60a32546cb73085a2de20afc0890c22184c0208a8d01ae057a336c66d0eaa192a454cac70ade2b4a132c265115a098c30a85bf1151099618f85e10baa184c130831904ca0b1478e8b0b03a604945224f1d83a207740928a3a96db2b140e88aca95c33c74519477596d6074459242658c26098418c831f1f0a06dc30782bb0b6e070c20f843f006a06047bf8fc51f92184c18c82bb04c61dd45b6806b15c2075c5958b650476031c1324ae195c229a457c823b01820992804c23b047a2c0a7dec43f0a351de60358b35165e)) (q (ReplayFast.packedGroup 6 0x2c5c7da843b15424196834851ea07301a481c810f154d3de63088f7920c92bd6126816f079b40040408069015e198c3a786df0c220cc41e68b0715ea02e428f848b070e0ea458f4af58116183c309820703062b760ec8adc879b01a405786630e9e1b7c2a890a52131052e045808100d202bc013860f0c26093c80f8b6b0406081c1048179029629a41e68b8694d318447bc43cd8cc21d5431b865f0ea6194c040806915e629cc02183cc8297020403480af0cc21d5431b865f0ea6194c5348043039e2c6c5358331029529a633087550c6e197c3a98653010201a457a8a69066200fc0a5c14b012d40f6126808102de01a405786630e9e1b7c3088b31160643045978fb5087640f455150c18aa2429459950bd804e1dd459b808b14fe2c9c81390bca07b147c06782ad09163fd2813cb37011629fc59381cf20853f5e7eb8b8708422e2a7ebc42908462e5a5c1c23f04922c1a5a0c60f10d3096c2db47758c223ef231dc0cf055a3fd2013c0270c762d044348b0116ee0c8418f8b530eca1dd2580cfd7010205bc1738bab048e409c30786111e862e442188069015e197c33187530e9e192436f903d16022d4c5c190ad8c2a183c30985bf0b4a260a5c1c069015e198c3a786df0cc21d5434f838903b200641968aff03d22e0c0c0854d00ca08240d84b018c1e18447a1902717562e44218824700d202bc32f87530c92198c3a786df207a01d433087550d3e1bcc1288ba31602429c0e181790b4a07ba580c08d0c22183c58050a387ea41e61fc8444a07b2eac5c8843100d22c942a89081071121a631d8b41166a023453f8b25207a21a2813c60f0c223d0c8138b90a07b0234127908ea04f0ea45d14b418c762d047ebc0c517453f265928bab0c1e184c5c88fab8aa225f25b5c24f204d2d06013863b17562e6c2168081028e01a43098b4116ee2dac59a82471f562c9412e831905460aec7e48fd720fd3eae31d832110d12dae3078613011629fc12c90a29683009c31d862b175521a60e98b52879b42c404b83cd0297052c00d463b804e2dac31d8b4120f23eac062886916e93eae31d802716d62d0483c8b2b048e3e4c0b8808100d202bc32f86630ea61d3c37986df207a1d9483d8fab16e940f60138f930c762dac83c903d165542ae80c8ab6a07b02040b88247207a42461908b74a07b183c3088f43216a01a4057865f0ea61bcc8554b4196d6009c84890ad1682030c0628b7504a62d325a0c02716d642448568b2b011a184430780b907ee0cd419582391e863e4c0b8808100d202bc331874f0dbe40f4129908d1682154485fd0bf160d40f60138b2b00d241ec587903d16dd42b604686110c1e02e41fb8335065608e47a18f9302e2020403490ad015e031485dc62f174942b631786630e9e1b7c7c9806917262e141d28511070d424684890ad2173030c0628b7506422d32856c63b004e424459582470c1e18445b58f431f2605c40408069015e198c3a786952176423485c8f93010205c4595824700d202bc32f87530de642b285fc31f03ba2c2a85dc0271f2602040b8863b21222cac1238069015e198c3a786950dbe197c3a986f30c1e18445b58f432176183c3088f431f5642d285dcb8b2173091c0348613163e2dd40bf855106320a8c0df50b586422dc2848c02716d618ec83cc171010218bc83c80c5174941e61228f9300d202bc32f86630ea61d3c37986df0c1e18447a18b931f262e947d5c06907520234308860f0a220e1c580c44306560fe41fa463b804e2c0431d9021165a21a619087648c772c0431d886904b2093c5bccb0f03a62cf2434c63b004e2c045958b6b216a21a482a824104960c8458348698c22183c0468613040e00e41fa83f90306080c1048f431f2605c404080690c2a02bc32f87530ca61bcc8588fab204e16fc4348447163e15445c54b2b915a2de231dcb010c1e18445b58f43004e3e4c0b8808100d22cdc5818b2d049641e485a863b165541e60138b371606092c83c8b6b011a184430780b907e60fe48484b2b8cf2184c18c82a30ef2075455182b316552c065b5808d0c22183c58080b904720fcc1fc90bb204242e285dcb012176093c013862f164e42f60e98b54a1772dac04686110c1e2c0405c83f307f208e485cd079212342445994b01804e42d458090b7a04218bc59b50b5818602f40628b33169a409c53b4b01804e0c3482a8b6b1f2605c40408069015e197c3a986530c5e2c02858c03f01353eae53581cf14d12c0604680810c22183c3098b370406081c104803903060fd458083f91f56010c04d8a7aa15f049c1604b6b804e13745b590b116e60974129900096d713745cb80c5004e2e747c98171010201a43098b6b1662091c05786630e9e19e485a8fa716e60c6415190aea16b2c6c31790b316e52dae307861316d542ce0ea81d316c20c745a450b189ba3e9e3178b9c804f3e9c013843921624182013cfa7004e42c612a825f2151009e0139060a1532d4c0e98b24a14b108403483312149429e03490a587520e227f1c207005602ea013cfa717362e8c30980b3087a2e448528b770632423c59a80271f8e0acc854402787523e9c5cd80c5004e02040348fe30476429a7f1c4211fc542be15d901920fd42967d3843d17220ea40598421018a009c040806902de423c59a82451fc702bc32f86610ea6) (ReplayFast.packedGroup 6 0x1d543748b6f209d3e0e308860f084a10845374ba99f4e253486090552026183c3088f43010205bc03480af0cc21d5437480271f060ecc870905f217205bc04080270cc21d54341908302522ea2870c39f00ee0cac1cb4f838cc21d54341865f0ea619240b78027010201a47c190e121c70b9c849d09302a9438630786111e86417e33087550dd2009c040905f204d437e127808b01753e9e4a68fa716ee2dc421e90dd8c522caa827d06f07aa2cb41fe8b6b14e12dbe30786111e862dcc30b861506560cbc5b781cf15da0ee42a68065202e10641bb4fa7883e2534013808100d21844307816f1f4e415405786610eaa1ba48098f43170a413c82f90b9a0de18bc5cd505f8c5e2e6c59a83d516d60ff453c504f929a01a40138fa7083e02040b79055015e19843aa8683215e005c0aa82e703aa073c193904e970b19843aa869f0d0605bc0408f91204e417c5c250af964a412e3178b26970b19843aa86e9083e02cc01380811f220f541fc83fb07fa2e1453d805f01413e0e32f87530c923e0a809cb910c5e2e4a7d3c16f083e02e405980810c1e184c21c843d170e2c5c12480af0cbe19843a987550ca61a0c34f86e915e60f54004905f16fb2cbc5b5820314e6082404d4af3849202cc04083f907f60ff45be8a7316d6017c597904b01452a5e0b7808120be2cbc0e7901f15e52536040806908460ea454b90c120aa25345bb817121ad253654b90c120aa0ea421180270102051c03486110bc21754307816f015e198433187550e9e1a0c36f908f0916253404683f7005a00dc05d824f202642bc08d494d8cc61d3c36f86610eaa1ba41bf8423004e02047d390a7129a3fbc2a883d520de0ff4535cb0316d629aa4a6c423004e3e9c33087550dd20ea404086110c262eac5ce9027091a0f541738ba907f625341e18b849f4f0cc47d38b9aa11f0dfc1c3838b06560cc48298fef17392a5e1d48423010201a454b8b7702e240b482a90d6953b29c45b58b2c952f0ea4211808100d205bc8169055015e197c33187530e9e192436f90b9153a047403c80090082429c54b855115092a76040816f00d202bc33087550d0602e40598027028e404c847901f09262a740e78aa0a173198c3a786df0cbe1d4c32483a90846052e034814aa05b02e457ac60f2059009e57a90b9004d3f460578fd10215436e30790d984c216da0a5c07900120e1a013c611004e052c28d50a185760c621c6c43106fe184428f848b00d20e34195833120a63fbc850838aa0a718443078953811a0fda1c6c4310c22147c245806920a60e320a5caf5004e10ec21f814b16e2254c5a28765216b074c58b495395ea009c21d90b502972bd4013843f02962dd44a98b4d0eca40060e98b1e92a72bd4848814b95ea009c21f8b2b086e107c04080690c2a183c30983a90296091c4a985bf20021d945b9856f1306053c86bc0af0cbe1d4c3798448a003009c21f861512a616fc57a8b2b0296091c21b841f010201a43078613200215bc86a80af029e260a86ac6630e9e1b7c7bcc3a900d23de24a9caf5004e10dc86b90d515ea009c21f8b2b02960ea430786130ade254c4c1855f13094356013843715ea435486bc32116e5435620f808115ea009c21f8b2b0296091c034814f015e198c3a786df07523de630883311ef1052e013843f15ea052c86a90210eca2cb286ac027087e18540a585bf15ea2cac21b841f14da0f340a790ad12ff184c4bf43cd879a434e120824b160d29b6594895b83a62c0a0a5caf502964084536414b95ea009c21f8b2b086e10ec05c80b30296256c4ac90d515ea0c8453849598c2e185404783fd083225624adc60f0c262cc47f7820304d625fa4acc60f0c26256c2d2895882972bd4013841f0102053c0a690d3208a052c86acb6b14db0c84596414b95ea009c21f8b2b086e107c536814b14d5434e57a8027087e2cac21b841f16622c6c0a5c24b0295411601f833107fa026432b874f0dbe4112868c2ad0ade2432867c43b17152bd6013861115ea146a866c07504a202ea865ca7716d62cca7d4cb3716d629ea57acaf5018a009c315906495eb009c3088fa915e943261d78442a18f097c8304af5804e2bd4861c611083e146a860c60f21852bd63158af521814316308851aa183184401390bd0a353fb67f68ab68c7705bc040863a8b67183c2d950bd887610fc5c950a187522e5a7c1c06921012bd631580270c1e428457a8b9d087e097c2db4af595ea0914040816f00d202bc331874f0dbe19843aa869f0d06009c308905f217a02e412f851f09163e0c1c350a1a182400457a8245010205bc03480af0cc61d3c36f86610eaa1a7c341802720be411485050bd95ea0914040816f00d202bc331874f0dbe19843aa869f0d06009c82f904521794306013860f21822e7421f90c384aa16ce2dd85b2a1832bd4122808102de01a405786630e9e1b7c33087550d3e1a0c013905f208a42f412a8ba4a17b183c83285b71749419621f8ba4a08b01a4308904495eb009c57a86111f512bd685e8af5084e10b45cb4af5a17a09340b78027010201a430880af0cc61d3c36f867915ea40845989099165e3ed421d906515454266198902100d21844599904587523de6822838695eb42f4126816f004e40f40a58af5004e05bc126808100d202bc331874f0cf23de4834c0690c22))) (q (q (ReplayFast.packedGroup 6 0x2e41d4837f0386009c03486110baa183c30985df071a0c6415182b1057612dc3bc80b5047629b44f681e712c502d61d481c3010201a405786630e9e1b7c33c885914da02d4374907294db2d4c2498aa68ef30dfc59a8b3115460cc43bc84930cfe1b8c1c3438d8752070c0408069071a410486b438d856640841d481c3010201a45968b29047e435a159c1c3004e185415985bf071a281e0b78b2b079b18443078a090b4a281a1c6c1c305660f3405c808100d2184c057838d0cc61d3c34a8a6d06323e241518fff217d29b60e182b3079a0e340f1808100d202bc1bf86150b7e009c5368b0103a62c945878b27086e0b9c86a8fef12fd2c063088613160e408c5aa855112d529b60e18a6d03a6412c5874a6d967a18bc5aa43cda0aa434c7c4438d8386183c05c80b30c260acc536820700720dfc0408069015e197c3a986f316020e3422083cd15bb074c593438d8752184430790a28567070c21f82b302e242a2159c43f038642a40e18add03c60acc8048243160d0ace56e80b9071a10e41d481c3010201a405786630e9e1b7c15986e921662c6a374c08100d202bc33087550dd2009c19883db200a079436742b3817201a45838b49066207541c38b3909260acc5534add8c2602e405981c30102183c536820703062de45c2823d15b92e1605c81c316012de630780b90166184c5368203041201a480280b916032c1c572c1cf15c90e360e18b7907170ea40e1808100d22e0c86b41c3871a09440e1841f0b4e41847c986110a362e8a0e1c1c3071605bc848438b83860e341289021010201a4309838b170a0c6415182bb160241844568ff716652c06040806916662c047fbc247015e198c3a7867900d242aa5c2c38b03860e341289021004e2e148308b752176404a5c2d0cf0b662c045ba862f1ef12c065d285b3887a2e2a1c5c32103860e341289021010201a41c585b3207e02bc5ba8ff7071a09440e1838b0b6642ea1c5c1c3071a40840408069170a3e0c81f80af16ea19843aa86e903863e0c1c69021004e02041c58b01086e419454b8b969f0710fc5d14b85838618b45ba41c3871a094403a80270102184430981c3170a05bc0b6832116fa2ab405d851f094e021c04687af16e229c45b9814920892e1619081c3071a3e0c5c290c720262ddc5348b70a027408401386110a363de27f6c48b00d22cbc253906715453de6308860f0c262e4459a8bab1e860b9c8288b9a970b2e147bc90dc9f07070c1c69021010201a43088f831fda40fc0578ff70a362dda7fbc6610eaa1ba41c690210c22146c580c02701022eac59a8b01152e2e6a7f6c38d04a216ca7c1c1c3071a09448108075004e020403486110c1e2e1481f80af0cc21d543748f79165a2cac54b8b73011a41b27bcc1c3071a09448108075004e051c308861301761ebc317902a8f970ff43e54b85871a094483081c38642070a54bc33120dd21661c380170662044455946cf8c22184c4b441c383861b3c0b78b7d08762dc2367c1c3152e1b3c5b88b2b08764212367c38d20422a5c81f808100d202bc0e180270c22183c3098b850c5e1b3c173896d0b4a25aa367cb3508762cba0e1ca97071a408401386110c1e184c0e1816f16fa2cb4595843716e615bc4b6814910b1070e1c69021152e40fc013808100d202bc0e186610eaa1ba43678b77165610dc5b98331209d1b3e1c69021152e40fc0408069015e19943a086cf0386094403a838b05ce41d21c5d021166a10dc331874f0dbe408484c8b3083870ea454b838d04a201d4013808100d202bc331874f0dbe3e0c595838b1ef22d5c0e1818103b62bb27d3c0af0cc61d3c36f865f0ea619241d49081214d0e2e286837f0c22175430785df096e2ab424989ed0b4a0e2a7c1c08100d202bc33087550d06197c3a986490752009c87190b707193de61288075056a071a5d4cb710c5a2e425bec16f02e22dda54bc38d129b094457a45a7883e108c8628f82871b0c844a68b75129a009c30885e10baa183c1c6841f152e43045be8b8b1e863ed4164907d174a3fdc15685a7126d2df62188ba4952f18443078a971f262eac218842d20ba404a54bc41f21810e360b7894d010201a454b8b7d2182415405786630e9e1b7c33c8ba5071a41a454b894d16fa05bc04080692182415405786630e9e1b7c5d2838d0c22147c245850d0c763fb25bec0270c22183c30980b3017210dc83290cf163e2e5c2a88a050ade40f4503826b04052a5e4a68b7d21822a5a5bec94d205a2a5e85d8ba2929b25348618a97161e2534308851b004e020421d843f086e2dc45958b730aa20cc4852904f16df1b7458bc7550dd12a5e54b841f0846109c21090c11f212a5e4a68611152e146a1f9c08d07e52bce03483a9211d2a5e0b7894d010201a421d843f086e415405786630e9e1b7c54b8b171ef22c6a54bc08102de01a405786610eaa1ba434f865f0ea6194c21b843b017202cc013860f0c262a5c1d490bd170e2bcc1ec83d50ade00245be4a97810205bc03480af0cc21d54374869f0d0610fc21d8437004e2dbc5c38af3152e0f525b7c08102de01a405786610eaa1a0c32f87530c92009c871808102de01a405786630e9e1b7c813903d0aa2407c852908a929b009c04080690c22183c4a68fa71f062ea45bb8b0f16e205c47a18b732182415459580af0cc2) (ReplayFast.packedGroup 6 0x9c0928a3c8387070c1228243161d070e2d38b2c82c32c6c1538b6082bf1d04338415d887e4302013cf9b02ba057c309825d06320ac40138acb02c207745644161864205720afcf9b0576057401385e10baa184c1298319063a0b1408388ab15560754562415d804e40440ae802702be1a0c81081c30ef215c430786111e8602341e580270c2616cc7c88ad102c200dc1fb84370c5e0aca2d9c65f1f36009c034861115922a647e28ad9018610c405786630e9e1b7c2d9905306560cd456783a5070e122c249851f15ad197e013806911562b247e28ad9018610c4057865f0ea619242d99053066a41aa2d9c0270b662b623bcc439218d15c60f384370ae1057e0af868320423e6c42c4757a112147a3a3c757157d1a0e0ae8f9b0575057e7cd815e8ae3009c308851b03cd0e2e01480ba82bf057c863815d0577009c564802703a62b120e1d04120ae2ca20afc15d1f36009c21f81e70ae210f420f80b9016601a45648ad315aa2b4411f808503860fe41fd83fd159e299c02f80a3041240120aec02702ba01a4308860f0c260e2c3418acd20162cac044816102be00dc15d8083048e15bc5b98f4307ee2dc420f84370ae22dd45bb83a902ea230a15dc6830576093c596468387161d1c34190211f36216404690cc8d071d1c01386110c1e184c3418779011a3d0c1fb8ad1006e05823bcc68307161d1c7cd802715a2216403b90de8d071d1c308851b07161d1c01386110c1e1de404683f7006e3dfc341477991523e6c3bc48a98716009c0f390551f3603141bf8fdf004e2b645628ad30aa202d242cc02720e11de60138ad48e8f0e2c7cd87468eaf15bc5514747804e057456c874720421d5a3a3c02715b2057456287470eaf22a42d9c4370b651d1e013901f039e2b0a341cad90b6718bc56b45a784922c0a2b8c027018a3e6c56a438d8db6192215dc0270c22183c3098acd165a022415d438b84aa2bd215dcf9902c1079e0b98177157a22ac56b41c3810a0ea40348634816b01a40428fdd2149009e05a80c3018a2d34190802681a72c3c59586110c1e2dc42a88a04804f02d406280bd01862d345ba90cb05ce009c36740b583ce070c05a80d3083e2d348639000856718443078a6e83cf034c05a86110c1e2e94218842d17163d0c5cb40d38386034c15982bb0eca079a15dc2b301a602d4309826106320e2c11d838d0546020458f82bb218e2adc2d98f83019e05b482d438b81a602d4599808b14fe4002159c0b50716020403480d303860acc8109057015e19843aa869f0d06421c5ba80b5004e0204308861305ce1ebc0aa8015019a07a4104820d04162a5453b8af900c2027a1c6c1d301a50e2e0b78b748567034c05a900081a702d40e18b4c816b169c05a40d185ce0ab448340b5838603440698765016a079e0ee81d3063e2c2a05ac0b50386034406987651f12423430a85bf160e079c594825915c9079e30786111e862d24013885881a7070c30a80d10b7e02d4013808100d21844309838b01a6408481f874702de02bc331874f0cf2079c317896f1ef20b9c7f6851e83cf03440699021004e02d40e186150b7e1d1c0a3838c81a70e2c0e1861501a216fc05a80270c220acc0f3816f02da034c5be41e783ce27b40689055010201a405786630e9e19e40f380b50ae218bc0e99069164915c60688add03cd0e2e0e1861501a216fc05a8027071640842b887478c22183c5958b71165a3d0c4b14571a042070c30a80d10b7e02d401381470ae210ec7bc862f071b40ac1c645718c22184c59782e712dd0e2e0f389ed004e02d406881c30c2a16fc159843b03a642ba159c3cd1725079e0e1861501a216fc05a8027010201a459e8b4516aa079c0b7824d011629fc0578b070cc61d3c33c82b312b6184428f84a7091640e2159c1c3011629fc58381e301722b92068c0b50386184c068826106320acc1c590c7056210f40ee8b5c8717070c159857121b50ace5a2843d21b5034605a80d1218e10fc21e8ba881a302d415986110ae203440b7816d16fa2dc4069cf3f1559034605a82b313da02d415985a3004e020403486110c1e184c11f80af0cc21d54341838b05ce25b40aa80d301a225ac29385f50aa61ba6826872e871702d4159838b0ae310f485a42b38b46070c013808100d218443078613167a2d140b78f43087a2d045a490c71652408c5c1896d015e15c44b586610bea1d542a986830e5e05543ab80d301a21d1a05ac1c3004e185415985bf016a1d941e68f88816b02d430887790566281c81086e8940f070c30a82b30b7e02d4013808100d241545048a07015d282630a85bf0c22198c3a786df15e6122c28f8a09079a2b72504cb3d16aa256e3178b52856702d430790d9016a431c30882b30ef3146c5be42b38752070c040806905664104057865f0cc21d4c3aa86490d061de44ad82e713db074c587495b804e020403490928ef3020403481c3208202bc33087550d06197c3a9864903c6009c811909285670acc05a838b8c1e21a44ad42b383860e2c59e40b58386009c30886150c1e0acc81080b50eca16fc3bc816f16fa2cac596843712c72dcc42cc56f14111de60e182b3204202d43b286e9a07e0ea4040806921ad0e3601386110c2625ba0f3c6110c26408c4b740b5856602e4309843f016a2df48508fc6816b10e421f82b32042)) (q (ReplayFast.packedGroup 6 0x18ee3a78679024a2ab406782ab021115c6013813d1491079e038805700f905860408091004e05bc5c181e70ae2294c58d8b49173a2e5c0368427018e02bc331874f0cf2049409e8ab302c240622b8c1e7012205bc0408619065215c4338863b027a022c013860f0c2628ec0368641041208140c18ffa8ce3186419485710c2a16fc09e8665804e183c3098a3d05ce15bc4c1463b804e04f45204571804e04f452f41e78122079c31d82bb0c26096c307808b040e060c0138ffb1475079e04880270c32079c2b88a528cbf031c21280ae8c77009c15d8a408b6707a40138ff08b4f19940574571827a0ca20f3c0910576079a1fbc4211fe50f4e366904687a30f3c44142bb827a07a630c832883cf2e0c0b78081004e28ec52b8a3d148201b4063842105ce05fc05786610eaa1a7c0f48209041a082c5148a370387021c7d640d180da40d2048c0270c1e184c048808b049e081c0e18a33057602440e180d115b22b145698acd16d6185c2f085d50c2a2b442a881e705922a64156841907a1079e2ea80d103862b64562802714662b4c566809116d6185c2f0861502560b045658419054e0f4a0e1c6130122183c045824f040e009c0e18a49057602440f181c3153a407c5768049161e01b40688a8d16e6020482a86130c1e022c127820702f22dc419881e7155a033c0b6801b0c6e1d5433080af01822dd20f3c027024a29220e1c08101a2184c048860f0116093c103820304122dac80f816f03ce070c15dc02b00460ace1e0807c8387009c529802714be10b451d806d0385079e0b7808101a202442f085d503ce0b24159862b17390ace30a861716d61064045901f049e183c30982030412081c040816f05663f040bc81e305760f4c1fb8aa1055204f458543f7855a2adc532830f12b10f4e5b581e30c1e0f441fb8a6b07a62c7a1e8c6110c1e0f4449a43f78c1e15445c58a7307a70ff42d2892287a325241e789208577020455f8ba51f52410c5c980cf07a10ace7ef8fc10565079e0688fdf1f82184c048860f0116093c101820916d6407c09282b281a3184c048860f0116093c1038b6b004e185c2f085d50c2a177c20c82bb087e10f40688ad715a22b345698a33158a2b5453381e707fa0b2454c84b7055a124c48d40d181220aec21e843f0c2a185c5b584190c26183c045824f040e078c01386110baa177c0688a4916e62dd454e8b7716e2079c1fe84dd155a12dc24989b88577184c307815d8116093c7f140d18102034430780910116093c30982030412081c5b5901f1f8205747eb82b303ce0aec58d8ab3170e2e5c53a8b9b04920ab4067849301823fd215dc15d0baa17841648fc10102185430b8b6b0832184c307808b049e081c0bc802b0046080c104901f03c6184415d80cf07a6137403e83f702620f141568a85162629ac58f8163080221221fbc61112650f4e5d18b9115fe29e41e8c33100920ff4060809b003641dc32b42bb8c2a185c20c86110c2641fc55b8a6507fa255c187891c8567009c0e18a5283cf00d401585e10baa177c09582c1023604b425641c3804e28ec52b8a371452092402483fd0182034e7f2809a8123183c309809101a241c40b7816d16fa2dcc5878b2d16562ab47da856f16e2034c2a8814f12f903460688acd02ba079a068c15d16f902467e280270bc2175415982c901a241c415d83f7012229245b98b0f16562ab42b785710c22183c309890d126e053441d40918bc2175416481c30c22183c30982e701222c6c5598b9d00da05fc06782ad121a18bc2d28b9b037e10ec28f869909161c6c33e8110812317842ea82c903860dfc04885b3055a18ac55f409185ce184430786130f2e1e64483890d07a213743a3856f07a6033c5938bab217a05fc28f848b0c76044433d87410c7a1a8c00d81e9007a0244104809f14f50fde15d80d10bc2175415982c9004e183c1fb8a4916e62c3c5b88b2b155a15442b789490ae30aac09e8b5687ef175406882bb20e2178415982c90c260b9c1fb8b1b15662e747f782ad12150fde15d80d120e217842ea82b305920fdc86282e70ae21844309865f0b4e241a32fc65f15420aa41938b0a8cbf183c30982ad15622afc3a38faa8b6718ac59345a7816e185c30a860f0c2624341e789010832104c0298f208ae3009c3078613147628c48688a5e87ef0b9c36784dd0ae22eaa15dc0d1165a18ac59b40d181a22b340ae862d15ad034615982bb01a201dc1bf843d14d209542f085d50592185c30886150176021c20c83f716e641ec5ba87cb14e10fde308860f0c260b9c3cc87af0f661eb483f83cf055a2c6a068c5e10baa0b2430885df02ba12dc06883f716e62c3c5b88b77155a124c26e892b05560c9c5ab43f78bbe17540ae84b70c260b9c367907f07ee2c6c5c38b9b055a124c48243f78bbe175425b861320fe13745928b91055a2414248813f174d03462f085d50592009c3088613147628c45248ae101a10aee12a85e10baa0b2401386170c2218543078a3d165a2cc45818aa300e20ab415d843d0176021c3d487a108320f3c3ce42bb954618442ea85df02ba2cbc25b8b350926137449542b385660aec838812507ed15c62b78fc887ef009c308860f0c2628ec5248a5314be0b9c2b7896d15c23ed47d58a508577430421f80270576049452e42bb824a009c3168a488567) (ReplayFast.packedGroup 6 0x6fe03681be822301ac088410b80d6042a086c06b0219043e035810e87ab02141ea43d9810a0f6204cc07f013107be04181ee87b702141ed41ed810607b2388c7510e211c963a887308e0f1d44383471f8ea21c9231cc74f0c711c2e3a7870a8cdf1d3c33746e78ea64162319c7530c651b4e3a986e68d931b4c36446bb8da61aea357c6d30d5d1a4e36986928e2b1c7c38a47018e3e1c02377c71f0ddd1a4638f86908e671d0c39d472d8e861cca372c7430dc91c9e3a187268c7b1d6431e471d8eb21cd238dc7590e591b46368871c8e1f1b4438746f98da21be236cc6d10db11b0638d86c08e1b1d0438646378eaa18da36bc7550dad17263a685c88e8b1d2c2e4463d8e8a172200dc63d003518e631c801a8c6f18dc00d46338c66006a486c2e702de0914188490b819e01ac7db41c180ea0702483c6011ee924161818f6492030c0c7b048df81163d42461c08b1ea522ae0328f2287df02341f740a3810e028a14fc5f1053d0fc604683f087eb02341fa45878c1e161a0e4c0750391071603a81c4838f01d40e342078116081a0ffc08b03fd080604582008407022c10148a981163c62102c08b04090be630982f8890717bc24144fd8c2213f22c5c60f0b1513fe30884fe8a03184428044fb8c2213ea1cbc077072d046e039811a8143021c05040a5810e02922a7c5ed0a9d12262f78488890b17bc24244818bde1202243c5ef090d162630785888b1b183c2c645858c1e161214ec5f105390a862f882a0853717c414d460d8bd6183217fc61305fd0bee30982fa85ef184c17b415b8112056a0acc08902b1140e3088502873301dc1cc439b80ee0e6a1cac0770729221e1e58570910b009c7fc48838be23ce242cc33b1e65212603a8f149077009c52f47cb804e29723d7c02714ad1eb60138a528f53009c52847a1804e29323cec02714891e660138a408f2f009c51e4775804e28ea3abc027146d1d1e0138a2c8d2b009c5144663804e28ca057c027149101f6084805300e2021c6d980cf02da01ac71b8e2d0476020c09f8e7100fa1a541e080af1cca198c248900e8dd708247f042298452189a34ac071083e02ec1308e75084e39ba341c2090d0518ae5e781631775042634a81090c5638dc33881271d451aae299803a8d4b1d0c355462b8d2a042435281270ce218aa367c309045d1a9634a81091836049c0ee8e468d3316743134695824a0422287c5a1045d0f4e041816f05ce1a640a8410987a60424729850f1d591a1e0988d3c8a1f074409e8ec6821304246de8e371cfe35f404082e7049205fc35241098a1e1a54367868702fe020c11f8173055a1bac65b820d03d6042435046eb82fe020c11f82e70d4b07bc33cc6a10e9e19e433d4695847e38b46d98d6b19a6020c0b782e7019e08340f686a50e361a240a881630262346a287c50f0d2a1b3a36fc5a108251b3e09e869f83a23a0234ac6950d3d04263a78109026f07446e1410980da19e408481371a111a7e0e8813d1b851a560bf8083047e0b9c0f786a10e9e19e433d8687827a07446c3467b82de01b415690188a1f143c6d94661818e39ba287cd6b00d605bc71682e7047e1b3c350874f0cf2406409e85b287a719ec34a83d31c6e38b460d8db31ad6020c173816f019e1a1c0aa84db018601a4041823f0d9e1a8434f874f0eaa19e4330850f015e39cc20f87568a1f030c034823f0a1d1b3e04186ce8a1f1a8434f874f0eaa19e4330850f02151a1e1738083047e1a1c3a086a30d9f07bc0f6817d0412070c6f0409f810e027a341c28903590f4e34186cf049202040b783d30dd639fa34ac67b0d2a16cc3418e371c5a306c6d98cd3047e020c17380c3007e08340f686a50e36196c04b81630266346a34ac6df0cf602040b786951c6e38b460d8d6b19a608fc1738069041a07b482486a08d2b05bc040806d04921d1c61c8e7f1afa3394173817f019e02f401f81ef0d421a7c3a787550c7219e434a8661003604440df80af06560e0c245841f1d6e0e7603b839c8e8f09240b780810dd60f4e173817f03de1a7c3aa83d28dd7074c615450f8a1e02ba36fcdb30d9f2fd40e98dbc8d331a640f746cd8a36147422f85008d33237c3434683855a35f40e98be48ce3074433846818c4a0ca233dce531d5a074c62b467183aa30e2332cea30c57074c62445b38b6635ac1548e468b670ab41538d868ae30c8404843f7804e28c452282ab14750f4636886ea8577194c0f4c7530d010426065810881233e6c0f483f703d20244810894d20e107a615d809107a207a415d857087a3009c3388a4885770f4431582ba87a316cc173862b0122408433280910cbe008c1e84665804e294c30a8a5f0b7e19921e8d02107a2021c30c86150cbe06047d2465f84be1ac21e8c0271482294c30c86170c2218543078613046628a41068887110a10641e845b3812240842d9862b8122197c33880270c56297a338c32704a201d42f085d5024a0b0c0e3465f929a0242320c03906f518ee0c081b082c3400c0f740918c3202440b08329004e04f451943f7804e0aec51941618122009c30a808102c229245b98b0f167a01b411e865f0c822dd42df867107ee15c4331863b16ad19c65958b0f02da2ab47da8b71079a15440a7897e8cbf1dd4320cb3d161e15c45ab8b7716fa009c524823d00da02045ba865f0cc6)))) (q (q (q (ReplayFast.packedGroup 6 0x34465443118c5628c418886cb024a2eea365d017024a1b2a188c17f11560c440bf90171fc208240f586a11fa62432518c127027a22aa188ccfb062232a2455c17f18ae2f94188c2e70cf640340f7422380fa0c841118311021222ac0ea8e8091570c447448109044601f40e781331be2405c6708db91a4a03340b18a310cf622aa518c03f0cee3cec32a8fa10c9e025c04c80f101e601e41048289069206bc2a68e8c9157049c6bb422380fa0c8411145b184ee0a6a111c07d062230ac6dc8081021201b4744824902de04f474081cd1be222ac0f380571d1a3a5c1cf83c1078e3a4c74c832d08463f6c7e78fd3070e0e2433d848d0aa235dc74d8e9d023e10fc12a85bb0b62088c1364a2da02e37c2188c07d06420c42514c43b07390e0e1dc839686230c441c1807d14520422191c3230c4d28a619381d51b8525be01f83af080201e433ed01b01310e0e188810903aa01f41c18109048605fc17381ef0d423f4c33d807d0622073c0ea896f0cfa04740ea81331b0d19f622a81270cfa33ba22acca908aa341a4b7c96f1413405c70a496f848605fc17381ef0d423f4c33d896f202e049c704496fa02e35724abc5930b1519f622a8d3287070c9c763431180fa0c84084807d062237345fa8687196e25bc1568173070604c46844383848605fc041806d008e032c7ea86770cfa3cec31b8f9d0b4e0cac0df841f0706374c48ec3c1072d1a1e80b813d1b5607346e14311821201f4188817f0c561a1c62b845501a2255a343c6870262049469e8d95008e04dc32b891d012e3bf41048a0784aa16ec136468782fe11540688a068c57023c121817f02c61a1c62b862b05ce07bc3508fd30cf604745f246878d0e090c0bf82e703de1a847e9867b140f04940988d0692af2f9408e8bce923b090c041806d02da3f6c2138efa826f04f47e98125026d0f4e0bf83d301a203340928d0686230c44084824302fe020c036891d18ae2eec173816f010e07bc3508fe91fa6409433d841f21362f9248ec109048605fc03e891d19f60b9c0f786a11fa619ec0928ca8923b090c0bf90171fc208240f586a11fa6049409e890d826e19ec6ae81cd1b0d04de6ca81371d8d0c46084807d048605fc1338327121a33ec67782e702de0a9c188490da02e3f84365cc07039a3122084c07d06420422351c2270c4d1a0e29185408cc3091c7ed41098212306c4ab8cd3017a00fc7168db31ca6091433086a30d0637843298649012e026403c82090d96346c7378061075e247472e46cb8d0619ac066845501e203cc0bc8289069206b40328e5c8cc336cc71681091836255c66980bd007e01f40b18d1b0d9601e409a86608d97058c68d8e530c921b2c193890d023a16ca4abc109183601f480b8de103b60c9c723468385ce09140f4869d03da00540f741ed85ce05bc0a841099b6601f40848cd31c5a04c468d81ed0642394a0f6c163008e033412282e702de11540a8817902fa1a143448de10cde40bc02b80f10d0607b2084c07d00a63c946d980811c5a04c4092813f1a3635ac73880cd02da0424035817d009a0f041e28e6512ae3972111c2270446162c2f281870a5a0a740d94a05898a115c7bb49ed865a0e1a34fc5a90175042680b8de080fb01f471b81091d4619c403e8e371cfe05fc6de808100da042475181cd026237ec69488ab00ae033475881251e4a013c6be83c1026e3adc33b832d0c6d04de155890a80fb01f408481370d3d26e621f841093070984795497f8a5a162a4bec09701e219bc32b42318b1e162a09bc07d021208c409b496f824a3542351c20f0d45199633280f092db09cc174496b880202624b1c509090501f66d9807d1c59042618f810892b700e40d94959852e06ca34bc10b0d2e06fa4abc491065a042c00dcf3b0035253679a81b0929317ac31346658cea19aa088c4930221196e23680f2882309842da415f82be006a118c07d021225340e981d102fe08c409881330cc908c611d823119de34cc10680bf02c6011c20842318476255c0f5902f0cb6252409e823092af083409e8bba929b0c7c0e881cb02fe01b411d80830cca38240298131024a3c944558d331b0e0f047718ed3019a05b476c80c7009e40c24a4c0c7027a31ca49bc2e5063124d62848626925710f4199839684632eec3158bcf008e025a116c2310c4608b2490c54d06f124761cf83b3075239c4732847d0a9a246e19983788eb3165411946a3809205f4208c09711ca07aa03ec07d19a6083405f8411183600fc0ee8e47024e04cc0a08d6b1a3639c40b680cf02c6025c3a086570cde3f4c07984bb021510460988d1b02c6033402380970cae19bc7e9813d1c8e04946b5890b059a03c219cc339066e17a2115c05d045610440514229845608a203ec10900fa306c0ee831f1c8d198673883b31cdd01f60928d6b0cc201f222ac163058d0c4618881ee858f03341e942bf857e176c16343118d4640ec18840d380fe034a229c45308a91d560318f26816b10a405a475381fa3c7a1e9c24507a51d4604190148e9f0314864474d84c642b23a5c085152d1d0e2158fbe8e8301fc80e473b8c263d22159c07705651cd603f90b08e631844798407980d201e20a8c08102a1026e03f809a83d7020c0f541538102054a0aac08102a90e260378388812f01fc04b43d7810a0f5a1c3c06f070d) (ReplayFast.packedGroup 6 0x1e7b981c8800b0b9c106800702a2001400a814e800f1a247dc902f0cb21d440038096980f13740aa414f8476053a5fac06b02ea199a5e7c17301961a1a5d5c4f709692ea61b880610a9d2e9638e86b295af0c0456b4b9180ea1ac401880ba96db1384345c68b02d122b630983010c4d206622b88158c0a17a2408c34d0fdb149429d47e18c1e22b413085ae8faf1bbc39447c98a5a07cc2c347b78c0a12b207dc27d01f60a7a1b4c5250e421c742b9435986b20da401d46e9972214843db86e917491eae6098e43074a39123c8c4d70ac91ba65b08309011a022c3d5881504ea06ec2fe8b6d10221e4429185950fd2162430685a30aca132c26886e90fda11343f0479196c2204440a8309010e022c40c852717521c84567853b032a066c11a87910b420a6c3eb85db069e0d2c30687e109a21f225d4c8151032149c2fe81bb0e362e9e2d2855496db021c045859f172e08cc11a879104c606541668b6d1e392e962908b6110392e8e7148e470ade393a5cec5250a7a2ab6556872a972f021c045859f034e08d25bcc4d50c191ede2908b610f6d20062b78e3e8f630aa46ed45218a421ec23f8cd9b1b1e0a9c6b947e9816602c4046808b0bae2e5a3cac79501de1dc23efc307053514864068b91168a14823e7c1990a85148629087e88f4f06ec374477b86320ca22e4c5c919560fec65345c987fa0ffc6d0452189161e9c5c88b6b016602c401885210a2e072418c85c9061e1db67668d990556395a2e4c5110fe114865bc80b3011a022429086cd09fd14865c8848b0b92183425c8b710f4e17fc13a80870066007c04586210a0e1fdc1ba87c30ef61db43ef87cf06920254226852119be079440047f789ae18322e4c0b3011a02242ec851d0a051486046808b0622162c3fb8521069e1724237c70108dd2e6e2cb8626972f162c2c6858f0b692e4e26684b097230b8c4064b5596aa1ae25c5c53d170f1c9c35b4b618612021c045826b16c12e16138828e96a702cc046808916a6147427f4b8383322df6292853c96f302c4046831901212dde0f2857496e30234044850516e12dd6238828f16e71aec3814b7188b214025b5c02f0236049c5a2880c92ff25fc11a4b618b3608ca5aec2e316912d5e0cc8ace94f717c453d4b558e0211c25a9c08d01122d3622f85008e6b00fc03c901b0e692d26300860c968b1804267860c9683095c0c486b0967b09447e64b3980be028a59bc11708ae120425884b308760e0a174c6c305d1063e0c781910bd12cd6041823b0ccd0e0e19983829667033c57c4b3187e2254c2838ac2965f030c0628dfc965b0bd40ac4b2b887a0e6a594c24f04322c9e0c181fe963f3a841908ec4963714942a04b13960602ec0448f40961f0ff41fd8c92928b148c293894491cb34a4695856f1a411a762c6859307dd194e01f83fd0131053e106809711ca3f2a006c42d0ade091c06083fd0132194c34e86d307ae0f640068019148a053c0f74b07818a108457c465b809e196a581c08b04b202ea580cf43096a164c2c3466d876211b4336807895ff032c0678c848cdb19b40794af980d63f4257ac06500752bce2a7859d0b3e028a576c0b90d62008c7924ae589362b8621d839a86fb10d41be4add8c060b543064ad7862609fc17b42e185c20a7256ace4b055235ba567c5230a792b3638d87209597148c7f54ac982020b7414e4ac388be13f255fc4591eed2af622c8480956f163c3134ab385c618321bec33b072d0dce1b9802506f92ac602f8409066a0dd2556c6bb05192aae2f2854e954f141422c8482954709e47a044e58a221392550c459090d2a7616e82a09533045c54bc605096d2a5630282c2951b0d94542c457090929fe22b848294f70c1c3134a79860e0a72353c71d0d4d29de1b5854e94eb181408b82c294e714b42c24a718a0e0f9427d4a6f8c0a045c26484b094db14c4297803a94d70c143134a6981de05aa533c6af042929962e7858694bf07e42c34a5d83f20bda52bc26b0b7d294e13982ec8dd7060c10046cb810a020c52845b38dd616cc3658e5294a314942bc4a4d889e138a524c25905ea0c62522c085085a1b9a520c087017528f601081ac9477141c2804a3786660edc1ca46e98dd21552519c05f014128c6519816d146128ce5198d4f02ea3742519c17302de05dc6a94a3182e205bc6cc4a2d8caa1b72504c0c5017a030c673497f8be217b40d9490d808a0e941c4838d00f122ae02980a08dd716cc6ca46cb855a0aac76346ab81ba0562343c2a91fa919ee071827902b118ae02c8f2288ab05cc1568fd487a7035c0ac433f835e06c413d829c81370304025840101350c462c8897e844705647b580e509f5058629a86aa826f14dc2f44109867e0cf42f440ab81060914173816080fb088c055807d1856031474b407d844602ac03e8ce101823a5a03ec07d021202ac09e8e81039a28b2055c223026e03146ea8223026e02f40628d0100fa0c8409b8109044602ac03e81cf03aa0c4480b8e08862328240bf82e703de1a847e9867b202e049c6ae42c7864a189a09bc223021201f409b8bf50d0e32dc0608dd4826f01f419081370212088c0558131023a22aa09bc10902fe01f411180ab06220b1c09b81250c5611540608efa826f05fc1e981370d421bac0f542c798ae0b1c5e7445582fe034422a462b99f6)) (q (ReplayFast.packedGroup 6 0x3d2669c035004206ca655c18103891a7634e858698b7179c1624be98c9201e259ac06102092c7e1a78b1a829f03940a749218c4a18840fb823491bf060c0d8488788b213f2069c0c1084e034a1eac32f07f60f52414c31906023d02411c18911bd207e6b781d31b4d1ef621b87bb89ee146a1f1c5930a660f8c2c245af8b5e207c0cd88228b5f065c0cc88288b5b16b405c85ae8f3f0944358479d80be027a3afc081019e05b47d14067810201bc24681711fba30aa026c073163e019c026875f07560ea46d2475f80e601c45f483a717cd1d7628484868d4717442e584b68c7f0e8463c406780ce01360a0804c8c6f13dc0ad4549835a153a25fcfcb205e2cd2112c07f010a334a0bdc4690bd1019e58f806707560ea402680751cee0c9c0e98ebe80cf2c7c03384910fca01dc03984af0a1a3652033c04d163e1eec065807118ee108c03a8071183e019c193831f187a316c11e80c7055a05cc31f82d70eb9013658f87bb073e01cc038801d00561a8c5ee80cb110e312c1d08423188a36540ba8493097e30cc0bd8047009a2ed41128c0082f715243af80710d460e7c3dd807317ba032c4438c4b163e108c1d08c451b2a05d424984bf1866248433b80751826290c3ce80670f3e339c3de8c0102f618dc1988c49080a0b1a3cfc07100e62f7403a8c130642132415f8c43055a1e7a2a4c0710d460e7c3dd807317ba032c4438c4b163e108c1d08c451b2a05d424984bf1866290c3ce802d003a0dd41bb84790a920b1a3afc6a300e22c7c62583a1188a01fc3af8bb507f236f225fc07100e62f7403a8c13005a007411e80c715f212fc3af83f906e924863518071163e1eec0398bdd019635ac6ca46a3963e0ea4038879d073e01dc03a801d0056221c4908b631c92073c0e98e0b1d4a1ef42a68479036232ac3514dcd9de63b9c2b78e869b0f01cc0a24d6b82ea124c0854b1f9ad601dc0398d8500ea39146c38b1f061a0ab415f87a2963f01dc58f4d879b0e01dc6b5807503a639126e1c0e9028935ae6c38077064e05046b58ebb07663ae26b5c1411ad6361a6dec01d014136ce55383749ad7074c6b54dab8a0e10626d3c1cf1bf1361e03b8071188e0b8c4044d47808e058c07946858cde1a1215dc04f057535062f184868da3144c368867e8c87190c22347bb8f7605046a04d438e061aec14a47bb9a821eec09a8d348f771eec0388d410752350a3ddcd4100ee1eea6a1c135179535066d380771b0e351c6a183b31a81351e1d583a91a8d361e03b80711b0e2f326d3c133110f01dc4438da707560ea47744da79dba366e1d98eda966f181459b488780ee01c46238c4d074e312a3d6c8870f59366663983ff1779365605b88089ad701dc03a8e691ad6399a6c3cbd3074e2f426bbc6e11f9e3cec7ed800f0215349635b869b03c134862f185d709652cce2848a7e92433b6c3e3c3a51da91ef6016801d12411eee09a8d30844b153411281b08f370f942c2478386620f523b3c16d16651d8e0ce85428ec316642c783f08ebf01c403f80850ec22ed42048c48897f2be42648762870b363c62340b785c612fc26a80b7026a12fa0dec5230a7502de25f84d7016e12fc3df84cf00ee01d403887e50ff20e046988d1903aa2f3205bc4bf1a4a135c26781bd03aa1efc0138d210bd602dc03b8075005a00741d483af1cd6396c28b837906ea339c283854d058e35da0dec4bf1a4a01046c38073099e135c69080c500ee019c6ca8edf1b1a0ea4065875f0f7601e43de87670f8e19241c280ef0c661e0c0de8b5d0f35365605b851c9b1f0ea41d78ed09b0f12fc26780b700ea14747264d25897e135c25f85eb1a4a1eec267876701de1e0c5ae830705c20a842f0867b1a6602dc03a8071003a30845f7851702c62ec4050809f0a0e08a2692c4bf016e01c42678d250a3a313a692cd25016e01d4038802d003a14746108c6706f215340e68c0c9a53141c53d4d259a4202dc03b8071074214746374ce7805a00742a483788fd7167c31344bf9a5212fc03a807118fa39ec0ea8eef05b634ca25fc4bf05be34945a48b5d00ee01d403980711a661fac6108e6b1ae207742488e3d0f3e0c84154876c96bb180c16a8ce68fd701d46928e4c897f1fac1658d251a4201dc03a807300e200a400e8f6d028a04142358d331ad630847358d71018a108c25f47eb80ee01d40398f6d16ba0b8c6928e4d1dbe363424887ea921b0cb448644bf892212fc386814a9aef01dc03a8071183235be6ef81d91c6935ae03b807500e20e9c1d98c189abb1efc25d87e49a570a3c5c3853a9a4334ac6908d289aa3072c0e78c3c955b2ab45674d299aa202dc03b80730a3a34a428d4d5384e2066c2918acf0bfa3e7a6a8c0b70c021472695cd211e2201cc6958da69a7b1b5c1a84d338f4606ec3fc4d2b80ee34ac2488f0a9a5701cc6908077095e1f923f5c7eb03761e7a694c45f0965349605b8b490a39348630580b700ea01c4267851d1dd631e40ea8e789a370c0c3134d0996e63e12683c1d3039e37ca680caab0535339e03a807304ee0b1266fc381069a396a655c01d005606cc18581b092ff187c4bf414b8c9e1b841d4814a994f18140844c39860a0be215dc0c102e2058c26e896b05760542615c32d07460e1a344c43d072d196620484f5866a0fba0a8c0cd02c6054a0a7c4f51ef9) (ReplayFast.packedGroup 6 0x189a316c62d109e18b437d8da71ce21ddc4ef81e30796276c528873f0d5e224c0ce8215012a26ca3bbc8d50c5b1bec6d38e7103c60f2c316885f10b6294439c871f10961dbe2d78b1e8c5b1bec6d38e711b7a1dbc0f183cb020a39fc0778e810c5a27141a788a3033a02543bb4e8181de078c1e58e8109e239d43168a510e721ad438f8e891d1b066c58f4e89923e22440ce8e8784e20a4a316c08d13821fd444f8095193a18b43148c91193e0c5484f4e8183c622b474085d114a213f439f81470d26059a740c3010c26252445688a7139a02545304e7f91da0f2c4748a510e7a1bbc468834f0806025443a4e75860239ce13f831305f1369e01a80371b4d39c66de8e71007215261a183350a9139c61f88f370322060c2a78a0b8ab60dd237dc3050df6282c7324e6f970e0a4a6a3c7290e561aec3808d47052539961358e5d845e395e1198ddf80ba02826a3c5c708e52b66380847494d72c7c3eb8402941709ac6968ad8930f066c5674229867610d41f84221844208a437dc2210a0e1b1c2f686fa84530c14309826b045e08cc696840b0452254c2e9803702b60bf237dc50707be0c14309808d1e7a09ac2e9822f04660bdc04e8315017600ac0d946c78c2629aa1c5c335071515de39c871f0fd90e2e26a8480844308842bb89e10aee0e2c0f183cb0df623f443689870d8e282a37dc38b0aee078c1e588ef14361bec2ae8dde8df72844528873f0d9225d443089ff029a294a2bbc38b1be6295a1c5c38b1a8e27821c5c1e31a8e23bc50f8a1b079627fc430844f01de15dc23884b91eda2504138838b142d15de37f86fb0e663d742bb8e538c52137a716c0250365385608e84ae9c13045c6ca4a4d8c0212b21c5c5270bea0e2a363c14d149a1b1c5294dfd88e637ee38087289be710e412d8df29bf310e452b4df3840e00e44a94df181ba056a6f0c057046d377e6e889ff142e21844d5844f0a4e17d42bd80ef1bb71ce437e872508e611c41d185529bab14446ea44cb8c02132c2564dd587023c326e9c6b5052926c62d289b09ba3169450b4da58976236a3d3c5f50b4a1e9a6b7c0c70c69351e0f8826b1a5a254c016826b1a5a023405d4d2d887216fa1c5c38b0af5341e1c085528af7149c2d2857a996f0d347a642218442141c27e85070c22174479e4c0786de2cde0d4854e965b34b469c862f1a6d15e6138838b8e221ce2110c2210a0e18445968c07011a0f7c1c585070796351c0f181470d56330c683841d068e2cdc50e8a110a4a15e439c871f03362c6a59bccb7166d351e30885071a8717ac79e4d07918223a447685250af21cfc36482ed04de09d445b82c90c0623c2596c5070c220c1431383df011a2cb42f5880899f73d6414a4ce59a8611d259bc26b166d330e0c48257040d2cde1848b36996f00840ac4c078bda3cf25cbc0d702092cde11b81830365088628383df04412cb60f880ba871709641c58b2c844308843088b370bda189a59bc2210436184431385eb0ac62b6643485be800b08fc00240ab82de02aa07ac04f01e9019e217806692ff186c4bf414b818a052a569c4c9166d02d606280b495a303346a34ac983aa341a563c171180d20662f7881892d703044b54ac584a602ea343c1730d0d139622884e492df03044b74751848a1d423a6c5a30e991d2e214874a8e8701bc3a14741807e1d021eac42107a91f262ca87c894e70b8c5bc4731860e2b22013c0270e61205e040860f0c2202145698f4315a2020c5639021158a425c40b8ad8915309e46b7480f8b2229ca3eac30b172d1f460298f248f6b0b8c5a2477f84ae22a23bece951d1e0e9461647738b361664052476f9b7a028a353c05d01450896112858f0b22203c3b985950efe067403f80830efe085435686910edd08963b98081010a01fc041822519ca1a9c6818ce1196e1df43e8877f0faa1b1451b87b505ea18b467d47d180fe020c0428ce10b3e087c407819b19851df667286a700fe02142cd85970ee61df40d78cc28efb165c2cd877c8d4f1dcc3e886a70efe1f54347876f8ede020403f81688d4f1a9c672807f01061dcc3e88597035e1df465e46a78ee61f4435383f91b4a36f601180251b4f080405c83f09b4b1dcc3e888230b2e339435383f900fe369c05c825b07e200e419d81b51b49369e41185970d4e0fe403f82010072060c1f88439086a36963be8cc1198e205c65d4ce58ee61a9c1fc87d10149299e27e85e71e811df60cd81970ef928de040808314a508963b98a37044a1a9c3e883f900fe020c04280a519c108963b987d1104628dc402859714ce16f40d7807f010a330c11281cb19c932e621f8cb584b602ea533c6a707f2029251bc7730d4e1f441fc808100fe020c21b83f107e600e4012833b09ee28dc0518cb0946f020403f88230402096c0518cb9196a32bc40bc5510ff51f5603f80830d4a065c10a47d38876126c51b47d18b3620123bbc21508061abc37846cb83020722353c6a70b2e16743ea46a78d4e1f442cc880e8d4f01fc0418da50d4e16642c988170efe1b2c0ce8a670e7d1a9e6d2807f01061f543bb858f033a1f4c10a86a70d9536962cd85a10fa91e3e13f82c08f1b188424085d90c191dce3b9878e8f13131424047738b361dcc2cb87890b1e1e3436587390e3e2e0a6cac4cd095d35be18182f699cf09440e340f588da))) (q (q (ReplayFast.packedGroup 6 0x88420185ef0a0a22444564403844214142f788ad0b32116427e8147079627242018e7f1431100e39f873d0d261bbc20145af8a0a11642408aa7066a1526031837688070254201816b068e03a424343438e721c942aa4221868608844ef44cb8b2e1522110c5af0ab208841a187450796224c4ed819d1ba50886265859904411d161a188d4899716bc1a184cb07960fcc1fa84390072009419a85590abe15e40da8745087215e42ac83cb0f4e279444a8995136a06741a5878e8f4f39fc39c871f0ee7276c5ab88928e8b235c46788d9118e39fc1a585768de3165c1f983f50872295c2a445af8686278a2bcc59b14ad11be1a6881108de1ca22b9c44d13dd0d0e1a1859b099616641f980b907ea00e40128597036a0cd421c8f430b5e15cc4768a0f138a39c41a788a3142a07240ce8ddd1c3a154470c457389960d0c2cc83f507e610e42d7859b017200e410080250b2e06d419a877307961bc42bc8e710abe15cc0ce8745069e1e3e70e86291c351d164e1898d0b4a0d3470e457993f62834738844f0a4e17d473f857912751bc6378872111d221d44688a67069e2c7c748820f19fd16be50e83430b36132c2cc83f301720fd401c82010b2e23c456b8a131392229450089430a4a0d3c0ce844f04e217e47cf8b1a868716bc1a1885e8e2b0d3c1a689908b5f1c541a183cb0e8a08842ac85ae8edf0b3414645af90b616bc53547458e2a17ac265850b11591bc638e86f08e2b0d0c43146ed80ca0de21a1c3430dda1c541a187451ce2283c47680ef114624fc0ce827105261adc3938b5714291d1650e834389960f2c1a180ef0e8a15642ad8a19140226b429385a50bea39fc2278dda8e8b132c38a834301de0f2c3b78e710ae61d14292819d1d020d343c7844f0abe24544d382710f4d1e3e2af89a08e8b065c4134573913a21f444f844f04e217e429287450e221ccc3898e530ae51dbe4528a13033a149450c878f0a791c5626582211bf20fca1a1c4cb0ede088441586130796168c21c895306820d0c2a488e90a4a15cc39c873d0e2a23c42f58e71116e238c2fc844f09be1c44288826f11b626ce30085e8905716fc4158539035e23c47388ce710ea23ac53388b7033206ec6f4482b91e21f5e2ac88e88edf132c04683f307ea02e421c8d2d006e056c52b830106423d6a378ce7f11d5132e37889df0de2213c3b784cb0de20f2c4158525137606744d980950fae0d2c4f1855f132526ce2cc89b29377166c449482b8b2e276a3b7c8d50de3132c1e586f110be166431088ed0ede20ac4dd89c49057165c507476f8b36228a378c3cb0ede20ac4e086f1033a0d3c7408a6a8de3132c2cb885b13821dbc41584cb0c420f2c04a86f106922e942cb855f1349209e49d882714192e962cb8a129383132c2cc884b0ede132c2cc8597079603bc4e085990b363a347388ba4904f09c44138e7e974b270c7448ba51cfd3a362cc89c89d0303bc6a38b1a95b32b64394482b899620ac3b748918b362292415c82b1122166c1e58e8d0e421c7473f88a09ce309fc56b83130c060b6441182c0912316642cd88909057165c2cd889e8edf0f2c2658e8f0b2e166c7408e931ce220ac73f87390e3e1dba749c59911a13a3e265859b10e93a062cb88e896ab11345aa46fb8a4e169468344cb8df6132c28386131d02278a6e9c5250a7a1e3c4ee4dbd84e20a3266dcb8705291bee26585070df617b445646fb8996141c37d86fd10c529ae292853d10ba1e3e390871d1cfd1bee26585070df61bf450e46fb8df6132c535850719b61e3c6de819d0a0e1bf429280ef1d26250a3c7c0ef079636f40ce88ad15ae0c4c2e581e3104629443c787390596374a6dec6fd1149336e28386fd142529ae2838613060225244784a678b4a23aa3ebc4030fae15024ddc34f012a1bc2413c7390d6a0a4a316c4030fae1fb2265c4cb109e132c4ef84cb0c5a20862ac89e28c5b132c37d83cb11aa276c2928893033a26cc04a862d0d521ce410b857304c6168c2df462d8e3e14f2265c4cb10be132c316855910c518b637d84cb104e0f2c410884b10b614940ce834f163e1c8438e85730c5206bc70d83730abe218a265c4cb0c5a1bb62ac8a1c8c5b1bec31684cb11da03bc1e589c51146025456b8a0f033a0d3c20186ed127e1ad4743463d889a11c2265c62d0df6132c2a483f1087202942ac8d2d15ae339c4e488a5012a250c50c85a50376336a265cdbd01de18b411486fb0796299c747862509da13c47a0826f04fe132c04a8a6b12760b3414786b70e6639fc50644cb9392270448f8e890a4a06742fc86b70d6618f4393844d163626ec1a684cb13193a3e6de8a67079603bc3098e8f012a29ac180894914253a3e31686131d1e14940ce8ad7060225244928e9384e22e2c1494e8f8c263a044e64a678df618b46de80ef1122299c31284f11e8209bc13f889f10fa0b3414786b70e4e3a32533c6fb0c5a36f4077861315ae0c044a4888114ce09c40a382cd051e1ae434881669d030c044a446fd8bd622b2378c0ef08061bb437886fd0d2611cc534844b028e13f2535c19d069e29aa4d7c55f135d36f66de855911e1152601c80250a9139fe29385a50ae536f637d83cb11d22344292834f10ea02546de4e71869e025420186ed0e3e066458f4dbd88061bb438f853a9b4f098c2df47778ba2) (ReplayFast.packedGroup 6 0x3ede01f80969f6b033c0854fad831e07fa7d5c2f5044513d621b84f49f53136c0ad4fa5831e230a688c249048a3442331cf9b0cc53e8e01f80789aab00846aa4e6f810602046584d55806e0dda3b1ce6f0ec532966ab82a71aa9328665082a719493e7e715856f1cb11b6636c865c9f3310d419d839c9f2706bc31d827705a20c1c030829c8f7f16443df46cf8b361b3a51dc3e514753e4612f81c69f1303bc5c2464180ca19040da4f83884211127bfce8f007603dc14e4f2186060a7a66fc2d304ee3c8466f4f0f8202134c2424ecb886e0fba6dfc5e70bb612c26ddc317065135c669685a90b09357631284828b630c1c16885b09a97149439387331efe14f2694c6111a5134ce0328a9899bf0b4c54a4b5d885610942198f0e955b031c2224a979ee60712443c175091e3b32404c423092230aa401c42906620e1a101c20303fe06442c247f981ba18da336c0410cd91fd618d8626822305d408847e5865a0e8c23683508fbb36ec6a584931b7d1efe29685868f4714144434787855a3b2a363c19b155914363278078816f1b8479d810a809b16041f8402d85520a9c6b8402b959a155a00ec80310120074026855f0f7d0076404880300ee01d401587a3059a1e1c2af87b50f7e1f9400e85db0e621fe469987dd070235743048e68803b202401587b50fca200c2af87bf00ee01d4016801d14e615643ee83790ff234cc66f87f480570b2c40480b70a1a200c03b807500e600b400e802b16ba15647b686030f0e06cc3fa855f058a066c3df85e7152e13543f287dd06f20d3436347238e461cdc5678f7f960e06540f1822e94bb0c1452e4f799a82153a52fc59514bd3dde1a383c89eeb06cc0d88f7186163d9e13b8efb85a60a720a5c4230295301e2d08c069be716046f94a778b3a29da6bbc3031df52af62828abc882f01ac6bb4415882e188420a4f65875e011403c476781021d9a7b0c0571ed1099e13380ba9eb70c2c3134f5980c60dd27a9c11b04fa0a727a8c237046a099c103441b810e023420d4f49811202342804119823212cc74d84b09e7f04641624f3d82260b1279cc5d90bb6039a002c0bf00093cce227847288bb116422e8f7c9e631d145004f2b88c20d12793c11501cd3c8e0d68f2183023a2278fc5ab1e1a16fa78cc1e504253c5603081ac84cb1e6413286949e230dac20e4ef386be116c2434ee783063b9a6f6c08901163d02108ce7d1bda084466e4e859d0a3a9c1068cf29533023477948158c22371c22f88148f6f2a643db4f0d849e09542c34f0b849e07fa132c1b704ca08343cb496b809625aa77ec18304093bee13c829c947b00d451e4ef3866a00ea773c0b903fd3b960dd89dc9db3042c00786e69d9b032c0854ec784d608da760c259040d3aee4f1844f14013ae613085789d6f414c048434186820fba758cc4d1d4e074c7254a95822e3a2454a8ead84ba1ac274ec8cf0a013a6e21d83969d33124c3b34e7b8a5a165c407858b03063a426e9cc7d1d82074c73d49d998763acc1d28eb88ae7374c2b989d8921b15444864e97808201e2564c3331d1d036e06d8c01159237620efc19703bd3a560cb8f1c9d270b1407085e89d23162c2d581fe9d1f09ec13e803a9b8f0a046e340db9d1e036a6e3c283007502d67748ee51c963b2c76e8c4d1de2371c125855102de02d24c2c0fb053e09ec01d4981930a16944c04e8f83b2072c6094e8d8c0a118c14185e89d1318147b84e81822e0afa729c5e705812a6654c84d89c47046c0a24e1d939e14444eb4e1b93c227dc25d89aa81b738c45648c3281b3036406d85e89c3309cc1388908815705fc0554df9837628626d0c315017536766d08be1075236726f4c333073129ae53582169bbb17dc2fc89309bb7182c6c14dd3889e11444ea4d5b83063d9a67fc35b090d331e01c81b0998b131453f4b1f8796137a56cc34f15b22c7a2bbc577160d12fe11d84be974b1b641a84b9b96e611ca323c6470e412dd62fb85f9125d2c6e2cc8948960f14942ba4a6b8d5e1caa533c1bb0aa911a601c846894af11cc6fd87ec949b37ec2a14a0f84e2113c5ba49ef93de084a4fec43f0a2d27be0f188a8938b11841c7834487e710dc1f9476f84e2065c3b7499f8bea267a4e1c43707e127061a48f4c82bf057c07847a783061e9a4ddc2d714e92646011803906e9235e1ef8412919f10dc28e48c790be0bda451c9e3135a12ec4fc489d849e09b244ac2f905f6022c42f48918112022c17d485f850a0a1c01d482b810a2c1a413c0b904d91e9e12782008f1f17b45cd46c79c32124c6ad438b866a0fd2110c38b11da1b1c3c783f3087215e4110473f9e0e3c2c1d28c7884431b1c3c783f50682009401c8f430716088426581b513fa28744518a0f0f4e157c0ce89f5142a26a428883811c451b1e11085050c261b1c3c783011292165c41346c787162872201c59b0d8d0e2e201822110561cf41f983f5087200e401b838b0c4a056c2bc873f0bb629ca1c5c82b0442100c39e83f506820e2a415c22108061e3c2ac88278abe13542d747a7898e2932201c8f108061e3c1f984390af2100c3c783f5004a132c01c81b507e6028c21c8a131392218c4528095033a33143148cc68f1f1cf411047458a2227e239fcf4105f20964100473d8bde166439cc50911591c9628889f08ddf179417b440390c6)) (q (ReplayFast.packedGroup 6 0x2d046455065975a3f340ec8c86a0c304f4647505f825604bc5d683ab1935417618e8c90a0b704ac647505987721a22782c3d3090512962528c6507523c12252c3a1074a31da24fd00f13c5126624f84990bd1128e25184a51ee5415e25585e89beb18142584d459bde35141ff8c989bdf10041fd8c969bd737d46f5823f1bdd37d611d82451be9415621e865f00720e72829c491021d2a965528b9ea0a301941bd4735817a1cd2827c05b020941361fd90470ade412e37a8b1707ad41260318104a08f0fec7c15045810e406c11a5043818a0ecc224906300f1410682085eb0be223c2820c5ed0bd6066c50948fb91f6111281fcb41167a08d281ec0c51f7e3d94577503b95f2105c81cc017070d00b6165802d0ed940d62758f6aa063183c2f482f10b1540be0718158a05b114424a499f8bee267a815c2db057d409e02c8f24899f133c28c4405880a13a427a4231811a022c11850238b3a408a3d9c08d010e022c044809519c232c41e7814d0f65408e284836b083540861b28788a037007c01881b2a023021c0458758a00b0234045808916a6140c31085e30b1540061808dec9fe7021c0458233010e007c04580310b3e06cc1164743981e15bc61140b782da033c24980b70e8535065ac808b0112350217dc08b01120c1417d4d4186020bea551c08b01120c0c5514d259a4a0a425ccc59b12912cde07c81150992051244ac50906d6350453b415d846a057411b42fd860a0bf40fa88c685fb00ec0ab8894850f14b401b81f9050e297c18882fd0872055c1f749e98116023418848fd8b3e0dc459b486d83f20c143cac0a104691e4e29881a114ed1e164418d7700c23fca3b4c7690bd617bc3c289e901de21b23c2c5eb0be223f23b4c7850f2a1da4165861f0bd6186c2f885bf20021e4c1948261130602ec21e8b98a0033ffc07785eb10c53fe604480ba9733172c2e88f96971b174c30f861b0116021c6f682330a412d665b0852094ab032c0ba810a92ff04a4161476986421da416582c90bda172c2e985f112fe04a452a828b15f6334c08d8b0d967a0b02552c3a9171929562f585f111c125fe2f585f111c2174c16585cb058617ac16689308ed30c8416585d314ea0b2c16485cb0ba225fc3b48041132e2e7c7fc80c514aa0e7c03c86490db62a7c2568b8d154a10dc4018b9894ab17b42f585f10ad609ac0d781db15f51da63b489978bda17ac26685668ed325fc2f685cb0bd6174452c8ff9024a12cc258843b07823d5c2b542c98f0a1da41648997022e2952552c5ed0bd62a947ab8562954b17b430f85eb0c360ca44c185bf0ac52a7e2f685cf0c3e17ac30d83910ac602ec7ab8f1f065243642df499789720b2c4cb8a558bd617c4513d01311e125fe2e9861f0062022c00f80871bda25fc29049978b96174425884b3087618742e98a75062e02ec7a48f7a85931da425c80e90b9617445ac89970592051480d83c108da12cc513476989721da2164c327132e2d6425c85cb0ba20b243c28a47872212ca164c2c90f09290627b8516944f17bc4e742c9827a265c8008b59097217b42e585eb0c36174425983b90ac616fc1649005145e11b45138a47200619fc38784bc944f295430e85eb0bde186c1308a41144e107420089b6859317ac2f68b590ac6186c2df90010082407c03c86490cea2a9458682a305920ac45ca81d3153d0b262e585d305922cee12f8b90961b3e4418f901116192a965529003063e2cea80fc0c501862d2a808c6490cea400c54f81d315492c3659d81d31619265e4cb9001873e2d7a5cac0cb02192d6609381252042049c0928a4300822d8c06280790c9e1c345ac846d09792d7e2f685eb0acd2d660938125148601045b180c500f2194437c86490db601cc25c85ef16b24034811811716d62d7c800901113252d7e5b185cf0b96186c2e88b5b095a108c5ca8803088a2d7c1fc89c3086e407a811cb630bde17ac451839f20022d6c2118448a043290c1d98b62a03f3c7c05d501d881228ca80dc145078a2d6280cc8e9033221d24adc06512b60de244fc19b032e227a80ac31904c216fc50f5013859a250a808c5eb0be2403e47880ef10c50e361c68802a01b17ac50f500b8db61b52804c0ef11a52e56401832b066a0e1c2118b94a00b0ee4525500382e63b32800c3b916b13fde0628f64801b058c00647699ff21da24cbc5eb0bde17c47fb89969fff17ac2f789e29ff7218c07789e28fc703bc47447958bd617bc2f887950fc53fe62e585d100e601dc2594ff7919a03bc42347e586e6292a3edc04f0fc91e162f785f110a2236c07789ce8ed317bc2f887db0ed203bc3c24b8f8922123c5c742ed84e607941764ff383f207f40d84a678bfa299a7f8c19b059a09c45ce4fef84ba3e3c0e4818b0fbd3fb624d8858800f09740034e1f98120eac70f4feb80b6028a7f2c27b05353ad61d78eb49fc714241b58480855f06ec13a82ae97c701a45f14fdf848e090c11d8e3e97c701ac0378be29fbb115c7ebc605022e12ca7eac5ef0c2214143134fd18c4218941194a6f88ae29ba323c44f0a4a0d3c29d83cf0c8d1e2622b87889ca717647294fc984b6081a7e3c50909113f161a5853a91ef0094792487f832e066447b486f90de22e40cb887e90df066c0cc886e9f7f010c03c4d7f838e1ac415b8f729af735fc5ed83ab1af5) (ReplayFast.packedGroup 6 0x2b683680dd193e005464480091906000c64a826119220ab483780ac81bb04ac00a8c8901ba41cc64640dd8012320c00a8c8920d203720dfc2ad20b9037600180dd1929005601a801520da1e7c6464015837e00d400a80ac837f000c64a8029005e107c218907f193d037621880ad8012320c040816d019208f47c34003993200dc06e8397073e00246419083037e32740868bad000602b40b68c850772324c7b286510df211141fc8bab1a89000e01b80dd073a00240868bad2106122c64180c90216000c79d84270c9e327c7b29059192506fe8418009190605d42128fcb000700dc06e8397073e0e742458009190608f4064810b15f23cec001850c81bb0024641823d0192107c21d8435193a325c64c8175010a420c57c8c9921060024641806b083e10ec64e8175047a10d464b80850dce192401b848b091e0e6464d83b7077e324c7b28bac815741b47b28383192500667fa801585460712004c009002a327c12a8c8d04be32240e981d120b62eb200ac009003232341288c8900da005406e8c85010208f40558f4502564092055c0dd190a002400c8c8d04a632441278c8b05ce0944644817f002a02e411e80c9006e3fa47d981ef02aa15b42b784db12a6325a00cd073191204345d6803520ed005600480b901ba3214014802f02de32440868ac504ba2eb464681d3191100260048c91161e32248398ffc80132c3c644806d01ba321404080df047a032401a830d02de002409581bf1f72005420f843d087e10e43348c95193a325c1e884dd158e0cc4173801907b500560df8fb9001204ac06e8c8502de0c345878c8901c2037c0648037006a10ac25580ab192e15f41008f2f1916136c00a40ab806e00242558389192a04ac06e8c85010208f40b78b0f191201b406f80e1085619a41e883310b6e01b45318a610ada0f6c26d84a90bd215fc05544a98952147a255c009025603746428081047a05bc5878c8900da00dc06f80e1085619a41e881bf1f720c34064803514c6298464e8667192e137456382e7191608042bf856d0bd20f6c1988c95095623da333cc850afa169e4a983f10a0e13f22bec06d0ada1604055c0ab191510ae5318a610b4e3274217842b192a325c47b857d20ad169e1c4906f19290e2625388f6837f04ac06e8c8502de2c3c644806d010208f42d38def193a32642118421192a325c2538f9880130024095d083193100662b682011915002664f8115001218bc64e4009961e322403680dd190a020411e816f1e8a3f6c7e786671f3a00dc5148c950aa2002464782a7037e07340ea8019190e2eb41c4839f03cd00265878c890aa201b406e8c85010208f40b78fdb0c9a3f3c095905f00122eb27a2c0df01ba10cc218842d193a325464b8f451f3108061038c3904012c3e0898b0e847b08f411c8b31806a1ac2587c035039108f6644823d191a092483d457d887215f45984b0187f212d237ac077073e420c0ba817102ee320c6428c9101123d9432886f91f4e10d45628c8d024e0774647449980d210948419084831b1bd45318a61094632740c5818d0932326c64f81891916091c0418427210600e40118b0f072e0e0c1cf83c119262eb4034904b1602117c7b984ab190605d4842504b884e325c6a28fa70ade0cbc8254b0f993e322c21a8391192e16342b78b0f1e4a2eb2587c3b313511bd601c839d1f3223dc1cc841f192e327c37a8c890312322c2b783c107722eb46498b0f065e412c3a746f5883e0f041dc8bad19262c3c197874f0dea073c58b8c8707ae060c2b78c8aa0d30aac1569068a10f109c1268fda9f4f420c64b8d451f05082e105817720f5082e1d49083086201bc12380830b4e19a479d86e31f4e15446448ce70546082c6418493207204427d3c083048e10c403790831f4d105e20b8386a10b3f6c3268f64a10703147e550818b0216da004c07900120e224f6c3a113d9414e0c782069f9704345d64def884a3262615c21904d92bb615181c891ef10f41ce467f8922050464d420b84a22cf40e38aad190d043647b8c95021a420464f8c9104163234193862b04aa281c647813f1926326c5768c89054e0494641849102e6414c33f86e31856107c6f74aed861216ec673903f1eda167c2b148f787823f2c64488f715d94206190820b19193ff61908c8c9f973f2c159469784c21a2421e8033017500561738154802305cc03582ad001e3f6c7fa8ffd002a06fa007c00f00221a5a838d073191141a682e8c8ea0c30c746474fcb80ae321c0e690609db31bdc3798fd31db12bb61e08aed072d37be2dd85b495ff01c405d4af5810609147ed4aad83b6073c64782b5191124de19c8af48417082c8388c888417043464f825f1f9a321c09e81d7191d0436834812519064204646813d191e41cc644813f19360904218862b19260e8c61586dd0dc23f3c7f48f3b0dee043415182a910923244645825d1f1e07246438179041624dc7e5410d80e204340878aff02e605d40448c91193a097405d8c99086e37bc5565081a0d210c43158c93027e326c61586e11e7604f46479081055241ea840c10f02e641ee1908c90a0d341a4248907aa0ff097c05d507d87520e9c5d6907b827e326a83bc1dd038a0ad464750758776409a839c1d3175a41c60e89060a0df108c64c506d818e3262835c071160541a60928c82a0cf))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a140ad80370731318e235847919fa318c77b83a51b9e056c01b83991df11a166e5868519f131ae6ef8c6b03b631b2641cd3b13420ebc69f4c6d9c2626841d78e1698d73b0c4d083af1d911b463688ecc98c705c43424c5f8b0a162c21e8cb495a306bc0d981831fa11a160a8868515a1316e0308f68985705b47da4bad841a3eda00ac0d700292eae27b8f2e894b176462d4389871212941d583a70746318a1c4c38917560ec41d68c6a97573bfc1d98c5e87130e247804385870a3b6a5d3c25d038d2d1608082b68bff17fc1c085230376155a157c5fd055d2cc61de86889637166c1358a611d8d2c3e07f836709092c362918a6687130e2478443bf86120efa57fc0ef02cd289629e8b87156d288e51185a514491a1e343903303d92bd62938ba68b6b162c2c2825b0b692bb62848480959328f459a4ac79092071c12e82f6956f09cc1494aad99b62b3a555c2c3058a09740724a9d860e0b7c14d85db0c1929d6189827f14e900462c8801094ff045c7c084a31b8e3c8a535ccdf0b611b6602583510db20262531c2db168929860d781b30b3640a2520cdd91c060ab46ab407780ee2b22514cc6307fa31824acc5c91b3d0846047820d0421255e0778ce4926f0b743ef47eb85ba35da3a8c4b5079119e60bf86790ea11e7e2ca8d428f370c242cd8fd48ebf29b40d381ee8e97016c05042d585aa3dba37ac1090731093e3108625049e2aac14f469f88ce119478d467f8be23a3c75b85e88cb3162c11a84390cb119a62c9879a8953066c25482948ccf30cc75283af1d3d16ae01a80210361160e535853c8aff16540fc8305046915f62848b1a8ac306ac014453b8c1e2ada28fc5ab0d3d145e1a7853a8a1b0db43ae44eb860e2a72255c3070b6201847b344a9970e14fa251c06100ae051224cc27705a63a22222c30704ee16c41688b0d0651006604680188857188c19443db8bb2179c16143d18bda1faa1a1ce7f0a4e0d0a1dfc26b06510e2625283af18d90e0e1808158858314b42b042bd88ae3f8a15bc4c914fd095e0778d0908e9093e1af837108fe261211ec6110a0e082e2f88f5a84030d847e341ef8b3e153a0dfc66f01e506362ca81f90b1504ae1f2895682070694081829e822317942eb82c0821f10241c5410d81ae056a055c3071ecd01d62d685b50872162a014c2791e41000e055800320e10056275815a800704345d680ab20da063411c825f193e095c6458c99005232540ec8c8704c6000c213808303ba323c00a860b0ace15a42cb85be8053000c64c818d04ae322c12f8c9f017202ac836810d175a0e0c649837d0256325a001c0ab031a08e412b8c8b1932020c0588029192a000c03a4029821a2eb40888029193901d6649810d175a02ac0ee8c8f031a097c64f839f03b2321c64c8427017201a41968cab056a320c0878fcf070e122c249851d1939000e03a810d175a000c5318a6103b207746438c8f030232ac15b80650a9a256449b418d8156043483240ab815632320bcc24f1855055e4248f8d046904ae21683af065e4132055c0ab191204345d681d5064e323a088c3b9192604345d686f5093102ae64c8b411916044464f824704a22e440558c95021a2eb420f90830416327421b8c97066204345d68b3d190e010c12886b102f2339c5a0806914c6298456b8aad03b6320c647875f1afe053c64241118b76281c184903f0b2a16b2055c25101563262072cf730d6102ae5c8843d031a1ac2014c43b005209445c840298876298c5308c8d00520e7424584a70946320c05586490cea0392087d08304ba095c12f8c911916327c0b98083210d03960e286b1054609740878173192100a60148c9b0766420c01c832b06660cec6498c9708422d0432f8c8b209a327a014c3bd15c9005664d83ab1f7632ac64882b5190612440b9903a802314b42a7400f86664162004c0711b0d000e0018c9520de002464f80151912003c64e8029005e04347968bad03a63232004c111191a03940048c83002a3224095823d000632542a8801120f5044600a907081cb000c64a800919060054644810d175a075433f8c8e803310dc05d40159662095c6458083047a0944646906d0012320c035825d192205cc33483d104be327c05c800f193a00546428003192a006424580dd0a2e325c26d874a80332cc41288c8d20da0024641825d192205cc12b8c8b010608f406480350031037621b8a40801f00d40078c8901ba0974576800f1912037412e8009190605d40018c950926005464280e501c608f4064803514c629840958ff5010602146458c9705ea330c0e48583057a17a206ecc91000632540648009190603740888fd3001e32240ba806b02562bd483340dd801e322415180350389003e0048c83001e0ab40ab8c90801f000c64a80dd193e15440048c8302ea124c11e80c90256003c7fa4157a0e632340048c830556418206ed073191a0024641817500063254249823d019209540958af9002a321401b8035010602146458c9708721604103815712a502b62178e98802b00bc00a8c8d015a00a483681ef0175005606e8c9f002a32240048c8302da02040018c95047a03240178255025607bc57f8bad193207542118c8f037e3e1a0f7c0dd193e0024641816d0102000c64a806b047a107c21c843f0cd2325c64e8c990dc60cc4249907d070d) (ReplayFast.packedGroup 6 0x15bc75141898312238a05fc0bf19e2031c67140bf817e030475247b18d5e3c62279c0950005105e02b87b11e49004e81d8013082d0d06279843706810bfe17f8f7c8f6304c43d8491d860a0bda481c5e105851ec60c08cab00ae3dd475680ab05ae06b41df86e58aba287a33ccf17090d01be196806e886312442478ebc815b0204056406f80de10c47ec466d8a06142a332cc91090918e66ba8d810ade35f2319cf171e1d17262338465007516362e48959195210046d14557966a41242a743b58e4e1b94396853f076a073c2ab42db85b6180c5bc44ed881e28ca273c18d0872297a22ac8f1156e25da17fc15b05fd10ce6e88a1a809b10e4026409b93da28b404d4359811632e2179c48f18550b06179902e847f263c4da834d1395089e48a893d070224b20f6d0950d010646291819b0a7d062628888da830b14cc29a8c9082bf17bc49a415786020bda096c2ab0f61039e4818f28812f01641bd407b8b1e16fa038c147012e096413080710a660fb42c64071828e025c12c82610f7e02e4098813f027a01c4310858f00f614745a48a1e80f713f42ec860d0ac501c612c82610f7e02c409f812500e2184409685870b1213b42f285d70a6a039c306803b00f6159a04bc13f024a04c409e807106420c6c0ab809720d602ec019808d16a64014310851d0b162474690409787d60c6404b85010a06188421f85890b0a17942eb853301ce057c162409787d601c42f1846708ca12940af80970c42162a0afc1890efe3cdc2ca80531bc1055e0388e7502ae057c2ec85e30bce119c232860d191e20a40fe8f3700b201ec02b80110ad5057e1f585010a06188421f85850b7e16242f285d7032214cc073860d1e6e01ec16041578176055c589808d200a2e3431084e70bb617948184157862a02ec58985e71e9104b6130825914ca1fd2061c4271add025e05983eb09fe14044c185e30b190016183800480e7011c05f820d0185001669a8d7702ae1aac6e280cd00e60a247b782a1053a2dac0c2827d000a3a9480b8b291f1a33c47418e49008e058c0bf806d044e025c625812d065600ec0328ed5065a3b6c08d84a10cda3ba2096c0cd0102057a04bcd3502ae35dc3558dc5010203347b782a1053a2dac0028ea5202e33c40b18f8d1c922ca4741817f00da025c13e81850bb6179c039828916c62d9402b81e7190604b419f832b1dd20d640f68ed4812f011c0398209034a3a3c19586390cae025c113c0bd044d001615081571ede00147648f8f1c92074c11340c3819a058c4be4005854234d46bb81570d5637140668081051208fc0b780c3038633c40238163017e0014741877f164e392412d806d1dda03c4335866f03d21b9c522865702a610c4771809909b62c0476d40c3853a0a847b78d7702ae34d45b781a50d5637145b580c3044f049462540c382de08fc0668081051201a402080c300f2192432586e71f4203c409481631dd233c407a8ed51bbe01dc2048edb08523b8a0abcd771a6a36240ab82271d4a0c1c7b782a1053a070c104821d205e18cc7418dc51dd204fc62584330cf232ac72444339d923e3c0e98e48844f055c80b822682af055c113c3070541055e69a8cf1008e36240658d77051210cc104830b053a09f40ac8dc502c6055c75280bf12f9055e6bb843306160a7413e81591b8a3dbc1048d89044e08640ab8e831c920c8433c8ec8886734d467880471b12032c14484331d4a2cf472483211d92115433b8fa101e2058c6e2867b14f110ce69a8cf1008e01fc6c48d77051202fc5d281830efe2c9c461825b1c9208e47648eed02e60ab42198dc502c6032c332890a886734d46c480cb1aee3dac7c3842d086633f25d2ccf11a6a35dc1448e83174a058c6e2815901c629e267eceeb09ee3b8a5d2c20d017e34d40238d89019625f2319c0cb05120174043863300e23f843e888ab0616067c1cf83f91efe0cac1aa8ed5009e03d42368ba50ce518ce25c81071b8507b6040804f01ea19ac0f4863303da05fc72441ed9f1e212476481ed1d052dbe18582a1073e2dbc0f38c4a96df0c2c14e82a1034a3dbc5b58b6f02523ba25b7c3ab07623b6c03b8ed48f3b020c11d8fda8f071e0c5b78802829f053c1e990350905106620c879d082533e62918fc499cb3f8c2f18a768403134c1004abf89a62afa66fc4570992120266dc4570992120465acc8714de327e1998e9a993b115c15b84c9190e32441998480993710e41f749039d363482457c333190d20be457882f01de240a64cc5e515552b0e8178f5502b1095e1a68256848b09241228e2885272dcc149449d893a1aac5614c978bb6174c2f085e720a5037e06f811a992b05642804c938992134c1cc464588a21912648c0f901fe00ea57ac5f515e9323e2c78d70800b05bc002478388521e0a587c4d3161d1e7e307879e93db108c4f6423d8b4208f2646c21d1ab5040e18581029917142467f42659f620992644c0bd1f451b3e13586ce990f13247ee4a8d898a2a3262ac59b18a9321603f8e6e990701c47b04c6d85063a4a635c3091ea1318e2c78e9098af163c78f4c5586123b1a46bc50711ad26fe2cc8d2c93330ccc19e84868d0b142423c868518a62f7c4df8c55092626641d08c58937f12d462b8c5907f626fa342c4791906142423c8c6b134211e42358c63075e0ea46c88ef502ea)) (q (ReplayFast.packedGroup 6 0x386e7768ee30ade3a0a6cdcd9b18960e9c6234d9b8756366a6e8c5e5068937260cc87b099ef17dc37d4979943e0b744bc85ad1ba2386c778497992f233dc4304d3993ee14444ff4cf785ba0c1c2d68dd11cde04d41948905054234e480b867b19ee058c6e44e6f8b5a39bc16e8dd1145a0e6c7708a1713ee0e044d54e6f826a24126c7cd8f0742311272bca2d0a3927d600487b51352277c25d89f4949b0d345268cb692f304d4055496795ca0d123c9ca6d1926206200ec89520460dac284859d083a017400e8793013d25464a889670df625e270bc43d095d29de811889514ee03e407f8a6c9c27178c2424e038b8611ca6e0c08b010e08d233dc67b1b8137be264845715d9299e29385a514cd34d62cd808b208931262829020930b18943118f788e633bcc398837113092eb66248c510ade309a522c0c500f11f561828ded0faa32421b6d0230f260db47f1486d860a1f5614281f5061704347a040fb834e0d9407d42fd833636f20f7cce71f2216fa081cf8f109222a207dc30b01f60bf40f785e502051bbe05e8bac85e30c1437742b985e2291206fc2b901bd196632c8586868716941a1468780d63b62061c2410185033e06786868423098c108445d88ba3c123afc59510d906de0db8fa485fb1f543af42fb85f60bf2463c891118d1e8e69a83f107a61e8a6f0c06306f5373e10687349b9713145424dc78a323bba6e2c3090b36395c3674cfd84f233f46bb4dc3821a1cea160c2c11b830f4c14e4db181fa325a6d0c5c30a8136662698abc9b2321a472e4d899a6a2a9a6c3c4570a0a14048178d089b0309cc1494d7f99060ca2128cb4104a1038607082c288c7118c08c4d7d84ee040477d42518d6209441174d758bda183c2968e8c9ae32d0432f8586948f13345234d6f81de236a08cc6050231356e07b8bfe9ab3132415e4d4f8a5e039a6a2c039004a06c269fc3db01c91c9639289fa8f471e8c21b8d349a77047415f42038406162269ac4590a0a325406b850096370c2458d4d338bde17a430b84829a1317bc30884590bd112263d6826488b7050409482c486b714241b6848309020d6c648436d8a12116c5d48c9106da12225ddc22f177608ca67fc2831e790a4e22680ef052611c2169c30b04ee3dc41698cfd8ea60a6a677c5991a5126864d08511133533ae0b1896e977701740d9498f8376263a345c68b09c52c1e390871d160d19e633c8b0196020ff41fd8cea96033b4c2008cee945328a46cc83fb08022eea33cccf11dc60ffc76a4297852e2c0200ec01d0cf10d6600e835899c700747fc45c9803a1722332c01d0cc907b600e81ec830b00740c24009803a002264ec01d1939316e00e8c5a992300746484c5f803a317a53fc01d14fd1a7e00e869e8ebf00743af4019803a0062127c01d049d19fe00e867e8a3f007428f4697803a1a5a65cc01d21292a7e00e8a9e85fb007417e4a6d803a29b2463c01d118d099e00e8266995300747bf4a99803a2a6240ac01d1029329600e8da0992f00747474985803a2612649c01d1b8d217e00e885e9917007486f4b03803a2c0a562c01d1589260e00e8982990700747ab4753803a1d4a5ffc01d1e3502ee00e80ba8077007401d4ba9803a3c5a5d2c72f14cd1cde39b872e841716841054223844613fa5c6c1dd182d2de62d08d428f632df43d8872a88d300d423442f5803a28ec53883e50b1e0bd44c185888ddf07e4377818c890f0dc45d4848696df028c59c805b090d2d960518b3900ba00424dcc9b905ea28ea4dcc59307ca26e42c44b5394e2178c28383e502563eac27f4b278bd2058600e816096271324553409b8926026a514ca29176d29061d28e5e825b29040968ca51ab12a861968350947316640af47318e620a7a4e5c1db03aa379a4dac1cb147126665e58bf3176a311462482bb189d252e2ca85869273166453d4901812a085a3aec50515410fbe26d83ee8e63179c24346858926004a322c1d117fd18ce2cd820a8ad7076460f42e983ca0ba439040098c661cc42f3830702020b74275856b0012121a2b5c0650a9a0cfa004c2dd1202040400483071ede1cc419085db14e6188480a40098c66002426484d30972040439885e71396176c539827d0bca0c1c16e8f6f136a13ac48083290382079c2b58f0b1a66121c3ae86210a0a3df40948a070b0e1a1418786448d0b141428c84b90d0a191611386448d0b14143b689390d0a14440a688508ad7040427587310bce176c539800909a615ac319827d0bca252c2b3854d068a3c6a4a5c0090992134c25c81010e62179c4e585db14e609f42f285e1060e0b747b789b509d624042f7837f1926322c4cc86210a0a1a045328f7d0a3207040f381290c8a16cc18789390eda137434249399b8236c41558d4e8c8b37747988931124a24e4322894a8c671cc42ed8a730012134c08084eb034e159a2b5c00909a61cc42ed8a73060e040416e8f6f120214843ea8b610ad5002639885e7060e040416e8f6f090a00243198b6b0c560512319c10109d61cc42f3848500ca0b7413e85db14e60c1c4da863300760d7c2b34b0180ca0cfa532c5850b16096c7d64a4584b2325a516c0b90631272e16e89010e62176c53989768c672c3c7bf83570c6526d613d8730876b148c1da405580aa3c924bec89f2031256642b851110a124d6145818891c7) (ReplayFast.packedGroup 6 0x16fc2cc87611386107c156809b813607747218ccd1c5239242008dce8137305c5d88c21183a30645ec8c0f041a026a156ce391c6630446658d611c4e38f4062840100fe3f7c0ba8642849b1d0c40081dd1c8633347148e4707fe373a122c4b9071103461d883ab1da101ce18382dd065212e455985db05c204742eb85d915ba15645b0859b0ea601cc05c8d2d01a2078c2bc85a316560d641a283470aee26946cd806703a212e46bd8431055624ba033c067183a0e9c60c406787560ecc733402d860e12e455985db05c2018416e8add178206542ac826304d616ec80b832103622f5446f811d1a8235fc454803907a60e646428389081600b4124862f048a10dc518871d055a360c6508d8d1a9a361403380bd17b9091620a8e1b1602263a016c4b90712107c0168e41199a358c6098e45048a02f42488173002500b625c8389083e18e42d98437146200b41268c6909e1093634282a9194235243f88d671ad202f412680668d0b38ac72c82470d0918e67cf82a90fe215bc6af400d832a02b42ac82dd060e003456e8ab31782176c170806106d206c45ea88df023a00e41cc8639059f3ac41678c1f03ba38ea35fca41183d18e61318321071222a420582a78c720a9c3c38d8a854f0aac1538d968c732b5472a4369860e2acc2ed82e10bae176416e8add17821564104826b16c2166c1df875300e602e469680d1191a15e4595834506e60fe41b48c1f19ae069439a43699d620b3e0e881d51879069660f8e69075239da068ce5d177220a2039cb61197215e2006c0ad0ab20b7418382890c1205e42d58bd1178204d448282e1067e3bf42f38297004a01741cc800d065204a40ac8e57063228b42d382610a0603444d08dcd034a347c71e8db519b201cc71740d181a21eac16781d317962fcc613807317690b3e7508e9f074a30ca068c0d1034b0744472863905560b3c35f867512161f745ca40d18e86077471983a51c69003605683070ab205e416e8135067e00941cc805d007a0b8414b85e1120a3bf43048bd116b22f042d581950512098c2de85bb064229ec6bf841f025205640d280d10816003400283690f8e3b3c6748ec518863b0c05e890c8f8f0da41568ddb17ba32846758d4c8e3b3b3c6748ec518863b0c05e855100dd0da67218ccd182633ac6d7400d8c5e0da421b85b31f3e0aa46508d490fe2357c0068d6c86d3107c22083cb06d118be15582a703aa2f7a1b4c369135e2dd41a14369805a28c45be83690e421c74528824709e218bc342cccf1aca394405e86848edb00b43b68d8d055a3932205c87b122e1ec447f40d184ca0e1412480cf099e10dc46b877d18c228a406885a5047d0926121824b04923a2a0d2c40b0f8e264c0d2844d133a2b644c547c78a0e133c4d08d37005a2452205c265070a102c06784370efa31843e383a11799102e688824304963a2a0d2c471133e1bfc39386a50e5a2df44a88f19111d05e616e80ad060e09ac5b0819f034a166c1df813519520b842f385e10bca0ae45cc8dc502f208cc205857916560d125fbc2dd0dcf0c1c4bc42658dce09925facf5302892fb60d3856497ab331c1bc4bd185ba02ac13b8f9302460b125e0cf8d1f1e0ca2056c0ad1435290673083a51cd125e60f389788f4f3a146c58eef19e63b74774809b1dad086610c87a692f304c415040ad943e25e41658a4101592ee611e810c94830c1c0f38c72936307740ed81d51bad19ee6028c090742300a132c265183902b61838979059602b4338c2a108b704d454e436986d22df2132cc1707423062105c671188215bc612417986e6082c2078fd0815b15940d581a3034e25e4165830704ca405c59e8a410642116c0bc8a0704da22a405880b9047219ec4d8851d19520e6c01b811b015a075472c8e6d1ae60aa411340ad97822fb45fd8c7b18e2320406080ac81a331745ea8bc118622fb46118bfb02c60342520cb3d202e15940d3854d05960c1c144832102f2281c13688a9017208e433d839b0a3a36740948135019f033c3bec1d50dcf1b9c1d783a91cb51b9e5208e668d8333541d78cd0807f010401f8002819f28c45f18c8509e22ee4067877d01820b3c35f86c10dce2fd42138c708efb314c15382ab0742364a067c77d17ce2fdc62c8bd102c6033a5dccbb7177a0e845dc44f1976230740608e7e84cb15940d1897905960c1c1948ead04ca13c42d689b103ba075471f44f18b5a26c462081d1184509961838979059615940d183291d5a116c2a581a70356027c13289491e8e15346178c7f053204d46ce85ad017220a408684f103ba0754400ce27100238da63fc3070596116c1948905145a0e6c0ee81d513b20ebc719445b9eda09dc301845a985f15942a5830712f20b2c19481a70356027c13289491e8e068c756854d1b1e0a6409a85ad1b3a02e4414810d09e231843e383ad185e31fc2b78c749b3b0e6c1c44d8f860e0b2c1948289120a0a7416080df0632395c5168239073636746c780c11cfe074461a83a1186d39fe5ec8bef183202b46104d9d976207445d947438e86306a634cc23049a3052630cc2918d215bc6304c539b3a0aa46294e6f80c601941504d8f98762fdc616807317a131ce54e81390541259e4b3850297eb0e842118d9d17ea319a3e3cc7b18e615bc61647a98f5e1e841d087a8870b0e146c787c71895))) (q (q (ReplayFast.packedGroup 6 0x3e54067837d055a001416e83070fbe01de03b8414819f001416e8007060e287c2cc8d290492033c2cc8fbd0b7d09260028a1f05ba001c18382690492405c0678019082a15342b34249800e0c1c15087df0bce176c1244005800e1ed4002407d80fa12da002c005143d097613d8384849304d4114c11d096501f609184ac800b001c3da8007000a01f43028321088901f6002826b05ba001c18382ad00fa08a421d839304920a8414e827d0c71092608e813501fa03dc6df8f370536068c2b3422980fa001418382dd0012001c06785150a1616f453d40cf819e0a742f385db1f2d033e08e8135095d01f6002826b055a320a03bce6f00ed001616e8007060e0ca400285b104ee045c18b84f0800b0c1c16e8009065218bc18c82610b7e165c1b982dd0c5e0c1c1948007145a0c6413085bf135a163c12c8dc5014a097411c82c109160b3c150807d025200142d9849b045215ac50482490d822d7406787671b5e07746d640cf9a0a169c6b38d6d05763522002c58f0c42033c3668a290a96160c00282ab0416248a067c5971a8a1d8203ec38900fa05142538229001a074c1f48bbf18ee31f463a8c6517f20aec5e9400d819e0032167c135135a116c16743e987d22292317c3070652001c5518279194a35dc44180f7026a047431783930c732ffc2b3462f895e348421f8515191e15e46e145b384ca16cc1d483af03a63aba2d9c1d313b1169e6d183af1b3d00164cc80048b072f0c5f28beb17c22ebc5eb82bb17cd15ae0e981d50ccd152e1248c1d178e2fbc60d8bb10576305a278c6051f9a0b1222dc07d019e07440e98c4b075a311203ec07d08b60ec41d98eb288b730ec1d68c3480fb01f461e44318a4602542c143e987d20eb46148c35041a2eda205c9830b7d0ffe1be8689101d0fa661d8bbd041a30b21f1c03706f1093e127873087471204310854e86ef16c44418318800f0024003436994720dda18ac38b0122377c7d842e18b2e14c42a742df90b22cac40742d590923e443df41c18382304a124c2491cf10ab65518520854f3e2c59e832884f709940e8877d186e27641d08c34849b1df433d424998420ebc731420f98320e8c60b40cf819e30741d88e5e819f0ecc1d68c16800f2fdc00340bf8f7e159a003c2dd000e0c1c2f880bf0a76163c06785b1126e13ac44185e504f603f45ac8ca90a3e16141f183ed0a15033e10782dd060e163c26c80cf00c203dc12483290ace27a42a3851f0b0e323c581424985ba163c183826b0b76037c045818311be322c65483e9101d083e107855905ba163c12681350c1a175c3f4851f0b0e1e14124424d860e163c05582e1120a2d642f2851f0b0e092659485be848b237c06f40bf8ad202fc107c45b09d5070672283a91c91069e0e68c2080eb01d42c340bf85ba15a400380bf0aca151c2a581a703f635dc2a681ab03462a8c1838ca9026a183405d85d907d2317c1a241a791521efc18a807482f3319c31f8c6e81bf161c2c4808d02c102fe2b48307017e0b7c19480070c1e17c42b289e90346069c2a3854b11861fd42c3858b087207b205fc00716522fb450387bf0ac902de05b8d511816074c6ff40b79c7615ac6f240b5981638941d48e20815b018c1bc407d9d6a3afa003c2dd060e25e4003400d817e307a003c2dd060e17c4006807d0b621f7c2f385e10bb602b419488a309b2001c16740ad85ba01f444180ad0b622d6418382a101fa1f7c13d8ca904fa00342de85bb0382037c1908159016e228c05a80771a02159a05ac1a507120cd405a81d5039a302a06fc00d09b1033e7b78bf480fb003418382dd00fa136445183291f160b3a03ec00d05ba0c1c03e8f6f09b22fd205bc11d016d01f608e807d167a003416e80b7864204d445182bf054e246203ec0ad04d603dc13486eb00fa0c84454815880fb00340568b3d04d60184039807d0b7a21643d68a7b016e0a64183873b16b2405c20a8c830a1610ec281869f0acd02fe73083af1ced02de16e811d01370c8415f407d815a09ac0308073001a13641c440738a9a2f52006c2dd060e0034338402d9bb233341078e28801b00344d480ad060e156403982dd001a27d4016832901360cfc012839905aa2f0417080df052e179c48282c116b23d1c13283851cae28b42d38cb900fa07540e88bdb186e310461f8bf10aa202da04dc061026a18ec1674073801a27d4056855902f20da2016c00d015a156416e8307051209ac2de85bb202e2cf413485ab0dd600b448282e105aa0cfc1908b590bb60a5c0128d7f0c1a0e640948159135209941c28249019e133c21b88d70c5e1df45148922805b02b4135800d0ab201840d88bd500720e644d4813507110036056855905ba0c1c00684b915ba2acc5e085db05c201840168329023a01cc0d88bd511be3e5401880390732091412689831972107c21c8415013602fc0e881d3184e2ed4514820d111502fe15680bf1d4a39f474f8ea11af23a8c7549047048612440ba8686855b10540ea8bdb14520aac489409b882a026c71c8e331c6a358471b83fb0922262a126c559049a082c2df85990ec2107c1ff81d103a6311c6288c45176a0ab462543ff87fe07545048e9f1d42243475543ff986a30ec61b8c4117660ab62008551047d082e10581d103a62eb2105c20b1cfa238c755420b83aa082a126cbe3049a) (ReplayFast.packedGroup 6 0x278c79885731402116c28589c90a76191c50e445b8b32116c50e8b8314ae1c841a38f5d163e10521e7c3cf1a05149604d880d0a491aa66a385428a4b026c478879101360b2c35487ab077e0c344728863143a14944bb819b144a2df4077872113c61b0c3cd8923029a2802354c8a510c6066c3c38e7515ae0c4c180814703c61b44194826304261aa4356871f0d221f3c0b38aff068e03a43ae89e28f0f218c0cd89770f0e278c0778a250a4628623c3c5390f0e25dc0cd89f90bee20442698a1904e6148c5658a2508a203a45538a00902314e42b346698c1e19a451d85e50bae1aac55547f7869e279a3e1c3130da11e4604d8a1e8de3225c077882488eb2afc378409b83220b6c29c809b203602cc0588033003e00c47b687b509ae3c941ca8379135e2d843588871049a1f0a19cc7911ed9026e04d81919eda062626b80048137180c16587f701360b2c16d89b90c06183425c8a630bd61eac13583bf062e04a405d8743191e0ce40c488c9033608fa0c4c34d03121bfc3938811142a0644476433991aa264c4ee89cf13be11d40cd8338937b141c11149b994c60b6c4f089f711de26ac0cd8a4c93670e043d1ccb7076a1bfa38ac8db149a235223ac5f50bee274a11fc843133623244a78d81132506261a68cb708ea35bc428409b8a723db426b8005035e180c53985eb059604a409f89af0e8626cc3ab818913620c4c18b8321013602ec32281b90d62008c01c8379013e26543d1823f159e1c8438d8af50e2a277a3d1c9bf082906267b6813f0a72135c00281af0f6a180c53989b3059604a409a86230c4a0c0418d832505860f6c34f899d0cb207743d18188936714e44be49b19afe02e415f409b8a3e163c22d877f013616fa4d7cf6d0a721e424cfc6030bd600d43588c6c857f180c2f58d3f057d077670081dd1819267668681dd17892666795803a90e306640e6819b04ca21c24cacdf703ba300a4c7c1d703b62f224c5c9cb181925e6140897e8c8b25e44d8864517f925e60eb81cd03b6304219cc5a50671239e0a688e692cf0a0c79f4959846608dc0c1868692a317ec4088acd0df511be22684bb08dd207e13f831312fd039e29980e6847f14e411f834f103d24be28484128cd329c433483590255248e4bb82eb11e124662c98a7107ca0fa248bc58f08b5244e8058aa0810f022c0438232921b409c0a2490b8cbe2cf42df4267861202ec1338dba920b10f41e4410982123a2247fccd316691e1e2b387870c2e2b4a472c51f0af1238e09883c887d30fa42c2489b98b6223e01c8e2c90f70c0c43d47a39c3a03bc4ac45a1926e36c427542f58612168413587a285e30f940c682f10bc60bd2445ca5d09ce329243dcd770f0a09e41854473869e11ca40fc34b1329085e3578216900322ac51983c8852f0a5c0d747538c1e1d4a015c52300550aee2f582ba8493116412442fd859a0bf23e3caa30f8d118e01b84628fe33e6c56142998c1e299214bc299052d1f761358dc48f8f0c1467e47bf9546329217ac2f513722d4a1a1c5f506851ee652c8b4f03b22bea3d5c2d706260efa3d1c5790b46352a3c9c2d7197d1e1e2f784570c0a045c6438b0f15560e3c649477d9a1e3fac65f46438482190a3afc3eb04411bae044808d09fd0e8e2f684570dd6132408b83650e860e8a3a9c9e9002235d438e46eb89921baa332c457099219922bbc81f0aee30123a1c5e30bba3262368cad71cea2d04368473585ae0efa398c2d70221046622b835f02321c761b8835f0f251bc66c48aa7157a0cd43d146eb88ae29bc64381171d36353c1af83a28dcf1bc42b8445d88b2141422e46d19be20afa360c60508ae127464c8d868d3f147421f85be8d33115c2648605022e3dea343c3131d811a1616b832888bb1174105467b94663152338c0ef17363e22333ce0d189a07647534659a05e082a125c30503f21962069c24b01a515fe3af805f0afd18fe1f284188c7726dc04a88968c7305d4368462f8c1e2c9a2fecc8f017505ee2ce817a8b6b07942a545b393d22ffc00845a78be225322c1c4c9150915de40f8c19039630da2b5c5070d3115564e68a03079e28822a9cf770aed03de07b80fd0075152e5838b7c826f3cd409b402b8bfa06ec0158b568a2f3784828829e86230f2c188451585ba0efa278c55b000912de0e28cab1fc9126629287231749119644d8095137909162d5824482f705ec2a7433987020ab2167c2cf144105ee19c817a88b7147c2c34393872608c20b0cb7102c11116291855487d310fc2da43938bc63d220b0c1611a110dce1a78dfd0a2d09ee05c81c884070df4101803904f50b3e4bd81e5114d0aee23089b2855b148c2a98acd0a790a862f38dd084f714cc13d429d8bca179c42c896707310a6e232834484fb1e040f287b884070e5c344837d0172080a13dc58f18c61612124c0370a0a0fb464a41ff83fe01d2105ce9d09f904262ed85e71725001616e8004819f165c2a740058dce0012003c1090965001618382dd000a178414e86110baa177c0038135023a3dea002c0070f6a001c535800480e718ec24c4005800a287c2cc8073019e0c1c16e83290d2e16fa03bc20b10022e8c0ee874280e7287c067800505ba0c1c13582ad06fa01cc150829d202e01da039ca1f04d6001406780091f2a0924030837d00e61052124ca1f04d6)) (q (ReplayFast.packedGroup 6 0x121200dc0330322203400d409b84fa206a019c09b0066006c2ac880c8137287c00d8033016202cc5c8801f0aba3c9408983091fe60c840ff4033803602cc0588033003e026c80d88131eda1ed416d84d706f21f1479283951722085a0bccb710d31044e05980b11722007c018826d035a191200dc01b0226156c0bc8a1e8037001400d41798322006a08cc86712f6280c2aa82cf029a36e2089c01b0136064450940e196823ab417b405f82f21cfa00dc01b0232017c13580e103420774367862b16821912070c11900360b2c02f83bf0b3e044c070868704d614b4647826682270efc75683130ab609ac2ac859f02f615e41338f251306147c34b8d2d0d0e3d3c367854d0a8e1b7c283811301d62662089c8a309b2374c1c489a080bf0464372805f0f6a15a202fc1190dca017a070c3090642397202fc5690406017c08c852f006e00e400d82cb0b3e180c7b6881f01c2044c0ff81590446153409f86031eda207c01b8159061207fc012823f1f322b8419e85030a1602842448948847f009401c8309047e17241a283e704cd08fe28c850b12921f2c3d489a0844714bc01280390612167c3ca854f0d0e0cd419b879f07d219b2089c309054e0942070cf6d027e0b2c301801b061204642cf805f0a5e0d742a782a71eda07fc09482c50072099c19083dd05422cac16f8687059601dc50d405f8ad20e64101801b059604643018f6d103e038408980230352017c184859f04a2004463587d11356085e132824c80bf0c242cf8023035209440ff805f064208da089cc9306ea044a070c2cb0c063db440f801b023205ec09a80e082f7167c01181a906de027410b40e18c060b2c00d8c9301c2044e0ee803b022633fc75682c281c303b428c82cb0a9a18ac07087470f9624d43ab40e18a8a153430185ed02f6038418b899e842f0044635420385b6287a0bcc17907520ebc78141dd8b3e14c40d0854e833f178c47e8ba88233026c08c87b5142504660cf82cb00360efc189831704d60c242cd869f023202ec4728d2d12b2088c28387dd1156377c66186448233026c50981190136067c165801b077e0c4c18b826b0612166c2f586031eda04a43a180bb191e256404789f110b6276c4b889fb029a1c942268b6c8233026c16d8a1281db18442838b7881d718144b340e181c217a2072c5970bda0b1c30786110dcd006e10b801b0ab6077200dc01b01ca26b203ac52d00e9006e072809b142617b450f8597114a23c41cf82cb10c6006c50c80eb0232065c4f1823f14ea03bc4bb84550d6e1ae43998701040611c450e85c30b4a2dda075c0e51402181404d8a1310c6229447882cb0f86065c12e89e3047e03bc3a48b7308a9006e0728a1f0136284c1cf8863114a23c416589f90036065c07589e311461134077829308e209cc38189770d2639d40a38afe81d70e7c50c89f9070217dc2f68597114a1414456897701d628742d281e50a4e1bec39b857481d7165c2f68505115a3f5422c88f1114a065c43182df0cd22d944e480950416330451e8382803703944fc8a0108a23cc42fb886311e222944058807059628641c087c3032e25dc139814d09c21c4c38b86b50e0e1c443648455092e14a429582eb01d603b400d8bce8233117c30285970bda18442828119115a1b0424e84cb0e86121c40a42038c0a184422f811715560a043a18a7504060a646b887b709d21fd4740425d8746132453f423f8b2e12e453f81171a9e118c2a785571219085e0728a1e83bb039404d8a128233184408c8abc81cb03940ee8559035d077607282cb1eda180c40f813f0f6a135c7c08399035e153453981950972077415381ff0642097411f41dd85963db4301881f147a056409487b509ae3e041cc862506360b4c1ed820b099e0d52072c2cb01ca15643018a73013607747b68135025204fc10b832110b610cc3f189da842f180c48189b081cb03944138321042d09960e68264842f43340ff40e585963db43018a73067215740ee8329062e04d409f80bb01ca10cc3228ead0046027c10b899111de278414580ef132a212c1a48844842f0f7c2ce8daa81cb3db40ee82cb02520ca418b8603103e29cc3da83390bd6085c2d682bf0eca039215fcf6d027e191210bc5eb0c061d0c307859100ea03942528fac83ff0afc7b641dd8c4a186431185eb058e07720d3c98b1396069a072c0e50d61077610b81ff0ab21ed418086250c461a7c18d809b0c061ed47b685eb059604a409f83db0fe213f4392897d03b9085e16586230636085a072c46901c9085e7b686030bd604a44bc8743042d10ce4c7899c857f04a481541ff85960c6c7b687b50602189430181ff12fe179c32c41ff9eda133c0ff84d70f6a186409482bf01720e6c1aac5ad135627fc50b84331baa27da0ffcf6d09ae15943018a730f6a0c0431286190c4617ac008852d05a60c5c0ff899f0502264431f817a85a73db426b85650a5a188c301812912f2085e6b8902a833f284404dc19f013620320c0c1811215067e2928a6b0a4a1e440558307000a16c416582a71a760c5c10b831305a609ac2cd819f0af204d4098851f0b6e3f2421e8e5d06aa0f2210bc525013616c429c84ab11be1e44165830701563e540d881871a8a0a9c00480e9032a17c443188a513c6116c677837b139202541a7854319a21cac0e8821688b7) (ReplayFast.packedGroup 6 0x38c202ace4918260ecc0e084a11c95012e64480bd0cf90056245869e800302b47218e4900aa04746b180010846034a000c0c31c9a04d4725800109161244722843b0a3900060618e4d015a390c0318e4900aa0e7c0258b0916160364722800102e605b47208daf01ae04341e980150c6e2e5c26d88830fea391c115878307fa333206cc0ad1c860ee402a4001826a392c7248055073e000406c86490262291460940d98db619d41c380170215030e72481351c9602b47218055023a358c197839f0186034e1dc8e44818703140ba800103fe2fa2056ce49015a393421281351c9604746b1848f018605d46d7810d09b6144c0988719182619347fb40c3815a393409a8e4b1c9204746b182f31e76193c7fb832e815b04c408e8d631c92304c7fb86490cea1b4c0698daf1856122c06a4055826a02b47218e4b00aa304c1d889ad015a390c0618b491c92015406ac51909b6304c7fb86490da60f544678e46818739345a48e4b015a390c098811d1826358c1d8848f133502b609a80ad1c9605547228e49074e030a056c135091603540aa8e450096392c1a28c13075603641038f3b1c92108c05686e30ca232246668005209d02b606a81551c8a018c0258803070e391c1958407153202b42988165066d03660aa8e4500963d6419a8e4705ce0c4206ac1551c8a035406b8d631b5e03642458c2b1e760cbc103c14b1c91036602580b101aa358c0aa8e4500c62c2458582071c961364304854501b1081e248899b07560bea0aac0630096246c199837507f20bac6d7832d006a032406a8d6302da0ccc1be8399072e3a6c49583ff1c8e122c05c841f1c9a30ac26e86771f662c5c0aa83d905ca081c5d1432d800a4122175c04b00c6246c19983750b3a022406b8a6d02cb035c0028556809703a42358e49065a392c02582eb1c8a04746b1835106aa304c062833906660404464884306ba12f4384870d0cea193c6158c891f7e33ec0b2435d8916123c1ca843b1c990ce61aa8c131c920cb4725804b05d639141a8846b1c863fdc32886f90c9e1c3425e820309160ce21aac04b00a90d461d683b31c86304c1a2c0631e490bae08e82eb08ae0cb47258e49074e0dfc02584b30c0226b2175c32d1c9639241d3804b01870bac4cd404b865a392c724804b06a2390c1aa8e450792030c1a243558782304c7fb86510df2080c7cc8e46868b0cb41a88e43073e392c724846b06aa39141e08c131fee0d14327435586a20cb41bf88e286a30e7c1968e4b1c9211ac1e283b9182639141a882eb892204746b1404b865a0bac7228a0509160e7c7258e4908d61d2c666804b1c860f14609835182960d1638684bc866f36bc08e8c2b1ac5012e4f6804b0802244a175ca05073e392423583c10772304c7218abd008a3fdc25a874b0c96391c33c86d705d50cbe0988c12865b134c19783f909920cb2197ce4908fa390c19b846b099204e460980451fee192c36b8aa106a23914197833990b2391a19bc3af0272304a196c47d1c863924235832d1c8a04e442c8c131c8e0ebc022831b9fee0fec197831a865b11f47218e4908d60e8419681390e96304c66680451fee100418dcd3d0c950c463a58ccc85f73c9460942eb865e0d42173c3ab071a322212ac25521390af680d889a846b03040e5c8fb013105fe0948d62821f100436c40d3821a136c27b83d51c8d030e248811f1ac502be46f8e2880df07742ae89908093112c2808572804f185c2cf806f004e153410e841c804f184c307806f1986186430885e10bba17542ef83f90b3e082415e835d0c56198c3ab877500da02bc11b86950f5a01246f980270f5e20ec0b880d2815f184c3078cc30eea086c0e5879880df177460386190c22183c2cf806f046a2bcc287810f0ae101be30b859f0a9a107480b859f0c2e153420d86190412104c03782eb015e1f4409e855b0fc20ca2057c6110c1e3d0c7e083cb0cc61e5c3cc87af110a3f0c3ba883b084605fc21c8cb9015e0b9c0b784be80df184430786170a9a167c2098f430796405c2d185bf01861d9420b87a10cc61e5c3cc80af0f5222147e182e702de01ba061c6110c1e185c2a6859f08263d0c1e5901707f2030c3e8855d1445030e7e08f9b102e184c3318799110a1dd406183cd0aa23f9a175c779082e20ea037c74d00dd030e3d480c30f5d0b4e2ae800485a33c3472e41f98b3e07e403a42cf8a821c0470142c383c60c4427142bf81560b445a08d3a857b17b42a786150bd1097e12f8fcc855f03bc35442a189ee3b2a0d2c0830cc1019e03381a48533136c28c42858b26106213ec6f110f1038673a8ad703f6338c070831307d609f2070c30115ae07f413f80e106261cc456b827f050a163c0fd90010b0a16a405d426d833609b2145c26d10fe066c43c42858496287a13ec2d70da109b643f88a684cf006c16689148497180c16c881f1ed904ae2cf852d03f20044125812b0afd099618782ae84bb163c18081f904d61b3c5dd8187050a222a128c3a9007d02d605a8e1f07660e9c602424783520bea01fc03f00f101be041824700dd036e32280da849b1134565423f833a1a0a111c45715da0d1c15e85091666284c0748b4511e2066c2a1872b0d760bf414a82178036250a101c42107f61d3a0ffc6750db6124c21790391ad5044e0f98234816300841f140339752)))) (q (q (q (ReplayFast.packedGroup 6 0x5c6b1800b1c8e39140168803027e02f201fc43f21b100b60008d150196002c723833108521b743708b171e760f5c5ca8d6b1856400c1518e4d1b5e3904044898314922e8a00ccc13002e07040008d150082002c7238e4508523924062807901b2194200bce4907f2002c72383fd07f633345198e428017005c724802d001639141de88588017005c0bf8423002e00b4023800b1c8600fc6098ff70c9219d432680c500d235ac72680dd003236bc11c808102da3f6a023c0011a2a032c0bf403f827e005a016c00b1c86005c01686491fee034a016c48b0016390c00b86db0cea27b4722849b02ca3932005c0170002345480e8ccd0296080c7228e49001603040b18daf027e304c0e0803f0c9204a46b181ff01ba393200bc02d199a005c02980471c9a392c0008d15014210247248e43075a11b402584bd091e081a025c0011a2a1c2433a8887040d005e02380171c99011e0008d15005a3334725804b07f210247248e43008e304c7fb864b0dae1f6c7228145094e0352023c04b005a33342048e431c920fe472580011a2a011c72287db0daa1b6c4048206808f012c0168ccd008e02741594047800234540168ccd009610247218e4907f2011c6d780cd013e000468a8e4b08da013c1d6805300ba304c6ec8ff70c961b5c7d08353033603d2025c02d199a029402a8e43005a33341048059004a014c02e89c3182637642b68019047207cc714817d03d61a84326804a80b300b40508ccc80ab00b40a9404b9fee3922023c02d199a023400080471c9a10dc27b80bb0c6e3dac01a8021006e038c6bb80a1013e2eac52e840d03e20c144c182530f922eea023c047005a333400b8e4b0002345445584091c863f1c236884e808f00b46668e49002e392c21280011a2a22ac1fc84091c8611b41d6804708861bdc38584c2808f3924725802d199a0f2c00b88ab0812390c1d680011a2a013c1fc8fe1084a051c05480a7018e38c4092821b202e358c7148dd9091e05f431c84530d1500b60008d15005a36bc0b1800a805b00b400b87bd1c9900b601684351c96000468a8e490016058c6d781251ac6011c3dd8e4c808f0304212848f021500b67258e451c920e9c7228e4b0002345400581631b5e04946b187bd1c9a12440ff87090981005e72580011a2a304c0208e49084a410a005c00b1c6202646098017005a01940008d1500b2032c6b1854d008e1d04104820d015d011e1cf81c100aa37a2005c0990002345402c80cb1ac6005c04b80710412002c1cf81c100aa0ccc4138394801702646098017005a01940008d1500b203346d780890196358c00580c91c920304023804b19120fe41fe864d1c8e0cd454c82a103063934714842504aa0c847278e4102ee069204cc00101323452016c0011a2a00b404cc0590196081a016c097005a01c660980011a2a01640658d631c921d041d981291c95016600b80971c92000468a804702e2392c04c80ad00b2304c0258c890e820fe432582091f4203cc078846b051200b42a68640805b082404780db113a00b202cc01720ea392400b81711c96026405680011a2a011c722810f07f20164079866b0ce607a438780711c9a123425e4071866a000468a82a109ea270c6d784db02a205bc0388e4080b3026400b8335021e0fe402c846b078a0dd2087ce491c8a108c0b88e4b013202b406080011a2a011c0e540d98df2110a056c3a701b2391204cc1711c96005c72480011a2a011c72383fd015a304c04c839f204d02660008d15008e392472383fd0182026432e86f91f0502b61d9804a802f3924721896f1826005c1d68154802f3924721896f1826000468a815512d6195c33780c108da196c00b810e812f392406080011a2a011c0b88e4b012e390c1d6846d12d6043c32b8017037d025e72480c10002345402380971c8e0ff421080990cba1be42234097812e0ccc0b88e4b1c92000468a804701b202b47268425046a410c1fc8c13096a01641dd8db2815b025c06c8333015a41d460940ad811a000468a80471912012c1fc84b5054208aa04bc1711c96392406080011a2a011c0478e45074e108c11a83f907fa391c046833505ca1014150834109ea36bc24184db012e304c0568250812f0cd402c8a0b012d0b967248e450846392c1d38e4d2086112460986f303fe081e0928d6282e304fc72480011a2a011c609896f1c8605c4644804b0c920fe41fe8e47011a052c1018e45040e393406e84f5045736bc26d80ac840f07fc0bf4203876e21620b8ce49182625bc72180c1073e070406c87d31c8e393432986571fa637a40b2c0011a2a122c2508a551ac5052e1e1848b000234540a580d91fda12847268d6302ea3b3479d864f1912034a0a5ce490296304c26481708297122c19a8e4502ca03040008d15008e01e432886f90846192436d8387002e05fc0a58f3b084630ac6b58daf1c9a41e41504171956233340608165066a3914211813f024a122c722808d1ac612bc6908437003208e4009876702e636bc72084f717562c0c65c869c82cb39141d381c102ab04fc725415394663332085c07f00023454065817515f208e467140d9873e0df2056c0011a2a058c06686490c9607a432a8153000234540b1817102de3934720843716062b1405640d3827e304a061cff720c6080a05ece4b074e3922056ce290dde) (ReplayFast.packedGroup 6 0x16141e585af1e2624ca079c0ef01e5058e4a1855f128100c629682d100e900be01a802f06b602c200fc031003e06b20b0c52305fa066c5c54155896e002a0a9c52d0c1e0b7c15d83fe82a303fc07c82491926058204cc9e90131030680080c082271654089414b886e1d7a0a3c231122d005e16e8016828b0b5c53a412b8c4216fa087c6110629001e230800680ab09ac62a86cf0fa20152085cdf91285032e2ad855901ba250c50c81bb01ea042c4d6826b16c20c240648141026604f4431877507a2032c077804f01c607740cf848481c715342768c54819734745e38d130762076468b854d1a150326478802b91de00ac18480e3119223ac2fa87b511b6156447480cb019229cc46885d50af9042e65588490d9d03d61df8ba70015038e2af88ee8197013c1a688db1b4a26ca064c5231f8a1c8438d80cb0bfe013c16d88b6805723bc47580e311e221d42c785590abe23a4464852316ae1c8438d802b01ea162c2c2825b0b4603c40648a6311b503d6478855911d225f42af88c90bae03d2015c8f10abe0df42ac81af12fa00ac46488eb05c61ed4703838111b503d63da8a730e29038e07188ee8057006c45b88f110ea23ac3da855f11b623241c0802b0fad03ce26a804e81c723ac47880e30fad03c62fd8d0681c714e447688f110ea169407188b71ce203544be85b481c723b443a8b57159a299a064c8b70a7221d44be81af038e00ac06481bb0742378a06ec01b144d026604c812a81ab25dc06e8971008f0354484804111820b340cd804712e603a455640dd81ba25da06cc0ef009d035606a8976808325dc02080d90aba25c206cc19101b101064bb80dd12ee15944b8804101ab180c06a40d992ea010602088c101b225ca020c04112ed035606a8ab281b3242470c82cd0d8d03563da89650972135c26a894f009e03544b986ff0bf60e0406c897101bb15644ba40d9869a0ed206ac4b9009e113423880e9008d014e22e8518808f0b8c02980d909ae0014460897301aa24245d382cd0376011a06ac7b512ca014c26b894f05c613540278005118225cc1c0801b01ba2b9406a8d3081bb180c00d87b500a6135c17184d5009e001446085eb12ca253c4b98381107e03bc5458d311a6e37a437a8511205e0a744b440d98f6a259402984d7129e0b8c26a804f000a23044b9838101b2006c41f80ef1a622cac5708b2c81b3014c26b80051182242416684d5009e1ed417189730376011c7c881c70172147459680d581de20fa029c7b505c63db455989090bb2176c4b98a7903762304166800b1f22339c0e38ba70d0202e428e8483107e2cb4077805281a729cc26a82e3121a176424240cd88ca2152065ccb71bf633e2064cb0d159a06f2062c8491f1e08ba061c63b012a402205ec82f052902be4fe85be815b14bc2a7405b908e25544669007134500a602d805d005102a6416886b10ce3fc441e40a78a0e166405480bd014e1844056822107c22eac05788ac818332940ab40bd8b32141c1f283930a3e1622057c61f0ba63d02054c3010c22141c2cc80a707ca02a431385d307be2c0c17c40ad8be2346a054c61105de13dc31385f10441029e05385070b321062053c599060a029c13580a9045e0d642df40a98152166428383050c22189c3c7823d014e02b410e8daa815b09ac2e983051a6a1664205891c8153029c18285990a0e184427b83df0c4e0c142e98c3916063d02053c5070dd6029c2838611060a16643bb84fa814f0bc411e8220813b06ec45e40998a5a06340d081a9050e0fb401d4097813e1072038c0ef10b501be018808b003e02340da85950b1501661b486ec809f278c029804b03222352025c04b13b6278c2ac89e08097013c0cd853900a6006c025889313c6092c4af8273173a277c2ca89e300a63db4025889306120b642b2826b00b208bc09f80559682036a029c92700a62354166827113ba015436389da80a7014c4f1405593c6015416988d480ab249c16689271dca012c449830913c60154171800b038a2124673850f00dd01664f1804b1126015400d824b05b2257c194830d009e001446a8f1d1ec6213c359814d0d86275c4b680ed13c2078c3ee404f809e278a02ac9271dca32ac4f182e300160b3446a8053800a013e2af89e0809727844f188210412010446a804b124e006c125895f13ba3a545c38772809720844ed804111aa06643b786b70e4e2b3c4ee40418abe001201bc19910e500b609880da803310cc6878d2703b22f2a00bc037005e00d464b80f714f1002e016801700160ee4721400b808e392c016839f0002345400c8c130082002c723846d06363922023c02d077a005a016ce490016391c0168e430032030c609402d802e00b42458de8805b000468a8019182601a400b800b1c8e02140078e4f1c920314023804b1c92002c7238017001e393c21680191826392c1d9802c80971f4c2508e4d1ac6059406581751fa620ac84382411c820c8471840479bd2005a00cc01720ea005c1e080011a2a390c0058e471c920fec09f8e4b08da0eb400c89890fa2105200cce430016391c724813f1c960eb400083fb1f8e263200bce491c8a00647258017024a304c1d5800b1c8e10a4016c00b1c8e000468a8041018a030c03c8e430ca21be422183f907fa054a00cc129002f39146b18019002e12440aa40178032)) (q (ReplayFast.packedGroup 6 0x22e184808b1faa1a62045c1790502188464e406f813e0a0414180d100de023401d833b190d01be04f85950bca162c045858500de09fc3028a6f02a23ef2068c0ff00df16541848fd5190e027c03785e508ae14342ca84b50b0a003c6438595013e179422b806f0a1a12d42c2802516622a12062c5871936162a037c09f05020a0c184859500de370401d88af0b0501be04f85e5018a03444f4806e81a3160c04f828105060314307871d0365027e068860f103214b429a85950c0a0c2422b85ef022e160c26480e7013e0d9c7ba8dc10c5d034630280c50c1e206407c85330a5a14d42ca860f0612115c2f782bd1b823242062c3091af902d62cc8a1e813f027c18b80350d620b5c075409f850626ea04ec52f1e5501ee3588fcd05c1019603280570791019e12d807b0409017e5448a8b0c4d01660ad8f4a808306ec735400185c6000201bc19b069e0a4435b86b90e4e0b3a017c02f006e2372017c19b02dd00363448578800300342af8005000100360008a9d032a010400680d91eda286c4a08a67159a2df2000c00101910036006800101b2034c30685db1eda00bc02088f50aba054c16a8059135602742a68381032204c468c402f805e003406c80d30c1a175c2ec85390a46017c004887b123227842268373138d017e00088ee805f00040178a9d11dd016654e800101b218342ed8f6d0aba054c16a8011135602743158066805f000401780c9008300142ae8a10805f00040178009005500be00080c901b20654306800d0be63db44a089e10082113413a8aca801b2d244fb400181b2034c30685db0bb22d247b680590002003414482cd00a621240bf81c5174e071c0ab8625004600d405c8159020a14741058d391a6d00367b680591281000602c802f01b2034c30685d70bb617645a48f6d090a2bb42408abd0f1a189469c8519001a26ac2ae817f0262047407f8abd051200043a58195035e223c0d98ad10faa1d440c183210b161db44a3890f128a2892006cabd0a3234e41cf817100be063400680b5013e075463e40b5816a0ec41d68c78816b3c1c1d98c66813f2af469c8dc680b3156406c8f6d00b224ec04f81bb059a03d204fc2890ab206bc4be85590abe01644d2802f01b2034c7b6893b04e206ec166809f1a4a0ec470240598c1a00bc2ac855f0512036406985d70bb62d247b680590fd203140688b5710fa02d444640d183361ca439587010d763a1c48a80f1125a32dc02740c5877e05dc75c831880b33db406980d90abe00bc02c8b49033602d449680f1127e254402740b5833609c40dd82cd02fa002c692818d01a101664d4819b16fa1cac35d8e871229014e0dd82cd001500be144860d0baa2d247b6805900a6157c2ac862b1bd226940178e23209211fc0d381af12fa02d2029c0531eda2502029c28901b2034c30685d916923db431581bb059a002c0bf81c51956339c3128301006a006482481590416014c69c8e0f1d5207646274059834a3db44a08539051218342ea8f6d0abe18ac0da8309077e09ac2cd80c501b601944478058836b3db45a480d90a4606942af862b1bd20a2429c81af10de0d1c29f80d30e561aec05a82670529069e1848b98834b0b3413880d90a460d1c0698d2a805f00bc6aa40758b3e0c240fc807516521dea0cfc4bb0c79064635f820f07620eac72d418d87320e6c01c827a82e304c424240d981b2156450b40d981b2034c7b6818d051208240d7893d113e05c41668e0d142e157c4d383ad1c1506367b6893d01b20a24069860d0bae176c506819b1d0e1adc35987270d862df43fe88a1142a1e7c2ca817701aa0c3c4b681e31296162c21c81ed0b76285a0bbc25d09ce297c2088a5c82e324f450688a104e206743b14001834e000470781cf189d036601580050abe285a069c1710c1a176c0748a7901b223e40b8860d0bb603a453c80d301b223643c581770bae157c2ac88cb11e60d347a6846f0dfe23b439387cf10ee0efc1358eb90bf90366069817101b22172069c0e901a605c450b417782e22d244f941718c1a03a40bb81710bb629e4166802a82ef05c430680e90bb23db40bb84830c4a05fc0dd800a82ef05dc027417f974e339c194409f8c1a17545a48f6d03760b340058849174e32ac0e381c519ce02e40118035007210ac34086670c5614741ce811b1a86027c3d341778c1a176c0748a79005603bc0bb8b4910a105f60dd82cd0336002c6558e0c82ef05dc0778171089a21842ac8d5310b505de30685db01d229e401541719eda250430685db01d229e42f98b491eda157c2ac8171116a22ec45888b90702034c0bb88b282e303a40b880d38ab218342ec89630abe12146aa8b491eda034c0928e2282e3013c2ac855f0c1a176c0748a790be62d247b680ef107220cc0b88831070205de25d834d0f4505c645c80ef106d025e284801d06d6167407f809682df065c44c416d9f0a03520b2cb290f0a08620aac1bb02a9058e032894c81e703cc61a81d51c6503ce0e88b8c81e3058c48a853901e2247c26a8a730bb224f42b289630a461cf40748a2501a903c61a585430e421cac7ae87050e361aec41a82af009e058c0788295051a03a407985c70b822a9c49987b501a6089c49681070a22125a078c91507f214e41658907125a135453985d7127a159467b852301e224fc2d186290b1e) (ReplayFast.packedGroup 6 0x3fbc07680f3032a15e46a281c30b7e18542cc80c50ec2286436690511bba046c02489c909fe163408c82a5159503ce01684ea818b001426686150ec22d343668e15018903b6078830705960ca400d80eb1fde026c5168b0316b232e407a85f10a76001400480ed071e28640dd83c1077203cc3ba85bf12721d8403b89c90fee284a076c0f501e203ac04d801b060e0b2c1948a2d0a3a3fbc1608a19073a181c7cc81bb004a0cf427f8f311c7a2c940eb86330b4e379a04dc0f501e2002418380050be2006c16586130fd6220c08180fd01da1efc07c8a7b127218cc29d809b1a8a378407d813502620f242dc83911f3201dc50e40fb81e203d4165832101db0c1c076832881f30b2c44187eb1546184c00480050be2006c3df80f90af21f1c09a811d0262260c21e83c91b2a181c3aa40f9800a1efc31087eb01fa0b2c44182790c26002418385f1003635140d888df1e96061c18584ef19de17a46f080f9064216fc098890481f3133430340f58ab60014078c0d9019103ae10b80b3000a03aa076c88302ca22a2075c0eb01b2006c45880b3117d03ae10b80d9073e001401540d981d60a2405980d881d7006c80940e789aa000206cc0d90002037206cc01b097203743da84d501b2039c49d80c9009e2454496819b069a32dc37f88350e4e14fc2e2829281b30364073c2cd0191036606e85590036250200bc021002d034e00280b3140103462f385db045103161658a790bb6179c2758307095a3ef40328579067d02ce26b800081470b24544409b843e237a042c01b12220b34462403381f600cc5b88aa320461e043b889e90fe61f6404d87b2806704041b28085034606ac2698032810b2614127408196ae2862014c029014501fe469882d012a21e2033c31315ae0c0410c86848097012c40587ef0f6a1f9c2288081010a020c271802b0e2e1b2451b80d504961e9403387b50fcd019e2fc80010972020404284510a221394389870709ae12543e083810ff5012e040807f10160004033808300561ed426b84d50fce1f0402582250dfa141c3b587cd14d21a344e0408383120002033c0b3100a00040c480c50ab217ac000860b0c12019c28383e50509019e0d78611010201fc06880a501061dfc03380d3195e32b40e68cb281a7119c0ac40679f5a063c1348066810706bc3088081010a01fc0418cb119ba338465e86ab09f221bc6518a9705563322068c07f0106006c06880a519b903463bf801b0c2203440888e5318ae3eb2068c08100fe06dc4618467004605640518cb2818b1564000830901da09ac30583bf00ea04fc75c8b410632006c06d808100fe334c10e8159196502ce0008189010a020c01580d50ffe28dc36287330af61fea04fcad706260afa039c5b1095601ca04ec26b0b3616fc1ac87dc811b0c5c05d408b82da0322043c3330a9101d62cd8e6480df239c4624059a05208da018c4c5140a0c2422b8b0f00b21e246e58d991e1e1884018806f00ea021c045866503ba18840468ddf15a10236184874b046d022e3108309071e02744478801046d01d6262800104d6287a037c4b507e60f2408f8d94806301646e58a051b3201bc018855b08ae3c3c1848d35030a19944e287890c4209ac5dd8581025501be01c806e806301646e583090f12188450280070116004401881f3026601d2045c4c50002158a037c5950a6a023202cc0590b2a0d5c22b8b0f00de281418485ef1466022c66282c701f240443ac8237030600ea045ca051466002402c859506ae0d9422b8b0f098a0c24282847f013e3704045409f8b2a06cc0c3808d83ee0312045c309022615fc49080bb1ed600ec1c881151e7212ca02cc4c5140a0164000867b143d016602c835706ca115c58783090116231c0c180090365022e184800700de0164045835706ca115c58785ef011a3cd401d8115148e14dc33f81b2811b131423a808d022a03e47b58f38811b0c24003805901160d5c22b8b0f0076060c3008a050fba287a045c8910dd10166502800700b20234516808a811b0d5c26283b900b2023408083650612027c69a80011039027e262835708ae2c3c0038c9110be07d408e8d21174e064a046c457161e28140038309198a18846e0879514920ae412c831903ea3c9c01d405986ae0d9422b8b0f140a001c18483c5013e03446628b130a3602340598a2d166e0162068c09f06ca115c587800701a2034c516851a81a7040443681b281a303e423f835706ca01bc26284570bde2dc423a8c5b0c02100c2b1409f898a0ee422b8d95095a176c70a811506ae0d9422b8b0f140a001c1848cc51626027c81b8a3300122b4204fcded00b3016401d408d9466002418e8ad0811740dc5198b03045901be2628a05000e0c2422b86130c1e18542ea85dd0bc2184430b8d330f120e2c0488a2d00de1d2c0ae406f8c1e18441c580910c2640dc08740078116001c5378c87087617bc66d83970c2e329a003ca6f190e10ec003808d011601bc30284570bde0e3c8628136800f321c00383b91969001e04f84c9022e022c302830908ae17bc542848101fe188430b8dc10f2a001c0c78c90813f132408b8457140a37bc4b1860508ae11f42598c9f1be90236045808d1032027c08b84c91a9d027e04f84570c0a2a342628c4902423dea04fc08b011a20642988a94811b185c810861719b5))) (q (q (ReplayFast.packedGroup 6 0x60459a809901c5004e01e900d0132186c2df85ed0c3e17ac2f88013013a08bc1454013807a00bc24582c90026003c5408a9b18562b0427b810c80d72d7c1cf8078807b00bc2458b5f077201f404c8b5f203e0e7c03586f70c9a01e4806803d008501f604c900d0c3616fc007843b167501ae04c8b5f203e0e7c03e806b16be0e7c04c8b4b208e2d1a03ec09900f900f630d861d08260b2404c85ed0c3e17c401e804514c21d2c547407d967e074c588406b83a62c648238b1c805f0264806861b0b7e17b42f888f720aa223c0654013801e403404c861b094e1a7a007c013005e03cc245800f145e29640358a430ed2048c515406b801e00bc5178013025e2962007c099201a186c2df802f01e603d42458013001e2e7c26684a1025e048c023808d0ed22a4a007c099201a186c2df802f01e603d408b8b6b0b9617440078047099a12b40938a9e801f0264806861b0b7e00bc07980f50916004c2e585d107520ebc035800f00fa12b4548812f0ed20232035cb81094201aa07ac5cb0ba22ad45c986a3008e003c1d78aae81e700bc009809901e60e7c07a901f01f22ad455d8ab9084a0f0c5578ff70ca21be422440f98252004c093801716cd03d60178013145e04a452c40f38026403404c861b0b7e17ac2f78b2b01e6136452c40f3808e17ac2f784d9154901ae5bd8b7f0752292a017c1070bda172c2f585d1005e2e4c2b3402fa01a026430d85bf0bda17c40178cd304be01ac2f585f111c217bc4ea8099166a21540778a2b01c72a1c0e98a8280d70264806861b0b7e17c42f6802f111e23dc12f806b14b603cc5a8406b892602645a18a4f03a62c52017d00d0132186c2df85ed0c3e17ac2f8802f01962d0482a822f05162bf42498af0805f026480685eb0bda159c03580130c3616fc30f80cb16824154117805f078600bc51a8af715fa2b8c56f8af115de407c0ba84250f3a3f3c4f6402f8bda17c4017405f81321ee2009d00d0132186c2df85cb0bd617bc2e884b900be041c25888a3073e410400b80e315ce2bf457180cb02ea123c0f78b41056241546f58af7084a031c0098af081c712e42e585d100be041c25885ef0bd6403404c88a3002e17c447885ed1426186c2df888f11ee0f245c7834713e60b2429184a880bf0264071805f203e031c51f40e3a01a026430d85bf0bda17c455a8ba1023a2a4c164848b091a2e2421e839d2082223c57b405f80be296c7ff8a2f01c6047451540e38bd617bc164846d0916123452588a30772293a02fd00d076603d407186f70c9a3a5c00b805f0266049c53e405f8c3a187c30d8aa9023a017a07ac5eb0be203d406e8b6881eb02645a8861b05ae07bc079c1d31645038e21285ed0bde1124223839f07660eb41fc87e48197032c0718a3503a62b6a071c1d91369032e04c8a3f15c6073c58240518bda17ac2f8828a8087010c52580511469010e022804315dd028e09283c1078e04c45548b5b16ce12440514099802e403419385ed0be209ac0d785eb013102862668fd681330a2c573408d96c60ea45ad4047934e26b402385591355011e00289ad005626940cd89a5002e261c0b0872b0d763c744d680470496245203dc17f00a5016e53b84d8804f2d8404c8027011a1cd2013c59f04d616fc04c855b0f56156403d83090bda16a421e8059004e05ec3138f2501c607747e486cf032a0b5c002801b077e0e14186805a80b339747e480230142016205bc1e70fa2315204ec25b1a5a420204cc55b000a032a03dc55b0bda0c24308856b00ea0c2430885ed0ad6167c2bc807b013a026462a85e31466153a03dc57901e6167c2f683090c22189c3cd807b1d7215ac1358b610f5602dc2d481ec81e70c7c03d409d8af22d840d481a10b92026603d8a490b3e17b418486111d7215ac13580990a0634b42c090d8813300fc04c831880f70c2430885ed0ad61f7403d825b0af101ee18486110bda15ac04e859f04d60efc03d85bf02822d840938e17017501ee2ad83090c2217b42b587dd077e09ac5b082e300f614b464781f3017501ee18486110bda0efc2cf86270f36228c26c80e3027a15e40ee83090c2217b42b587dd09e209ac12d85b716563f2403d814b048e151c14d40b79d823ebc4c882e080f701ec05b40f183ce409c06740ad86be02b2075c59d1e21012e025864281b3012c31a40a381462d9a062cd5d053d026e3618f5d029a0b0c52940498ac602cc2b24017802e287c06c808311de005e07880050abe03c4183801b059612dc50c80f501e203ac06282cb077e0c1c00d809b16b235fc00b8329037603cc2dd804910c503ce07880eb059613ac096813103b630541548bd88093012431080f1060e006c04d8b59059603ac0628d7f037603d41df80170652098c07980fd048a284c50e89771b922292079c307065205940ca800504c60efc53c833f0bce176c2f282970946291c0a383bd01e6110450e83cb068503ce28c88d71426272421888a4802f0b2c00b8307000a006c08e811b025213ac19f839100c9031619080c481db254c67783f0818b0b2c00d809b16b20124516862103da16fa024c01b01e203ac0248269018a0c1c2f882cb01da189c2f08a79023a04c41fb40ed8b7a0122062c6cb0392062c49b404981e20c1c2f8853b01d6026c00d8b5901ea002400b82cb065228b41608cb91606) (ReplayFast.packedGroup 6 0x160c00980350a9a337a009c01314ee00d40808007026604c42cb80e503de036a01ac11d001e017c23d8d4f0ad211fc310854f015e189401380bd017200d47d48f4a817b11fc310854f0a12009c0ca80af01d202e40d188f1114a27244318043012a1ae4348816b029a035205cc1011e29017e009855b00bd021e0cc88a480bf00240078a19000e017650988f102c2250a021c0170529004e50f800f898e0002003c2db14de321c21d800719be031c05740078992003c5378c87087605140a782d7022e35641b2837106be243400389c308fe0172003c00f0026181400384570c1e1d4c02181ac804b3b5462580f51db5003e0128101001d00965318007035e017c01280af0c0a115c0a2903501821aac25880d708f2160a02fc0250a12001c02f8b391fd6160a02fc863010e284c02f819d11e1021e00388a480bf00942848007015e18940438e730036017c3c940878036053416b8da8804b0b6c01282b719be13246438223010d009650982b701d2001c00d8789068e286447880251149003e302800708ae09dc0028cc5098a372c30b800f018902a61768a1c814321040778960807700ec0fe80df0b1601e621c83ee80c7220404a8924806300c4147405f911202544ae4059979603d4698403d814602bc241402580be2e1c11f40218152156450c852d0b2e0284013855b007a00941ff8063008a02bc0178b650a5a00842ab82d50172004402b88f100b201e44db8925109a06ec0778bc701ea346203cc07913c501664a181bb1a2e016466840b98a9a02e4452819711e102e64a181bb1a1632ec02cc27d00b2218a031c0250042158403185b2807b27a401e885f0172147c407403d817a27a401e80ba817b16a405e880e8143181405040478742011a07ac3a5008d03ce1d4804681d70ebc02340e38762011a06cc3b3008d034e1c080468197136c28540c789b6146a061c4db07e9030626d8f7c80470f9401140bd87d6008a05cc3ed004502be28280228153117c01140a78c22008a01bc017006d012e063804a8133005c0ef4091802e0992047c01703c101be28480ea80bb14745a6851a80b30824061404b884e012a018c27304e2244200ac015004e159a00ac015143a2d84472401580b20c2402e826b137e166c2df843f012210f4037830d0172009c50982f50eb6168c18f803106ee0654153854b03c6005451680ab04ee047416281090be6023a018c05900ba09ac4df859b0b7e10fc0188091814e26f2018c05900ba09ac2cd85bf087a26fc037830d087e009c50982f50b4628641848023012238240188499117d02463ad85f5011f3cc4318406f8612009c2cd83bf012200fc16e8141027a0f24207836316350176135859b0b7e15b4434802714260164184826b0b3616fc057856d21b20efc16582f50d6e1a3c01986cf0466065402e888f011e231c75b803f0a0e0b5c054809900de05a2057c56d21b2145202cc579015e009c50985a30612166c50c826b0ada1c8c3978059062617d405ac10b088902be1df859b04d615b42d1802714260c24057843d1cba078c0a0813d0aa502be135859b06123642018c4db004e284c4a180b513f200c475d80ae816b009c5098451015f354c50c40a388b2008a050c61304fe00e204ec85301de274204ccdbd1e3a02f204bc55b1a8902362d880ab1f2634ea044c0a710f500f605c803c810b33bc011407d8eba008a03cc349008d01d6151801702aa2862035c599007d01a61748b8280bf067414a405187120f24023400f801e058a026c00f0645011600788ac8087003c79a403f801e189a01cc00f0bd100ce01984d1000100ce05a8201020203240198abf06c2080401f892f079600e4080850909a6120422580e9004609b402184df0e261ad414a8ab70109010e55f8a051e6100ce2698032807f0d8428484d30902177c184815e807b07ec0604039816a003c39c403386da025a017c5070047280406980c901ce02cc0238023000212e4125801b10ae013c4ff80d50ab2095c4fd402b869e368423940239402039c3da80b3008e034c01588571266013c4f5827101de067c38186bb002e0a3a00ac30300ea0c0c13c8f41014e04343f5401380660012007c00f027a005c5af80a3001f403404c861b0b7e003c01780150c3a174c2e685d1087e098401f8fbd0d9a0fb451d804d10521744011801301422d7a017c61f0046004c04c85cb0ba20ca40a081270965008e007900d0132186c34f40158046003c00a84f7201a026430d80ae8047003c00a80130b9617444cb87f90965005600a8089201a173c30d80230a3e1612011d00d001e026430d85bf087e21a200ac5cf001e186c2c58023007e00bc00a80ca805f187c2e982f70c3a17b42f885d119a6325417f4023a01a026430d85be802b004c5af839f201a02642f6861f0bde186c2df825f0cbe07bc5a0822f004600e400d8051146a2bdc5718af1165e2b7c5738069084608ec15a82b115362bac0b9879d01b219341fc837b2079004e80680990c3616fc00785cf002600fc118851e8027003c0098b5f077a296480680990c3e186c194813314560054164401396be0ef4009805f01322d3c806861b0302074c5904013805e122c5af83b90bda17bc2f882c90026011402188ff151d004e017848b05920264806901f0c3617b42f785f100d6192433a801319a6)) (q (ReplayFast.packedGroup 6 0x3400580030ab22182006c00300161564003800901de2782005c0030016005c05987b50012000425c8005000e01240068055002600441a38de90162381c8248d0f001e034c432895713c90046001800d0166000409f8010802700144be4011802a3812006c0030092001c0598005035e334c4ad888f016e2cd400680110041002e001801701660024002800703360124009801b035e256c18480b704d631141538e9f03a6002a00dc003002e00240cd80b300261ed40008e051bd2381c70580f3027e3002009c003016600041a38013027e005660080eb1c15004e0018049016600140d7888f016e003401240118012001c038804e801f000c00480070f6a0272004c0050191001e0738002800b020c001c027001200140018007143e003c0088f810ab60e6400b801308fa04ec09c8024802700140048a1f0006004400f800f0ab6018451e8a6d000e3e041cc80f10a9a0142008c009143e000c003855b0022016c6724011943e0024001855b000e165c0568399001e28647f589f901a6001445288f1032e008c660400f8006002450f859714320014003855b002a22540568399001e029c057807d007a0dc4008804d02860b5c0f7857701a627e2008c003015e028c5b78a19002e3c94008801319da03cc6784013802e000c00380cd00fe034c0168e068023000c0038bb50022311a007c015143e0024001800f0026384c06740138006001c0048a1f05321d142ad8597002a02b41cc889514322ce400b801b05ae28640f7801319b206ec4a140138006001c066801301a60102007c003000e002450f82990e8a156c2cb8015015a0e6444a8a19001e2ce400b81410037000c0038edf19ea004606980cc801f000c0048a1f0b2e005405688950022030c052800e802b001450f80090ab6000c2cb8a19000e06547c0801f147a15342a3839900fa0054307801b0e7a0384022803b0c0e015c02888f10006001c3a285f5097211dc01c826f002e0a34359870513f2034c816401b802a000c0048a1f0a9a01f42ad80051f0239ec00d81c300dd006e03c83ef1dce02fa00ac0030012153403e80051f02007406186a7001f2874001800705321d1401183cf1391002650f8009000a017450c40098ace001400a81af0516000c019801b002a0b5c0528023197d00160048003801e04cc002849f000600ac0028a1f001e0b2c4788599005200bc02280310d661af44a180d501222862014ca1f000a23c400a8029128500ae16b800e8007287c00a80a50056008c001402b800a127a011c8a510c602544e4400f800a287c00a800f035e008c0078037060200d4033802a806b0c04070802b928601ec50c4023801e001450f8015159200dc0ca802b0d6622944f1900f10c6005c01f8e7b01aa00d40118b6509e6272201fc8a5143a3bf40218d22806f0014478400f800a23c450f8015001e00b60cb88a4801f287c00a8017001e218c452800513c6403c6878f95197e024c14a86b90d221adc352869b006e002c01682630b76084c7058e11048600fc213848b02ce04743b38d56807f005c2cc8ae9008e383c3a2802f064a00fa023c599002e2ba414c802f007e0c940164037802e06e404c821110461dfc0708848801f005c0028a1f002a22944f189c910c6403c04a877c800b287c16e8037000a00542d887df0ab6284c137800f1bba0c1c50c8075125224c44408199049900de50f82dd060e00dc5e080170216002a021c1e501a900de0ca8307000a005400d80ab0956203404b88a51ab603dc7ca886314263e4c04688df030e002c18982c1028e01b44bb8a1d03ca3a0c66e8db70a961ec404a81490095003e002855b000a133400a800f00e6148401b84eb126e16841c780d0806f005400780730a42284c00284cd060e06546a2803704de179464b8a190bea01941bf83911afe02ec156830d18ae22944c08069143900de0028307002a29e47af818701fa237c0748073178235140078521099a051c0988a1d006e0e446bf80ed21b2320c03b403794260c1c02883470a2e1fb4042872913c61c0479940358d86113c0a6809b015100ae00b8f1d01420a52012c025005631140798ed08057011c0758c4680430164697400f806a001c309800f143e0c0414489e300421e3c509828b1ff600aa010c035000e032c010402b80861adc35c87270e0200ac4e44021800e278c01a800f028a287c4a18271114a218c4e480ef0ede00dc35b8a130e5a2864010810b15ea287201ac00f000e184c0a28a1f0602250c035802f1ff600a614488a510c6013c06e844f170a283c33886b70e4e1a6c014855b0102284a014c8a501c6065c085808e801f287c4788007000a003c2ad8a13143a286404f85f50606184c4f188a510c6021c5ab87210e561c6c357802900d6272404a834f0c5a08542b780b4805309e449b8a13114a218c4f1830304f2027c5638d450b561cec7d4802f005227248288095069e042c668400f91e22864002855b001e168c509858f114a218c0438b570e561abc01a89c9011216fc18e826313dd00d66d38900801f23c450c8a130a46027c2fa800f0e421c6c05a400f810e14f2003c00f000e017c2b34027802a287a009c0631079001e0078a1f00be0014003805f0b2e07bc2648027001e004c2a688a5128628640dd88f1032e1dbc35b869b011e379406c8de28027) (ReplayFast.packedGroup 2 0x60b8c0018001000a002c2ac89408003000c007800d002e001c3da8009000212e402989f3009e2d545c2400f8006001400680011956339c09f813500310016006800b000615641258017000e1ed400084b9000a013c04586b90e0211c422689f6801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30650 : (runProg 6 (evenMask 217) (s30650,get4 s30650 0) p30650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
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
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h63 h64 h76 h80 h84 h96 h104 h115 h116 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u79 := (R u96 (R u80 (R u76 Z790 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z796 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z801 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z803 76) 80) 96)
  have u32 := (R u96 Z1606 96)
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
  have u60 := (R u64 (R u63 (R u62 Z3265 62) 63) 64)
  have u56 := (R u64 (R u63 (R u62 Z3266 62) 63) 64)
  have u48 := (R u64 (R u63 (R u62 Z3267 62) 63) 64)
  have good : Claims4 f s30650 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4660 u48 48) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1072,(R (R (R Z5821 u48 48) u60 60) u112 112),Z1072,Z1072⟩,⟨Z1937,Z6796,Z1937,Z1937⟩,⟨(R u121 Z3047 121),Z7519,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5220 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1276 121),Z6114,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2183,Z6882,Z2183,Z2183⟩,⟨Z3441,Z7646,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z482 76),Z5420,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6400,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2346,(R Z7022 u104 104),Z2346,Z2346⟩,⟨Z3713,Z7799,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5579 u60 60) u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,Z6614,Z1773,Z1773⟩,⟨Z2761,Z7247,Z2761,Z2761⟩,(R Z4248 u60 60)⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R Z4930 u48 48) u78 78) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1110,(R Z5858 u60 60),Z1110,Z1110⟩,⟨(R u7 Z1981 7),Z6815,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3207 126),Z7548,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R (R Z5293 u48 48) u112 112) u115 115),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1340,Z6184,Z1340,Z1340⟩,⟨Z2224,Z6904,Z2224,Z2224⟩,⟨Z3521,Z7690,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z575 76),(R Z5459 u115 115),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z6434,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2507,Z7107,Z2507,Z2507⟩,Z3775⟩,⟨⟨Z897,(R (R Z5680 u48 48) u112 112),Z897,Z897⟩,⟨Z1819,(R Z6678 u104 104),Z1819,Z1819⟩,⟨(R u126 Z2818 126),(R Z7267 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4340⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4977 u60 60) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1139 7),Z5988,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2024 u104 104),Z6838,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3326,Z7588,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5333 u48 48) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1389,Z6238,Z1389,Z1389⟩,⟨(R (R (R Z2267 u12 12) u48 48) u60 60),Z6952,(R (R (R Z2267 u12 12) u48 48) u60 60),(R (R (R Z2267 u12 12) u48 48) u60 60)⟩,⟨Z3586,Z7727,Z3586,Z3586⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R (R Z5491 u48 48) u56 56) u112 112),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u65 Z1703 65),Z6504,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7153 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3823⟩,⟨⟨(R Z964 u84 84),(R (R Z5732 u48 48) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 Z1854 116),Z6730,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2941 57),Z7353,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4487 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5039 u48 48) u56 56) u78 78) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1175 71),Z6030,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),Z6857,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3384,Z7608,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z428 65),(R Z5388 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u76 Z1436 76),Z6356,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6976,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3647,Z7753,Z3647,Z3647⟩⟩,⟨⟨(R Z651 u79 79),(R Z5549 u60 60),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1749,Z6548,Z1749,Z1749⟩,⟨(R u116 (R Z2713 u115 115) 116),Z7216,(R u116 (R Z2713 u115 115) 116),(R u116 (R Z2713 u115 115) 116)⟩,Z3931⟩,⟨⟨(R (R u20 Z994 20) u52 52),(R (R (R Z5771 u48 48) u56 56) u112 112),(R (R u20 Z994 20) u52 52),(R (R u20 Z994 20) u52 52)⟩,⟨Z1902,Z6756,Z1902,Z1902⟩,⟨(R u121 Z2960 121),Z7495,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4580 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4666 u48 48) u60 60) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1076,(R Z5832 u56 56),Z1076,Z1076⟩,⟨Z1957,(R Z6801 u104 104),Z1957,Z1957⟩,⟨(R u116 Z3105 116),Z7525,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5233 u60 60),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1288,Z6130,Z1288,Z1288⟩,⟨Z2188,Z6888,Z2188,Z2188⟩,⟨Z3447,Z7654,Z3447,Z3447⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5424 u48 48) u112 112),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6410,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u126 Z2391 126),Z7062,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3725,(R Z7823 u104 104),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z849 65),Z5653,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R Z6634 u104 104),Z1788,Z1788⟩,⟨Z2769,(R Z7252 u104 104),Z2769,Z2769⟩,Z4291⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4946 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1119,Z5956,Z1119,Z1119⟩,⟨(R u7 Z1990 7),Z6821,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 (R u63 Z3219 63) 64),Z7568,(R u64 (R u63 Z3219 63) 64),(R u64 (R u63 Z3219 63) 64)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z5304 u56 56) u115 115),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1347,Z6194,Z1347,Z1347⟩,⟨Z2234,Z6911,Z2234,Z2234⟩,⟨Z3530,Z7694,Z3530,Z3530⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z5471 u60 60),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6452,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u57 Z2521 57),Z7122,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3782⟩,⟨⟨Z909,(R (R Z5689 u48 48) u112 112),Z909,Z909⟩,⟨Z1825,Z6700,Z1825,Z1825⟩,⟨Z2854,Z7310,Z2854,Z2854⟩,Z4356⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5004 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1146 7),Z5996,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6842,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3351,(R Z7592 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z387,(R (R Z5356 u48 48) u112 112),Z387,Z387⟩,⟨Z1393,Z6252,Z1393,Z1393⟩,⟨(R u76 Z2272 76),Z6959,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3596,(R Z7736 u104 104),Z3596,Z3596⟩⟩,⟨⟨Z602,(R Z5499 u115 115),Z602,Z602⟩,⟨Z1723,Z6512,Z1723,Z1723⟩,⟨(R u116 Z2598 116),Z7175,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3837⟩,⟨⟨(R Z969 u115 115),(R (R (R Z5736 u48 48) u60 60) u112 112),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R Z1866 u104 104),Z6737,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7361,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4504 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5048 u56 56) u78 78) u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u96 Z1217 96),Z6048,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2131,Z6862,Z2131,Z2131⟩,⟨Z3390,Z7614,Z3390,Z3390⟩⟩,⟨⟨Z440,(R (R Z5397 u48 48) u112 112),Z440,Z440⟩,⟨(R (R Z1469 u30 30) u61 61),Z6364,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2323,Z6992,Z2323,Z2323⟩,⟨Z3663,(R Z7759 u104 104),Z3663,Z3663⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z5559 u48 48) u112 112),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1754,Z6558,Z1754,Z1754⟩,⟨(R u116 (R (R Z2717 u84 84) u115 115) 116),Z7220,(R u116 (R (R Z2717 u84 84) u115 115) 116),(R u116 (R (R Z2717 u84 84) u115 115) 116)⟩,(R Z4086 u78 78)⟩,⟨⟨Z1044,(R (R Z5786 u56 56) u60 60),Z1044,Z1044⟩,⟨Z1909,Z6760,Z1909,Z1909⟩,⟨(R u121 Z2964 121),Z7500,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4596 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4684 u56 56),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1088,(R (R (R Z5840 u48 48) u56 56) u112 112),Z1088,Z1088⟩,⟨Z1969,Z6807,Z1969,Z1969⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7530,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z259,(R (R Z5261 u48 48) u112 112),Z259,Z259⟩,⟨(R Z1312 u58 58),Z6142,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2198,Z6892,Z2198,Z2198⟩,⟨Z3456,Z7666,Z3456,Z3456⟩⟩,⟨⟨Z519,(R Z5429 u60 60),Z519,Z519⟩,⟨(R Z1574 u32 32),Z6418,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u63 Z2413 63),Z7095,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3733,(R Z7843 u104 104),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z856 65),Z5659,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1796,Z6644,Z1796,Z1796⟩,⟨(R u126 Z2803 126),Z7257,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4304 u56 56)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4954 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1125,Z5964,Z1125,Z1125⟩,⟨(R u7 Z1996 7),Z6828,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7578,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u71 Z325 71),Z5315,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,Z6208,Z1372,Z1372⟩,⟨Z2238,Z6920,Z2238,Z2238⟩,⟨Z3550,Z7706,Z3550,Z3550⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5479 u60 60),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u1 Z1672 1),Z6472,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z7130,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3787⟩,⟨⟨(R Z913 u84 84),(R (R Z5699 u56 56) u115 115),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1833,Z6718,Z1833,Z1833⟩,⟨(R Z2874 u115 115),Z7323,(R Z2874 u115 115),(R Z2874 u115 115)⟩,(R (R Z4396 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5022 u48 48) u78 78) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1161 71),Z6004,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z6847,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3359,Z7598,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z5366 u48 48) u112 112),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u96 Z1421 96),Z6268,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2282,Z6963,Z2282,Z2282⟩,⟨Z3613,Z7741,Z3613,Z3613⟩⟩,⟨⟨Z620,Z5526,Z620,Z620⟩,⟨Z1734,Z6522,Z1734,Z1734⟩,⟨Z2632,Z7182,Z2632,Z2632⟩,Z3861⟩,⟨⟨(R u20 Z975 20),Z5755,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1885,(R Z6743 u104 104),Z1885,Z1885⟩,⟨(R u121 Z2952 121),Z7367,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4531⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5196,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1239 57),Z6068,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6868,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3417,Z7619,Z3417,Z3417⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z5401 u48 48) u60 60) u112 112),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1484,Z6374,Z1484,Z1484⟩,⟨Z2330,(R Z6996 u104 104),Z2330,Z2330⟩,⟨Z3679,Z7765,Z3679,Z3679⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5566 u48 48) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,Z6576,Z1758,Z1758⟩,⟨Z2738,Z7224,Z2738,Z2738⟩,(R (R Z4116 u60 60) u78 78)⟩,⟨⟨Z1051,(R (R Z5796 u48 48) u112 112),Z1051,Z1051⟩,⟨Z1920,Z6768,Z1920,Z1920⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7506,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4624 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4712 u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1103,(R (R (R (R Z5845 u48 48) u60 60) u112 112) u115 115),Z1103,Z1103⟩,⟨(R Z1974 u104 104),Z6811,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z3199 126),Z7539,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z269,Z5279,Z269,Z269⟩,⟨Z1322,Z6172,Z1322,Z1322⟩,⟨Z2217,(R Z6896 u104 104),Z2217,Z2217⟩,⟨Z3505,Z7674,Z3505,Z3505⟩⟩,⟨⟨Z535,(R Z5452 u60 60),Z535,Z535⟩,⟨(R (R Z1605 u79 79) u127 127),Z6426,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z7100,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,Z3753⟩,⟨⟨(R u20 Z877 20),Z5672,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1815 u115 115),Z6658,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u126 Z2812 126),Z7262,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4961 u78 78) u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1129,Z5978,Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z6833,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3321,(R Z7583 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z332 71),Z5321,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1379,Z6218,Z1379,Z1379⟩,⟨Z2242,Z6931,Z2242,Z2242⟩,⟨Z3569,(R Z7713 u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u76 Z587 76),(R Z5486 u60 60),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1695 65),Z6496,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z7136,Z2560,Z2560⟩,Z3805⟩,⟨⟨Z917,Z5717,Z917,Z917⟩,⟨(R u116 Z1847 116),Z6724,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2905 116),Z7337,(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R Z4416 u60 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5032 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1169 71),Z6014,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),(R Z6851 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3376,Z7604,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z421 65),(R Z5377 u115 115),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1427 96),Z6292,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2289 u112 112),Z6968,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3641,Z7748,Z3641,Z3641⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5537 u115 115),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1741,Z6538,Z1741,Z1741⟩,⟨(R u116 Z2703 116),Z7206,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3881⟩,⟨⟨(R u20 Z982 20),(R Z5766 u60 60),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1895,Z6751,Z1895,Z1895⟩,⟨(R u121 Z2956 121),Z7491,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4548 u60 60)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5206 u60 60),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u121 Z1268 121),Z6092,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2173,(R Z6875 u104 104),Z2173,Z2173⟩,⟨Z3425,(R Z7624 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5409 u56 56) u115 115),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1496,(R Z6384 u104 104),Z1496,Z1496⟩,⟨Z2339,Z7001,Z2339,Z2339⟩,⟨Z3696,(R Z7777 u104 104),Z3696,Z3696⟩⟩,⟨⟨Z811,(R Z5572 u115 115),Z811,Z811⟩,⟨Z1762,Z6600,Z1762,Z1762⟩,⟨(R (R Z2744 u54 54) u61 61),Z7238,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4224⟩,⟨⟨Z1058,(R (R (R Z5800 u48 48) u60 60) u112 112),Z1058,Z1058⟩,⟨Z1924,Z6775,Z1924,Z1924⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7515,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R (R (R Z4654 u48 48) u112 112) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4662 u48 48) u56 56) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1073,(R Z5826 u60 60),Z1073,Z1073⟩,⟨(R (R Z1949 u46 46) u54 54),Z6798,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3048 121),Z7522,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5224,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1277 121),Z6118,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2185,Z6884,Z2185,Z2185⟩,⟨Z3443,(R Z7647 u104 104),Z3443,Z3443⟩⟩,⟨⟨Z486,Z5421,Z486,Z486⟩,⟨(R u126 Z1533 126),Z6404,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2347,Z7024,Z2347,Z2347⟩,⟨Z3715,Z7800,Z3715,Z3715⟩⟩,⟨⟨(R u65 Z843 65),(R Z5581 u56 56),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1777,Z6620,Z1777,Z1777⟩,⟨Z2764,Z7249,Z2764,Z2764⟩,Z4266⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4931 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1113,(R (R (R Z5866 u56 56) u60 60) u115 115),Z1113,Z1113⟩,⟨(R u7 Z1984 7),Z6817,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3208 126),Z7549,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z5294 u48 48) u112 112),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1341,Z6188,Z1341,Z1341⟩,⟨Z2226,Z6905,Z2226,Z2226⟩,⟨Z3522,Z7691,Z3522,Z3522⟩⟩,⟨⟨(R u76 Z576 76),Z5460,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u96 Z1643 96),Z6438,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 Z2509 57),Z7108,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3776⟩,⟨⟨Z899,(R Z5685 u60 60),Z899,Z899⟩,⟨Z1820,(R Z6680 u104 104),Z1820,Z1820⟩,⟨Z2825,(R Z7278 u104 104),Z2825,Z2825⟩,(R (R Z4342 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4995 u48 48) u78 78) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1141 7),Z5990,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2052 u48 48),Z6839,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3328,Z7589,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z340 7),Z5336,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1390,Z6240,Z1390,Z1390⟩,⟨(R (R (R Z2268 u12 12) u48 48) u60 60),Z6953,(R (R (R Z2268 u12 12) u48 48) u60 60),(R (R (R Z2268 u12 12) u48 48) u60 60)⟩,⟨Z3589,Z7733,Z3589,Z3589⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5492 u48 48) u60 60) u112 112),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1704 65),Z6506,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7154,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3830⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R (R (R Z5733 u48 48) u112 112) u115 115),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R u116 Z1858 116),Z6731,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z2945 57),Z7356,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4488 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5040 u48 48) u60 60) u78 78) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1182,Z6032,Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R Z6858 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3385,Z7609,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5390 u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z6358,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6982,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3651,(R Z7754 u104 104),Z3651,Z3651⟩⟩,⟨⟨Z657,Z5551,Z657,Z657⟩,⟨Z1751,(R Z6550 u104 104),Z1751,Z1751⟩,⟨(R u116 (R (R Z2714 u84 84) u115 115) 116),Z7217,(R u116 (R (R Z2714 u84 84) u115 115) 116),(R u116 (R (R Z2714 u84 84) u115 115) 116)⟩,Z3939⟩,⟨⟨Z1023,(R (R (R Z5772 u48 48) u60 60) u112 112),Z1023,Z1023⟩,⟨Z1903,Z6757,Z1903,Z1903⟩,⟨(R u121 Z2961 121),(R Z7496 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4584 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4667 u48 48) u60 60) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1077,(R (R Z5835 u56 56) u60 60),Z1077,Z1077⟩,⟨Z1959,Z6802,Z1959,Z1959⟩,⟨(R u116 Z3117 116),(R Z7526 u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5247,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1302,Z6132,Z1302,Z1302⟩,⟨Z2189,Z6889,Z2189,Z2189⟩,⟨Z3451,Z7659,Z3451,Z3451⟩⟩,⟨⟨(R Z515 u12 12),(R Z5426 u115 115),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 Z1544 126),Z6412,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2396 u78 78) u112 112),Z7082,(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,⟨Z3727,(R Z7824 u104 104),Z3727,Z3727⟩⟩,⟨⟨(R u65 Z851 65),Z5654,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,(R Z6636 u104 104),Z1790,Z1790⟩,⟨Z2770,Z7253,Z2770,Z2770⟩,(R Z4296 u115 115)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4947 u78 78) u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1121,Z5958,Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z6823,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 (R u63 Z3220 63) 64),Z7569,(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z5307 u56 56),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1349,Z6196,Z1349,Z1349⟩,⟨Z2235,(R Z6912 u104 104),Z2235,Z2235⟩,⟨Z3531,Z7696,Z3531,Z3531⟩⟩,⟨⟨(R u76 Z580 76),Z5473,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1659,Z6456,Z1659,Z1659⟩,⟨(R u57 Z2522 57),Z7127,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3783⟩,⟨⟨Z910,(R (R (R Z5690 u48 48) u56 56) u112 112),Z910,Z910⟩,⟨Z1827,Z6708,Z1827,Z1827⟩,⟨Z2855,Z7314,Z2855,Z2855⟩,(R Z4360 u56 56)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5005 u48 48) u78 78) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1148 7),Z5998,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z6843 u104 104),Z2083,Z2083⟩,⟨Z3352,Z7593,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z389 1),(R Z5358 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1394,Z6256,Z1394,Z1394⟩,⟨Z2276,Z6960,Z2276,Z2276⟩,⟨Z3606,Z7737,Z3606,Z3606⟩⟩,⟨⟨Z606,(R Z5504 u60 60),Z606,Z606⟩,⟨Z1724,(R Z6514 u104 104),Z1724,Z1724⟩,⟨(R u116 Z2599 116),Z7177,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3839⟩,⟨⟨(R u20 Z971 20),(R Z5738 u115 115),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1871,Z6738,Z1871,Z1871⟩,⟨(R u121 Z2949 121),Z7362,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4524⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5052 u60 60) u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u96 Z1223 96),Z6052,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2136,(R Z6864 u104 104),Z2136,Z2136⟩,⟨Z3412,Z7615,Z3412,Z3412⟩⟩,⟨⟨Z446,(R (R (R Z5398 u48 48) u112 112) u115 115),Z446,Z446⟩,⟨(R (R Z1470 u30 30) u61 61),Z6366,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2325,Z6993,Z2325,Z2325⟩,⟨Z3670,(R Z7760 u104 104),Z3670,Z3670⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5561 u115 115),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1755,Z6560,Z1755,Z1755⟩,⟨(R u116 (R Z2718 u84 84) 116),Z7221,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,(R (R (R Z4095 u48 48) u78 78) u112 112)⟩,⟨⟨Z1046,(R (R Z5789 u48 48) u112 112),Z1046,Z1046⟩,⟨Z1911,Z6761,Z1911,Z1911⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7501,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4602 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4688 u60 60),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5841 u48 48) u60 60) u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1971 u104 104),Z6808,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7531,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z261,(R (R Z5270 u48 48) u112 112),Z261,Z261⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6150 u104 104),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2207,Z6893,Z2207,Z2207⟩,⟨Z3458,Z7667,Z3458,Z3458⟩⟩,⟨⟨(R u76 Z522 76),Z5443,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u96 Z1580 96),Z6420,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2423 u48 48),Z7096,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3737⟩,⟨⟨Z859,(R (R Z5665 u48 48) u112 112),Z859,Z859⟩,⟨Z1802,Z6652,Z1802,Z1802⟩,⟨(R u126 Z2806 126),Z7258,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4306 u60 60)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4957 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1126,Z5968,Z1126,Z1126⟩,⟨(R u7 Z1997 7),Z6829,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3317,Z7580,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z326 71),Z5317,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1373,Z6212,Z1373,Z1373⟩,⟨Z2239,Z6922,Z2239,Z2239⟩,⟨Z3563,(R Z7707 u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z5481 u48 48) u112 112),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R u65 Z1689 65),(R Z6476 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2550 121),Z7131,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3789⟩,⟨⟨(R Z914 u84 84),(R (R Z5710 u48 48) u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1836,Z6720,Z1836,Z1836⟩,⟨(R Z2875 u127 127),Z7326,(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z4408⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5023 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1163 71),Z6008,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2100 57),Z6848,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3372,Z7599,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z405 1),(R Z5371 u60 60),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u76 Z1423 76),Z6272,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u76 Z2283 76),Z6965,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3620,Z7742,Z3620,Z3620⟩⟩,⟨⟨Z621,Z5528,Z621,Z621⟩,⟨Z1738,Z6524,Z1738,Z1738⟩,⟨(R Z2634 u52 52),Z7185,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3866⟩,⟨⟨(R u20 Z976 20),(R Z5756 u115 115),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1888,Z6744,Z1888,Z1888⟩,⟨(R u121 Z2953 121),Z7377,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4539⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5199,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1242 57),Z6076,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6869 u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3420,Z7620,Z3420,Z3420⟩⟩,⟨⟨(R Z462 u12 12),(R Z5403 u115 115),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1485,Z6376,Z1485,Z1485⟩,⟨Z2332,Z6997,Z2332,Z2332⟩,⟨Z3689,Z7767,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5567 u48 48) u112 112) u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1759,Z6580,Z1759,Z1759⟩,⟨(R (R Z2740 u54 54) u61 61),Z7226,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4191⟩,⟨⟨Z1053,(R (R (R Z5797 u48 48) u112 112) u115 115),Z1053,Z1053⟩,⟨Z1921,Z6769,Z1921,Z1921⟩,⟨Z3018,Z7512,Z3018,Z3018⟩,(R Z4644 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4716 u60 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,(R (R (R Z5847 u48 48) u56 56) u112 112),Z1105,Z1105⟩,⟨Z1975,Z6812,Z1975,Z1975⟩,⟨(R u126 Z3204 126),Z7543,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z270,(R Z5283 u60 60),Z270,Z270⟩,⟨Z1336,Z6178,Z1336,Z1336⟩,⟨Z2220,Z6897,Z2220,Z2220⟩,⟨Z3512,Z7675,Z3512,Z3512⟩⟩,⟨⟨(R Z545 u79 79),Z5455,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u96 (R u80 Z1635 80) 96),Z6428,(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),Z7101,(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,Z3756⟩,⟨⟨(R u20 Z879 20),(R (R Z5673 u48 48) u112 112),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1816 u115 115),Z6664,(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u126 Z2813 126),Z7264,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4962 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1132 7),Z5980,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),(R Z6834 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3322,Z7584,Z3322,Z3322⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R Z5322 u115 115),(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨Z1384,Z6222,Z1384,Z1384⟩,⟨Z2244,Z6946,Z2244,Z2244⟩,⟨Z3570,Z7714,Z3570,Z3570⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5488 u48 48) u112 112),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1698 65),Z6498,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7137,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3806⟩,⟨⟨(R u20 Z926 20),(R (R Z5718 u48 48) u112 112),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1848,Z6725,Z1848,Z1848⟩,⟨(R u116 Z2911 116),Z7346,(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z4474⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5036 u48 48) u78 78) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1171 71),Z6018,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z6852,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3378,Z7605,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5383 u48 48) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u76 Z1430 76),Z6350,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2295,Z6970,Z2295,Z2295⟩,⟨Z3642,(R Z7749 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z5538,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1743,Z6542,Z1743,Z1743⟩,⟨(R u116 Z2704 116),Z7207,(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3884⟩,⟨⟨(R u20 Z984 20),(R (R Z5768 u48 48) u112 112),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1897,Z6753,Z1897,Z1897⟩,⟨(R u121 Z2957 121),Z7492,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4554⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5210,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u121 Z1270 121),Z6100,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2175,(R Z6877 u104 104),Z2175,Z2175⟩,⟨Z3427,Z7627,Z3427,Z3427⟩⟩,⟨⟨Z476,(R Z5413 u60 60),Z476,Z476⟩,⟨Z1497,Z6386,Z1497,Z1497⟩,⟨Z2342,Z7003,Z2342,Z2342⟩,⟨Z3707,(R Z7782 u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u1 Z814 1),(R Z5575 u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,Z6602,Z1763,Z1763⟩,⟨(R Z2745 u61 61),Z7241,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R Z4228 u48 48) u112 112)⟩,⟨⟨Z1064,(R (R Z5817 u48 48) u112 112),Z1064,Z1064⟩,⟨Z1925,Z6778,Z1925,Z1925⟩,⟨(R u57 Z3032 57),Z7516,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4655 u48 48) u112 112) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4663 u48 48) u56 56) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1074,(R Z5828 u115 115),Z1074,Z1074⟩,⟨Z1955,Z6799,Z1955,Z1955⟩,⟨(R u121 Z3060 121),Z7523,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5227,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1279 121),Z6120,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2186,Z6885,Z2186,Z2186⟩,⟨Z3445,Z7648,Z3445,Z3445⟩⟩,⟨⟨(R Z491 u78 78),Z5422,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u126 Z1535 126),Z6406,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2380 126),Z7040,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3716,(R Z7808 u104 104),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z845 65),(R Z5582 u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1779,Z6628,Z1779,Z1779⟩,⟨Z2766,Z7250,Z2766,Z2766⟩,Z4278⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4935 u60 60) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R (R Z5869 u56 56) u60 60),Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z6818,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3209 126),(R Z7557 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R (R Z5296 u48 48) u60 60) u112 112),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1344,Z6190,Z1344,Z1344⟩,⟨Z2232,Z6907,Z2232,Z2232⟩,⟨Z3524,(R Z7692 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z5462 u60 60),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z6440,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u57 Z2512 57),Z7112,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3778⟩,⟨⟨Z907,(R (R Z5687 u48 48) u112 112),Z907,Z907⟩,⟨Z1822,(R Z6688 u104 104),Z1822,Z1822⟩,⟨(R u63 Z2836 63),(R Z7283 u104 104),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4343 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4999 u56 56) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1143 7),Z5992,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2053 u56 56),Z6840,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3333,Z7590,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z341 7),(R Z5338 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1391,Z6244,Z1391,Z1391⟩,⟨Z2270,Z6956,Z2270,Z2270⟩,⟨Z3594,Z7734,Z3594,Z3594⟩⟩,⟨⟨(R u76 Z596 76),Z5495,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1706,Z6508,Z1706,Z1706⟩,⟨(R u116 Z2589 116),(R Z7158 u104 104),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3833⟩,⟨⟨(R (R Z967 u84 84) u115 115),(R (R Z5734 u48 48) u112 112),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u116 Z1860 116),Z6734,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2946 57),(R Z7357 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4492⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5042 u78 78) u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1206 u32 32) u56 56),Z6036,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u121 Z2126 121),Z6859,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3386,Z7612,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z431 65),Z5393,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,Z6360,Z1447,Z1447⟩,⟨(R Z2321 u61 61),Z6986,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3656,Z7755,Z3656,Z3656⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z5552 u48 48) u112 112),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1752,(R Z6552 u104 104),Z1752,Z1752⟩,⟨(R u116 (R (R Z2715 u84 84) u115 115) 116),Z7218,(R u116 (R (R Z2715 u84 84) u115 115) 116),(R u116 (R (R Z2715 u84 84) u115 115) 116)⟩,(R Z4056 u78 78)⟩,⟨⟨Z1032,(R Z5774 u115 115),Z1032,Z1032⟩,⟨Z1905,Z6758,Z1905,Z1905⟩,⟨(R u121 Z2962 121),Z7497,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4594 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4668 u48 48) u60 60) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1079,(R (R (R Z5838 u48 48) u112 112) u115 115),Z1079,Z1079⟩,⟨Z1960,Z6803,Z1960,Z1960⟩,⟨(R Z3120 u128 128),Z7527,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5251 u48 48) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6136,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2194,Z6890,Z2194,Z2194⟩,⟨Z3454,Z7661,Z3454,Z3454⟩⟩,⟨⟨(R Z517 u12 12),Z5427,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1553,Z6414,Z1553,Z1553⟩,⟨Z2401,Z7084,Z2401,Z2401⟩,⟨Z3729,Z7831,Z3729,Z3729⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5656 u48 48) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,Z6638,Z1791,Z1791⟩,⟨Z2771,Z7254,Z2771,Z2771⟩,Z4299⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4950 u60 60) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1123,Z5960,Z1123,Z1123⟩,⟨(R u7 Z1993 7),(R Z6824 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 (R u63 Z3221 63) 64),Z7572,(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5310 u56 56) u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1358,Z6200,Z1358,Z1358⟩,⟨Z2236,Z6918,Z2236,Z2236⟩,⟨Z3533,Z7699,Z3533,Z3533⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5474 u48 48) u112 112),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u1 Z1663 1),Z6460,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),Z7128,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3784⟩,⟨⟨(R Z911 u84 84),(R (R (R Z5691 u48 48) u60 60) u112 112),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1829,Z6713,Z1829,Z1829⟩,⟨(R (R Z2872 u115 115) u127 127),Z7321,(R (R Z2872 u115 115) u127 127),(R (R Z2872 u115 115) u127 127)⟩,Z4380⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5010 u60 60) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1149 7),Z6000,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),Z6844,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3353,Z7594,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z392 1),(R Z5361 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u20 Z1396 20),Z6260,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u76 Z2277 76),Z6961,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3608,Z7738,Z3608,Z3608⟩⟩,⟨⟨Z609,Z5524,Z609,Z609⟩,⟨Z1726,(R Z6516 u104 104),Z1726,Z1726⟩,⟨(R u116 Z2602 116),Z7178,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3840⟩,⟨⟨(R u20 Z972 20),(R Z5741 u60 60),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1876,Z6741,Z1876,Z1876⟩,⟨(R u121 Z2950 121),Z7364,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4527 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5054 u56 56) u60 60) u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1231 u72 72) u84 84),Z6056,(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z2151,Z6865,Z2151,Z2151⟩,⟨Z3413,Z7617,Z3413,Z3413⟩⟩,⟨⟨Z457,(R (R Z5399 u48 48) u112 112),Z457,Z457⟩,⟨(R (R Z1472 u30 30) u61 61),Z6368,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2326,Z6994,Z2326,Z2326⟩,⟨Z3674,(R Z7762 u104 104),Z3674,Z3674⟩⟩,⟨⟨(R u7 Z716 7),Z5562,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,Z6568,Z1756,Z1756⟩,⟨Z2719,(R Z7222 u104 104),Z2719,Z2719⟩,(R (R (R Z4096 u48 48) u78 78) u112 112)⟩,⟨⟨Z1047,Z5792,Z1047,Z1047⟩,⟨Z1914,Z6763,Z1914,Z1914⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7502,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4612 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4700 u56 56) u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5843 u48 48) u112 112) u115 115),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1972 u104 104),Z6809,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z3197 126),Z7533,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z267,(R Z5272 u115 115),Z267,Z267⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6152 u104 104),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2210,Z6894,Z2210,Z2210⟩,⟨Z3501,(R Z7668 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z5447 u48 48) u112 112),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u96 Z1581 96),Z6422,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2438,Z7097,Z2438,Z2438⟩,Z3739⟩,⟨⟨Z864,(R Z5667 u115 115),Z864,Z864⟩,⟨Z1813,(R Z6654 u104 104),Z1813,Z1813⟩,⟨(R u126 Z2807 126),Z7259,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4308 u60 60)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4959 u48 48) u78 78) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1127,Z5974,Z1127,Z1127⟩,⟨(R u71 Z2016 71),Z6831,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3318,Z7581,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z328 71),Z5318,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1375,(R Z6214 u104 104),Z1375,Z1375⟩,⟨Z2240,Z6925,Z2240,Z2240⟩,⟨Z3566,Z7708,Z3566,Z3566⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z5483 u115 115),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u65 Z1692 65),Z6484,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),(R Z7132 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3801⟩,⟨⟨Z915,(R Z5712 u115 115),Z915,Z915⟩,⟨(R Z1842 u52 52),Z6721,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R Z2876 u115 115) u127 127),Z7329,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩,(R Z4411 u56 56)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5027 u60 60) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1165 71),(R Z6010 u104 104),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2102 57),Z6849,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3373,Z7601,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5375 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1424,(R Z6276 u104 104),Z1424,Z1424⟩,⟨(R u76 Z2284 76),(R Z6966 u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3632,(R Z7743 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z625,(R Z5530 u60 60),Z625,Z625⟩,⟨Z1739,Z6532,Z1739,Z1739⟩,⟨(R Z2635 u52 52),Z7202,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3868⟩,⟨⟨(R u20 Z978 20),(R Z5759 u60 60),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1893,Z6747,Z1893,Z1893⟩,⟨(R u121 Z2954 121),(R Z7383 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4543 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5201 u48 48) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1248 57),Z6080,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6870,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3422,Z7622,Z3422,Z3422⟩⟩,⟨⟨(R Z464 u12 12),(R Z5405 u56 56),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1487,Z6380,Z1487,Z1487⟩,⟨Z2334,Z6998,Z2334,Z2334⟩,⟨Z3690,Z7769,Z3690,Z3690⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5569 u48 48) u56 56) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1760,(R Z6584 u104 104),Z1760,Z1760⟩,⟨(R (R Z2741 u54 54) u61 61),Z7227,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4200⟩,⟨⟨Z1054,(R (R Z5798 u48 48) u112 112),Z1054,Z1054⟩,⟨Z1922,Z6773,Z1922,Z1922⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7513,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R Z4650 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4724 u56 56) u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,(R (R (R Z5848 u48 48) u60 60) u112 112),Z1108,Z1108⟩,⟨(R Z1976 u104 104),(R Z6813 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z3205 126),Z7545,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z292,(R (R Z5285 u48 48) u112 112),Z292,Z292⟩,⟨Z1337,Z6180,Z1337,Z1337⟩,⟨Z2222,Z6898,Z2222,Z2222⟩,⟨Z3517,Z7677,Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z5456,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u96 Z1637 96),(R Z6430 u104 104),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),Z7103,(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,Z3757⟩,⟨⟨Z882,Z5674,Z882,Z882⟩,⟨(R Z1817 u115 115),Z6672,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u126 Z2815 126),Z7265,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4328⟩⟩,⟨⟨⟨Z35,(R (R Z4964 u60 60) u78 78),Z35,Z35⟩,⟨(R u7 Z1135 7),Z5984,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z6835,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3323,Z7585,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z335 7),(R Z5324 u56 56),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1385,Z6224,Z1385,Z1385⟩,⟨(R (R Z2264 u12 12) u48 48),Z6947,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3572,Z7715,Z3572,Z3572⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R (R Z5489 u48 48) u112 112) u115 115),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u65 Z1700 65),Z6500,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7139,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3808⟩,⟨⟨Z932,(R Z5723 u60 60),Z932,Z932⟩,⟨(R u116 Z1852 116),(R Z6726 u104 104),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2917 116),Z7347,(R u116 Z2917 116),(R u116 Z2917 116)⟩,Z4478⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5037 u48 48) u78 78) u112 112) u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1172 71),Z6020,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z6855,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3380,Z7606,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z424 65),Z5384,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u76 Z1432 76) 96),Z6352,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2310,Z6972,Z2310,Z2310⟩,⟨Z3644,Z7750,Z3644,Z3644⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z5540 u60 60),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1744,Z6544,Z1744,Z1744⟩,⟨(R u116 Z2706 116),Z7209,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3915⟩,⟨⟨(R u20 Z987 20),(R (R (R Z5769 u48 48) u112 112) u115 115),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1898,Z6754,Z1898,Z1898⟩,⟨(R u121 Z2958 121),Z7493,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4562 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5215 u48 48) u112 112),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u121 Z1271 121),Z6102,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2177,Z6878,Z2177,Z2177⟩,⟨Z3428,Z7633,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z5415 u56 56) u60 60),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1498,Z6390,Z1498,Z1498⟩,⟨Z2344,(R Z7004 u104 104),Z2344,Z2344⟩,⟨Z3710,Z7786,Z3710,Z3710⟩⟩,⟨⟨(R u1 Z817 1),(R Z5577 u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1764,Z6604,Z1764,Z1764⟩,⟨Z2757,Z7242,Z2757,Z2757⟩,Z4231⟩,⟨⟨Z1067,(R (R Z5819 u48 48) u112 112),Z1067,Z1067⟩,⟨Z1928,Z6793,Z1928,Z1928⟩,⟨(R u57 Z3033 57),(R Z7517 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R Z4656 u48 48) u112 112) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4665 u48 48) u60 60) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1075,(R (R Z5829 u56 56) u115 115),Z1075,Z1075⟩,⟨Z1956,Z6800,Z1956,Z1956⟩,⟨(R (R Z3069 u115 115) u127 127),Z7524,(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5231,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1280 121),Z6126,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2187,Z6887,Z2187,Z2187⟩,⟨Z3446,Z7649,Z3446,Z3446⟩⟩,⟨⟨Z493,Z5423,Z493,Z493⟩,⟨(R u126 (R u96 Z1539 96) 126),Z6408,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u126 Z2382 126),Z7047,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3719,(R Z7809 u104 104),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5584 u56 56) u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,Z6632,Z1787,Z1787⟩,⟨Z2767,Z7251,Z2767,Z2767⟩,(R (R Z4286 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4945 u48 48) u78 78) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1115,Z5954,Z1115,Z1115⟩,⟨(R u7 Z1987 7),Z6819,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7567,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u7 Z302 7),(R Z5301 u60 60),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1346,Z6192,Z1346,Z1346⟩,⟨Z2233,Z6909,Z2233,Z2233⟩,⟨Z3527,Z7693,Z3527,Z3527⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R Z5466 u48 48) u112 112),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z6448,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u57 Z2518 57),Z7118,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3780⟩,⟨⟨Z908,(R (R (R Z5688 u48 48) u112 112) u115 115),Z908,Z908⟩,⟨Z1823,Z6692,Z1823,Z1823⟩,⟨(R u63 Z2839 63),(R Z7284 u104 104),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z4344 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5000 u60 60) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1145 7),Z5994,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2054 u48 48) u56 56),Z6841,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3341,Z7591,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z344 7),Z5353,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1392,Z6248,Z1392,Z1392⟩,⟨Z2271,Z6958,Z2271,Z2271⟩,⟨Z3595,Z7735,Z3595,Z3595⟩⟩,⟨⟨Z599,(R Z5496 u56 56),Z599,Z599⟩,⟨Z1712,Z6510,Z1712,Z1712⟩,⟨(R u116 Z2590 116),(R Z7163 u104 104),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3835⟩,⟨⟨(R (R Z968 u84 84) u115 115),(R (R (R Z5735 u48 48) u56 56) u112 112),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R u116 Z1864 116),Z6735,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u57 Z2947 57),Z7358,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4494 u115 115)⟩⟩,⟨⟨⟨Z88,(R (R Z5045 u60 60) u78 78),Z88,Z88⟩,⟨(R u96 Z1210 96),Z6040,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2128 121),Z6860,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3388,(R Z7613 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z436,(R Z5395 u60 60),Z436,Z436⟩,⟨Z1461,Z6362,Z1461,Z1461⟩,⟨Z2322,(R Z6987 u104 104),Z2322,Z2322⟩,⟨Z3661,Z7756,Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z5553,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1753,Z6554,Z1753,Z1753⟩,⟨(R u116 (R (R Z2716 u84 84) u115 115) 116),Z7219,(R u116 (R (R Z2716 u84 84) u115 115) 116),(R u116 (R (R Z2716 u84 84) u115 115) 116)⟩,(R Z4074 u78 78)⟩,⟨⟨Z1038,(R Z5784 u60 60),Z1038,Z1038⟩,⟨Z1908,(R Z6759 u104 104),Z1908,Z1908⟩,⟨(R u121 Z2963 121),Z7498,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4595 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4683 u56 56),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1082,(R (R Z5839 u48 48) u112 112),Z1082,Z1082⟩,⟨Z1968,Z6806,Z1968,Z1968⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7528,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z247,Z5252,Z247,Z247⟩,⟨(R (R Z1311 u30 30) u58 58),Z6138,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2196,Z6891,Z2196,Z2196⟩,⟨Z3455,(R Z7662 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R Z518 u12 12),(R Z5428 u56 56),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u63 Z1566 63),Z6416,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2412,Z7085,Z2412,Z2412⟩,⟨Z3732,(R Z7836 u104 104),Z3732,Z3732⟩⟩,⟨⟨(R u65 Z854 65),(R Z5658 u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1793,Z6642,Z1793,Z1793⟩,⟨(R u126 Z2800 126),Z7256,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4303 u56 56)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4952 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1124,Z5962,Z1124,Z1124⟩,⟨(R u7 Z1995 7),Z6825,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z3231 63),Z7575,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z317 7),Z5313,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1363,Z6202,Z1363,Z1363⟩,⟨Z2237,Z6919,Z2237,Z2237⟩,⟨Z3534,Z7705,Z3534,Z3534⟩⟩,⟨⟨(R u76 Z582 76),Z5475,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u1 Z1666 1),Z6468,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z7129,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3786⟩,⟨⟨(R Z912 u84 84),(R Z5693 u115 115),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1831,Z6714,Z1831,Z1831⟩,⟨(R (R Z2873 u115 115) u127 127),Z7322,(R (R Z2873 u115 115) u127 127),(R (R Z2873 u115 115) u127 127)⟩,Z4392⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5014 u48 48) u78 78) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1158 71),Z6002,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),Z6845,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3355,Z7596,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z398 1),Z5363,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1417 u12 12) u32 32) u60 60),Z6264,(R (R (R Z1417 u12 12) u32 32) u60 60),(R (R (R Z1417 u12 12) u32 32) u60 60)⟩,⟨(R u76 Z2278 76),Z6962,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3610,Z7740,Z3610,Z3610⟩⟩,⟨⟨Z615,(R (R Z5525 u48 48) u112 112),Z615,Z615⟩,⟨Z1729,Z6518,Z1729,Z1729⟩,⟨Z2611,Z7179,Z2611,Z2611⟩,Z3854⟩,⟨⟨(R u20 Z973 20),(R (R Z5754 u48 48) u112 112),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1879,Z6742,Z1879,Z1879⟩,⟨(R u121 Z2951 121),(R Z7365 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4528 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5193,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1235,Z6060,Z1235,Z1235⟩,⟨(R (R Z2157 u46 46) u58 58),Z6866,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3415,(R Z7618 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z459,(R (R (R Z5400 u48 48) u56 56) u112 112),Z459,Z459⟩,⟨Z1481,Z6370,Z1481,Z1481⟩,⟨Z2328,Z6995,Z2328,Z2328⟩,⟨Z3677,Z7763,Z3677,Z3677⟩⟩,⟨⟨(R u7 Z719 7),(R Z5563 u56 56),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1757,Z6572,Z1757,Z1757⟩,⟨Z2735,Z7223,Z2735,Z2735⟩,(R (R Z4111 u56 56) u78 78)⟩,⟨⟨Z1049,(R Z5794 u60 60),Z1049,Z1049⟩,⟨Z1919,Z6766,Z1919,Z1919⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7503,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4623 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4711 u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R (R Z5844 u48 48) u56 56) u112 112) u115 115),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1973 u104 104),Z6810,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z3198 126),(R Z7534 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z268,(R Z5275 u60 60),Z268,Z268⟩,⟨Z1316,Z6168,Z1316,Z1316⟩,⟨Z2215,Z6895,Z2215,Z2215⟩,⟨Z3503,(R Z7673 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z529 76),Z5448,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u96 Z1584 96),Z6424,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2449 u79 79) u112 112),Z7099,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3741⟩,⟨⟨(R u20 Z875 20),(R Z5670 u60 60),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1814 u115 115),(R Z6656 u104 104),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u126 Z2809 126),Z7261,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4313⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4960 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,Z5976,Z1128,Z1128⟩,⟨(R u71 Z2018 71),Z6832,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,Z7582,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5320 u48 48) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1376,(R Z6216 u104 104),Z1376,Z1376⟩,⟨Z2241,Z6926,Z2241,Z2241⟩,⟨Z3568,Z7712,Z3568,Z3568⟩⟩,⟨⟨(R u76 Z586 76),Z5484,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1694 65),Z6492,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2556 u115 115),Z7134,(R Z2556 u115 115),(R Z2556 u115 115)⟩,Z3803⟩,⟨⟨(R Z916 u84 84),(R Z5715 u60 60),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1846,Z6723,Z1846,Z1846⟩,⟨(R (R Z2877 u115 115) u127 127),Z7333,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩,(R Z4412 u56 56)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5029 u48 48) u78 78) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1167 71),(R Z6012 u104 104),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),Z6850,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3375,Z7602,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z418 65),Z5376,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z6284,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u76 Z2288 76),Z6967,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3633,Z7744,Z3633,Z3633⟩⟩,⟨⟨Z644,Z5534,Z644,Z644⟩,⟨Z1740,Z6536,Z1740,Z1740⟩,⟨(R Z2637 u52 52),Z7205,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3875⟩,⟨⟨(R u20 Z981 20),(R (R Z5761 u48 48) u112 112),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1894,Z6748,Z1894,Z1894⟩,⟨(R u121 Z2955 121),Z7490,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4544 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5203 u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1265 121),(R Z6084 u104 104),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2163,(R Z6874 u104 104),Z2163,Z2163⟩,⟨Z3424,(R Z7623 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z469 76),(R Z5406 u60 60),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1495,(R Z6382 u104 104),Z1495,Z1495⟩,⟨Z2336,Z7000,Z2336,Z2336⟩,⟨Z3691,(R Z7771 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5570 u48 48) u60 60) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1761,Z6592,Z1761,Z1761⟩,⟨(R (R Z2743 u54 54) u61 61),Z7232,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4211⟩,⟨⟨Z1056,(R (R (R Z5799 u48 48) u56 56) u112 112),Z1056,Z1056⟩,⟨Z1923,(R Z6774 u104 104),Z1923,Z1923⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7514,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R (R Z4652 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4921 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1109,(R (R (R (R Z5850 u48 48) u56 56) u60 60) u112 112),Z1109,Z1109⟩,⟨Z1977,Z6814,Z1977,Z1977⟩,⟨(R u126 Z3206 126),(R Z7547 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z5292 u48 48) u112 112),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1339,Z6182,Z1339,Z1339⟩,⟨Z2223,Z6900,Z2223,Z2223⟩,⟨Z3519,Z7689,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5457 u48 48) u112 112),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z6432 u104 104),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R (R Z2453 u79 79) u127 127),Z7104,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3763⟩,⟨⟨Z895,(R Z5675 u115 115),Z895,Z895⟩,⟨Z1818,(R Z6674 u104 104),Z1818,Z1818⟩,⟨(R u126 Z2816 126),Z7266,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4334⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4972 u48 48) u78 78) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1137 7),Z5986,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),Z6836,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3324,Z7587,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z337 7),(R Z5325 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1388,Z6232,Z1388,Z1388⟩,⟨(R (R Z2266 u12 12) u60 60),Z6949,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3581,(R Z7723 u104 104),Z3581,Z3581⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z5490 u48 48) u112 112),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u65 Z1701 65),Z6502,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7140 u104 104),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3809⟩,⟨⟨Z943,(R (R Z5725 u48 48) u112 112),Z943,Z943⟩,⟨Z1853,Z6727,Z1853,Z1853⟩,⟨(R (R Z2928 u104 104) u128 128),Z7350,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R (R Z4486 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5038 u48 48) u78 78) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1174 71),Z6028,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),Z6856,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3382,(R Z7607 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z427 65),Z5386,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1433 96),Z6354,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6974,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3645,Z7751,Z3645,Z3645⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z5544 u48 48) u112 112),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1746,Z6546,Z1746,Z1746⟩,⟨(R u116 Z2709 116),Z7215,(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3927⟩,⟨⟨(R (R u20 Z992 20) u52 52),(R (R Z5770 u48 48) u112 112),(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨Z1899,Z6755,Z1899,Z1899⟩,⟨(R u121 Z2959 121),Z7494,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4564 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5216,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1274 121),Z6108,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2180,Z6880,Z2180,Z2180⟩,⟨Z3430,Z7637,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z481 76),Z5419,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1499,Z6392,Z1499,Z1499⟩,⟨Z2345,Z7015,Z2345,Z2345⟩,⟨Z3712,(R Z7798 u104 104),Z3712,Z3712⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5578 u56 56) u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,(R Z6610 u104 104),Z1765,Z1765⟩,⟨Z2758,Z7244,Z2758,Z2758⟩,(R Z4243 u56 56)⟩,⟨⟨Z1070,(R (R (R Z5820 u48 48) u56 56) u112 112),Z1070,Z1070⟩,⟨Z1931,Z6795,Z1931,Z1931⟩,⟨(R u57 Z3034 57),Z7518,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4659 u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30650 ok30650)
