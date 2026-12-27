import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s37809 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178845) (lf 90117) (lf 90117)) (node (lf 56628540153895) (lf 819747498674798632) (lf 56628540153895) (lf 56628540153895)) (node (lf 5839118407) (lf 8412679170193105797178) (lf 5839118407) (lf 5839118407)) (node (lf 108203214782563847118798918) (lf 6125012663782550487052) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187979) (lf 92368305848360) (lf 1187979) (lf 1187979)) (node (lf 102816082665643) (lf 8412526040109193527340) (lf 102816082665643) (lf 102816082665643)) (node (lf 100344827939109294114897932) (lf 981901273442500692) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194667) (lf 8560262112390119358490) (lf 7584194667) (lf 7584194667))) (node (node (lf 1761439) (lf 6862945485923151052828) (lf 1761439) (lf 1761439)) (node (lf 11216124826914795094032) (lf 1053936878321745964) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 102762974726248130400518164) (lf 8053981280) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986667575) (lf 7674638261661448142890) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319071) (lf 8043735265026314502172) (lf 1319071) (lf 1319071)) (node (lf 105015911276699) (lf 7527109351664846848054) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241755165) (lf 8560009900915381501960) (lf 6241755165) (lf 6241755165)) (node (lf 3162411) (lf 8781650092559614853200) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 3408231) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583082487970) (lf 918826690477129768) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 4765294601) (lf 128655343566906) (lf 4765294601) (lf 4765294601)) (node (lf 135805726941351) (lf 7453376395475658784780) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 2214731785) (lf 100064887177270) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131661) (lf 7527109346167288709164) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 126458065109076) (lf 6375989323) (lf 6375989323)) (node (lf 13503521126143666798638) (lf 8560289137286418513952) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 118757994430600) (lf 7822194192156302082076) (lf 118757994430600) (lf 118757994430600)) (node (lf 12550840499) (lf 7896044232040197341236) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881991) (lf 15436021862) (lf 122610110881991) (lf 122610110881991)) (node (lf 892989) (lf 8191291214212866113584) (lf 892989) (lf 892989))) (node (node (lf 10805829789) (lf 8634058096983858167836) (lf 10805829789) (lf 10805829789)) (node (lf 11732412989545260630046) (lf 112162400469046) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1004422578034032798) (lf 8781397851398063046664) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3211577))) (node (node (node (lf 221195) (lf 3482023) (lf 221195) (lf 221195)) (node (lf 26940786647049) (lf 117659019165736) (lf 26940786647049) (lf 26940786647049)) (node (lf 7047159817) (lf 8412697194487219961932) (lf 7047159817) (lf 7047159817)) (node (lf 8121032807) (lf 7305604288900155785236) (lf 8121032807) (lf 8121032807))) (node (node (lf 1204243) (lf 14228217940) (lf 1204243) (lf 1204243)) (node (lf 96768634470540) (lf 112161729380396) (lf 96768634470540) (lf 96768634470540)) (node (lf 1712209) (lf 14362083414) (lf 1712209) (lf 1712209)) (node (lf 13577312604388730732592) (lf 8560181053094384680996) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 6862900449933387776138) (lf 810733702350274588) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 93091568025196665124454420) (lf 112162266251316) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526426882133) (lf 936857582399258694) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 7674737355146901635140) (lf 3195149) (lf 3195149))) (node (node (lf 12013854883) (lf 1053928082765594652) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 8634058111277509328950) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 8191237149027105013768) (lf 7181492323) (lf 7181492323)) (lf 3227975))) (node (node (node (lf 112711552966797) (lf 3391869) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318121808009) (lf 1026913082071089192) (lf 97318121808009) (lf 97318121808009)) (node (lf 120410416439491) (lf 8634112166567665778764) (lf 120410416439491) (lf 120410416439491)) (node (lf 15638249640) (lf 8560226080294565445652) (lf 15638249640) (lf 15638249640))) (node (node (lf 10182836931262867980292) (lf 15301640203) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819243183) (lf 981879284283686956) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 119854821277786) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 7305793449980110340134) (lf 2023635) (lf 2023635))) (node (node (lf 88521223397525) (lf 8486340029205837201436) (lf 88521223397525) (lf 88521223397525)) (node (lf 3691421737) (lf 1035926877187604532) (lf 3691421737) (lf 3691421737)) (node (lf 122610245001371) (lf 7674476113383164837896) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326235) (lf 8781587036667273412678) (lf 3326235) (lf 3326235))) (node (node (lf 95119098552483) (lf 7527082322370501181480) (lf 95119098552483) (lf 95119098552483)) (node (lf 55531042021443) (lf 1053942375879884854) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076771388835266596) (lf 8781695088973470040072) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457357)))) (node (node (node (node (lf 286731) (lf 3342687) (lf 286731) (lf 286731)) (node (lf 88859811120685952419553286) (lf 837761896110571560) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 118211393151171) (lf 8634058113476532584506) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108608643271) (lf 7969687071156861091852) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1302667) (lf 1053936880133685292) (lf 1302667) (lf 1302667)) (node (lf 129205167038635) (lf 810742498980167724) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724033677) (lf 119860995244116) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194661) (lf 8191093047033168429088) (lf 7584194661) (lf 7584194661))) (node (node (lf 14429905055) (lf 8043537106642709839900) (lf 14429905055) (lf 14429905055)) (node (lf 11879686313) (lf 11543642156) (lf 11879686313) (lf 11879686313)) (node (lf 118761551708356) (lf 1035953266674679908) (lf 118761551708356) (lf 118761551708356)) (node (lf 135805122822326) (lf 8560181056392919564330) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 12819095707) (lf 8634031075386093895708) (lf 12819095707) (lf 12819095707)) (node (lf 104466155454618) (lf 8633913996089433210934) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690001999) (lf 7674584199774221926408) (lf 53332690001999) (lf 53332690001999)) (node (lf 3457325) (lf 8781695136252470034526) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3441003) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 954855486422417448) (lf 1384489) (lf 1384489)) (node (lf 7047159879) (lf 8043735291414593568844) (lf 7047159879) (lf 7047159879)) (node (lf 9076870068535266394278) (lf 7969903243938975268876) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5436088337) (lf 981886982677020730) (lf 5436088337) (lf 5436088337)) (node (lf 33538393350181) (lf 8486340038001930223660) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449862223) (lf 116556286525524) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994799) (lf 8191102056431446442020) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 32437539397651) (lf 8633850931400998748188) (lf 32437539397651) (lf 32437539397651)) (node (lf 12282388643) (lf 8633913994989921583156) (lf 12282388643) (lf 12282388643)) (node (lf 16577667287) (lf 983152) (lf 16577667287) (lf 16577667287)) (node (lf 3219847) (lf 8560289146082511536176) (lf 3219847) (lf 3219847))) (node (node (lf 1319069) (lf 1026906483659112476) (lf 1319069) (lf 1319069)) (node (lf 11732412989545260630046) (lf 8634031089679745056822) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332555735073) (lf 7305703361494888349704) (lf 53332555735073) (lf 53332555735073)) (lf 3359035))) (node (node (node (lf 1269899) (lf 3424627) (lf 1269899) (lf 1269899)) (node (lf 57727112224777) (lf 8634058103580927934504) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 981896877006602316) (lf 1663051) (lf 1663051)) (node (lf 7584161893) (lf 7231844334202947633172) (lf 7584161893) (lf 7584161893))) (node (node (lf 12013707411) (lf 14362435670) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 8634031084182186917932) (lf 3288719403) (lf 3288719403)) (node (lf 7584096337) (lf 8634112172065223917654) (lf 7584096337) (lf 7584096337)) (node (lf 1007735) (lf 7969930278730879074340) (lf 1007735) (lf 1007735))) (node (node (lf 8043618172539877081226) (lf 7527091322972686172188) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 99517749035156) (lf 954862085102796852) (lf 99517749035156) (lf 99517749035156)) (node (lf 6510288981) (lf 1044949470611832912) (lf 6510288981) (lf 6510288981)) (node (lf 3211535) (lf 7969930296323065118788) (lf 3211535) (lf 3211535))) (node (node (lf 8338730055520019054755) (lf 10469965852) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 1035927976699232310) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 8191246156226359771144) (lf 15369789603) (lf 15369789603)) (lf 3408201))) (node (node (node (lf 7527046286980976582794) (lf 3506557) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 792726454291169416) (lf 1035920281325846568) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8043708269824413548682) (lf 1053954470507790412) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288176133265261609034) (lf 8781695095570539806740) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 14295408787) (lf 15435874315) (lf 14295408787) (lf 14295408787)) (node (lf 16040452267) (lf 1053936877919010860) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 1053962167089184858) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 7969885243834116915238) (lf 1728691) (lf 1728691))) (node (node (lf 87971467575444) (lf 102265050841116) (lf 87971467575444) (lf 87971467575444)) (node (lf 171527438237736) (lf 8634103146174271488052) (lf 171527438237736) (lf 171527438237736)) (node (lf 122060489179290) (lf 7231790284410349322248) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178785) (lf 8781650087062056714310) (lf 3178785) (lf 3178785))) (node (node (lf 125905692565667) (lf 8412526037910170271784) (lf 125905692565667) (lf 125905692565667)) (node (lf 6778560517) (lf 7822338323837052616762) (lf 6778560517) (lf 6778560517)) (node (lf 128108474179749) (lf 6124985642184786214924) (lf 128108474179749) (lf 128108474179749)) (lf 3391829)))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 127004935774371) (lf 837761897721184296) (lf 127004935774371) (lf 127004935774371)) (node (lf 117661570228418) (lf 102262635233338) (lf 117661570228418) (lf 117661570228418)) (node (lf 131407277777063) (lf 7674566187574735667212) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695903) (lf 837768496066019380) (lf 1695903) (lf 1695903)) (node (lf 6862972516324592599178) (lf 7822239236948668891180) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713499443340) (lf 116555749523540) (lf 112713499443340) (lf 112713499443340)) (node (lf 7315693613) (lf 7674737335355692335136) (lf 7315693613) (lf 7315693613))) (node (node (lf 1777813) (lf 8633832917002489233436) (lf 1777813) (lf 1777813)) (node (lf 797232803100295312) (lf 7822239241346715402292) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118761551593620) (lf 128658162139236) (lf 118761551593620) (lf 118761551593620)) (node (lf 1007723) (lf 8560262121186212380714) (lf 1007723) (lf 1007723))) (node (node (lf 14966841503) (lf 963856088607408156) (lf 14966841503) (lf 14966841503)) (node (lf 4094124085) (lf 7822338321638029361206) (lf 4094124085) (lf 4094124085)) (node (lf 12913153249393488019486) (lf 6272640657369000624136) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3244337))) (node (node (node (lf 73735) (lf 3260783) (lf 73735) (lf 73735)) (node (lf 57727112241189) (lf 954855487496159272) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047094341) (lf 954875279242330188) (lf 7047094341) (lf 7047094341)) (node (lf 9076870067985174806694) (lf 8781587004781436207116) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456909) (lf 12483387450) (lf 11879456909) (lf 11879456909)) (node (lf 90673421238057828838834188) (lf 102266124582956) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040730831) (lf 981902374027870294) (lf 16040730831) (lf 16040730831)) (node (lf 131407344681134) (lf 7969786163542802956324) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 102815008792731) (lf 6715425576528734748700) (lf 102815008792731) (lf 102815008792731)) (node (lf 6863008549520194945170) (lf 7822338320538517733428) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804653068487) (lf 738667312957390860) (lf 135804653068487) (lf 135804653068487)) (node (lf 3318163) (lf 7969885257028256448574) (lf 3318163) (lf 3318163))) (node (node (lf 2617548835) (lf 85769960816668) (lf 2617548835) (lf 2617548835)) (node (lf 12819292335) (lf 8043744286519220420662) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738600452128) (lf 8781442887394336833544) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162431))) (node (node (node (lf 42334217674757) (lf 3408249) (lf 42334217674757) (lf 42334217674757)) (node (lf 7046766601) (lf 1035920280117837864) (lf 7046766601) (lf 7046766601)) (node (lf 99740291233317385855918090) (lf 1053954470105055308) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121098345) (lf 8560027921910960783380) (lf 8121098345) (lf 8121098345))) (node (node (lf 1728659) (lf 9329115232) (lf 1728659) (lf 1728659)) (node (lf 3154468903) (lf 963864884700430380) (lf 3154468903) (lf 3154468903)) (node (lf 14027440272) (lf 128657222615126) (lf 14027440272) (lf 14027440272)) (node (lf 1007715) (lf 8560262117887677497380) (lf 1007715) (lf 1007715))) (node (node (lf 33537319477275) (lf 8412535038512355262492) (lf 33537319477275) (lf 33537319477275)) (node (lf 105015642841255) (lf 963869283820683316) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564384981) (lf 999917872787210328) (lf 14564384981) (lf 14564384981)) (node (lf 3326223) (lf 8781623064364780814404) (lf 3326223) (lf 3326223))) (node (node (lf 29140078370853) (lf 7822194198753371848744) (lf 29140078370853) (lf 29140078370853)) (node (lf 13624729795) (lf 12214599734) (lf 13624729795) (lf 13624729795)) (node (lf 15772442819) (lf 7969930263337716285448) (lf 15772442819) (lf 15772442819)) (lf 3162443))) (node (node (node (lf 647185) (lf 10470121500) (lf 647185) (lf 647185)) (node (lf 1044931881915957384) (lf 92367030714408) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8634058124478159274122) (lf 13691125836) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411962027) (lf 7674566195271317061658) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12147990677) (lf 9329115248) (lf 12147990677) (lf 12147990677)) (node (lf 8781505959783715651750) (lf 8634103141776224976940) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569875) (lf 14630715482) (lf 14698569875) (lf 14698569875)) (node (lf 958549) (lf 8191291208715307974694) (lf 958549) (lf 958549))) (node (node (lf 1302559) (lf 918820092333621276) (lf 1302559) (lf 1302559)) (node (lf 171531867422760) (lf 1035926877858742324) (lf 171531867422760) (lf 171531867422760)) (node (lf 6241869909) (lf 5903651732698609958920) (lf 6241869909) (lf 6241869909)) (node (lf 3195173) (lf 8560226109981379395658) (lf 3195173) (lf 3195173))) (node (node (lf 125906229469349) (lf 98967321215016) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840311491) (lf 8486421110491804434490) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909249589412) (lf 7231790286609372577804) (lf 125909249589412) (lf 125909249589412)) (lf 3539285)))) (node (node (node (node (lf 1597587) (lf 3457381) (lf 1597587) (lf 1597587)) (node (lf 127005338427555) (lf 8043699242826365239336) (lf 127005338427555) (lf 127005338427555)) (node (lf 1035945575865442498) (lf 125356808634426) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 131407143526599) (lf 7969759128750899150860) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1140957193) (lf 12080021511) (lf 1140957193) (lf 1140957193)) (node (lf 8633913991695749628042) (lf 8633895976193365557292) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465223) (lf 125358553464916) (lf 5436465223) (lf 5436465223)) (node (lf 62129856929871) (lf 7969930276531855818784) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10805747849) (lf 6641602571436743295004) (lf 10805747849) (lf 10805747849)) (node (lf 3959873587) (lf 819754095744565300) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856315822162) (lf 1053968764158951526) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1007709) (lf 7969876242132420296752) (lf 1007709) (lf 1007709))) (node (node (lf 1297054836638056464) (lf 963856090218020892) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 4094074909) (lf 8486421108292781178934) (lf 4094074909) (lf 4094074909)) (node (lf 122610177982670) (lf 7453232278088559411208) (lf 122610177982670) (lf 122610177982670)) (lf 3473717))) (node (node (node (lf 9740061023700435124228) (lf 3375473) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 2751782921) (lf 8412679160297501147176) (lf 2751782921) (lf 2751782921)) (node (lf 7046995977) (lf 963882477960216652) (lf 7046995977) (lf 7046995977)) (node (lf 7047274597) (lf 8560289126291302236172) (lf 7047274597) (lf 7047274597))) (node (node (lf 11879587985) (lf 13691347020) (lf 11879587985) (lf 11879587985)) (node (lf 95119232770189) (lf 8412634126500250615852) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 1035945568885276758) (lf 14966972615) (lf 14966972615)) (node (lf 62129856716849) (lf 7969876235535350530084) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 120409073885339) (lf 8043591149838238384156) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094074917) (lf 8412634130898297126964) (lf 4094074917) (lf 4094074917)) (node (lf 9076798002144061571270) (lf 999883787524096026) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178761) (lf 8560226103384309628990) (lf 3178761) (lf 3178761))) (node (node (lf 11476967587) (lf 125354795368476) (lf 11476967587) (lf 11476967587)) (node (lf 1564849) (lf 8634040096878999814198) (lf 1564849) (lf 1564849)) (node (lf 6913040483) (lf 8560145008904202862600) (lf 6913040483) (lf 6913040483)) (lf 3350935))) (node (node (node (lf 81000834017446539126980612) (lf 3506553) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128104447402149) (lf 11275075624) (lf 128104447402149) (lf 128104447402149)) (node (lf 129206509478091) (lf 8634103159368411021388) (lf 129206509478091) (lf 129206509478091)) (node (lf 128108608659625) (lf 8560181044298291658772) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 29139004465171) (lf 125352379449351) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449468967) (lf 117659287601196) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 1026940568519573594) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 7969759143044550311974) (lf 811059) (lf 811059))) (node (node (lf 33537319477269) (lf 100066027552796) (lf 33537319477269) (lf 33537319477269)) (node (lf 135802505322663) (lf 8634058110177997701172) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608357357961290) (lf 5903588682303826657288) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195163) (lf 8560199086184591867974) (lf 3195163) (lf 3195163))) (node (node (lf 55528894341157) (lf 774711502401011752) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235375299) (lf 125356540198966) (lf 15235375299) (lf 15235375299)) (node (lf 59930162274341) (lf 8191327221019652587528) (lf 59930162274341) (lf 59930162274341)) (lf 3342667))) (node (node (node (lf 385055) (lf 1053934681110429736) (lf 385055) (lf 385055)) (node (lf 58827831877675) (lf 6862999537914772619308) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 8634040113371674230868) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857656139946) (lf 7969759136447480545306) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 954862087519248530) (lf 1138808) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 62125695672337) (lf 8634112148975479734316) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762974726248130400632900) (lf 15435874400) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147479) (lf 8560262118987189125158) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228112411) (lf 918820093407363100) (lf 4228112411) (lf 4228112411)) (node (lf 94905178124558541550665754) (lf 128654940913716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321741) (lf 7231844327605877866504) (lf 6510321741) (lf 6510321741)) (node (lf 3260711) (lf 8191327260602071187536) (lf 3260711) (lf 3260711))) (node (node (lf 1026919682362613922) (lf 7896026211044618059816) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 125358017388738) (lf 8043735281518988918842) (lf 125358017388738) (lf 125358017388738)) (node (lf 61029942616103) (lf 7969660049559096819724) (lf 61029942616103) (lf 61029942616103)) (lf 3391835))))) (node (node (node (node (node (lf 286725) (lf 3162463) (lf 286725) (lf 286725)) (node (lf 88858040197222780681601030) (lf 100066832859176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6912860231) (lf 117660227125306) (lf 6912860231) (lf 6912860231)) (node (lf 108203214782563847118798886) (lf 7231817308207136849932) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1302673) (lf 11275427880) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 8486313016404165951532) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724082885) (lf 8634058127770183745620) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742821) (lf 8781623041275036631066) (lf 7315742821) (lf 7315742821))) (node (node (lf 1761463) (lf 7527028272577902870556) (lf 1761463) (lf 1761463)) (node (lf 97318524526761) (lf 1053936878858616876) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311307530437) (lf 917600) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781975) (lf 7969786166841337839658) (lf 16577781975) (lf 16577781975))) (node (node (lf 12819112095) (lf 954848889352650780) (lf 12819112095) (lf 12819112095)) (node (lf 105015911211163) (lf 7896044233139708969014) (lf 105015911211163) (lf 105015911211163)) (node (lf 105180088500219139439820828) (lf 6125057697579801018376) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3195179) (lf 8781695128555888640080) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483101701) (lf 3457383) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981128999074) (lf 918826691014000680) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5973352519) (lf 102262635364410) (lf 5973352519) (lf 5973352519)) (node (lf 131407143297191) (lf 7674737324360576057356) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473609) (lf 12214255623) (lf 3288473609) (lf 3288473609)) (node (lf 59926672416811) (lf 7822257251347178405932) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449731147) (lf 1053958868554301524) (lf 7449731147) (lf 7449731147)) (node (lf 13503521126143398363182) (lf 8781695102167609573408) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1269787) (lf 774704904257503260) (lf 1269787) (lf 1269787)) (node (lf 12148170915) (lf 837768493180338228) (lf 12148170915) (lf 12148170915)) (node (lf 14967054551) (lf 128650914431082) (lf 14967054551) (lf 14967054551)) (node (lf 761917) (lf 8560226095687728234544) (lf 761917) (lf 761917))) (node (node (lf 10805829789) (lf 981870488190664732) (lf 10805829789) (lf 10805829789)) (node (lf 1432179320012849198) (lf 8043735279319965663286) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 53332690018385) (lf 7674611221371986198536) (lf 53332690018385) (lf 53332690018385)) (lf 3227961))) (node (node (node (lf 352267) (lf 3506545) (lf 352267) (lf 352267)) (node (lf 57727649128485) (lf 981877084186689576) (lf 57727649128485) (lf 57727649128485)) (node (lf 12101532535098593296452) (lf 8486484170782192386124) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 66527500754985) (lf 7674539170375017906196) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1812111379) (lf 117657073090646) (lf 1812111379) (lf 1812111379)) (node (lf 95119165653132) (lf 8043735273822407524396) (lf 95119165653132) (lf 95119165653132)) (node (lf 6510223437) (lf 8634103164865969160278) (lf 6510223437) (lf 6510223437)) (node (lf 974965) (lf 7674755351953225105444) (lf 974965) (lf 974965))) (node (node (lf 8043492070650799079562) (lf 810733702887145500) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 99517816152213) (lf 7896161325630509187124) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288983) (lf 972886379418288198) (lf 6510288983) (lf 6510288983)) (node (lf 3244301) (lf 7969885260326791331908) (lf 3244301) (lf 3244301))) (node (node (lf 15235080355) (lf 128653330300956) (lf 15235080355) (lf 15235080355)) (node (lf 4765294659) (lf 981884781841825846) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 8560172030501967134728) (lf 15504023779) (lf 15504023779)) (lf 3260743))) (node (node (node (lf 774704907479523466) (lf 3416479) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 128104984289445) (lf 125355600674856) (lf 128104984289445) (lf 128104984289445)) (node (lf 129206509461699) (lf 1035940071998275660) (lf 129206509461699) (lf 129206509461699)) (node (lf 15638233256) (lf 8191327227616722354196) (lf 15638233256) (lf 15638233256))) (node (node (lf 10182981059645553156100) (lf 15301959780) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16040468655) (lf 981879284820557868) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 14630518874) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 7674728331454972461094) (lf 2023603) (lf 2023603))) (node (node (lf 88521223397517) (lf 8633913981795782049820) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120623157) (lf 98963563479092) (lf 8120623157) (lf 8120623157)) (node (lf 120410684874907) (lf 8559919828922833928200) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391773) (lf 8191327255104513048646) (lf 3391773) (lf 3391773))) (node (node (lf 99517145063587) (lf 7822230227550390878248) (lf 99517145063587) (lf 99517145063587)) (node (lf 5704884293) (lf 128655075131446) (lf 5704884293) (lf 5704884293)) (node (lf 107598678076773038304034852) (lf 5682263784414951669772) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3490125)))) (node (node (node (node (lf 548875) (lf 3408225) (lf 548875) (lf 548875)) (node (lf 88859811120685952352403462) (lf 8412553059507934543912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007486173379) (lf 981886981401952314) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108608643239) (lf 6125039685380314759180) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1433739) (lf 94567329038380) (lf 1433739) (lf 1433739)) (node (lf 102816082649251) (lf 98967589650476) (lf 102816082649251) (lf 102816082649251)) (node (lf 114362968260804) (lf 1026937269984690260) (lf 114362968260804) (lf 114362968260804)) (node (lf 7584194637) (lf 8560027928508030550048) (lf 7584194637) (lf 7584194637))) (node (node (lf 117659959279762) (lf 756690505747988508) (lf 117659959279762) (lf 117659959279762)) (node (lf 97318390276241) (lf 11543707692) (lf 97318390276241) (lf 97318390276241)) (node (lf 118761551708308) (lf 126459138850916) (lf 118761551708308) (lf 118761551708308)) (node (lf 8121147497) (lf 8191291210914331230250) (lf 8121147497) (lf 8121147497))) (node (node (lf 14966579355) (lf 954848890426392604) (lf 14966579355) (lf 14966579355)) (node (lf 104466155389082) (lf 837769593765707830) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690001951) (lf 7969732104954111623176) (lf 53332690001951) (lf 53332690001951)) (lf 3522861))) (node (node (node (lf 4630618117) (lf 3457387) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 8412670153098246389800) (lf 26940786663461) (lf 26940786663461)) (node (lf 5973270537) (lf 954875277631717452) (lf 5973270537) (lf 5973270537)) (node (lf 8781695141208057757862) (lf 7969930265536739541004) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5436219409) (lf 1053944576715079738) (lf 5436219409) (lf 5436219409)) (node (lf 26941055082509) (lf 8633913990591875072044) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 14227996756) (lf 14027448523) (lf 14027448523)) (node (lf 131407344877774) (lf 8560036937906308562980) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 50031738724379) (lf 774704905331245084) (lf 50031738724379) (lf 50031738724379)) (node (lf 12282388627) (lf 837768494254080052) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631495) (lf 972852294557827080) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227907) (lf 8781695110963702595632) (lf 3227907) (lf 3227907))) (node (node (lf 10805813393) (lf 1035913683048071196) (lf 10805813393) (lf 10805813393)) (node (lf 12819325111) (lf 954863184077553718) (lf 12819325111) (lf 12819325111)) (node (lf 53332287299617) (lf 7674638242969750470664) (lf 53332287299617) (lf 53332287299617)) (lf 3391803))) (node (node (node (lf 1400971) (lf 3506547) (lf 1400971) (lf 1400971)) (node (lf 3288670217) (lf 981877085797302312) (lf 3288670217) (lf 3288670217)) (node (lf 58829979623499) (lf 119860458373196) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121032805) (lf 7305631310497920057364) (lf 8121032805) (lf 8121032805))) (node (node (lf 14161191059) (lf 119856096346202) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 954857686519414828) (lf 3288719399) (lf 3288719399)) (node (lf 14027440332) (lf 1035945569556414550) (lf 14027440332) (lf 14027440332)) (node (lf 974947) (lf 8560226089090658467876) (lf 974947) (lf 974947))) (node (node (lf 1286173) (lf 7822239228152575868956) (lf 1286173) (lf 1286173)) (node (lf 12148048020) (lf 116560312827956) (lf 12148048020) (lf 12148048020)) (node (lf 66526963769429) (lf 1044949471014486096) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244303) (lf 8560226106682844512324) (lf 3244303) (lf 3244303))) (node (node (lf 1351717) (lf 6641602578033813061672) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 1053942375477149750) (lf 13624713411) (lf 13624713411)) (node (lf 15772475619) (lf 8560181037701221892104) (lf 15772475619) (lf 15772475619)) (lf 3424585))) (node (node (node (lf 918828892453707914) (lf 3539325) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1044931881915957412) (lf 126455112319016) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8634004080183119200394) (lf 1053954471044661324) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 109412288176133265261609002) (lf 6125039693076896153626) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 99516339626131) (lf 128652189499498) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226791) (lf 94565516967980) (lf 12819226791) (lf 12819226791)) (node (lf 14430134467) (lf 1053962167626055770) (lf 14430134467) (lf 14430134467)) (node (lf 135255098540210) (lf 8560181054193896308774) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 87971467575436) (lf 7822338307344378200092) (lf 87971467575436) (lf 87971467575436)) (node (lf 1405189058061565992) (lf 1026919678603984948) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 120410617757850) (lf 7305577260705321746440) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211553) (lf 8781695123058330501190) (lf 3211553) (lf 3211553))) (node (node (lf 125906229436579) (lf 8486313014205142695976) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042086981) (lf 8043699252721969889338) (lf 55531042086981) (lf 55531042086981)) (node (lf 127558718603460) (lf 6272559594774731063308) (lf 127558718603460) (lf 127558718603460)) (lf 3424597)))) (node (node (node (node (lf 1335435) (lf 3375461) (lf 1335435) (lf 1335435)) (node (lf 100617059377319) (lf 102265856147496) (lf 100617059377319) (lf 100617059377319)) (node (lf 126457663250626) (lf 12483035194) (lf 126457663250626) (lf 126457663250626)) (node (lf 135805324288199) (lf 7969714092754625363980) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1695919) (lf 98965375549492) (lf 1695919) (lf 1695919)) (node (lf 8633859947400709554314) (lf 7896026213243641315372) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114362968211596) (lf 116556286394452) (lf 114362968211596) (lf 114362968211596)) (node (lf 7315497005) (lf 7969885240535582031904) (lf 7315497005) (lf 7315497005))) (node (node (lf 1319049) (lf 756690506821730332) (lf 1319049) (lf 1319049)) (node (lf 1466419) (lf 7896026217641687826484) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 125352379547748) (lf 1761367) (lf 1761367)) (node (lf 1007707) (lf 8781623050071129653290) (lf 1007707) (lf 1007707))) (node (node (lf 1318945) (lf 8412679153700431380508) (lf 1318945) (lf 1318945)) (node (lf 4094124077) (lf 7896125297933001785398) (lf 4094124077) (lf 4094124077)) (node (lf 12913148743045081579550) (lf 6494001586253917896712) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3309873))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (node (lf 3288670247) (lf 954855488033030184) (lf 3288670247) (lf 3288670247)) (node (lf 5436383241) (lf 116561923440716) (lf 5436383241) (lf 5436383241)) (node (lf 1908841) (lf 8191327223218675843084) (lf 1908841) (lf 1908841))) (node (node (lf 14026940557) (lf 981896878281670732) (lf 14026940557) (lf 14026940557)) (node (lf 90673421238059478307602444) (lf 7822338316140471222316) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893198023) (lf 981902374564741206) (lf 13893198023) (lf 13893198023)) (node (lf 131407076245678) (lf 8560081973902582349860) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 120407194837147) (lf 6862999529118679597084) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482805) (lf 7896125296833490157620) (lf 1482805) (lf 1482805)) (node (lf 14967038151) (lf 936825696159399948) (lf 14967038151) (lf 14967038151)) (node (lf 3326211) (lf 8560181067388035842110) (lf 3326211) (lf 3326211))) (node (node (lf 2885984291) (lf 10469769244) (lf 2885984291) (lf 2885984291)) (node (lf 12819292319) (lf 963870382258569270) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738332016672) (lf 7305766411889671651336) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3244351))) (node (node (node (lf 42334217805837) (lf 3424633) (lf 42334217805837) (lf 42334217805837)) (node (lf 89464347790445215167578120) (lf 1053934678895755304) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 99740291233317385788735498) (lf 112157703012428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642281) (lf 8191102047635353419796) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12013756563) (lf 1138784) (lf 12013756563) (lf 12013756563)) (node (lf 4228243499) (lf 8412679162496524402732) (lf 4228243499) (lf 4228243499)) (node (lf 14027423888) (lf 117655798153302) (lf 14027423888) (lf 14027423888)) (node (lf 1007699) (lf 8781623046772594769956) (lf 1007699) (lf 1007699))) (node (node (lf 15944730714125) (lf 8633895967397272535068) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292339) (lf 963869284357554228) (lf 12819292339) (lf 12819292339)) (node (lf 14564376788) (lf 1044953869060997208) (lf 14564376788) (lf 14564376788)) (node (lf 3195157) (lf 8560289157077627813956) (lf 3195157) (lf 3195157))) (node (node (lf 55528357437477) (lf 7895981175048344272936) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161600707) (lf 8486529194683838267446) (lf 14161600707) (lf 14161600707)) (node (lf 15772442787) (lf 8191291192222633558024) (lf 15772442787) (lf 15772442787)) (lf 3195211))) (node (node (node (lf 253963) (lf 810740295393411079) (lf 253963) (lf 253963)) (node (lf 1044931881915941000) (lf 11275206696) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1679437) (lf 13691191372) (lf 1679437) (lf 1679437)) (node (lf 131407411765419) (lf 7969714100451206758426) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14295474325) (lf 1138800) (lf 14295474325) (lf 14295474325)) (node (lf 1450033) (lf 1026915280557473836) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 125352379449440) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958517) (lf 8560226090190170095654) (lf 958517) (lf 958517))) (node (node (lf 2214846491) (lf 8412634117704157593628) (lf 2214846491) (lf 2214846491)) (node (lf 1531963) (lf 1035926878395613236) (lf 1531963) (lf 1531963)) (node (lf 6241869901) (lf 7305604282303086018568) (lf 6241869901) (lf 6241869901)) (node (lf 3162407) (lf 8781587038866296668234) (lf 3162407) (lf 3162407))) (node (node (lf 125906229502117) (lf 6863008542915004121128) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182403) (lf 918836586081779770) (lf 125908377182403) (lf 125908377182403)) (node (lf 127558718357668) (lf 7305577262904345001996) (lf 127558718357668) (lf 127558718357668)) (lf 3359063)))) (node (node (node (node (lf 1597603) (lf 3506533) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 918826689403387944) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436399685) (lf 126456320278586) (lf 5436399685) (lf 5436399685)) (node (lf 131407143526567) (lf 7674638245168773726220) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214731789) (lf 12080021515) (lf 2214731789) (lf 2214731789)) (node (lf 1417261) (lf 819749697698054188) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 8634112170965712289876) (lf 6376005711) (lf 6376005711)) (node (lf 62129856897103) (lf 8560226086891635212320) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14563942549) (lf 6715389547731715719196) (lf 14563942549) (lf 14563942549)) (node (lf 3691405347) (lf 819754096281436212) (lf 3691405347) (lf 3691405347)) (node (lf 12618104419557713788998) (lf 128658296356966) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1007677) (lf 7674737344151785357360) (lf 1007677) (lf 1007677))) (node (node (lf 1297089471455674396) (lf 117658213859356) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 4094009373) (lf 8633995060882726027318) (lf 4094009373) (lf 4094009373)) (node (lf 122610177982622) (lf 7674593206973476683784) (lf 122610177982622) (lf 122610177982622)) (lf 3506485))) (node (node (node (lf 11342585993) (lf 3408241) (lf 11342585993) (lf 11342585993)) (node (lf 7046766631) (lf 8486466136592473571368) (lf 7046766631) (lf 7046766631)) (node (lf 7047159889) (lf 963882478497087564) (lf 7047159889) (lf 7047159889)) (node (lf 66528037642343) (lf 8781695091172493295628) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14027071633) (lf 963886877818667092) (lf 14027071633) (lf 14027071633)) (node (lf 97318390243469) (lf 8633995055385167888428) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 1053959967663194198) (lf 16040714439) (lf 16040714439)) (node (lf 62129454063665) (lf 8191237164420267802660) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 102815008776339) (lf 810733701276532764) (lf 102815008776339) (lf 102815008776339)) (node (lf 4094074901) (lf 8633995059783214399540) (lf 4094074901) (lf 4094074901)) (node (lf 1777753) (lf 1044925281758674980) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 8191327250706466537534) (lf 3227913) (lf 3227913))) (node (node (lf 12013838499) (lf 1035913683719208988) (lf 12013838499) (lf 12013838499)) (node (lf 1564833) (lf 963870383869182006) (lf 1564833) (lf 1564833)) (node (lf 7181475939) (lf 7305793433487435923464) (lf 7181475939) (lf 7181475939)) (lf 3547567))) (node (node (node (lf 95118293082253) (lf 3187075) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318121824393) (lf 8486529186987256873000) (lf 97318121824393) (lf 97318121824393)) (node (lf 120410282221763) (lf 1026932872743518284) (lf 120410282221763) (lf 120410282221763)) (node (lf 15638249700) (lf 7674755343157132083220) (lf 15638249700) (lf 15638249700))) (node (node (lf 46732801122323) (lf 125352379449355) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449600047) (lf 981879283209945132) (lf 7449600047) (lf 7449600047)) (node (lf 5704933395) (lf 1035947767908532314) (lf 5704933395) (lf 5704933395)) (node (lf 679987) (lf 8560054953404329705510) (lf 679987) (lf 679987))) (node (node (lf 33537050976269) (lf 7822257242551085383708) (lf 33537050976269) (lf 33537050976269)) (node (lf 16577454263) (lf 981883682330198068) (lf 16577454263) (lf 16577454263)) (node (lf 104576584825608357357961242) (lf 7231754255613330292744) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244315) (lf 7969930297422576746566) (lf 3244315) (lf 3244315))) (node (node (lf 88253503491431971867082756) (lf 774711502937882664) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8338874188302428700867) (lf 1035927977370370102) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 8560262102494514708488) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3375437))) (node (node (node (lf 647199) (lf 92368305782824) (lf 647199) (lf 647199)) (node (lf 90067113590792198824411146) (lf 7527082324569524437036) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114947140) (lf 963886876006727764) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130857655943338) (lf 7969903251635556663322) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1499283) (lf 6346436651858344083484) (lf 1499283) (lf 1499283)) (node (lf 11215841098488869093392) (lf 1035922479812231212) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400632852) (lf 128650377511008) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147447) (lf 8781623047872106397734) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375596059) (lf 918820093944234012) (lf 6375596059) (lf 6375596059)) (node (lf 94905178124558541550600218) (lf 98964100481076) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321693) (lf 7305631303900850290696) (lf 6510321693) (lf 6510321693)) (node (lf 3309863) (lf 8560262142076933308496) (lf 3309863) (lf 3309863))) (node (node (lf 1026919682631049378) (lf 819747497601056808) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125358554259650) (lf 954865382027067450) (lf 125358554259650) (lf 125358554259650)) (node (lf 57731273252903) (lf 8191020978444014092300) (lf 57731273252903) (lf 57731273252903)) (lf 3440987))))) (node (node (node (node (node (lf 548869) (lf 3277151) (lf 548869) (lf 548869)) (node (lf 88859811084653856798556166) (lf 7527109343968265453608) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6912925767) (lf 981886979791339578) (lf 6912925767) (lf 6912925767)) (node (lf 108203214755541699262988326) (lf 7305604284502109274124) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1433745) (lf 810742500255236140) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 8633886968994110799916) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082829) (lf 981901274516242516) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742797) (lf 8781695098869074690074) (lf 7315742797) (lf 7315742797))) (node (node (lf 12282224787) (lf 7822176177757792567324) (lf 12282224787) (lf 12282224787)) (node (lf 11879702701) (lf 128654404042796) (lf 11879702701) (lf 11879702701)) (node (lf 117112149942421) (lf 983136) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 7674728333653995716650) (lf 16577781943) (lf 16577781943))) (node (node (lf 14966595743) (lf 8412670146501176623132) (lf 14966595743) (lf 14966595743)) (node (lf 102816351084699) (lf 837769592691966006) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 6493992579054663139336) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 8560289168072744091736) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630585349) (lf 3359083) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531660455) (lf 112161460944936) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7047094343) (lf 12483166266) (lf 7047094343) (lf 7047094343)) (node (lf 135805189808295) (lf 8560181039900245147660) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5435957257) (lf 12214255627) (lf 5435957257) (lf 5435957257)) (node (lf 33538124898341) (lf 837764095133827116) (lf 33538124898341) (lf 33538124898341)) (node (lf 6375989319) (lf 1053958869091172436) (lf 6375989319) (lf 6375989319)) (node (lf 13503516619794991923246) (lf 6494001601647080685604) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 32437673631771) (lf 8412490002516081475612) (lf 32437673631771) (lf 32437673631771)) (node (lf 12148170899) (lf 8412553066105004310580) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 15704391786) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020074998952721350716) (lf 8560262124484747264048) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1319071) (lf 981870488727535644) (lf 1319071) (lf 1319071)) (node (lf 1432179320012783646) (lf 954863183003811894) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 53332690018337) (lf 8560054936911655288840) (lf 53332690018337) (lf 53332690018337)) (lf 3277113))) (node (node (node (lf 614411) (lf 3359091) (lf 614411) (lf 614411)) (node (lf 2751766537) (lf 8412697174696010661928) (lf 2751766537) (lf 2751766537)) (node (lf 12101532535098593296392) (lf 8634058123372137234508) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 7047274537) (lf 7969687075554907602964) (lf 7047274537) (lf 7047274537))) (node (node (lf 1220755) (lf 1035945571368353878) (lf 1220755) (lf 1220755)) (node (lf 96768634421388) (lf 954857685445673004) (lf 96768634421388) (lf 96768634421388)) (node (lf 7583965261) (lf 1026938370838528086) (lf 7583965261) (lf 7583965261)) (node (lf 958563) (lf 7969903257133114802212) (lf 958563) (lf 958563))) (node (node (lf 8043618172539944263818) (lf 98966515908636) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12148162724) (lf 954862083492184116) (lf 12148162724) (lf 12148162724)) (node (lf 66526963769431) (lf 1044943973456347206) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260685) (lf 8560181070686570725444) (lf 3260685) (lf 3260685))) (node (node (lf 12013887651) (lf 85769960947740) (lf 12013887651) (lf 12013887651)) (node (lf 5033730115) (lf 981884782378696758) (lf 5033730115) (lf 5033730115)) (node (lf 15772459235) (lf 7674737322161552801800) (lf 15772459235) (lf 15772459235)) (lf 3293511))) (node (node (node (lf 918820095555379338) (lf 3441021) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 128104447385737) (lf 8634112146776456478760) (lf 128104447385737) (lf 128104447385737)) (node (lf 129207314800843) (lf 1035940072535146572) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 8560262109091584475156) (lf 1925227) (lf 1925227))) (node (node (lf 10537312403) (lf 126453166243942) (lf 10537312403) (lf 10537312403)) (node (lf 11745452199) (lf 119858310889516) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 125358956118106) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 7969876236634862157862) (lf 1859795) (lf 1859795))) (node (node (lf 86322065875085) (lf 837755300114546716) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120623145) (lf 98964100350004) (lf 8120623145) (lf 8120623145)) (node (lf 122060489244874) (lf 5682263782215928414216) (lf 122060489244874) (lf 122060489244874)) (node (lf 3522845) (lf 8560262136579375169606) (lf 3522845) (lf 3522845))) (node (node (lf 125905424130211) (lf 7896017203845363302440) (lf 125905424130211) (lf 125905424130211)) (node (lf 6778626117) (lf 12214730806) (lf 6778626117) (lf 6778626117)) (node (lf 128108474425509) (lf 5903624713299868942348) (lf 128108474425509) (lf 128108474425509)) (lf 3539277)))) (node (node (node (node (lf 548899) (lf 3440993) (lf 548899) (lf 548899)) (node (lf 96218610196643) (lf 8633913988392851816488) (lf 96218610196643) (lf 96218610196643)) (node (lf 127008023044291) (lf 119859250413626) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726957799) (lf 7231844329804901122060) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1695883) (lf 94566053412871) (lf 1695883) (lf 1695883)) (node (lf 129205167055019) (lf 6863008545114027376684) (lf 129205167055019) (lf 129205167055019)) (node (lf 936861435992506508) (lf 1035944469373648980) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584194605) (lf 7674728328156437577760) (lf 7584194605) (lf 7584194605))) (node (node (lf 1319061) (lf 8412471988117571960860) (lf 1319061) (lf 1319061)) (node (lf 11879686289) (lf 6863008549512073887796) (lf 11879686289) (lf 11879686289)) (node (lf 972894631594852500) (lf 1053967664647323748) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121032793) (lf 8560226092389193351210) (lf 8121032793) (lf 8121032793))) (node (node (lf 1564831) (lf 954848890963263516) (lf 1564831) (lf 1564831)) (node (lf 102816283967642) (lf 837769594302578742) (lf 102816283967642) (lf 102816283967642)) (node (lf 105784551419033653416149022) (lf 8560027915313891016712) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178801))) (node (node (node (lf 2483200005) (lf 3506539) (lf 2483200005) (lf 2483200005)) (node (lf 2751782949) (lf 8486457129393218813992) (lf 2751782949) (lf 2751782949)) (node (lf 7047012361) (lf 8634031101774372962380) (lf 7047012361) (lf 7047012361)) (node (lf 9076843046387410583718) (lf 8191291194421656813580) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9731940489) (lf 102262634921995) (lf 9731940489) (lf 9731940489)) (node (lf 90673421238059478307651620) (lf 837764096207568940) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027448519) (lf 14228062292) (lf 14027448519) (lf 14027448519)) (node (lf 131407344877742) (lf 8781397866791225835556) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 85232590831888008332066826) (lf 774704905868115996) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12550824099) (lf 837768494790950964) (lf 12550824099) (lf 12550824099)) (node (lf 14967038163) (lf 666609718516678668) (lf 14967038163) (lf 14967038163)) (node (lf 3260675) (lf 7969876249829001691198) (lf 3260675) (lf 3260675))) (node (node (lf 1319057) (lf 1053928081825988636) (lf 1319057) (lf 1319057)) (node (lf 12819325103) (lf 954863184614424630) (lf 12819325103) (lf 12819325103)) (node (lf 12986944728738600517712) (lf 7969786148149640167432) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440955))) (node (node (node (lf 1663115) (lf 3252619) (lf 1663115) (lf 1663115)) (node (lf 7046832169) (lf 119858042454056) (lf 7046832169) (lf 7046832169)) (node (lf 99739700883462732043010058) (lf 1026932871938179148) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500738601) (lf 7674566191972782178324) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1269907) (lf 119856096542810) (lf 1269907) (lf 1269907)) (node (lf 4228259887) (lf 954857687056285740) (lf 4228259887) (lf 4228259887)) (node (lf 114912791199888) (lf 126458199326806) (lf 114912791199888) (lf 114912791199888)) (node (lf 974931) (lf 8781587017975575740452) (lf 974931) (lf 974931))) (node (node (lf 18143888236565) (lf 7896026204447548293148) (lf 18143888236565) (lf 18143888236565)) (node (lf 1499191) (lf 963869282746941492) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 1071971068376105040) (lf 8120901717) (lf 8120901717)) (node (lf 3260687) (lf 8191327254005001420868) (lf 3260687) (lf 3260687))) (node (node (lf 29140078338083) (lf 6862963506918730334248) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161584323) (lf 100063075106870) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 7674755336560062316552) (lf 15504007363) (lf 15504007363)) (lf 3457353))) (node (node (node (lf 253969) (lf 3383707) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 1053934679298490408) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8634058124478226456714) (lf 128656551526476) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 109412288167125515646877738) (lf 7231844337501482516506) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 117108525670547) (lf 128652189565034) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452263) (lf 94566053838892) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 128657491050586) (lf 14430134419) (lf 14430134419)) (node (lf 991349) (lf 8560199068592405823526) (lf 991349) (lf 991349))) (node (node (lf 86321998758028) (lf 7896125283639350624284) (lf 86321998758028) (lf 86321998758028)) (node (lf 171531867439156) (lf 1026919679140855860) (lf 171531867439156) (lf 171531867439156)) (node (lf 999919527894007962) (lf 7674512142180183867400) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244321) (lf 7969930299621600002122) (lf 3244321) (lf 3244321))) (node (node (lf 99517413531813) (lf 810740299420041256) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042021381) (lf 918836585008037946) (lf 55531042021381) (lf 55531042021381)) (node (lf 127558718603428) (lf 6493920523659648335884) (lf 127558718603428) (lf 127558718603428)) (lf 3473749)))) (node (node (node (node (lf 1597579) (lf 3391845) (lf 1597579) (lf 1597579)) (node (lf 127005338443943) (lf 7822338313941447966760) (lf 127005338443943) (lf 127005338443943)) (node (lf 126458200121538) (lf 8634103149472806371386) (lf 126458200121538) (lf 126458200121538)) (node (lf 135805324288167) (lf 7969732107153134878732) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 927837191354318986) (lf 98964099989515) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 8633913991695816810634) (lf 8043600165833586163756) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1695823) (lf 14227865684) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 8560181050895361425440) (lf 1957999) (lf 1957999))) (node (node (lf 1777825) (lf 756690507358601244) (lf 1777825) (lf 1777825)) (node (lf 3691421747) (lf 819754094670823476) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 15301738596) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007675) (lf 8781695107665167712298) (lf 1007675) (lf 1007675))) (node (node (lf 53328528793629) (lf 8634040082585348653084) (lf 53328528793629) (lf 53328528793629)) (node (lf 4094124061) (lf 8043699250522946633782) (lf 4094124061) (lf 4094124061)) (node (lf 122610245099727) (lf 7231871349203642138632) (lf 122610245099727) (lf 122610245099727)) (lf 3391797))) (node (node (node (lf 581639) (lf 3309935) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 116559507521576) (lf 26940786663433) (lf 26940786663433)) (node (lf 7047159877) (lf 8043744298613848326220) (lf 7047159877) (lf 7047159877)) (node (lf 62129454243941) (lf 8560262104693537964044) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11879456905) (lf 112159514951756) (lf 11879456905) (lf 11879456905)) (node (lf 97318390292645) (lf 8043699245025388494892) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 119861129461846) (lf 14966972619) (lf 14966972619)) (node (lf 62129856913489) (lf 8781442902787499622436) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 102814874558611) (lf 7527082315773431414812) (lf 102814874558611) (lf 102814874558611)) (node (lf 3557187621) (lf 8043699249423435006004) (lf 3557187621) (lf 3557187621)) (node (lf 16577716439) (lf 936825696562053132) (lf 16577716439) (lf 16577716439)) (node (lf 3482023) (lf 7969930293024530235454) (lf 3482023) (lf 3482023))) (node (node (lf 2886000675) (lf 8634103132980131954716) (lf 2886000675) (lf 2886000675)) (node (lf 860289795624386718) (lf 8412679167994082541622) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 12986944727638820388896) (lf 7674701293364533772296) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3277119))) (node (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318121824421) (lf 92366493712424) (lf 97318121824421) (lf 97318121824421)) (node (lf 113813212455107) (lf 112158239883340) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584161833) (lf 7969876226739257507860) (lf 7584161833) (lf 7584161833))) (node (node (lf 14161240211) (lf 1053967666459263076) (lf 14161240211) (lf 14161240211)) (node (lf 7449468971) (lf 8634040091381441675308) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 14362214486) (lf 1728595) (lf 1728595)) (node (lf 1007667) (lf 8560289139485441769508) (lf 1007667) (lf 1007667))) (node (node (lf 33537051025429) (lf 819740901605031964) (lf 33537051025429) (lf 33537051025429)) (node (lf 12282388647) (lf 117659824472116) (lf 12282388647) (lf 12282388647)) (node (lf 1794139) (lf 5460866824533992112136) (lf 1794139) (lf 1794139)) (node (lf 3227925) (lf 8781695121958818873412) (lf 3227925) (lf 3227925))) (node (node (lf 55528894308389) (lf 8486276985408123666472) (lf 55528894308389) (lf 55528894308389)) (node (lf 15235342531) (lf 1026920778115612726) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 8560226073697495678984) (lf 1876069) (lf 1876069)) (lf 3260747))) (node (node (node (lf 385035) (lf 810740295393411083) (lf 385035) (lf 385035)) (node (lf 1400875) (lf 11275272232) (lf 1400875) (lf 1400875)) (node (lf 51132727140427) (lf 963886874932985940) (lf 51132727140427) (lf 51132727140427)) (node (lf 129207851638955) (lf 7969732114849716273178) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14295670933) (lf 983047) (lf 14295670933) (lf 14295670933)) (node (lf 62125695688749) (lf 1026915281094344748) (lf 62125695688749) (lf 62125695688749)) (node (lf 1744981) (lf 15301640288) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 8781587019075087368230) (lf 2023543) (lf 2023543))) (node (node (lf 4228128799) (lf 8486421093999130017820) (lf 4228128799) (lf 4228128799)) (node (lf 34638576050203) (lf 126455917625396) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869853) (lf 7674539163777948139528) (lf 6241869853) (lf 6241869853)) (node (lf 3211559) (lf 8560262138778398425162) (lf 3211559) (lf 3211559))) (node (node (lf 810742502202319010) (lf 7527091329569755938856) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 125908377247941) (lf 918836586618650682) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 7453151215494289850380) (lf 1892455) (lf 1892455)) (lf 3424599)))) (node (node (node (node (lf 106663500726410) (lf 3539301) (lf 106663500726410) (lf 106663500726410)) (node (lf 127005875364007) (lf 8412634124301227360296) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973270597) (lf 1053944574903140410) (lf 5973270597) (lf 5973270597)) (node (lf 127008828350631) (lf 7969786150348663422988) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473613) (lf 12080734260) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131685) (lf 819749698234925100) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 1035944470044786772) (lf 7449747535) (lf 7449747535)) (node (lf 62129856897071) (lf 8560262115688654241824) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14563844233) (lf 6862963500321660567580) (lf 14563844233) (lf 14563844233)) (node (lf 3691405331) (lf 100067638165556) (lf 3691405331) (lf 3691405331)) (node (lf 119311441748167) (lf 126451891175526) (lf 119311441748167) (lf 119311441748167)) (node (lf 958557) (lf 8560181059691454447664) (lf 958557) (lf 958557))) (node (node (lf 1297089471455674384) (lf 981870487116922908) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1564735) (lf 918834387058524214) (lf 1564735) (lf 1564735)) (node (lf 122610177917086) (lf 7969741112153366380552) (lf 122610177917086) (lf 122610177917086)) (lf 3522869))) (node (node (node (lf 11275468937) (lf 3441009) (lf 11275468937) (lf 11275468937)) (node (lf 57727112241161) (lf 963862686750916648) (lf 57727112241161) (lf 57727112241161)) (node (lf 5973352457) (lf 117661435084876) (lf 5973352457) (lf 5973352457)) (node (lf 7584161895) (lf 6125012668180596998164) (lf 7584161895) (lf 7584161895))) (node (node (lf 14027202705) (lf 116557561462868) (lf 14027202705) (lf 14027202705)) (node (lf 792728653582860428) (lf 918828889500385324) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845519) (lf 117655261151318) (lf 16040845519) (lf 16040845519)) (node (lf 13577312605488510992464) (lf 7674737337554715590692) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 120409073901723) (lf 8486313007608072929308) (lf 120409073901723) (lf 120409073901723)) (node (lf 3557072917) (lf 918833287546896436) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348821) (lf 936839990213214246) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260681) (lf 8560262132181328658494) (lf 3260681) (lf 3260681))) (node (node (lf 15235063971) (lf 126454307012636) (lf 15235063971) (lf 15235063971)) (node (lf 1450145) (lf 117659958689846) (lf 1450145) (lf 1450145)) (node (lf 6778806339) (lf 7674728314962298044424) (lf 6778806339) (lf 6778806339)) (lf 3162439))) (node (node (node (lf 112710479126669) (lf 3219847) (lf 112710479126669) (lf 112710479126669)) (node (lf 128104984289447) (lf 8634103139577201721384) (lf 128104984289447) (lf 128104984289447)) (node (lf 129206375243971) (lf 1026932873280389196) (lf 129206375243971) (lf 129206375243971)) (node (lf 128108541542568) (lf 7969930269934786052116) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 46732801187861) (lf 125353654681700) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 8486484153190006341676) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 1053962166686449754) (lf 6107619411) (lf 6107619411)) (node (lf 111830139851395718072385586) (lf 7969786164642314584102) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85837127663781805736280084) (lf 837755299040804892) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16577388711) (lf 981883682867068980) (lf 16577388711) (lf 16577388711)) (node (lf 104576584816600607743361050) (lf 7305541231908302716936) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277083) (lf 8191291226307494019142) (lf 3277083) (lf 3277083))) (node (node (lf 88255274378863047984037892) (lf 94569274638376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 1035927977907241014) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 8781623031379431981064) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391821))) (node (node (node (lf 647215) (lf 92367030124551) (lf 647215) (lf 647215)) (node (lf 90068884478223274941366282) (lf 7822230229749414133804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947084) (lf 963886876543598676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 129207784521898) (lf 7969930273233320935450) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1761427) (lf 6641584557038233780252) (lf 1761427) (lf 1761427)) (node (lf 11216124826914795126824) (lf 1035922480349102124) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 102762974708232082422267924) (lf 128650914381920) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986798679) (lf 8560289140584953397286) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375858207) (lf 112160655638556) (lf 6375858207) (lf 6375858207)) (node (lf 94905178115550791936065562) (lf 12080513076) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241820749) (lf 7674566185375712411656) (lf 6241820749) (lf 6241820749)) (node (lf 3326247) (lf 8781623070961850581072) (lf 3326247) (lf 3326247))) (node (node (lf 1026919682631073957) (lf 8412535045109425029160) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125358554316997) (lf 954865383637680186) (lf 125358554316997) (lf 125358554316997)) (node (lf 61029808365639) (lf 8559955859918876213260) (lf 61029808365639) (lf 61029808365639)) (lf 3473755))))) (node (node (node (node (node (lf 548871) (lf 3318163) (lf 548871) (lf 548871)) (node (lf 88859811120682653817520134) (lf 7822257249148155150376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768159698950) (lf 8412697184591615311930) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777123) (lf 7674539165976971395084) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695889) (lf 837764098019508268) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 810742498443296812) (lf 129204227498147) (lf 129204227498147)) (node (lf 112713566560397) (lf 981901275053113428) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742765) (lf 7969732118148251156512) (lf 7315742765) (lf 7315742765))) (node (node (lf 14429905043) (lf 7895963154052764991516) (lf 14429905043) (lf 14429905043)) (node (lf 11879702697) (lf 94566053969964) (lf 11879702697) (lf 11879702697)) (node (lf 119311307415701) (lf 1035953266137808996) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577650871) (lf 7674737340853250474026) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302683) (lf 8486457122796149047324) (lf 1302683) (lf 1302683)) (node (lf 104466155454634) (lf 8412553067204515938358) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332690034775) (lf 7305649318299359805448) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391789) (lf 8781695132953935151192) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409392645) (lf 3391851) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652258) (lf 7896161319033439420456) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5436399625) (lf 12483231802) (lf 5436399625) (lf 5436399625)) (node (lf 9076870068535266394310) (lf 7674755338759085572108) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3288604689) (lf 12214951990) (lf 3288604689) (lf 3288604689)) (node (lf 24741897609229) (lf 8412553061706957799468) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 128657088397396) (lf 7449731143) (lf 7449731143)) (node (lf 131407411994831) (lf 7969741127546529169444) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 50029859676187) (lf 8486276978811053899804) (lf 50029859676187) (lf 50029859676187)) (node (lf 12550856883) (lf 8486340042399976734772) (lf 12550856883) (lf 12550856883)) (node (lf 14564384967) (lf 15704457322) (lf 14564384967) (lf 14564384967)) (node (lf 3195139) (lf 8781623053369664536624) (lf 3195139) (lf 3195139))) (node (node (lf 10805813393) (lf 119857237147676) (lf 10805813393) (lf 10805813393)) (node (lf 1432179319744348190) (lf 8486457137089800208438) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 53332689952801) (lf 7231916385199915925512) (lf 53332689952801) (lf 53332689952801)) (lf 3309881))) (node (node (node (lf 1155211) (lf 3391859) (lf 1155211) (lf 1155211)) (node (lf 7046766629) (lf 8486484150990983086120) (lf 7046766629) (lf 7046766629)) (node (lf 12101532535098593280008) (lf 981896876469731404) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 66528037642341) (lf 6125039689778361270292) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403094675) (lf 117657073287254) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 8412670155297269645356) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 125358687682646) (lf 62128917192781) (lf 62128917192781)) (node (lf 958547) (lf 8560199067492894195748) (lf 958547) (lf 958547))) (node (node (lf 8043618171440365453450) (lf 6863008536317934354460) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12148162708) (lf 954862084565925940) (lf 12148162708) (lf 12148162708)) (node (lf 8120901719) (lf 972891876976427088) (lf 8120901719) (lf 8120901719)) (node (lf 3162383) (lf 7674755369545411149892) (lf 3162383) (lf 3162383))) (node (node (lf 15235113123) (lf 10469900316) (lf 15235113123) (lf 15235113123)) (node (lf 5033746499) (lf 119858981978166) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 7969885227341442498568) (lf 15369789635) (lf 15369789635)) (lf 3342663))) (node (node (node (lf 918828891648401546) (lf 3473789) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 128104984289417) (lf 1035920280788975656) (lf 128104984289417) (lf 128104984289417)) (node (lf 129207314768067) (lf 126457528238156) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076604459) (lf 8560289130689348747284) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12147925139) (lf 126453166309478) (lf 12147925139) (lf 12147925139)) (node (lf 12819226795) (lf 1035922479141093420) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 126458467762266) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 7674737338654227218470) (lf 1859763) (lf 1859763))) (node (node (lf 88521223348365) (lf 837755300651417628) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120606761) (lf 12080382004) (lf 8120606761) (lf 8120606761)) (node (lf 122060489244826) (lf 5903624711100845686792) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522847) (lf 8560289158177139441734) (lf 3522847) (lf 3522847))) (node (node (lf 99517413499043) (lf 810740298346299432) (lf 99517413499043) (lf 99517413499043)) (node (lf 6778691653) (lf 12214796342) (lf 6778691653) (lf 6778691653)) (node (lf 125909316706469) (lf 6051198665889813790732) (lf 125909316706469) (lf 125909316706469)) (lf 3375445)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100616656707747) (lf 837761897184313384) (lf 100616656707747) (lf 100616656707747)) (node (lf 127008023109831) (lf 1026922976333529146) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777095) (lf 7305631306099873546252) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1433759) (lf 94567329103916) (lf 1433759) (lf 1433759)) (node (lf 129205167022243) (lf 7527091331768779194412) (lf 129205167022243) (lf 129205167022243)) (node (lf 114362968260748) (lf 1053958868151566420) (lf 114362968260748) (lf 114362968260748)) (node (lf 7315693645) (lf 7969876233336327274528) (lf 7315693645) (lf 7315693645))) (node (node (lf 1220745) (lf 8486258964412544385052) (lf 1220745) (lf 1220745)) (node (lf 11879653521) (lf 7527091336166825705524) (lf 11879653521) (lf 11879653521)) (node (lf 117112082825364) (lf 1053967665184194660) (lf 117112082825364) (lf 117112082825364)) (node (lf 13872496543863466164312) (lf 8191327239711350259754) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1826975) (lf 116558702215196) (lf 1826975) (lf 1826975)) (node (lf 855786745484361882) (lf 102266795671606) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12913153249393756454942) (lf 8781388844198808289288) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211569))) (node (node (node (lf 4630683653) (lf 3162479) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 8634031081983163662376) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973352517) (lf 954875278705459276) (lf 5973352517) (lf 5973352517)) (node (lf 9076870068535266164902) (lf 8560226075896518934540) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10805715085) (lf 102263910498362) (lf 10805715085) (lf 10805715085)) (node (lf 90673421238059478307651596) (lf 837764096744439852) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966989007) (lf 981902372954128470) (lf 14966989007) (lf 14966989007)) (node (lf 1076488969238724782) (lf 7969759141945038684196) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 85232590957989897410068490) (lf 94568469331996) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12550824083) (lf 102266661453876) (lf 12550824083) (lf 12550824083)) (node (lf 14430134471) (lf 666609718919331852) (lf 14430134471) (lf 14430134471)) (node (lf 3285391) (lf 7674737351848366751806) (lf 3285391) (lf 3285391))) (node (node (lf 1335331) (lf 85769423945756) (lf 1335331) (lf 1335331)) (node (lf 12819325087) (lf 116560447045686) (lf 12819325087) (lf 12819325087)) (node (lf 12986944728738600517664) (lf 8560081958509419560968) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3522875))) (node (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 57727649128457) (lf 1026913080728879144) (lf 57727649128457) (lf 57727649128457)) (node (lf 99740291179273090748661770) (lf 1035940071327137868) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047258153) (lf 7969714097152671875092) (lf 7047258153) (lf 7047258153))) (node (node (lf 1466515) (lf 14630871130) (lf 1466515) (lf 1466515)) (node (lf 7449485359) (lf 116559775957036) (lf 7449485359) (lf 7449485359)) (node (lf 114912791199888) (lf 1053959968602800214) (lf 114912791199888) (lf 114912791199888)) (node (lf 974899) (lf 8191327236412815376420) (lf 974899) (lf 974899))) (node (node (lf 18143888236557) (lf 819740900531290140) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228309031) (lf 8486466143189543338036) (lf 4228309031) (lf 4228309031)) (node (lf 8120967257) (lf 1071971068778758224) (lf 8120967257) (lf 8120967257)) (node (lf 3293455) (lf 8560262135479863541828) (lf 3293455) (lf 3293455))) (node (node (lf 55528894275619) (lf 7527046293573482151976) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235326147) (lf 100063611977782) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 8560199052099731406856) (lf 15504007331) (lf 15504007331)) (lf 3490121))) (node (node (node (lf 385041) (lf 85771236081692) (lf 385041) (lf 385041)) (node (lf 1044928033423917192) (lf 128654135607336) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8634058123378647646346) (lf 112158240014412) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411962059) (lf 7305631313796454940698) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117110136283283) (lf 15704612970) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 11543511084) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 14630649946) (lf 14698569923) (lf 14698569923)) (node (lf 958565) (lf 7969930279830390702118) (lf 958565) (lf 958565))) (node (node (lf 87971467526284) (lf 8043699236229295472668) (lf 87971467526284) (lf 87971467526284)) (node (lf 171531867439144) (lf 125356405981236) (lf 171531867439144) (lf 171531867439144)) (node (lf 6510321755) (lf 8559955857719852957704) (lf 6510321755) (lf 6510321755)) (node (lf 3277089) (lf 8191291228506517274698) (lf 3277089) (lf 3277089))) (node (node (lf 125905692598437) (lf 810740299956912168) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747289283) (lf 8412634134196832010298) (lf 117111747289283) (lf 117111747289283)) (node (lf 1044961022799544484) (lf 7010429357724455305228) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3490133)))) (node (node (node (node (lf 1335443) (lf 3424613) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 7896125290236420390952) (lf 127005875314855) (lf 127005875314855)) (node (lf 126458200178887) (lf 1026922977675739194) (lf 126458200178887) (lf 126458200178887)) (node (lf 128108608413863) (lf 8191093036038052151308) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187857) (lf 98965375615028) (lf 1187857) (lf 1187857)) (node (lf 8633913990596238000266) (lf 819749696624312364) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465227) (lf 1026937271326900308) (lf 5436465227) (lf 5436465227)) (node (lf 62129856929895) (lf 7674755349754201849888) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1777801) (lf 92369446043676) (lf 1777801) (lf 1777801)) (node (lf 3959857203) (lf 8412535051706494795828) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 15301804132) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007725) (lf 7674728336952530599984) (lf 1007725) (lf 1007725))) (node (node (lf 53328528777233) (lf 963856089681149980) (lf 53328528777233) (lf 53328528777233)) (node (lf 4094074925) (lf 918834385984782390) (lf 4094074925) (lf 4094074925)) (node (lf 122610245099679) (lf 7305658325498614562824) (lf 122610245099679) (lf 122610245099679)) (lf 3424565))) (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (node (lf 57727649128487) (lf 963862685677174824) (lf 57727649128487) (lf 57727649128487)) (node (lf 5973254153) (lf 8412679180088710447180) (lf 5973254153) (lf 5973254153)) (node (lf 66527500755045) (lf 8781623033578455236620) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14026940553) (lf 112159515148364) (lf 14026940553) (lf 14026940553)) (node (lf 97318390292621) (lf 918828888426643500) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 1026938369496318038) (lf 16040714443) (lf 16040714443)) (node (lf 62129856913457) (lf 8191210142822503530532) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 120407060603027) (lf 7822230220953321111580) (lf 120407060603027) (lf 120407060603027)) (node (lf 3557187605) (lf 918833286473154612) (lf 3557187605) (lf 3557187605)) (node (lf 16577650887) (lf 936830094608564244) (lf 16577650887) (lf 16577650887)) (node (lf 3514795) (lf 8191291221909447508030) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 1026906485001322524) (lf 11208532131) (lf 11208532131)) (node (lf 12819243169) (lf 8486466144289054965814) (lf 12819243169) (lf 12819243169)) (node (lf 1859683) (lf 7969849198544423469064) (lf 1859683) (lf 1859683)) (lf 3309887))) (node (node (node (lf 81000833945388945089052676) (lf 3473785) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 92919941079177) (lf 92367030583336) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410416455883) (lf 13690994764) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121032745) (lf 7674737328758622568468) (lf 8121032745) (lf 8121032745))) (node (node (lf 1220629) (lf 125353654616164) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 963864886311043116) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 14362280022) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 8781695104366632828964) (lf 811091) (lf 811091))) (node (node (lf 18143888187405) (lf 819740902141902876) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819292327) (lf 981883681256456244) (lf 12819292327) (lf 12819292327)) (node (lf 52232909840411) (lf 5682227753418909384712) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 7969903275824812474438) (lf 3277077) (lf 3277077))) (node (node (lf 29140078338053) (lf 8633850937998068514856) (lf 29140078338053) (lf 29140078338053)) (node (lf 14161633475) (lf 1026920778652483638) (lf 14161633475) (lf 14161633475)) (node (lf 55531981545509) (lf 8781587002582412951560) (lf 55531981545509) (lf 55531981545509)) (lf 3293515))) (node (node (node (lf 385031) (lf 1035920282600914984) (lf 385031) (lf 385031)) (node (lf 32438613270563) (lf 6715425585324827770924) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535388921869) (lf 8412679184486756958292) (lf 44535388921869) (lf 44535388921869)) (node (lf 130857656139978) (lf 8560036932408750424090) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 117110136348821) (lf 983051) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695672361) (lf 125355869110316) (lf 62125695672361) (lf 62125695672361)) (node (lf 46734814781461) (lf 126451891093600) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147495) (lf 8191327237512327004198) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375612447) (lf 8633995046589074866204) (lf 6375612447) (lf 6375612447)) (node (lf 94905178124558541550665770) (lf 1053941276368257076) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321749) (lf 8559982879317617229832) (lf 6510321749) (lf 6510321749)) (node (lf 3227943) (lf 8781695125257353756746) (lf 3227943) (lf 3227943))) (node (node (lf 1026915284316102818) (lf 7822239234749645635624) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 116561924366530) (lf 112162668904506) (lf 116561924366530) (lf 116561924366530)) (node (lf 61029942616135) (lf 7674512144379207122956) (lf 61029942616135) (lf 61029942616135)) (lf 3359067)))) (node (node (node (node (lf 872488965) (lf 3359079) (lf 872488965) (lf 872488965)) (node (lf 819750800968704162) (lf 8633995053186144632872) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 7047012421) (lf 1053944575440011322) (lf 7047012421) (lf 7047012421)) (node (lf 135805726941383) (lf 7969876222341210996748) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5435957261) (lf 954863182198259719) (lf 5435957261) (lf 5435957261)) (node (lf 33538393350187) (lf 100067101294636) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302214727) (lf 1035944470581657684) (lf 5302214727) (lf 5302214727)) (node (lf 110620845065368920025317422) (lf 8781623044573571514400) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14563942537) (lf 7527046286976412385308) (lf 14563942537) (lf 14563942537)) (node (lf 12282405043) (lf 7527109350565335220276) (lf 12282405043) (lf 12282405043)) (node (lf 14564384979) (lf 15435956326) (lf 14564384979) (lf 14564384979)) (node (lf 893021) (lf 7969930285327948841008) (lf 893021) (lf 893021))) (node (node (lf 1297089471455658000) (lf 8412697168098940895260) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 34638576148511) (lf 918834387595395126) (lf 34638576148511) (lf 34638576148511)) (node (lf 122609909481630) (lf 8560036922513145774088) (lf 122609909481630) (lf 122609909481630)) (lf 3178809))) (node (node (node (lf 106507) (lf 3457393) (lf 106507) (lf 106507)) (node (lf 3288670245) (lf 963862687287787560) (lf 3288670245) (lf 3288670245)) (node (lf 7047094281) (lf 981896875395989580) (lf 7047094281) (lf 7047094281)) (node (lf 62129454243881) (lf 7231817312605183361044) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7674638256168252833928) (lf 116557561659476) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 96768634470564) (lf 918828890037256236) (lf 96768634470564) (lf 96768634470564)) (node (lf 8781650092566125297862) (lf 117655798022230) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312605488510992432) (lf 7969885242734605287460) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 120409073868947) (lf 8633886960198017777692) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538661720085) (lf 918833288083767348) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973401685) (lf 1044942873944719428) (lf 5973401685) (lf 5973401685)) (node (lf 3293449) (lf 8781695118660283990078) (lf 3293449) (lf 3293449))) (node (node (lf 11476983971) (lf 1053928082228723740) (lf 11476983971) (lf 11476983971)) (node (lf 12752126112) (lf 981884780768084022) (lf 12752126112) (lf 12752126112)) (node (lf 6778806307) (lf 7969876220142187741192) (lf 6778806307) (lf 6778806307)) (lf 3211591))) (node (node (node (lf 112711552868493) (lf 3375485) (lf 112711552868493) (lf 112711552868493)) (node (lf 128104447402121) (lf 1026913081534218280) (lf 128104447402121) (lf 128104447402121)) (node (lf 129207314784459) (lf 125358016593996) (lf 129207314784459) (lf 129207314784459)) (node (lf 128108541542568) (lf 8191291198819703324692) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 46732801122309) (lf 15301640199) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702695) (lf 8634058105779951190060) (lf 11879702695) (lf 11879702695)) (node (lf 5839151123) (lf 119854284406874) (lf 5839151123) (lf 5839151123)) (node (lf 2023651) (lf 8560081975002093977638) (lf 2023651) (lf 2023651))) (node (node (lf 85837127663780156267462668) (lf 8412553052910864777244) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1107989974220161190) (lf 119858847760436) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610245066907) (lf 7453115184498247565320) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293467) (lf 8560226107782356140102) (lf 3293467) (lf 3293467))) (node (node (lf 88255274414891845003001860) (lf 6862999535715749363752) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5704818755) (lf 126456051843126) (lf 5704818755) (lf 5704818755)) (node (lf 107598678058756990325784612) (lf 8560289124092278980616) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3440973))) (node (node (node (lf 81605370723245044590002182) (lf 92367030124555) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884532267569981440010) (lf 810742497369554988) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344827939107644646129676) (lf 117661971955796) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1071985919098699946) (lf 8191327230915257237530) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1499295) (lf 6715371533333206204444) (lf 1499295) (lf 1499295)) (node (lf 91882494582086001678942224) (lf 126455380754476) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 102762974726246480931749908) (lf 15704342624) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986798647) (lf 8781695105466144456742) (lf 7986798647) (lf 7986798647))) (node (node (lf 10551960982613844549658) (lf 7896161312436369653788) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 105015911276715) (lf 12080578612) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820701) (lf 7969714090555602108424) (lf 6241820701) (lf 6241820701)) (node (lf 3408169) (lf 8560289163674697580624) (lf 3408169) (lf 3408169))) (node (node (lf 1368103) (lf 8633895973994342301736) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 116560715481146) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 8781316788803793485836) (lf 61029808136231) (lf 61029808136231)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p37809 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ee63dc883690131ee44044807900e20d23d3c8070f4d201641988048f4b20cc3d2476f90661dba393c85d0e4d1dc642e87708e4b21ac392485f90d21c92425c8610e49211642f87249003219c392476790ca1c9236ec84b0db91cce42286dc8b0720042c1417f8ece05fa007c733001d1cb6396800e8e571cac00747278e4e003a833c0a10062419a865c37502f20b4c1d050ad806642b2846c4ad211942463899090a00b012c80250078096401a864c0b71f7d11a6026846880d7011c0354067808e019a235c04d08d511be026846e8533012c14c429180960a42149c04b05250a5602582949f53012c7d4429780960a5a032c04700c901a602380689f3f01247cf41438092050a0a0c0490281051e02481469fa70f447e950c7816e3f22862c5c707b5419e8338038a187174400e478990821e22860c5c50cf942fe16690bd814e0bea3c0c78104f941161a783a88f6f006420947b38b3a167c3bdc4e90ad51dde40387b687530b5c01983a88ebf1d7c3bd43a982f20dd482283a90eee21343d947d98f721f6285dc01907f542e60c08094a14f06dc0fb4fab80963eaa3a6c033214d01fe3a6807ea16f02f485ac4ad012942ce05e90b1895e0252857c26700791d5e41987569fd300c47f450a3878e428a3c9c79300fd42b61689044a15702f485447d390ba1f4a854c04b05ba0252236c04d08d9429e1a7820a88e3013423850a585be025202cc01f00b13fa611a83011fd241123a8c75100fd428e3338452a1430a7417d47478e8e01fa824d0490409211e43188470db9427e018822f004600e284ec73b0f21426e1e484108f271e4c10447b590661ed282ac07f20aa0672394c00f00fe1ca4393509983f206e416047c78f721f1a3afc8070ebd425e0dc81f48e931d2403f5067a0ce066284ac1b703e9424e39d874284f70dd413d50918ade13742c3855a8f57218c3d5508f816a00f2846c617082d018e02380b10576018a845c1a902d1422616f821ea10f1c94428886310c140de08a85388e6f1cdc3f74fe785be40da3fcc8630ff1214e42a88528e9f1d3c03f47e990c61fa23c0c7811fce0bea842c1890769414e0579052a10712c404a5081897a167283fc0ad20d941f642d8780a0f706d42ff820aa0f321343bb50678eda1cee426873a8f5321b43d4478381220ed217fc78320ce0bfa83bd04105fd3eb636e87251f5a211283ac5dd20a31b748288812a0d3010c01981b520d209f43ba907390ba1e0a3c9c7930eed41c60199068a0df0f947ec506d808e018a3a5c74b00fd1f0642687c0a0d71dec40387c4a0d306d4102474180aa0bec3a0906790ba1e3a832c04d09560252831c0a720851e4e426874a8e631cc43c95053808e059c031503f807201fc81f87388ebb20cc3ae4773a0a61dca830c85b0ee51d6642e87588f7b216c3de472f80fe1d64394c85d0e91001e09687590eba1ca439787490faa01fc003844ca0bf029c82c505d806608cc101819920b71dcc42d8768a0b3066482bc07f20ab40fc3b4414580920512829c85b0e711dae0cc80e10ed61d4e42e8752a0a321b442250478096411a827c33d005a076a826c7310ef5209e4318826a09702a40cc50498ef601fc398874ea08f0b9c14a414980920522822c1b5040505260668148a0870bec820c07f0f1a40fe42d8746a07b020c81dc085076940e61759037836e087a41fc1b704411cd639a883ea06b006c0fa50338982122a818c1f1068940be0248148a05b153c26486511ffd40ae0e081c30dd51cde39b8858a053017424950278dee19043875025834e05ba3cac8630f29408e07890188a2f1bf42028516a0330c7c1a345b18e4a16c480c8860a0433f5400e501f8b5e1bc426b880d0fd613ea80ec0f120370c841a3501990c6202a80bc1a7202b03cc0b4501389c21544808c0f30a15403e190900d81ea0d1a424c8490db91fae42a87ea8fef21b43fb47f390da1fca805c38907160cb4149479790aa1e5a804c1ab00ba05aa803c2e7052140161728292a0070fd4245500188be122a7ffc70f0b5a134e42988551019132e265808709a53ff6378853f09ae13e27fdc01907ed3fe60dd81b907193fde1c4838d1feb012c0dc82e705253fce02684b307a211c27f8cff11d26109474c4ff1887610a47484fef9fde37442128dc69fdf3f946ea84291b893fb600b81f89fd70bfc7f4c7731fcf216c3c647b190b61ec27f2c43b0846372a7f1c4131fc3182430986ea9fbf0c841a24fdd811a00727edc6891fb31bbc2f18fd78e4a205c42a88649fab06ec0de86ea9fa712cc2084fd1897a02527e7c0cb09e5200e42d88029f9b12bc2684fcb816a098401e4fc984ca00f27e3c0e703ce00727e2c2e30d653f0e25784d1010616727e0c4ad0b370f2420945998b3602442cc4fbf895a13427dec0b700793eee25684129f7312b42084fb789d613b437483451f6b07ac00e4fb38ae61c4c22586851f6315647d7c7250fee3eb6436885e9f570ba414a4fa9837e0a427d3c851102b218c40a4fa58e2615cc225855c9f47188c7cb4fa18ade156a7cfc0d502853e76176821e9f373e6c648854119793e6e2a2854b18f53e6627284e700393e5e0df82e5044d3e562b787130b0e13742ac4f938a86130c7c54f918d1615e423d4f8f8a8e153c5d9470f8dda1c3a7c6c4c5099231527c5c4050885) (ReplayFast.packedGroup 6 0x5aa90ec73709f5486e023804902d9381e0ab814d1c0d4866046808109a145ae8b58766a42f465c27c52158dda1c3c4289213902a204436885dc9c27054c709521185ca06fc110520f85be06dc12a8220a41b28ac1f28a14a4171a1c13c88450f520dda904c1c5038e1baa903c04305921d3a902c1b704b20882901c4a3078e17fc2035201a35e11c28ffc04509421d1a8fec2d702fa1d2a8fdc5a30b2147e605882b700cd47de0c48383028147d605c8183012947ce0c28094a3e312ec20b51ef85ba0ad48f6c1b9052147ae8f58daf04723b7a8f5c24d0466092c6cf51e98d1246d28f3c4eb0a620f5437551e589d245ba8f1c5bb0bc147868ea809500920e328efc44b1e8d477639a8856801f1f6400751db817602bc6fb51d98c46089a02ad09300a9475e407885ea3ab012c1738094a3a7034c81751d18b9a473e38286eaa39b021c04286b0a3970c3402f82c0a393061c066810aa38f14848e2c4b9082d46a625991a8a3870e0c80351c18162019a8dfc3ab064e0e1a8dec06102dd46ee17083b4a37312f47e251b7965e0e5c558501f8e4614f480f51b58b7217728d9c4d70a7a13ea83ac5b920e946c60788346a35f13a42b351ad818e05028d5c4e30a1146a61e88412a34f205c41451a580c20b128d1c4850995468640087350d81467e0598066a33b121c8cdc3cb07ed466637385f0a32f1fbc42f51958ade16ba8c9c4e30a154646190838ca31f1fa440a85db0dae13e28c6c4e30a1d462e271918987ea143a286c4e10a19461e0f8834aa30b2004415866ca3071b942f583cd07ed4606270850aa2ff04e48bec45f0ad545ee1fa85f0a2f307cc7ef517785120e328bac5c50ced45ce22f8564a2e3202c2d6516f8272159a8b6c5c90039457e8af84d90ff645ae3f584faa2d307b488d51678b92171c00e5165904a21128b1c54b09f613e406b83dd02de124c0c984c10b6945862718564a2bf15c48a3515d851219e28adc5c50bd9456642283170f520df2843d0870e1d455e1448386a2ab1f843fe515386420e1a8a8c31706f9453e0dc8292a297011401f914aa29b214c414514b898e11f28a4c5bb0cd9451e26c855ca10b0b9c1c190848f8b00cc3e287c1209a1d2c8a2c0090409450e02284a30e8d45068048095008e05aa70dc0a50132028c70d513f859a0e8289ec5cb0ced44ee17184b10d5d44e62ca913789d2159289ac187019a0502899c0d306420502857c0b5215d44c60858523024144be0fe81f706460d1a06ac141028a03542b242ff853a06cc17f512d8a261642861c5d3218544ae30c861f0dd544a61ea83d30dd5449e43683f6a24b13842845123905e1fec2ac50fb82e643ea890c4d90ab1447e0d8909f0ee6080a88ec4bb0825446e18f8344a23312e420c511784c60c4288ac5c50bd5444e2b78766a2230b8c18843a58f6a0e92887c34f2159443614d8310a217155409748678666219a884c3af0129441e33e86e7037a17141a381f89fdf3fbc02a4fd183223f42882c6b30d62440e2e5867ca203031408550ff8bea104a87ec86d07f543ee00f814f20cd43e61ad83530dd5436625c90d8a1ef0b2c2fc86b70d3d3f461778fd08eab015407087550e8543d62e5862ca1e71ae435050f1895e167a851d0a3215943be3d28778a1db0c5c1bb50eb88f2015a874c5330821439e25684cca1cb0f242908410a1c70f241fb50e180360fe27f5c2cb0bf21adc7f58204a1bf0bbc35950dd83c600723abcff903e91cb63ab872ca1b719f42e285d303f543662998418a1af3f540fd50d58976166a869c6b90601434617784b1219f063404a50cd82020252851c7790f4a0da283dc2ef20d312ec04a42ff85920bfc13e505d9fae17823c0c0430f014126056803c9fdf1d143b781989fd300848334fe5816612240334fa187920fea7c8c043053a06cc3c0486d879e0f34375486b90be203c2d64741813a00a4155874090d31f8c42f4867853607d2432c7b52195218e053905c800f0114003478185921e023a0c03f0e81218601990488f2700cc3c9485d85963fa213dc04304f5216e166830090ab0114851484d8952164a425c03520f521263198fee80b300fc02c484185a241a241bc43d1fc900e601880388cdb1c44336466b8e2219aa334c7110cd1156638985588bbf1bbc2ef45e18dde1782101c033040509f6021827c825b0104096412f808204ba02ac03f00a9113e022844e880f00d420342078066081a105c033041508160198204841300cc104444d808a1132228c04508a1015e01f8056906b131c7c843418de60d0227ec6f109f91406378850089ff1bc427f44fb8de213ea13fc04304fd114e022845286ef1c541bb455d8e2615722adc7130ab520ce3898fa086fb1c541be437b8e2a0dea1bcc71506f113e637884f88bc71bbc2f145db8dde176a2eec6ef0bb920be42a88488feb21543fa47cb90aa1f2a40bc855102d2046431884a8fbb218c3ee478790c61e1a3b1c8630ec51cae426872a8f4721343d14755909a1d523a3c85b0e8d1f4642d882e8f77216c3e8417f8f7605fa3d7c7bb0f5d1e763dd879c8f171eec3c547658f761d92407c811101d1ffe40887fe8fdf20443f747e390221f8a3e7c8110f9d20ae420882a9047210441147e190821f823e6c8410f99206642088188e6721b4399482590da209240fc86d103d)) (q (ReplayFast.packedGroup 6 0x2ca41ca893ea6331c445bc4b69a6322da43408b6aa6331a243418b76a4af160492b5131831e44c2869c0ab21a547f601991fca3f7126c8fd4feb846e3faa42ec0a310b94c4e34193188a371be428d52df89824c4a96cc02100714b3e01992d8a57b10b495e52cda59a4b3a944c17b251149b6341926ca1d7027c87550e7817a439a8fac2e123e906160c2859ea22f02f488b514b8d16452a13dc2d304f5216e053885a90ab127c42a484d82fa2132425c2d5109515860c58560a49f062c96f51e38d06478a8f4c681249d476631a91e8a3670bb48ec4fa98aee46ca02cc09900b13c1e1728fa89e0b3c1c78284211b454cfe99f8066a69b11b423584e326970f2c287534987f214229a3c6d70ab94d1609c8568a68704e49a0c5670dd20e3299fc085010e0a4c00d846aa67b12f499dc2e90129439625c90e4a673131c2d653378de61c541c88800a66b0764158533382724c1a998c7f70ab94cbe193835ea65b1be4387532b85be0892994c1b704454c9e34485daa64b1b9c316477384121dcc01c532386420e227f3c2551fcd4c868808120a63f0a7485f531d836208b4101420b836a082a98dc99b072a300a98cc3eb23c539ce73993190d161a2462c53199ce634343478c689ce71a04342868318b5328e564868d1945146e2a084d70a35384e1cc839b151138267048e131ce54c5e37e86f91a414c56383870508293426324863d0ca23422989c42725b54b0638285c30c4d21269608848a5970e3415a8ff6906f4b046ea88371bb54b0696592c0a62319543288a60a61f0f946304055803e0152986c1b105ae080a985c0ad00c94c260dc81f6a60f138c2b35305831646b2981c6eb10da4c062e7801ca5ff0f247dc52fd871a0ed297dc60f223940160df9004a5f30b5c1a7879280ab026402a8038a5ef028401c4561896a15842ce52f58ba2117433b52f38042028c01c46ad836e089a355c6ab01261ab2978c289057d4bbe0d8820303be4bb63b88774a5d71a3c2ed52978bfe4a5a974c41b1ba54b9e2b892e589b213e2971c6890d794b0e0d892c2a5c31dd410251d7a3ae16d296fc56102853fbe04d8feea5bb13cc3754e0982ae053470452dba5b610cc21c8f5ea5b73d0421f8f44a5b3010c0da8726a5af17ac96ac6e50a1d35e66bc8d7d083635ea95ec42525794b4e39b870ea56f4adc22152d1885210d46dd52cfa59e3d0c2208f44a59f10dc21c8f64a59b1084216842b1e9d4b2e2158427085a3dea964c1b510c141c61689070a23f08bc88f52c78ee21e3a962cdcb083a370a961c22b253d39ee2b88e7aa5834b0421e843f1ec94b067ad84411ebd4afe42887e90a014af620f8dbca57716ec34185dca573170c2f64daf9b5e367a95bc7cf10b14ad633186612567170c2f8462f8b72176a315c62f0dbe18aa958c01f207d39be2b281429c0b381473781531c1d38160ab814d1c0935c627091889acf117c33b4d6580c2124a6acc3c70899355e6ab8d671aaa053c6b24d579aae35640a98d709aaf055c0a68d56a55f076434885e29ad335ac20d8d68a55b109c2128ddea557135c27c52a9a5523d9c2fc8f68a55317ec2ff8f889b5f08ac6d752a7827205a2952c44b08f946668cc8344a547170c31652a1a4ca45c289fc175227d4a7e1658860a53b1b9437481c8a5370a641938388a53306c494bc2d904094a567ee8412a527185c90252918d4e172c313528f890e4a361e58468a0b305d482c528ba056087a944c557025d4a1e275928587b21baa941c08125030f2c00e420b85a2082a93fc0d10a5e042a93ec165235949ee22b9138a4f320044158668a4ef20ac3fe52758dee1c3a939c69308f549c6270926f8e0e1baa934c68f24d149b61f3926b8b76176a934c3e50c96176a933c18323a9499634485770a921924931c3e7231d498636b84f70bc1495e1cd9256a4bf019c0b5525d88be124292dc7e3103549668cd85eaa4af1a4c029925590021f8424052538e0e14e2928c459091d21a62bc88691069493e34b85c10cd1493603082c0a20701340259102a497205c41e5249808e012c1615247808e012c0f982c2a48b2044921c6d309f549060268047091d48960468081009a011c912523f8dfe17047d6523d898a1af291dc5b90dde3eb291cc04d009215a291bc4c911ad48d6263886aa467475c2d752318cf619f42e586b2a45f1fbc27c522d81ea461a915c6e7068948a640c8798a44f1c943b2815ea41716ec2ee51df8c6617b28b2c44b0ab139ee26c84fa9cf301340248e788fe31e743f84e7989c615aa475c01f0071181e30386ea90e321c447c48d790021cd435e48d5900220642ed48cfa2ca19aa460c7150726482a444c8c111d61a3444448c18d021a1c44548b991721a2434188ea9173235434088d690e3233c008808910e2042c2a8808d0102013402384d1091e020404684d111a6012c026808d0116441433d801507ee013446088f311de22e426483e323bd21c643888cf811200440858e83119d1e9e3d3873e90e30224008810b1cf6460491088b110e204ac73c88d2a44b13442474e7b91a60044044810b244222c491280f51d0639ec4674e83809a01243bd4e7b90e204ac73cc08d011601340258049118244142a5867b1d0639ec73c866711dd489644e8363114d488e0d4816aa443011c024921f021a05b290fc0470092) (q (ReplayFast.packedGroup 6 0x3432a5cc6cd27da52d62ae94b3824650529f6c6fb17c53116167904297831c4c42f87ff27d92ee667f86f3089252cc236846f188a024c00d8293237e0d8c5cd8a9917c22f04263868b072e1c4c42f87e30ffe11f47ca80531772404c4a954b387ea0d8c1b394b30a1e1424a5885f10bd652d4238801b03ea098c5f183ab296f04541df54b587ea021c255849301e641b2a59c3f5009a1b9427285f108e2024c9bd91bf13fe07947cc54b187ea143c37385c907b2522c23880c7012212aca468142a95f1e1c42854ad8c6617aa622c5790ade31124d0c57b0ade2682a55cb050d223442a54c399294f0e5c49454a58daa0d02a3ac39703b251d2620c5790ade3102a51c57b12895286a5085730ade3152a50cce10af23122a4fc7970db31b641a0549d872e24b2a4dd421070d52663438b0aa6631c44422933119e1525e38285cf0dd55256058906ca92726946708575136126962b7857b1349524659b857316ad51ee37286e128f5523e5af856f16cd5236026801d0796124c0b2850ea9170e341c482e7052552262a88538927324e449d857516ad24e62b7857b1271521ea43856f0af2312a4fec36306ce27f2a43cc570ae6338aa42c4c30b59520e325854f0bba52067d3870ea8ff1b6c2f0547d864e49c2a3dc21b0c61421e3769086a8f310ec21a84291e8151de3738386a8eb1d9c2f0c797102e0d04a3485e0a8e70f74287546b89c651aaa38c363172d51be2e481e50bd951b638186eaa8d714241e583f8a8d30f7406b850e989b2d942bd894292f731344bd8579136131362c0857b18a925ce62685790af625ca626cc4d0b0226a2a33c7052605519629d850aa8c3518462b94638b0226caa30c5790af625f2a2fccf50af2317aa2ed45d166e160449d545d8af215ec49a545b8de63264a188acea6f74dec1494ba3974615bc5d24ac3958615bc5624981930215bc2ba8982930332042bd8980a8b30f9ca2bd22f24d551561f3926d245f48bc40d54478afe511aa29c39710bd51460d4816ea89f0d8c5ec537b8b924deaa26c5710aee3372a25c68f07d6485aa24c0d70681511e2b885771339511626c9216a7374e6c3ef847a952f0d8c54b544386c62a52a09c3eb231d2c5e1d58217282527a64f48365162d51061cb81d90ece205c1f391e2a87f0d8c54f5431872e50c2a1ec3371f5950ee2b8857716ad50e62b8857d0aee30faa1bc5710aee338aa1ac09300360a4aa19c36713b950c60ec93f488ff1c4423f5407a80e206aa17c1d513b911fe2be847ea85b15dc4a7542b90ae208c3005429862a1bfc399516da2da17b2a13c3631749499e22b81392686159c37286e91fee0e242f8848702d6402493352178de2485aa12d1bf07565082a11d3a306815086802932ea83f192c936535586c62eba23fc3eb0d0a1bc442f876726aa1f8c40b847f054e4c4aa0ec36317c54a161eb9284a8370d8c54754118d065042a0cc6870d0a29ea911d33f0272488aa0bc3150681505619383ab0711504e382932e98b33164348868f15753166578869318b1504634386851571503e029885f0fc611fa4b5d40f282225ac2bc8982a82315ec2c08c2aa81f15f42bb857f12e150369148340a81718dc93a540983de0afaa03c7ef0a015016139930b0589500e278813f0acd50061b18948a7ff465c28053fd864e47429fdc3d1096611aa9fcc54113214fde1c683870312050a9fac7110b761a0c9f9cfd70bb949e638885bb0d0649e29f8c4830956142427284e308e14fbe1de82c4a7db3e5466853eb895613429f4c7030c614f9e37c8cd0a7cb03b400e53e3a3d245349d653e186c60d9c50053df8df62ef29eec4710956124a9edc5af09a7134c38753d9856e0efa5eac36317a94f5e414881724d54f5637686ef16d94f4e2a7854719754f460d491bca767023c04893b2a2e31fe48b853cfa4ea2dd29e6c017205d4f2e1b38a34a793132432a86bca78f0c2416253c589d600729e1c50109f20cf493051498d0645229e0c0d723794efe2f585f103de19829dec6cb0e1d4eee098816aa2c7214442c87e9101e458a9dcd37d128a4dae1ca8b2e927f4dac49f53478e0614e28c2c4ff0d8f1fbc40d46c5a30a1b14363866d24ee15728c2c845230a1fdc9a353b7838e06e42f653b58e0a0d7a9d9c299003611c29d8c39913914ebe1b38a6ea75b18ec93a53ab8ca21c3a9d4c633274f0f742f553a5830e03340a153a38db613ea9d0c0bb09a14e7e32386bea73b12dc358539b8fd60cec27d5399a50e11c29cbc4c923ad4e561cc89bca727209c9c8c83b0d794e3e18481ef05894e3600e832f109313b43754837909220da9c5c36516294e260818552a70f33c46908cd7080a161c7b14951936e24341b28950a70b152c2805151872245429c1c30d05894e0634b8ca0a6ff1014300537d87220e644b4537b837217c29bcc85326ef1c3c37c8b54a6eb0f9c7fe5373899234929b8c9c501ba32a29b7c6ed0de22d229b6c391073225728c2c71123094dae1c8839912c54da64a0839516554d9e8d385dca6cb1a04689536390a21c3a9b0c0dd13814d7e36b866ca6bb1bbc9aa535b8c9249b263cc54318f14d660df82e505314d5e06380f8a6ab1c443419354a2b30e448ac53558b7646128acc71522b14d4e69186891a1d4d4637d8b1c96531c543888b28a69f152c29e8b52927f) (ReplayFast.packedGroup 6 0x53ae2bc856f1669537e1c4838b0096530aa6cc04900960e2aa67d4c3003a533609a948a972b1bec5ca54c995c6424456b54c3865a0cbc00e501781e605b480b8066a8fb1c4c3888cea972b15e42b78b94a7bb4f74248541789224f9605984d0a4e70b741494bb38df21bec5d9405180a2138c73c9333027215ac25a949b2026167a91ac6fb20593ece2bc92349edb0fd46b8c3cb08d5312e19685c90dd501460288561a9861a1c3408b0880a3537c028856107ea521c67886f319d21c4c1fa83dd10021f846938c731616112c26192728ac301442b0948719e251f467486f31896404c66b4c4b8e2621143fb8587212248cc091819320291586028856119e2312c674c3971615312e2b787130922011c379872510be1e7440794eb0b0e335c9f294d91ae245ec5f380d70396505a028c56119d253241fa854f099601441cb8b0915ca2b04263844b1eda141c19d8e5a80a3153c1fa948707ba1c44379814b1002217c3e687e1101e3ecc5728c4b19de130c32891d7090216b48d0844702ee014417b90669f671bcc38888010fc20fd41ee8fb3299e112c261847aa99333a4a3e94c9290e53341cb8b0915ca2b04263844b29e2404c56c54f18b0e45c47ca54cda8fa1c44379876710a6533467793ad19ce31a4a5454cda8fa1c447d994cf08961bcc40087e1299a131c8eb847d0326013ca77c0f302dd533e8098c3c9f671c4437988450fee161c84884dd1f66048c1b19415174153262b0849129920e5ca6c943ea993158424894ef19d21c4437983330ece217c429880f29d6533c2c394c8a99f011ca3e93e529b245ec2f594cd0c664eb484386fb299d53be2b794c9a9b252a2a3ec53b01e61442674c6f323c233b4582856f072e1d9c42f8853101e33a41fa947c99d333b42b791e10de62c141cb885f101e1d9c429856119d251f66368d25098e15bc2a793ad0b5a194468d85870e1e170c668947d27d933a624894d928392c0658086850d0e1a0455e4cb3a02632ca56fcadf19d21a1c5704adf8d021a3456f5499a9325322a76d4ed0d0a1a1c55f54ed96061a4c63554eba006124426085ad0a76142428886e50dd205947fb917aa9d31a1c3408a9aa9cf130c7b754e5a82a46fc091900521224cbc38387051991538e0799450a9c31c1410b85c30cb218a2a6fc6f319fe2bbc6718711072e1a1ca6f83dd07ea521c62b880108961f8493984c51a05537e6828cff15de1a1c1cb871119c615843798d0329be521c62b8801089620ac8f48cf906c60d9c5e88b1714b1537e24894d9286953761d5932ea7cb1b942e485c727ca143aa6dc4b109a153660239415237e05949bd850f05163e62a6bc6810d0e2baaa6ad415237e0eac0b1937b05ba0efaa5dc32f0dd552d610d94b18c5a18a49a1c4bb082115860269343096a15842ce949b811e0644805534386664d0a9b9d34329962b3c4bb9343192a1a1c1cb87110de611246558c89195a15bc400884510561fdc8f48f95194231fc2e1870326aa112419386eb09aa52d29a1d37326662c2c9a1943ea91b0d8c54d537392ee5234a4d8687072e4ccc38886f3089252ec4008725108a20ac3ce87f726e63e54a585373a6661124a6691e926e611bc1eb83cb29a703cc287537387ea4dcc2f885eb0396533c18a834106c6035c6b88cd6a99f2ef45ef84e10cb21c0ca1054cda0263352a5dc56f296333c4a54c363178d526e9999342a91b4ccc9a18d05286b0d8c5e854219faa07d29d1c36114ad4d0e8df934308da50d423753738dca52c29a1c3f5282a46fc09a937b010a024c145847107ae1344a465223864e526a4bbc977160934de1d58bb9a37e1c1ca104977977225dc69b8ca719fe15dca5494ab0de6349468881d924461d9c36886d5138603741a08799103219242ee52238fd61e5c2bb94a91386037469383410a964e8a8f0c71319d934de5dc8cff194e478491183d722de531c4bb8d36a3c3531c9b981392686115c2b386e907120b9c80483af23c14dce5dc897719fe329c69bcd3707ce344269bc9772956533a4bbd4cd295225dc1e583dd0de6112469b8b0100d611ac25594bb19fd34dea6689771772120c67f94c3194e15dca5483dd0de6533ca0180f913864dcc06e85491a6e4ffaa67c577299d534626c9162a99f152467694458e265112911c46f24464d0a4bbd4cd177233fca678b01194e34944bb8d26a487131c029847c92ef25dca5486f30892152c58289c318da0374263805308fa1f7c3f087eb24862002a67cbc12806116c0268d2706c62f8c8df937b05160072a66cbc129974d0c933922297832f0469354c99a461a3458154c3a98634925e0cbb919fe349422494c729862f02a63c39716092f0664186f306c633b45f181031781320e2bb856f190553160298d30a98300741969302a97f07647ec4c698e0a50925dccd2717724ccc2718c6919fe52fc1ee94ab295234344e1857b1a222c140ec854f1fb21b2490a4c6997724ccca5486f30892530467f8b0118d20f7403584cb297734946368b0513864dcc43480531a6931a65dc84e3297d2c06a5d8c690d262c024bbc57b0af225daa61c68d1609530627183f5297f1424088850e97732ee469354bd879611baa5dc68b0d1a2aeaa5cc7f50ff52ee6379844919fe2ee4a558ced0e2615bc582839710be1ffca5c8d0d0a9e421a686c6510c96)))) (q (q (ReplayFast.packedGroup 6 0x2f060288bc095bf103c88244858c6604e40b08051293612148af83dd25ca196469b8adf25de2d2c5bf923fa6e621443f492e716bd2b7e56f9147a93251f46568ce119ef33dc67884d90a92451a67bd47d0de62f3c5768cf7266633f418a8397247d2b7e9d194d12746539c38788510fd24b9c671857709f21b4c56f86f310220e5ca2153a3aa2e539c379870f10a2509c2b08c89159e1c4c2b7839710214b96242804902c2526c8af83f12a360f7431981350272014433087032982135497292ef169650ec27c87ef10b22dfc9979372a5cb058409c804907e21c0c09a94c109aa0f7402892e5293251f464391470206549c2a493a2a28f33848a34c878de628cc6548c93190e2b342b784c9072e544617b91a0a9fb153c64a54f185ee0ab2972c16100920fc4a8d870325c94f3e381859d0a5612f431852e5a65e53528afc0490be240a413181e5077e533c0b1951129e140a684b81f5065a0e1a242d49b0c660124028838307020eac1dd848507ba0fc42f490290cb254940ff825f22be4bbc5bc8b7f29ce4f3c42b8b7d16ea208c34b85c10c05457e1d581390de6548c972949928fa338467884d922be14eca7e8120aa4f15245e752e5a9a2539c38788510fd20d8c5e88bc70aee4b92a92c1c9299d548e9aa8cacaa2f0d8c2a78ba4a05312141f883dd0756058431981350272012402886610e06530426a902925de2d2ca1d84f90fde21645bf9373a6a21c3a814c48507e201240b086610e0604d4a6084d507ba0eec1d581390de640a4a6a949928fa33848af937302de53f606b84ff0fde33a442f54d586ce4fa61b18a02a6e714ec0b29331a09204828afd499228f33a490b5029875601445e08bad06c228ca5e0c36706c627da242c381075a0584a4d8633026204e4091804900a217c49f4865903ca533c27586eb0dea40a47e190b5089212145e092ef228d2f061dd816f01ae11241d58139024601443798bc126e6457c99894d186c6152c79d515fa2be0d8c3878bd1178e15dca685331a932338467884d919d24cc28afcce122be33c285ad02909220f6c02e90b4a05340a424584550129526e02485c90b8e533a9f4c3ab075a04c409c804902c217c40fa903900364f7402e80952936198420793e8a91f0d8c4fd514796962dfca4793cf10a22d7c3fc9146a937536c9ce848aa76f1b9c2e4948a99c315dc2b88ce0a70f0e24a91832d299d4cce67084d919254bbe8058b650a922d22805c54f0a9a2d1279dc54d174905860b0813900a2402c93385850b3e023422b84b9097a45042b583dd07e2135437086e50dd213c400e8c75071a40149db86310c66505479d80d7270e4ccc9779376a70f31d46568d050aee13f43f4880b0b5a1324694533386c62ebc27e87ef10b249d45ef52ef909e2dd45aa87f30a2d499e044949aa28312bc22b848aa017499c9a24f3b80a2058409c816902da3cec8ce856b0dd20eec1c44f3b82c204e40b6805d02d2486c1dd900b0716116ca6a4e33896a167a5bbc05d233a12244bbc4bf012905865bb89771c663cec1d581609e770fc4a91951f2a3105861f881611e760124044808b011a450279dc3f12a3e53f2719c97716ee0fc490d951f237e4d7a4bbc59900a22ddc63a855312ee2d9ca80938707e217a476785d526660d3419394150756544c0b2951b1e7638cc77b802905ae08b49775387a70e4d7a4bbcb7712ee4ccca8b55238092537a0b0c3bb02c2537aa90c4c922e14e162bb9384a6670fc499991c929bd547e9db94ceaa3b3dec74e85a71f09546e8029519a9860e1a145c1c905160252a8bc97726bd514e2b78c86a86f15dc2b78c88a6bf06a48e4816892ef01445bb855307e20f741939415075646fca898275200a537437a8705262a31d4a6793b70c664e1c06b816502c225dc1df848f05e613049af5387875606a41df90af024131d663a85490a9e32b263ad51718ea151c649535fa82a46fc80294dd0e0a1bd409186f326be4e1c2bb85010fce1fbc3fb88590e1e5264a3e945329914e1e2cc8553194e1c4456783970d0e4e1c387908710ae15bc39a86c119094d7e8df900529ba1bd49af870f1a094d7e42888570fd21cd49af94370a014d7e6488c8f0d021b024bbc59900a2154c224937312ee4d7c2a495178a9a34129afc59926be15dc28087ef10b21c3c9c3535f9a0a535c38788510fd2209c9af84fcaa2b104431555138092004ca455511817640a2a7ed4c323920e328b8c56f22e153c680594fd0925402e248848b02c61344049900aa9cf1bec37b8bdea9ab4dec14594ce96ef01442a981a916ee006c2e385eb0be207d41318265077e04841d59333875e44025bbd3dd008e0174a6a933309162ddc2685333a7ba5354023847116ef533c048801702150146a7394f100a2138c99981390ad612d47b6405180a253c41f983f508de404c5bf84cb0b322d9ca7595012a1e2ddc26485ad101a214c3289376aa1f153c2a18b52a2e342442c39170aa1b170434b866aaa171bec37c8b12aa131bec84355078ca218f45b955058c5a189c10a86b0aa07116ca6154e7864203de07b834696ef2cf45ad8b770896539aa80cb5f29ff161c5aa54f1a02653c2a7ec45509a153ee17983be8307060c0b454f985ba53de0588310a9eb194432b89eca9e719445b154f181e606a40b7816929aa472259dc6931675) (q (ReplayFast.packedGroup 6 0x226444d8b1d26e6136437d8851109e515c39987e907c20fb407054d1a36240248f29513027250541c68ff72916401414594d129e72f8c1b18b78a9a3499c26a8051288215dca689332a9db50fc54554d18272505480494ab8c8e516e5be836317c94fa69f489f0a8831a0ca5551e5a012014465391e5286e46c45a5945b06c618dc5d78c69194147968048139282a3fdc5d783631fbe2d2a804c0511a2e3414a208b0a851704e41c681c700360e241d791e509d216542b5828b201211aaa20ccad203a4fd42bb86ef216a2dfca208d26a99f13ac2e6946ca8fb0faca039312a7eb1a443418b02a6cf1fdc41948278d221bbc4138811108a4fd441d88250d7e0a749e74827a6ce20ec40a882724160a949e753d7a7ae4f3a5e2d47d0dde2f142dd8b0319d6526e1cb8fae978b2f141cb94c9299e2a725e2c76710be526c3ff90911789533ea4d87faa99b1c3c7d3920aa85f161c2ad539b83b250ba2add39b0ab5532e8aa847aa98f005ca6654c199c615c464a54bb943615cc521431d863a340aa5ccc7f175e1374a4dc3150e0220ba950c5492541516657b839716dd510e197948aa85f50bc545543ba98e2de2a1cc4c723ad4d9e2dd86bf053e0aa49b393cea84f52ac34086870d062bcaa0dccef212233527d7cfaf212150662bb8ba2a82315dc56153cf8b7619aa933c13922de15ac9338e32a76f1c447eb926a990b15dc2b78c84a753492c36052a189924a829c8d265272108062e086ff0d2e080430153a388ae15a29cdd4b90a314e1e00d84f2a70b112c23d537b81ae14029a0c86d07f14cce2a49458a5cb1bbca184c59a8223162969d1290831491637793f4a47f1b1c2f15235898a11ea919c2ed25152a5e043859e80a3014454b91478272451a8f0c4eb1f69207e40f85aca067112481951cf83e217ba8afc4eb0dd52a5e80e8a96a28f0c847fb8fde90731fdc2ad481f901e210a23ec81f10710c7634b8cf880a311f40288b7e82c315e42bb8b3080a3451c0288a970272058423e936f276e0c742c2941522be1c8c5be92351639457e98c8b011696457c2bb854b032620443b3816910a21fac06b9373275214028afd319169615dc2a59232a28f2d9c23ec16100a22a5c18e858522be341467490b50de62c0409c8cad0aee217c3f18d2918e6131c8a385b10a7a064c66b816b09d2013c2b5844908f9457e54b8139063a1614a0a816122be473c1cb943ea39f04e4a0a86f316024edc02893550aee152c8e787110ece48cc3f5819302d2035c28084fb07ba1b34a569086a39f04e4a0a941ca2bf2a5c09c94152869451e408880b0272475c2d681930b0a05ac9a0933f0ad142d63888d26a05315dc2d6880b0fd2491267bc4b508d5321e37c92d31ff91cb61f18ffc863b04e4a65856886371c4440840e189f60c7418d872d01c130b60dc92729853170c2f74b15a87230a254bca9702c201446438b1525de33dc5af94eb150a2d0426c9029185933de54b8cf6962b4bbc59b8b1516ca2d145ab83e30df64b9c3f7885929e61c3a54bcc8702c22a5a624c4d908961524616c3e3098613e423d8adf8fc21fb254bc0512a4650e454b8adf072e2c2c1cb94430a960e5c39084d9185a2c141f184c308964e6a616c39728352b7e5d386f315be53b442f87ef185a31242a483e3098614048eb925501ae064c027816e985b31cc2a483e328892b7e56f8363153330b43498685153130b65cd8687151d2b7e1b18bc70a960d8ca2283e317412a5e028952315be30b41cb8a9715d930b66828ba729a250e4379885f0fde0d8c5cb8bbf07c64b9a59dcb3b0d261a145644b3b985a1a1c5594a85a8322cec542502988962de267bc051169520ce26c8832994705a40b680af00cd321e0b08051237e0eac0d483bf05ba4dec1498c8180360fda296c52d0dd530a664085790ade30a2640cc2b0ae63202628c6cd242d2f062e191ce974f1c448f04adf95be1a143438ab695bf31443498ae88eaf328c340868715951cde346908689fb1bec37b8ba6890b17240f285f082c312148048161244a13f48f284e924f6165c2b5845b270e0eb404a44fda44a13f4242941500a21d5c31986590e6e2b7c1ee83f1270e0eec0b480d717822dfc670947d293233da5e0d4e7178253449774bc18e1e21443f4938525ce338a56fd2250eae40249db85f11fee098c37494c315be2dde0d483be95bf0eb41d7809508aa42d239bc73719591d5e9db85eb0bda0fc4a618ff68e6f18cc32c93a3169513f624293b702c2014427e84e90ad6116c3ab93870be20eec8ce816a89fb48942429009276e058402887570be217b41ee83f10c6619849c38703075a0ebc1dd816902d6035c5e084d50dd20e34a45900505164f3c2078b770d2a13f4a4c947d0e6e1bc467084ff0fda1fbc39a885f19d227bc5bd93c916c91cde6438b4889fb12149db92250eae17c41f885ed0cc205843818bc109aa4e1c1dd816901ae18cc1ee941500a22b7ca6a92ef26e61cdc27e4adf890a014456f8b4a978352eca604adfa82a2f02242c049293612142f685eb07e22b7c0f294ce95bf04e42428049293617ac1f8951f237e0f740288adf16fe4bbca7a923f16952b7e0b081392936121402485eb07e2547c8df85ed205240e41d68adf07ba01448a3949b090a01242f583f12a3e46fca6a4adf8e0618b43148ff315bd) (ReplayFast.packedGroup 6 0x48ac2f6552b81d60072a94c5c50cfa425c2f6552786460c9400e551b8652546aa92caed0a922b32a91c0fd020240ba28fc5290a3e1baaa8fcaef15ca161c56c551b86560072a8bc4af0999544e7888f3d06ea3a020b1c16302ca0482a87c579098616d2a85c39124a9540e2cc94fd0b3d53fe2bb8579186531263428c48a9fb04cc0d0816889db1c1c276832b0dd553b67cc801d01da142aa72c16f02da06848175475a8ea53262a694fca98f018424754bf81e20d2aa5cc6e906bd51f6a938baca8eb32b42a48d04a8b3539c3875457826615aa8f5d1eb04a2093411d8d92a87f032406586eaa0531bc4814543186ca2822a0ecb1d06ca27c29aac4c326a9506602d816aa7eb13c42b3537f8d16421a9b9c6f719994d561f1934f8a923d2299fc2890b8a19f433c84b724ce0134884838b0262025418282c102c60efa884c3ad221149de7e290df077d499e02d830d0581482e1cb94bea3f313642b882a8a33f1c0c3145147a29e454a804c5bb24d13ebe37c8cd49e031bec5f24d37827215aa659c1d903aa276a658c3c9082931a62dd8668977318e468e4bb186c629ea58dc4d909ae32c241cd355169520a63888ca6904f43741a2470b8d2e4dfa23fcb0703b22dea154c83910890a961f3864928ad0a2e26c84dd18f903de31a8697104d038693b8fa480a303840288cf500a2038468880e100a203dc152832706420aa207bc0f707562ee407b91bf200a11fc14595130b32505409894dd0e0a1b848df83ab01e606a4287816f077e0b748fc80b107de122424380950d564c5425f40f781ee014415280e1055103de07b847f81c2014423f8577193111fe23f8d370e1511fe15286ed01c2014423f870b203a5054091871115ee331c67294590d0e3eba385c0e100a20a948d882a888ff014407082a5027250548a382a9a89e2dba152c0511a2e038615480e1054a34121f6c571177d038615280e1064e50d2154c2a501c20c845b342a581c20a9415483ed064e50721f6c2a51a4d0aa615280e106422de2152c3ed20260aa4152882901c20c9c19094ed0dde0d8ca0c94310e164fd2154c3ed202620a42a782a5105203841938321062616ec38886ef16be2c745a584d90df6211c428864b26e50a961f6901301c20fb47418829054a04e43418711064e06a40b480d7287e04e4374856b064e0c4c37781d9072e0d8c1a0879d0e4a15dc2bc950317210a960708321151620a42a780e1064e0c8458e80e1064220a41f6882f1d060d9409c81a902d2035c0b586e90ad611241908b4b13e2540c5a08067233e4cfc5be847f28fa0c3c26382a505523c02417c57716950fb641480e1064e0c8418986e924ce2c6c63494ed0b761a0c388882f0ade0fb41b1934f0a8a2ec2634cb1b01c21ba49338829064e0c8418994ed0b761a0c38886ef072e31a42b794310ece1c2c7d684d9297131a61f693f49637038419086e924ce2c6c19388290b761c4418986ef16be542c6348b5496370384414832706420c4c65985bb0e22542c3778b551696135c42388510c961c3a417c6ef28e920a64149013201120a680485bb0e22038419383130dd21bbc9338b1b153a2b5c571870109ba20bc3fd882929912c6e37780e106260c8419387110b764024374926716361a0c197832d03b20e5c2f087670ade5284466801d21170fbca694b1b96362d4c3808b5d18d3137441787fb212220a609183e181e6422a070c0e119fe0f8480980e115de01441f09427298e31a407094d1237e4014a6e870504ea07642dd831d0cd620a440b864b24155346079935ea98f038468254b38c923402a55c4e52961526e38186eb2603173498043e181c20f8467f542f8fce13ea1f0d42f201231a407086ef15de53041b1943107c22f42a17d00901c204e4a0a943518d10a2e145942ea883525c00e543b8a8e2d32a05c3ef0a1d31a607091b116cd2f1600d81f681c32f142a780e08ab7035ca1d40e18ab6502c6348bc500a203848099427160a15bc38986ef072e0d8c42f87ff19a24244a598be28ab7038480980e1281631a42b78bc501e606a40b4812328822b642c384dd0df2156aa20c6830ade1c4c2aa86ef072e50c442f86470ffe506aa05d44128160384809950ea88331a45e2940b01c206a407981690246404c2b7855529360eac911950116aa1bd4a20549ba9fe542c2b78b55288313742ad4c6998d2404c07053f58d0616ec0ec948298d32f142a7940b178a0384a178051284e2d7c5728ced196a076437c94cd06c618dc5e38c6919cd4d3e0ec94cd0c8e0d8c5e14cb38a8a4d3c5a14bc5a012404c65993f528162f14a0a81230ade1c4c3778cd716fe526c5854bc59966502ca63944116fe048c66b856f0aaa4fd426e8bc4a8830e241d7810aa8770f742884cb3a01250ec145851319650a2ea8981391fee522c1c69005051550ee8048cf1285f138c933540b81ee03828f2c68329990fb637c86fb1761038680486ed00a247942bb854b288246c4a688ba701c20eac1f68ced2876204442288510fee502ca7243ed81c2505409191bf200a152c2bb83ed15ca136469b94dd15b21bd4a175433a8662a2a1f6c0e1282a048c8df90050a9615dc37683e128622d7c26c8d3729ba54045aa86f50ab50f868df90050c6e191ca6e87051a3d0386a798ba70a9615dc376814b0b7653b4a55943116be))) (q (ReplayFast.packedGroup 6 0x4d8ab1fc665089611bc7a34ebd850a0e326c4cd8908563af2b1ec1f3257158ee26286c0a8cf0fd428453a98d12091412593a90bc54d1622f9344a58f12f425a913c9c3b062c70e4edfaa36519a385c63d0e1536be76f8daf1b193b7e76f8235045e3aca76fceab04823b7a0edc0a3059206cc011829d04820bec96381daac47588412096229fff1be42c38ffea83f507c2a69480a2cb13748b25639897a58cab1bc34f2c6d38060ab814d1c0158de16b8208a9731b84a5c55af85d20a6287ac4ad082d39b6736824d048e08ec7524e6d9cda08b411f8ede9cdb3acc1198eaa9c9f085c1354e4787ca4baa706c6f10afe2042701ce0302a605347064e039c06055c7364a5b94b637ca329c6531bd1391635890f50d65390605b8fb9002a025401e83b12b5d38f66fc8e45029e393a52dce4b029e3902329ce3d029e391a31dc63b2c69193653089ef03b2276a321c1d103a62db231dc6430c9a297c31d8a5a8c9b18dc3238a668c87190c32686531a0d58d6b1a8a610c9229c2b1ac6550c9e344ab10c0232c4158ce17786b0880700d42018746ac6300541fc562fa4120a42b16ce61084e3962b15c611044158a62aa8142ac4f0a8416482faac4b48248035623a13a0beab10c2410071587e0ec95f4ac3b03440854d71895635c2b0dc18b0281586600e83f303f5585e1ab83bea0830b3c82090d2a59f0b4496756159bda379c7c88deaac2700641fc561180360064198886cac1f010c164829d208558362558490ac1706fc172821eac1312cc1e88418ac0f096c01e5605801600344305603895212742d655ed8b8657b2970c4a90d494b3e96792e0ac030c2415f46058c6e1812affc2ed044957f62b3856b096a0f2c88494deabf703d41a551958b0e4652afcd527003a039c1a355f78b9a103431655f58c8e1a2490ac6ef242a1b2c36493f299ef1b942b3856b07b233da877c4c507ca1af492592ea86d70d3c98690ef06d557ce32383e70a9a178c7d393aa9e3b3ccc78e8e25200e0a8478455f19f3214229f1c1a507670ecc1df5033a0664f8a95bd2b70e1d57be18492f0abdb19642f655eb83e2446aaf4c4670ac9579e1ca8810a79f16ec40c882b279e17729c9d3930cd1540e07990132a052b7e2be853d106a2b7c95555e5a9be033400e55e1abc229b4af1c68b143d578634086851441577e19f84feabbb0a341408050abb740ac11155d98c2e166a858c0b7032242c2aebc04b05ca02520e3c2950522071c33b5517816e545aaeac5c50cf1574e0f785f0a72313243449390aba31fa43e455cf8b964572434c68b10d14ce62bc9338ab9b04ac8484379862e0e441bc55cb88423d2aae4c57f0a01571e42883dd2b6d571626b921da43a1c3a9e7d3cf039609d415f55c3a5aa17c2ae0d15d051251da94dc2e924124a6aadfd01903f1434e16790d2a88f01842484c698d0631a29e7c683279d2606a238980a4d71a0c935514b8af2452a9eac6f327a9441e15a910690c70b2c431530d869e4c32835c5ff240641ac10455bd8ef21cf4addc03900060812909c6ef242556e61868305012956de40a85e2ab6b07b41a252e38d2a4b8a396c57d0e5956ce0858325068d56c60f68fdea6ff18ec9bf55af860e0efaad6c54d0a9e323aad5d5ab1a461a2c63555ab8d021a1463755a9858a0b0c1828298a707016c9c155a7811e024435855a58cf23c1c31855a3aaca0c42ad0c047009a1242acfc049009a15aaaa1d2cd1b7e550c6ed559d87ea17aaacdc0fd003956663828217296153ae0568066a92353aca4855978b8e0fcc2f55595879217aaac9c083034e4092ac8c5f30bda171c1fb54458ae25112ac7c20f039156360ba8feeab1718843755589823a09c2ac3c5650ad644e40c58094a8fb1c143164f3b9e7651f2a9bc7051f3254daac2c4e309ce40baac1c5c903d217b2ac0c32b205d55fe741953f003955f600e813529bd55ee27583daa2bf1c1c8af5373a62e4dcaabccb4525ce2d5a8acc27922b155de18f91d0855b09e41565575880a335aab9c7150e223082ab8c7130e2a3032ab7c3f309ca143aab6d56d180a15cc5f6556d8ade15e45f548498e062122ab5c04900960e32a7fd4ff192615e461854ff8aee15f462a53cda79a0a42940d4ff192a15f462b5025a05e05aa781c04d25013abe07890249c3b06441c44e198aee28d270ace151e0638741538eb09c2b385414e82ab1c31385670a82a11d5d1dee3bd90f10ad155a62bb85b4aacf171c1f885eaa33f18ac8cf8fd2a7eb04dc9fa526f89d249baa8ad19f2a29559616e82e30cf1558e92c9174aac30b74148437784f20dda875c02b21d5557e0dc8296aabb06ec0fa555b831240baaacc01703e9555e2a7854d17f5555623785c7079617c2aa9c39707222a92aa8c39307222a2aaa7ccad1a0a349c6398c4919e143b61c890ecaa9b0b9c14c51e18cce09f279dc54f1e753c5e78b952d23c1552e34a8678a6df1bcc9b755499c6615aaa98d5311615551e8178168aa8b116c2454f1b88ce45d278bc31f24dd36ae6d58f1708423c6aaa1c41f1b8d54fe27881372a7e550667b856aaa7f15942b3846b026e3f72a9ec0952a77165c099856681d73ed4a9380eaaa731c14a9bd51b0dd554d61e49526a98350dca60553381a21baaa98cd2704f2309a075c0eb068d54be7b392ad1efd54b63838848a457) (q (ReplayFast.packedGroup 6 0x355405b96e3ad5e37dab70c4231bf15b5631196d4adbf0d5c08580cf2a655b760d982d1045e0812295c4970932126c6fa8df31bf614acb0456db85920a74b1156d98a26042ab6bcfa31f2e5b566f986112da710b46fe56d1832219cc2b585a0ad9f199414c56cd816a025294fc0bd2d9237da865c175059a1d1a82ccded0496064c01b80bf0242025c04292f72c42000c6f3965d0bd24a7c6f481b704b256fc10f43a182ea010c169807f20b21ed40a590cb0742378c1b98140a163010c169874a87530ea46aa8495020642c46fb84991be65b2e84d96c9886637c2858c3a91aaa01c403e8495020603fc3b990b11be51dce1a6909b21ea10446f885f50e0a44a401283551bd208e43b943a9822e0ea2855c2cb05a237b48558deaad8f00042fa86b2a49f12c42cf50b1894a167c6fd43a98206044c9278df7075237bc1a9835b2d8e37cc25390b105de37fab63d1291f71493e0818499092e37cc7e98df487530ea405b8120875304846f2810301f603fc1a6807b092a39046f9849f094a129c6fa8dfb1bfe013404a82ed05d20b8c6f48deb1bda06d411988630752052c9278de2ad8b21b400e56c3ac4200e46f381b7004a00744368df0ad830d5c6f456bf897a1ac2b5ec045084a37f48578ded2c565adc6f280a9093200d40bb87472d7958ae16382c905960b3c6f58de91bfe06fc12f962aad7b5adc6f285a702ee02a43b4819ca16312948588dfaad770e9c6f756b99f7a097c214c4291bf95ade21384231aaa047c6fc56b5884e3552b53c0330ea221843ec800d08a54b2602192c8acbb05c40bb96a71bf547deade876f0332052c000834f1bde597402180411bd6378c06691f6acbb1d1c430873900064bda000c2090f264184000965cad67431c6fe84292d5908ae11b822b046a37f46f38d552d62431c6fb56b1884e3554b57c4232d5b045c6fc4d71890635c2858c49f093237d46fb804d2161002635b85f9046e0b2cb558043008200246f58de31fd608141c182e705361df414a87b90cca1a7ab55c2cb006621843a79077035e06d4403829b1bd61a7c8e190070cca0dfca4553fb89661adc2fc8237059647546f590710efa1ee434f866527f6120c6f8843921923552126d6ab049a434ab55c5f7059e1ae424c96a98f1a1f44351440380820634b548d55022e044c6fc8de5084610a40b98df71bfa02dc8638fbd095e42bc8ea8de70452097c6f68deb053a37a416580a7217a41c4201878cad53063421584271bf237dcb53c52321e11e3e7e5822d1bcd09f60da827d1be608cc94b427d836a0b647e48de704560a7410285f5235237d4333827d20e61e3c08990bd1bc95a9616d849d0822104c28985330a4e17d46fd8df902fa1a8c8fd88051061181e306860680b7016c0b756a381e646b26d7c50b202246b2604cc091b7e109c7a44c09883610846e846ad8e223022298c5250a3a1baa295c52b0a6240aa112c6ad044918162dc86048d5b1ab41394d838a6e1baa604c7130e2a3022123c2471d5609446c14247848a091c6cf4d93871a06241c34231846208f46c74d858aee15ec48248f38b3a5a5404a48e581a60502094cdaf11e604a44728daf11e604a46c248f39b5e090c12482311b25239611b8d82916b109c20d8dc291430fec1e5848e912710c47ad48919ba610b47ae488789c251b243dc87b11e5221644388910726221243dc8b5112621c4b3e88f9011a022c32b864110f6239435894e0912723e40249191282a22844494e3d81ea38f2a1cc1f12bd922f62bc943891571c5438888aa917722ec2a0854b118522ee45d8545117922861b188a0ad43131c2da569f89ae150427d4e3da0324b6a704ce091c7922e688188b891970fd4ad048b58ca223e2449c8f90ca2224a454c7130e2a22a2459c8cb116a15bc45948cb8ae615e4465488787220e5c44348f391f223cc32388e2a4f31bbc93c569d8dc61b9c31352dba32221c2476c21704e12376344868111ba59f44764ea580a61202705c633085a4b6a094c23d049e09247524125824a04a43944e0582a6382a52dce0514b55a6e023804b05814c963719324ad330c9cab55697809a012c33e4d919b22199c6d05695809a01242b4808d0112013402487b2a323012c0249190ad27006c00c8330ad2307b4a5f52d587ea4b548bd568f803213bcb46c56b2c361592b45d48124d55a264c6857713615a1e2bd857713095a164d3857b19c55a0e0d480f323795a0600e813f29bd59fe2e2801905120cbc8ae90c1071a12dc09f8468acfb012c02690c0acf70a249789679858659de058806499bb17240f4917a934326844d6857519b959d60f682bea1df19248775673ac9a3f7ab38c39b0af62042b37c6311fa619da9cfc689273d59b62d38177033959ae1778678a12712dc86f4059a1260162b34c6310cb53e9e7d391d893c72c441b289e2a7170d9c9c556678a9e28a292dc68f0902496c2f1566586ce27dab31c1392829598614491bea0a341442ed565fa392537489a565d8e7200e2b2dc5b911a95966a758120a76f1a0c9db5657992e152467956558a9a153c645565383520482820c0ab2081594618b827906f9593e2e58678ac9b0a2414781f6ac970c2c16256478c62591c1a886eaac9314847e9564785d64a2ab22c4e30a16590e2b593050ac90ab61c982acac834824149518fa31e) (ReplayFast.packedGroup 6 0x8c6fe82591bcd01e600880a9012a05cc6f2842723b501d600b82c700ea01e46ff807d044e033c169407d80f237fc03a832b00fa0b4e068807680fb01d41638017044201f46f682cd2dc901f6054872a80f30b3c6f6869500f201d41638017015201f4113821f2a2e097430d407d85b637bc1ab807480f301e403a807d1bea0b541698dfe85ab006400b91b30c4619bc195875a85a7004416380a900fa37d4259809500ea005c1678ded05a60c3c10f42d380fa37d4259807905aa37ac33a8019065643da03ec07500fa5b94195807900ea006416d82d31bfe37ac31186710eb754b4b7d407d889201e403a82c7002e089c8d9913c80f301d41638017015201e46ff82cf1bda01f410f872b84ba096c30dcdfd1aaa581c2c6c43f1bed01f603a80791bfe0b546f5935905b60eac6f74079802e01d41638079044e0334068835d06ae37bc94d970880f301e425d8df3096237dc03a8611084a37f203cc075058e004405480952daa1aba03bc61b2b1501d61638de905b237fc03a86b11bd20b446f582d71bde01dc1c18019002201d416c8dff002e02a433880791bf601f429a938c80fb5b4427885a080f337a41688deb05b237fc3398df50cca0b5c6f780770706378c1b982cb1bda004403a91f51bca5bcc6fb807d00f2030400c85a70aae4a243b087d91012114c2c683c70a264d0c6f940779bd20b2c6f680a900220b1c03a82d71bde02541688deb002e0c3480340759bd20b446f582d71bde0b646ff82c7002e02a403a83b505320cac338835b2a6501d616c8dff096e37d425d8df3078e12f46fd96f31bee0b446f582cb1bda0b5c6f7807d00ee01d4060801900220dcca6183831bc6155c944875b0ec21f6422986652596379c0d8872b00465af46aa56f385b237fc05484b12155480625b866f2401070eb8981c1038614c46fc801b0826021c21e96f31aa95c4e00d8414ae2302f4268527f8b9e17d434a801b002e02a4052810b24fe103c38192091faa40aca8a8deb1bce37a48578d552dba418439c909ea8f70ca4a3d9496ad8300ccb60570f893a129c2518df71be637d402690b6ae1b0974b85c43f1bf95c261698deaae0f00cc0528239069e42b483c90b102ea5c166f281152e0710f46fc510b85ba442ab5ac4bb01520b8cb66887b2d6910a66f481b11be64a5c3be90790f8e10a4b818dfb0a2a5ab2b81d31f1bee5bdeb5696e3884637cab5ad0af1bf910a625382d90bfe00cc203800b085237ec98f96e28853044c6f281770e96025c0538117007a37b46fc8267085159b61719082aa2f099c12d862aa0af37bc05283b71bca05dc82b966ca3c337ac0d782d523c14c7e05b8fcc8fa30bac1df4105820a0f241e887d1079237c46fb8117085e37e23e8c4912a2d041625c90e8815302a48508df70fa235540898de50b4e126c05281051bd200cc0b8818d030e37bc6f182d7008241523e8d0a11bee5ad46f98091087a10cc6fc931f1be102a60c78dfa814b029405487d0adc306e415a8292ad6b42846fb96b5022e4284b708df6a5f712946f984a9094237fc6fa83d125f5442e15a91168d47482414c4181853211c41b9910a820b04143518ded04b635540c796f71bf61cf43b781811bca59b46fb90a18122020c26846a38d463e8e05380a30fa337940898d548d471a8c3c8873b2dee355408982f3031a0efa351c2f301fe04143518fa30fa237ccb818de704e6185c7cb8deb05924282b81c1b704b246cc6fe93fb1bfd1f467d18d55020a1a8c0c68def059a0bec3e890bf84b25b4a3e8c29b059a0bccb8187d101fe04140478de704e60a746f581bf1f2e0a4c0c785f50c2219946fd92e11bfd3e8eb8180ff020a1a8c047811304be095c6f28dfd1bce4fec6ff97051bd606fc7d18df3006a06346f790bf05360a4c3398df5008a127c86557038e721e34b7b97031aa95c16164829d21795c0e351810504be37f412d8ded02263794b81885b031a37bab81c09101061aecb7453fb859e4feab7bc1052dee37f412e82591bda379c0519620adef024421c8df1088210b46fc8df3263f149c84d510d9be23f046f94105820a5bdc6aa4105820a06046f280a1030e378c0c68def0d46020c04780390e721cfc83e873101fe087cb0581af036e37ac6f3931f04f644346f64105811e022401180251bce37c40db8221043e1c1408257018c2e0882351c229010600f435156f7810600f2351c08f1aaa5c046fe86a3240a5bda351d7011bfa355401881710106023c2fa86110c2e18546ff8df3094e06340c381811bde378c6f282db0082028421087490e9e37c483988070d465c0c10f960b035e37ac13d829b05ee0c446f657038112086c082c355020a5b12b80c2511aa95bfe40287c2ac93129c25484a31be637ecb248df4adfb0ad418853fb8d6e0c0287bd52d082141ee43d809523aa0b1c17582e11bd637a46f681b520f608143be87b9087e43dc6fb866727f637d2b7dc4bb08315be60c6810aac0f21ec16390b71be6581c2168d54adef09146f350b9817242e2b36c0a52cd95bd62138df2849b096c12f8ded049a37f2b03c0b52c0d5bce12f803cade310e420983c91be15bbe8578deca0f721ec2fd85f91be641ec6ff56a59bfe1ae4049840d2d495bb61148235007a3552b75cfcd1bf55ba62688df6adcf05d4b72c3571bdd5b563118df32daa))))) (q (q (q (ReplayFast.packedGroup 6 0x3346f1817305aa09346fa823d1bfe01f400880a900e2025404b80771bd200cc02080750182006400b807f0e9e1d7440392c90d4a37ac332818085ab0b4c6f98071003243fa169c24d1bea08f46ff8011015201c404a8097001a37bc03b8de9006603346f1804101a201d400c85ff094e100c6f281730e9e0b54403874d0cca1a92126c23d1bfe01f400880a900e2025404b800d1bde01dc6f48033019a378c02080750182005c251824d1be617fc2018de502e601fc3a782d525921d744038dfb1bd64a2416986a4849b01c400c8411047a37fc2518011015201c404a809700ee37a401980cd1bc6010403a85130a6637ec0bd855700fe20142c9423d80e21acc05480cd019e03440068def08a609346fa85f5225608f46f9424d8cde19cc12686ea88a701c4358423d80fa00440548071012a025c0068def00ee37a40668de300ea030424f823d1bf60b540b984519bca100eb5b91da85ab00cc020874f209a100a11ec033008205ec3c9807f069a1d741da8373251101f6008807100ee37a406880cf003208f46fe807d1fc637ca03ec011015201c403b8de9045637b4b66807c849b0d6c97e407180e208a403b8de9010e00f403ec2391aa901c603b8de900e201f46f58495006603346f1804101a201d42288df3097212cc25d8dfb0ada37d46ff817b0aae199c3a7875105aa41343ec8a49215a09348c38b5906c633aa228c38f00e201f46f58495010e00346f780771bd203346f18075002212b486884af1be637fc6fd85ff02f64b22038c00d1bde01dc6f480cd01a202940388df7095a12bc2558df30ada11442298d55014602846f683b71bc9114e6f180a51bee12ac6fa84af1bf6155c2568dff022637940538ded08a642bc3154453822637940538ded1bd202946fb84ad1be617fc52382610852379a228c22b1bda08e43c78d5480fb03346f1807d02f605cc6fd8de5097212bc6f996b71bed01f603e84b309560f166f9838fad6237da03ec0cd1bc6010403a849500ee37a4019807f0eba1d443ec807d0e9e41340068def0182005c6fa82d505320dcc9448dfb0972100c6f942d59bea37fc24a804100ea00cc3a887d90e9e201c3329175049a155c6fd84b9095e37cc6fb85ff078e1a7c262844e849b125400c845308a20f1423983f91be101f624a80c1002e12ec25e84b71be637ec6fa855725120f1c16a400d80ee37a401980cd1bc6010406780750182005c1ce8179001a01c403e875d049a125425d84bd096e1d446f98dfb1bea1f642ab9289078e0dd41c78452849b01f43ae800d00e203346f18179073a01dc6f4804101a2033c03a8011002e02a43ad85f52256181c6f98dfd047a1e146f5824d0b4219943398dfb1bea12942ab96a68f0b05e403a80c1003206d41ba92c920e204bc24f87750aaa37d483984710cca09fa11ec0a9046e08f46f696cd1aa9168612686710ce61bac2b585350b411d6e359800c8e9b159c238461badf648046c1458f8a665bea03ec00d00e203346f1817900ee37a4019804101a2033c03a801900fe163c6fd807d0932125c6f98df50a6644acb04407d8032033c068800d019a378c0bc804100ea01dc6f4803300e201fc00880a9092a02542c78dfb0ef20e7400b8df7216602dc6f68d55046a01f46f9849f1bea1acc2fa90711bd619cc126458f894a37cc03ed12b223901c600880a9012e029404a84b11bed00360668de302f20e7403b8de9019e01d40608011002e02a46ff800d012e029404a8df7095a12bc2558df31bf637d42ff855700fa14546fc807110621f549708855071f19941268dea80e302946fb84af1bf612ac6fa855700e21d74402812d0b1e065c13dc1151bc901f690196ff109900366ff80cd1bc605e403b8de90066010403a827b071e1d3c03f874b209a20143e0807d0a26186c6f985ff080e00343a6461b8a2603346f18179003214cc2938dfb1bf247ec7dd8df680fb03346f1804100ea05e403b8de900660e3c3a788070032186c6fd807d0bfe10546f9407d80ea4b84332807c8c3701dc6f48033019a378c020807502f20e3c3a7904d003244646f985ff069e4be498e822b0472379c6f68fcb1aa90e3e25484a7094637ec6f98df50a66582213dcdff00ee37a401980cd003217d413d870300fa0e3c24e84a71bee3ee46f9438f8cca17d46ff8de302f2010403a874f100e1a9203ec0cd1bc60e7403b8de9019e005c1268deb069e01f213dc5f51bfe03346f18179073a01dc6f4803301a2033c03a80170dd6172c2e1824d1bd60e3c0da83750c3609ec14d8749259208a40fb8de703a630623a4c019095212742538dfb0e5737dc6f985331f71186e020807501821e14839875d0e9204bc25384a30aaa37cc7f98df4849b0e2414c407d841621943bc407781f603440678017044e01dc6f980798c3a1894375407781a2033c00b822700ee087c0668de300ea01e41268d550c3601f40bd8dfb095e19d62138df68c37028c6f6825d2da50b5622982d386e65b3a03ec077049a35546ff84a7006a08a4020807c849b37fc253803507fe08a402081132a2e097c6f28ded1bfa05cc053874f0e624fea03cc0d1019e005c11380771bfe087c00880a9012a01e46aa824d016e37da03cc0110152025404b80d1019e005c11380771bfe129c01a821f045203346f1804100ea01e403ed03f085a) (ReplayFast.packedGroup 6 0x12b404a82c7054637fc10282571bd200cc2fc8499020a4fec6fd87910e6212a483c91450e9d08161d08dfd054637fc43d84a11bee02dc0548419095a025417982290226379c10287d11bd108161d08dfd0d6e0b1c7d181131bca17e40d882051fd641e414e87911bd6216c1738dee8547044c6f283a11bfa21ec2508df7016e02a420c84ad012a0bbc6f7817505da37a41748deb036a0b1c1148009069e411410188631bc61de40a587b50546050220cc4a11bee37cc20c80b7074237f443d80a90bf617dc6f48dff05da420a20ccdf3094237dc05b8229074237f443d80a9099a1064021804511d237ac6fa84ab012a575c174862a899b129422944198226379420c8def006a02dc7d183a11bfa432c3c693fb29b637fa20cc0b7074237f443d90d11bfe17dc35b82cf094e5aa420c44a3884a37ca250c3a11bfa045c21d8df888333e8c18043a1ad5a18cc1d08df7045637fc20c931f1bf612a424c8513022637942d290af1bda06743b488030b2106767d1819c8933044c6f2817708a74c7c6fd43a18832044c6f283a102ee37ec29996f68833114c6fb84192ded114e20c8df3022e37e431990c70456379c6ff90af1bda08fcb5c842888330024054810b022637940828dfb02ee0e846fb84ad1c810e86b7783a12c560bcc0898de5014a002405496af1be604140ce8dfb0ed2126c20c8fd3021637d48ff96c1077d10660898de5033a1da44018105225a37ea1d2d085077d0e860898de50b565ab21bac1771bc90b560be96e485a75c2c12e81c32e010a7e8e3970284ff02a413f90a480eb02841a68031001202a414f8ded05be0e84b8780751bfe37dc21e8499092e126c6fc8df31bea37ec31185212c1101d605e82df01521254b8790a500ea37fa14fc2f3053d0a8e1b9913e853f064c1ce83be84ff02f46fb827f2e1a4caa13fd20f1bce008c05c8de5017a37dc0188097010a5b9c13f82451bfa00e412e873b044248442958deb21625b9213fc0bd0b1909f6b6d8dea847b10ac21b910c846f17142f8422b830237b46fe84b1098202a4a6d8081010a476c05b8de51aaa08ac6f48237047a37ac13e827f02ee37ec291924e84ff0d34165824b1f461a546968d2f04fe37c401292f720ce1cf439f876f0f4a1cc40ce836905f60c042bd83990d1a235a13fc2cb1f460d3488f8de70372092c0048f03003a37d41e48df3093e5b1a13ecded1bca35546f482cb049600c47d18009015244c40858dfb0a4e4bec0bb8df323ee17d421086610cb637c4126c5e904d108f60c08ded098237f4a6d91db1bca02dc6aa84b1045637a411b82cb049600c47d18009008608f41a691311bf64bec0bb960f207e47dc6f380250bea37c42f4865a847b06046f682cb04963e8c34a84c11a5a34bc856885d0ef241e43b7879105f60a8c14f88d72cba06642bd819c846f536c05b8df90962355404286b30c1e10ac6f9422b810a1844359418189625c420bcc34d06ae5aea097c515022a37e2083c483099901f66aa80a11bca045403e4079885a37ca03bc0bd2cd901d60048013002a013443d8df51bfa127c6f9860f252901c62ff822b00831f14b028406801b12b46fb400980ea030400c80cd019e03446f18041001a01dc0048dff05c60bbc17482ed1bda37bc6f58de91f460dd4019807900e237cc2c78dfb0c3637d494484a10e5d01c600680091bfe0b8c6f682ed1bd208cc1778def05d237ac887800d001237fc1768de9006603346f182ef1bde0ba46f58375036a0b8c6f68fa300ee024c0208075018200643ba907920e61d643a5827f025e127c332807080f300340048dff05da37a41748deb036a0b8c6f68fa305de37bc04980cd1bc6034406780750bea44ac3038df31bfa08dc3c2875f0409002600680091bda0b8416e82df1bde37ac6f480790eea041c2fa834f0415041e03c8775001a00246f682df1bd20b846f782dd1bd6041c6f9834f1095041e00680930f6d01e60668de3001a00246f682e11bde0b746f5837505be37a40da8077012601d4060801920e61d6413f812f0cca199c038c55508e237d2004c00d012603440678019002e00246f480711be605e403c8419020e088a0bcc0711be600246f4800d0126006410a841280e303346f1800d001237a41758def05ca37ac1ba80771f46010403a80711aaa00c425383a500fd01c600680091bd20bac08994fa8013003404296ed1f4601dc0068093019a378c0208075003200246fd84a900e235540bc8df321fe3e8c9648deb05ce4be46f741799f4617fc9618de72d625acc6fb407180ee00cc0668de3008201d43a7904d00e237cc94b8003800640fa038c00d012601c203ec4411bf101c600c80fd0821002600c8009093a129c395400980663e8c03b800d019a378c02080d1019e01d400c874f209a00246f78077019a378c020800d012600648748df30bfe4be2004cfa30126021417380091bd637f40da827d252e35540388df280ef00340498085019a378c06880cf0032004403d817b02e605e46fd8de51bde3f4408991f505d637fc6aa8ded1bd208d40388df3084e5ba2038c0a920f614cc6fe8fe1083100360668de3003201c41698df3001a05ec8748dfa801b00440548071012a06046f291db047a37fc85c8ded0d72127403e8097001a37bc03b8de9019a378c02082d52d55060611e8dff0e92)) (q (ReplayFast.packedGroup 6 0x1bc6aa800901520ea408585270a6637e46fd849b095237dc6ff8441045501c600480a900fa01ec03885130752042a052c4ab020d01f6b588df700de355403e842b1bf2597413d407d80ea37a4b588df700f20034165806f1aaa08d47d18009015201c4289810b069a000203cc5ff00f901c6038849f094a37d403c8dfa80e35ac46fb800d00ea37a4165806f1aaa08d47d1804100e201f62fd822b1bfd01e6b588df7095e01bc0e18d5480eb01bc6aa80791bee5bd403c8df700ea024c0378d5500fa5764b64407d80f201f46fb407980ea0b946f582ed1bfe00347d1806f1aaa02946fe824f0d6e01e46f382ff0cca199c6fa8d71025d01e605280791bf904be21c8df080f306dc0378d5500ea022c00484391be200741e48078814b01d41728deb05da37fc00680a51be6185c8468fbb23520f546fa8667025e0964994835522bd04be6f58fa300de35546f382411f21029603a82e505da082c0528df51ae20f2c24195d507f1029603a82e51bd60bb46ff800d1f460bcc33380a504520964b0a40a580ea0b946f582ed1bfe199c105812f001a3e8c17980a52c2a06dc2f495bf2651082e03781791aa904be03a82ed05ca0bac6f782c70126022c006806f1aaa18543058215043a08640978df50387041c0bcc4211be104be6ff84a71bd6010c179806f1aaa1124333867f014a27fc2108df1025e379c15e829d13ad04be7d1806f1aaa00c400485e92d8a07e40fb8321053628341cf9042814b01bc1258d5480eb00340378d55015201d46fb90651bea04bc6f9824b014904be03a8df7015212b404a801510f637f430b8fba814b01d46fb96eb00ea37dc006806f1aaa10b4215822b1bf237fc052817704f5029616783c7093e01147d1806f1aaa00c400480a90e961d3c3e08777014a101c0bc96d8814b0b3c7d1804500de355401887510fb2450c3c682cf06021a5c2658473089d01d603a807d80de5c2c6aa4075841600347d1806f1aaa00c430b9293053e379c6fd80230482126c03a8dff03860b3c11382d5235237d4022903e80eb185c05484bb04fd00360378d551bda00346fe8075074237dc03e8de905be185c169407d80de355411c83a11bee37b40378d55015202946f3812f1bd60b4403e8df5009a025417182e11bfe37bc24e970680fb02946f3812f1bd637b403e82d1078a0e846fb8075001a37f40378d550152112424b97071bde0b8404a88770c12183c33f8dff0cce21e2168c2d100860e846fb8ded00ea01bc6aa8031092a12e4b8390571bf504be1e2812f1bd902961d08df71bda01d403e806f1aaa02a405243c5874237dc6f6807500fa00346fe806f1aaa02a4114826304ba379c6f480a5814a1ce483096dd253237ac6ff84bb215102960378d55014a427a1d0cded1f7e01d603a84d10789082eb588df283bb41e4105412f85ba5bf203ac00d00fa37cc1d08093025e0c440378d55077a37941dc8245047237bc6f38de9056a3f9c03a8dea825f37cc0378d550cea003403e83a1092a024c0468dfd00de3554054822b216612ac6ff83111bf637d40978025004637c46f385e90cc504be14d812f1bd207746f3910b1bd6199c420412f825e1ce483e87b10851077694c92ed03b904be1e3812f080e1efc3e190730f6a10a621490892c164782214c2d502f20d5c16d8dee825f01bc6aa812f25ee37920eec29b0362077420cc5d50cc50e86049808d1bfa01bc6aa80a90452098c12e8de71bd2008c1d08dff25321df483087c70e724bdc6f284271bee42cc2558dfb1bea04bc90143a180de3554115867480fb0e8403e8df2874317d41d08df721ce3f048d48490874301bc6aa85f5086637c41e48415071f10f42938df880fb003403e8de908320c1c1d0838e883300342fa86611bf909fe13f8094874317d4054822b1bfe17fc6f984ad216e09fe00a841280fb17d40068dfd04ba0b7c907921105860c42006c06f1aaa02a443d807d0bea10646f4827f001a37cc2fb83a11bfd003616f806f1aaa0b4c006441980fa21ec05485f90bf637fc6f982e320d101f60378d5504a210646ff887b0c6601bc0548453093237a43158429215202546f5807d05c2010c8388def20f201bc6aa8439088237c46fc90e52c9247f46fd449988a610646ff887b00de355405490a500f20b7c43d8009015242dc2058df71fba086c93f445380de3554214807900de5bc46aa442990f601bc6aa80a9012610b46f990b70b19106643d806f1aaa02a41d0c0770b190a8e0db83552d8901be250806e840b5b7c6f74105859e1d2a037cdf71f7a0e846fe887b015208a40828ded04c2096c6f38de9040a01bc03680a51bee01dc6ff85f925321de43da82a3216e0b846f7834f074d0a8e11481051bda09846f3825b01520e846fe887b040a02946fb8077085237fa102c1051bda096c6f483a11bfa0814b7982d91bee37fcb5a84a2840b0e846fe887b015204146f682051bfe01dcb5a84a31bed08161d08dfd10f602a40828ded040a5b3424a825b1bd200cc1308de70452044c6f285f9253241e4151874b02ee37ec2578117097237dcb718df8854737f46f485f90d2a01144748df5096618aa102c1051bda096c6f48229074237f40898de5058e0b8c17082dd1bfe37bc6f585f902ea4b2424e84a908a637da082c229074237f443d80a91f4612846fb80b70832) (q (ReplayFast.packedGroup 6 0x205442993bd24d120162bb8c510789200e40a86ed0af249a434786d110211f662bc96a08fab0bcc26086c08fa31cd4118478f8f1e4aaa3e3d09102a24652118c68b04611f1610d81c88f8715dc95047bf8de245aa3dec57502560aa23dcc5c322f51ede1ee937a8f6b15f4a0947b187361a343b347938dde18e42dc868f1fae391a3c7c6c70bb50a7614e8f5a8f1b0c24a0447858d1a53c23bec6691f2e0e1a3bcc0dd2b911dd62648f8a8ee72bbc2b78ae48ed3177491487468ec333bc09589c68ebf348469486971a4d1d7622d83f109211d6e01f803101324ac23acd58708ca54f23a8c5cb0b9e0a623a7c6932ce11d3633e867705d21aca31fc5c328d9080631f82008e930a3c0e44747862e0e441a0466985d6089a0dac1b5259d038622580e10cd116be3ff87f910be202c0ac85ae8e8b0c7c78b474189d245ca39fc10d077d1b6634881d9102a1e5436c85dc8e5f15dc2a483e727851cae2a294cc8d4b015c31446a184f2454224ccf7b04763bba123c24709311a7e1f383e5185d19d62bc94848cdf15bc2a1858710d5189e271845f2c86143a03dc5c500fa08dc92e81b9057201ea30dc6112bfd182e1cd8395155d168637893fe8b2305040a3818b0ac9163e2c785911439164e89484108b230f8c906458f87ce48322c6c7152bcd15b63b386d10bb5155e06593c48a57151c202942b204d1496144967f267e4fda290c31f2aee510228ac0c7028502be0578064899b44a420a44af89e213bc7da44a98992130c62344a38cfa0b0c25b928e848f08ec12344a19a12128432586411a0d128668484531a2512661238239045a3632229c5d51a122ee2228c1070c965202214c6892be5100e00d8291052e0ba497a43c58a96421a1d4c01703ed0e8e14482c28463131c35e422f84623bfc76b822f1bc108c61188da104923ab21d0c0cd28290e3e27084e52b310d262f786e706910dd61f592ea86031b34364857f22d50bfe2e6840d0c4d0b965838aed098e2afa16ac04d096a47ca169c2d31efe1adc79042d38d6a1ae479442d18b0e3352163c3272b010af63799158853f0b3c3a0429d981210cc6e3427f8b96171432d427d8d1218d42dc86bd2496176a13dc5730d0a112ca659164817b02f47e6423d862e1a0c1cc81d92ca209e499a8153068108d62709466845715448c0421987361a4ca07420b8d025432102c1cb2891070e07291bc825f1c0c370917d22e604cc097419d87262c8a0bcc4d707d615f427c412da2de04b469b412fa58e167a096ce1d1c65041e32585e2820b06442cf40bb851219f2054d25d07de027e00e85d3051e01f622f867c80f741b404280b320020a4a03cd6890afe15ec6494075803a3e64a05407399c2514c649407189161244059906c80df1c4c37891f880af1b9c36f835e808307bcaf6400d814e0412002c49b013e11dc2ab812d0ec21d743ec8745089a001402b400b8d561acc25b867c8013116489e4003890e019a000c003001202f46fb800100de355421e8df90a4e5bd2004c001001637cc2938df91bda00246f482cb00de355411a8003012e10f46fb800d047a1dbc2fa95bc801b00040058df30a6637ec2938df91bda000c05d8de502ee16940ce400b80de35546f680091bd20004289800b1bf6148c2158df880170b2c0378d55046a000c252800b02ee1142005c003012e01bc6aa8073008100260008003010a02040048103001637cc29785372056089c206801c801700040818ded0006025c042806f1aaa002c39c96211bce06dc85f821e801700040818ded0a2601bc6aa800d1bf6002c16782c91bfe5b5c6f5400b80de35546f68003012e021400585f5044a48147cb827d1bcd002e25287bd0006025c0378d550062101c213800b23b60dd43a3400d800601bc0048403226100060018097010201bc6aa80090152042c0068df300e237b40008de906ae0d741aa8def059a092cb6187390e7e1ec439882fb00ea379c0db96c502f101d614d82cd069a000c042829d1bd606fc1488373074500060068df300de3554000807380f219d2000c0711bda0b2c0378d55046a00346f980090152042c1d4834d0006025c2108209000210b46f8842720c201cc6fe91db0e7241646f24071801a37cc001806f1aaa02f433a400d8006021c0378d55001a045484d8071253e02fa038c0090152042c0018097010e01bc6aa80bd0ee637b47dc90f521560b342e68705040a37a2006c00300de00348ed8120801b000c0378071001a37b2038c06f0982000c17981ad017d003605c8120800701bc6aa80711be601f46fb8003001a12e46fd81772e090036006807d1bee01c46f9806f2d963552006c07d1bee01c46f9806f071e3552001c07d1bee01bc6aa96c900e237cc1e481071bd6012c03e8df700e237cc00680a90006104c8ea8095082237bc17496a4800701c46f984b31bea011403a84150bea000a03ac513001a01d46f482cb1f4601bc6aa803100f601c46f984b31bea01143a887b9101208d403e8df7097637fc35c9077053612e46fd8093020e37ac8fd86a11bf2199428e85252c81041e03e8df700f601c46f9800d00ea37a4165806f1aaa08d47d180312592481c2fa8807086637c41e491a9223a37d46ff866721e5000e03d800d00ea37a4165806f1aaa08d47d180310006218203ec0711f7e37ca03dc0711be6) (ReplayFast.packedGroup 6 0x1b9c3718ea11c8a1aac04884bd096e441c8b083db0cfa47ac1df91d307ba31240b6819317de51645c388510e3e56dc4b94bef94e229a45308a230d1616e48774b87a8b221644078a590b6a1324a878c709707403437480f5064a38f48c7801d2816021418282ef05d20efc16081a900c92e0637386e30dd218b4919969c92bb198c31648b581ea4034374850a91630964b3448078cee19f4174962e8eab0b9c6f14107a01a1ba407a81070a1d1d2e1f284508c9f4b7c45a8dca820f257480780f5203222c4806834b03960c94374918f06660f74083829b03e6411c00e940b100e305c5088bf50c9e15e4261868f24b6178c40a883b0996308c33193a91cc21b046ea82330eaa41a43a58e76900f257480780f50696463c80c900d0dd21b8c19288b1020e411c00e940b03e654d41ee81cb0a9e2fbc2a78b81170e1a3c3258451100e1be42c2948917052fbe37d8365141628143478450820f257480788b1201a0c948c78107003a03d41ee900d064a1ba4807940b07960fcc5f78bed154e305c261895f0dda495c389968d180d041e07a834b07ba257480788b1201a072c19286e9231e041c557801d28162fb45fa896712f6130c029914524b5041e07a834b201e4064458900d064a1ba48c7810697db03d480c9013170b4724651410787ba072c2a7864b1e060074a058b850af2130c403810724b616148b0804f29c92e165c08aa10df61a4422841078a9e1bbc2bc868f020e114440c86c90df62004552ca8d0736251a4aed00f01ea4064458900d0696072c19286e9231e2e1460891950df60f7400e940b07e62fb4607868f234e11445528bed0d1e192c1ee853b23264044602956d12ba1c4c1cd8fd8a34f03d4807901918222e148239430a32b403c07a88b121d1463e191900ca2d70fd496b5119873244628b2c68b2479457e625938ca2b317240db85ec9c9b49ac634d1a718d105360a68153029e39320a6c001029a384235dc6b50d763c9a8a6d359057d45163248c229a1b343468786491a45450e7a7823f0b1d410624e9040a27f54045b342ad8f160ab2750d6350c964c4432b8a5e8b573a842d58f7ea25b08ac88fc119077d224e89495f8883f107c449511d9e9e3d9420d8f7aa2331de406e87f0a21f3d8c7bc84251f094436087901884af095c0db90691f96044cb0b510b858e0e1c81750ff8092061c8738514a1ef1bbc3788c96a1e71be49ef50e99f32143a395c6f90e55432e02690cb2bf1439e37590d189e213bc00e4755813a009c3aa50cb87ae55da85fc5410a9628da433c14d0186026c013876b10ce3fba859c24525ed42c62e290ab9bfe1d327e7c5051f9d42a605d84b722b9427e0f795ed0b8a4efa84dcb650e8e3042848c3950722250a846c57928c5420e38a8c26a0fb3e5c134507b8ba60a1c33c507785120b02823c1ed06953c1e783904706bd37de6fb89790af6314a839c04b267940fe0c4838111c9129e0518031059e129c81f506b8ba2174c69b45a5a75a453410545a38b4a3a6c2d1951ca0d300f4042821e8b4b1694a8e491d872224720e9c9f103a60754545505986ae19a282bc69f18b541362e884670cfd2a8e1cd8aa285433c3471782a11e451ade7be86b71e3d3abe047808306211d5606181530ea9360e6c18d2f2a4d1d2e1a5834703da412401e80831d5e44ca021c04305921d2a815d06d091d3ff67fe8c5d0d262bd27fec6910d1e2afa7f9c53f1ffa57442214feb8c7216e47234fe3850e174cac74fe18b2618c27ebd4670dca45ea7dfc66122b53ef6344923a9f471bbc344858c9f231bbc9db4f418c924e4278bc0d704553b7e26386c09013192c34788089db3543c4b74ead8d161a2462f4e6f8d021a1459e4e418d022de2719c01901f137fe354913c9bfb078400e41b1836606c476c4dfb9ff603e2475c09d05f5026604c88ea9bf330442bd89669bef15e42c089ae9beb263c2bd8c949be7383440586f107c6130c2a485a10b6a055c92a4df18aee24ea6f7c689167937b650e8689144137ae69286831a2937a637d8ba09bcf3e5c11382ed2ba91fc63f883409bcb148c89a91ae9bc71b8c37486a297ab2f545b54dc7a6d20e441cc896496430e641ca8b209b43033cb7c4b23a6da24ec9b683951645360e06981468e031c045f3427b8b0e130c13d4d718df232d26acc651256d355626484c5187d34de074801c8f6b03ec76f42db8d1e1ed20bec17d05b522d621288b49a5f116cb474d2d813a589a156c687055934262b991648c0b1bdc3024ceb802e54fa24fc49f1ab1338615b94f885ff1c0c17f4c4985724c22604c7032bed2ee6116930c82cf059c0574149830e05225aec6f726fd1b1638986c496b30caca9942a58d060a92524c5772665291e2bd924285b30b6483540f78e2203da4ffc333273523a634193d690f315c462448778652525a432c3c907a6143a431cfd325fe123a430c6770cfa12ec99d485d8dda1bcc5ae485b89c2404c7374855857653da426c1a5077d0e9e1e5848707f10b6e16d83a68f1f0e0c04180852ab64f34063805a8ce70ba4339914e853b0a74604842b084610746de429d853a1e3c21b842f1b891e3e7a0843d1b750a7614e8f42899b1b7c37384cc8c6f16e431b85410f1d212e2bc83eb0a96463a418c0f5045520263768767210e205c3659268900f153c33a880b101a)))) (q (q (ReplayFast.packedGroup 6 0x3ba96bc71114dd4b3e04280648443088416f82bea5970d9c5b852c98dee2bfa85fca550aee28c268ccd190d0e2bea7e7c6570ca219045334a27a17e289a068c17f0c66170c2f5870501a20f243a2c86d06aa4a8a068c63302fe1d142e1958310f6007406895388e8b4b2c18f874502fe170c382887b223607ac8738bc1259221b47e79018a5971d140bf85c30e0a18cc8ef9035259e52c23a2c17f2596170c43d874522354b2e8ef817f0e0a18cc96592a3259f086c0fa52cba3be40d40bf85c310f614bca9c52c982fe170ca5651df82fe170c8ef52c38b8654da95bd1cd29b54ac6319959710f617ac37286df20414a8621684251ad92cee3f488110a022cea94fc36716e9260e9fc8982a537019416052938dce4a4a94cc0d70b414a5e43d863322db17cc1f8916ca52755742f6529199ce33342c38cf8a51f565c1fa916b0bd6172469b42358aa208d2944cfbb091949feacb94b1043654da934c39901ba1efa60ac7151829493e0818c74a4974c1c25a9232a487068c099925ea47b13a4a9d41c7838e19ea4efc9df072e0e444e6523b863e446c853835ea467138cb21522f8aee15f450d49df93be0e4c4e54a9781062a5a914c4e30dd54876531920d86ce2dba513ca270a8a28a23a8c2e70ea1481e7cc850b0a120fbc69b52038b9e480a902c59f031615aa901c6e50b9a34dc285520183f20afa8ffd0fd091547f62b88577180947ee0798074a3f3138c86b4df18afe37c28fbc0c7028d47d69d2941481df03bc00e46a5861e0efa290c0fb0a410b8638282e105c61a9245ec68b117947ce3888d10982b1c4460a51e18ca234528eec0fb0039476e0e591d381ae1d1a3f8c4d701ba1fc427d51c7ad0e15fc4d451afa0360c841a291a783c646562ab80e72935463e97783631e754526275949aa28b131c92b51078d064f3a877c4670ced39de030816a9c7b38f40308e76a0df1a9c3548094a0d31a9c94884b32279407e904829691ab1bbc46a500d81e606a40a4816886f70e741bd4fff877e3ff618783070129010e07a804302d93f86270949a9f6309e48a44edb86060c2c04a4ed9826256e273bd1930a16139ca724e3d8a16144427283f88b63161c2d847d58faa35926f1c56f1ffd33ce2bc9086998b219499241a182420684085438f8dca0e3a62cc6e50dd23f820c1c1890305305e861915c8c6f0fac31b484b83964aea06ac0d50ad120ce323872307d60b6c36586cd245e4c9a3f3c31f0b2516be2be83eb10961b2c366922f25d50b6e16d936282ab172cad241518b0e055473d901f0fce05449b3415582aa16bc41942ad855a4aea607c06105850ab6156881c86ef0e4c1bb4c07802e4e1a04fc3ef013d2fd6144947701751ece25e87b297df4344af4801c813f0fe48be813f013d2fb686186ea97af15448c94bb58e263ec25d9c3ef0a110e0e1c18144972b4eac32891dd22c92e4e2108ee28e1717043854b878a9e15ecafa49b78d921b4c90e491f89ae1efa46dc1f3245523660f982c4833f0ed41df419b8cc217aa036c19f00da066a363c3e70b724dd43639326916b155423441298cba04a2425c68f109510a637c84288fcb59348a947cb8d021a5c35e478b8aea163231acd670dca45ca221c5b90c6a176a200c1ab28310b2637490d104ef0a3c1c6423d902620743d4878b0f3a08f2092c92b07322a1a021d00d069638f419290dd008604940bfc6510c963452092c043201a1ba4a05904717da041c68b86ef2966192463783e509862c2c4e4871524ad010e823834b201a1ba4a058bed00d60f0445a85510a76072c80c81070452247c4bd8ffd12a22e1c5eb88d911b633cc62e8cc515ea26dc029800128e6014c26184810fbe1f943e5878b088e110c15982b100424bcc20082c9014609dc39d8043024a162c1cf819502fd2e1e083904706964034374940b17da25444bd8715039641bc639495187260e54496491fa08e4034374940b17da22d42a881070e2a4064376891f0df21bec5d98bb517262a4c4a684c307ca495a48fd00d0dd24d2c1a59047201a1ba4a058bed116a14ec083871503961b9c3718e3d231e403c4338b87210e25441c98395123e0f9449249518e2a25425c3c9730e1e571c8744951a10e0e4c1ca84511249219e4038c5882db05b471e900d064a463c07a834b003a55bc897464f8c9e3754ae58f5e82db38f48068325231e03d400e8865170e0ef40b641719db608e46d2416d81ea0d2c5c382bb172a07cc80686e90dce22d471e90470cc605b4192918f003a502c80791ef0cf239cc75090191702154429d81070396042c89a817121d20f744a8875f1cd238ec74288671d452546376945910a220542f189730b1a25425cac0f528a12e1e80686e90dce22d471e80f5069607cc823866302da40645c09329064a463c00e940b0aa214ec08381cb201e2fd40c981a9022647ac87483dd1e0619dcb468ea1170e39cc2658599172a1d7c5f74bf581ea22d42a8900d20322e0e6d083be82db03d480c834b208e403437181f30cc62e049948b8302da021c722416d970603d480c834b208e403445a8e3d03e6198c192918f003a154429d900f007a36840b64b95972a293c50e8a451472130c7ff4b958e2a178c7ec881b072a54bc407890b1db2161c4834b87a94226844b994bb172a47920b6c69517024ca4374940b0396) (q (ReplayFast.packedGroup 6 0x205455392bb15f12e8e2a3854d18fd2b1e67f8577194d20c664c857719e90ac63819427020e0fb44188ac729922e248d880f1297e1b9c192921b03964374158840d035205bc5d184cb07fa53ac033864f239a22c25d1c40d0e0649ec22d805d2a0a44dc7e49130971326044b592db1a5e209a563d573020e532484386cd0df64fb45d7945517b12b0eb42856f0aea26ca367c1070dda57d460a90870d9e1be46008ad31182330a4cfc56f0af6267a1f6d191235d0ac60838ac729ca0fb4561804f0df60ac4a57870e96573c448518ef8958f2b0c563944d04f247f2563cac704f22fe42b78bfa87db2e8c2bb83ec958f320c6474aa7994e38344e14827aa4e209a53cc1072bea47cc84349d186ca29e24e6c9050736274235dd33312020e6c4e646b78d761ada499c2111265257e0288b2a924b24944af839b154d24961c9839512492616563839b13092cae970896596560e4c543492b971225941c9892a97130e541cd8aac96371c543888b889453020c9214a15a45e28a42bc8a1494f34f8458c4a37963613e2413d5f9002e209a136d4272b6207b4184826c942f0aec8e049d3831a4c82483c907142e28dc52389d292670a140e4491994f224641c9893299230d8c4a74c8d991a15dc2bf89aa991b32342bd898697a715bc4b84bb7935e15144cb4b4d81ba5a7a2a0c54b0a822d325ccc6812bc5264e4c2969f132525562bd894192aa0d8c4a0498b9732262c2bd8c90973315dc2bf89ae943f031409049d7827a275c2b486e91c39275e09e856a84db4534136413b80325464a6f828102760252112c22504e1244648889d700a6287a329c6531c0238147354a0d8e2a1c4450644fd8d9a1bec37b84fd1732512c5e94aa98dee2eda4b0c36316e9249e4a7836328b923f647e8927072a2aa247ec39b0726258247dc8fd07320e5c47d49cb827e510a47ec8fd0736272a8dbc39b1561446681f81891c1746b41a34a8daaa246da53bca8d07260e4453b4a8d951a0e5c586416182c22d142be8b3697232e445cb857d1749361659281e31b092e462bc857717212c96a93834495034c7c592839315013616a93952b068d253e4a7857b0b022e5a4a5d33b174a15ec4a54cbd8af615e44814c8b86423f7c8a7838697b7023c14983af22a529e61cd839514f1253e4a48579129d2dc63888be295f71c444e14af9ad0e471c6454349a68636145144107820e12845b8863311b6041c5b884a11f9e0af43288641020e3f3c2508b7115f20d2464e4af98ca219040838afb13762dc42508fcf15f22f6c6318581073607c42a683e322312f6e0f88bdb252d2ede37c86fb176d2f6e192903097ab04d4abe83bb02d12f0e1fa92b097174694ac84b71820e2dc408386410ca203441b18bda8ec3024c10f46db8ec2309232bc5c32b39041e328865701a218cc5ea8107008258f49b142bd83e252fa083c6db06e60af4083865101a2516a1a4c87b0692461c81880ef87e60c8c07746db8ca21b6c3198bd5057a170cace86ed171610d42a3843b0a9e32f45758c532026495c4d74b8b97aa0af45c5816d2bf52e2e3198bd5057a170cace865101a22e2c5c2d01301e62e125c5c6db16021bb40928df71022211440587a917862e2c5e64bc386c62df25c5cbe115362c644aa8b9d17161a8433a8123025616149838bc297ab194432580d1057a010c5ea4dbb9c164af46dd84311b894c462a884e11766477e69b822a983b549c077834682db07c40b642bd82fe0af402086332c7a53d406886570ca20d8c50042bd82fe0af432b8651146218cc60e82bd0ca203445d58363168d0af615e817f0cae19448ef81f114e54a9ead383b4a533244c1cd89d8a2333f7c1a586db253130760f892b88db71c543888c1c857b1c3415e80d10ca204949888a870726014459542bd8ca24bac06891df02fe170c31986db274e2df41b18be1153606a415e857717990af634394451786168406b92a702d22e2c09182bc8db7194497581cb02fe170c0688633274e2df488c83630db62f8454d89550d0e49a62bf9268a6cf4b9c5ad5311872e5232092c12526220e6c4a0511986c644644aa536394020d8ca7a534b8da613e29a1c57f0aee242a99ec57f0aee26ca3f8c3990fe1451e04783af228d4cee2bf942ca66b0e6c1cb8932a6670e541c988faa63f0e441cb8aa6a63b1034a934b4f87e653b22f7c5c30bdd2b6e37c86f7169d2b0ea088ac30ae22b6a185c30b007609ca110d211044139be7378b789be3170c95183c9296134666f889370af62d1257ccaf91a314b0e1f992c296e319445b8434983e20d22988c333072e0492958c63322d617cc07692b0a61b49bc2e4957ea5f7139c96f44ed8b86085c27692a2a4ff0eac1df40d18ca20342276d5952b31034697d927f02fe18cc88a80d10b8a13b4382821725460f24acc52fba5f649fa97fd0d10ac94bee068817f10f618cc382821729c24a8c8e695a70976025417186330e0a085c95185c310f603ec13592f9ab2a4b7a5b8c64116e12be6340868d15f12a0e541839307362c9c028893ca5db0e5c1c883991552014449352eb8e223492970c397072204940288aac89db05fc06884ed0ca249fe3208d1e89db18cc2e18217181213b493f52df83ca007293fc87b0c6651bc00e45ef90f618cc93f40d181a23f3a1a4c87b0c6617bc1a485c70b92) (ReplayFast.packedGroup 6 0x3abc9904e1187720d7a6c8c66303e6445c049971082e305c46c84dbb9b763c0a6c8d0d3047636426ddc3cb03d60fea128c25104723bac2138ef282e3094411c81711dfe199c7764da384723bfa6b0cd611b35366617792a698d331a495d4d619b2a106c6cb47a786e21e9c94e4d5d84722e4e5c98433084e3b825c9cb931dcd356e6ad8d61083635726c8cd911b3135d66cd8d751c22368a327cdbb0c9d38468228db49c1f0dc43d2873d25ee026470740399c22386c04c8039004a387a958cf051b5634b46b050d39b9e36943338de09c2337446d690d31bb9383e70884271c1d207e264881ea53b386c04c92d900014a5e96692c49eb3109c7c14f099ed63d643338f08a4971d7c355866124963e1a35cc3f509951ade35b8f871e4a1ae47bd42d185a2340a936c6e707b5492e32a8a698c7a29a2923c3e7280e49b213cc2791599490e6568cd71a2e135c3248968a47f1a5c4de42d185a233ba3c1c0930f0532ee0c8810501260ed240fc81f0d811abe17186ae98f3135c63c4c8f808632942bf90b50f7d31e62bf8715072a1efa29fcc790a9214fc65d4c7998f2323a021c0432bf548cea4c91692b5548be1f3923f26e948b6378880110320f9c2ed86d7242d25b661a857512d926762bc85730b0226728fec8cb07ea55bc9ee90e919ba41b404380b308e2400a66dc4e3195e0f2c2b547bb8aea15cc4b8458394361604485444d8b061eec22649ab935615d466d4a43921615d452151f3864e34bca8d51cfa3a2471e980953886030c0484351b78df21514843421987ba08625e9c68117a51856ac181e9050a18540e451af91964b548bd80e922cd2b261ee9124957719642f544fd89fa421a553cabb15921cb456a49ad954e15dc2bf89ac8adb214442988150ad913fe2ed86d709fd417e263868b04621f6499c86c12c060b3c0bb905ea35b0fd466e90e8a2d3491c8a64e0ba266382a8a6c1f32299069e26488570e6a1f2a02dc1a700b544962a89124a2c7020c032514d868a1b9c19283230be2447e1f8801c99b339e445949a999b215d44d44b43a09242bc16245418a822d0c2a28b44a1ef232c66e8f9928cd42ce38885bb20a11a1e3888686a01f559c7da916c9f37549c1a34caf89c655049834991932215d46574f5394ba1a245364f5187e2551278ec5c3110d3c6695a85f29d07130c59e4e6ba5aa45ec076c0ed22cd378e81c960b22a52a566b28f03298d1f563ea91a495232a4473d8a949b5f13243e54da18d2e08c25e9c68517391a1e343967092df3e64142929c8b5f2f4c4b7413b802204ea170c2df05c1152e2a585ae8e031be438046d9872e1b621c1c5451bc505b61c99334808705b4021418983120e0a221c689088533ae01190b2985300646754b838dda43da3aac37f0ea92bc61a98da095a71394a054aa385363c72549c0732a9d29262bb91628f7b1c543de48cf8e22233a402c54b1009128e25186788adb1bbc2b6466f8e2619ba361c5552c7d1906acf95fc8a57190429542198b020862180c6c306010f162bb83c48eb31a049c9417b89d21d62070c68501c100160bd8004815339e40544a47ab0a36ba4c9d4d92d012616051962293071bcca14436b845a0daa4bfd4d92bc925364a6952492d31a0c524470b8d26291a32bd4d92a310bfe37e870a81d703ac59242b18cb2195a0d0c10705621c8c4b481a122d257ac88d90192046040c58b81cb01ae256c49489252576206c3f7969f26350686158896903420bfc1f68e052aae0e4c4a6c54d0a9e2b123dbc9830a9615144bf42ff834225a463a41a1a5b6209c2e681a10e060fb420687b7057a03c4a5f81a905fe098c45883bf05de060c1da42ff835252fc1f692db104e302417f82151fce569c0cf47b783420fb41588969020e3814494895b185250e449241a1a5b6209c00c89690f6e46c407894bf0352154c0d0826117051ede15892db104e17344b48723020e2614702894d1252256c3878c2910a224943f48659239e1edc8c34985820e0c84ad88fdf203640c44a681cb01ae1c3c42887e9130a479454949858e4626144c9969f07362b4a549c7e90e461c84083898915e20e6c9318ac892d348b4021495b92b60e54551495b92b60e4c490494d8df21bec549839b1299258e4b18395236d258e4b48393125d24a6494839b0726258a706c395123524a6555839512512bc6578839b136930a6391941f0d9a51524cac659185126264c4969f13290ac61588e05ab6a411cad881ed06120afc9ac8755223e09a2700c05f2c9534fe1ed86e10c59330e7a98f670842377a5d1c7030dce2e8ca934c839e923c6435c8f50982b1b9c37186e907b64e743184c01a46611ac04891ad24950c0e181826a856350e41584bf98dd621b428283f694f30ff441491f307ce34fa367c3e707ca2fa2158c107284e1b3c15890230206010c9758faf13163e6c84342b197f2010c3678c01056229e2600c05113152fe636794271e024bac08390871097153c68146cfa84e212c382831f042e0d7c1ce90230206446c58b80430396078c63a86cf2196010c87e807112d52e8e206863097133a0c274949a9097509c158884a954f323c2bd898894f32e24078935e909743cc0838a792ae6010c5d1870f210e214440a810710622e24563884b297d29e60838321201e3f7c8d881cb17461c3c53c88510e32))) (q (ReplayFast.packedGroup 6 0xf7487990870e1e4afc4ad4499877a0daa1dbc34506463f7c88d92bc86d700e40ef82d70e220d2c06b834506461b8c3748fdf2236041c3768c750aa64c844e991c910e2023c0c783bf0ace57e435190f31302466496a870f07ba0fc4b00885116760bc63f482e18a02256a16bc039020e0ccc1b581f103e607ac2a982f105ae06940d6906d18ea376c6ee82e11e7a0ef4792824b0a42126439e8ef90f4a0d3c1b442e19c6a0edc7fa90391e4a3c448f58d2d213a148216bc1f103e6364450f810703d60ccc63a8ddb1d3a184c7bd8893077e3cf403182e102ea38d490786ab1df23e1c11c82d7093a1d6a449c34d1fea0d5c77c82391655184e2659219201d0bc62a9836b03d607cc0f885e90cc232ec0d281ad1bc637cc70583bb053a183c309861705e24644190889285e3557c43882f12bf2102c04a4e0b835a41b4265960d274137ce1de8cba9bc7377465dc55306d607cc0f88cbb1b23274c70d83be99770dac0f581f10cc2154c50f812106863bb42f481f3219601c4616c4cb053930560f8866103d604841a18a1f1dda17a46c8829c86d700e4083833303be0dac0d281ad18ea154c378822903da41b4290873d0f4a0da41a692db104e20fe00c810a8de3154c63a8ddb034a0ef4792824b0de20ea4085873b86660d34853930916551bc679280a30496069414d81e71bba126477c82cb05f61e4439d92d9021a399224cd0392c16378c10f8e0b01260bb4a8993a10d6e283a1b6c0a305960bec3c8873b20f256ea1b5c03903be041c199836b0342078c2a9849918ea376c1b68e9c893309c482c83be86db08a40318255060e38d4b7090fb16563a041a691c886d7154c50f803903be041c1998c751bb60dac98490a71e223be411c90a3069a0d3cb7c8f3c86d700e408381df18ea376c50f81210666079c1b583bf1e4a274c125834d2c2e0eac1d8829916550dae01c810703be31d41a18063056a3c440ed83fb21fa36ec1e48f7506d6199c41b913b1f0d0dae1fd87051fce1d520efc65b0342198a01cc36d007248ac1b6834b021e0db488d834b01ae0d14191803906d606940d6811b18ea01e40ef827304de4b6c18390a52bf2089c2058c152d39077e7508ed11bb609140ef8a3286d70db488d83450dd200e41b5827325b60c3c184906d0aa64c848508187031e20dc2b38fd32a6a1244549436ba2360d1419183331d42154c99089d3011e31d479e821f1da20dac77c436d985a07ac0f8803918ea154c1b68113007a3f2c12b8081010e02dc1df95f92c661adcab38d0114e231bc261849886db154c63a8c2d03d648cc0f8803911b61c441b68193077a1bc48f58cbb107e024c9d08417106d1bc603c8a71146624544ed8a570de20e6c9cb4cbb8b86154c46d90050776454c2f58cbb1bbb043480c4cbb843e21c404995f927420f2441b436d83d607c446d8333143e0db41df8ff513a60d6c1a696170fce47ac9518a7114d22caa1b6ca1f03d607c446d833300c6386c1a6836d0f4a1cf4170875f241e1aac71b8efb1d3e377400f823925ed0b8646d870505c21f9c18891cd258130b668292431a5130560c088368eab0ff41e583c9091e4adc31545219bb6026471a4371856a30b20efd24714c1076e63a85531e9e376c2198f7b259a06c62569710807337cc01c911b25b60d14191834b0666209c29085d50cb206c463a855303be046413482271f2e0bb43af8f271da63c4c0ed8ddc83bf0d143748fdf22360efc88c8cbb2332159c1f88a92836308a41a28323060e099c12e830905260ccc1b887a10ee231d42a9875f0d563b4c6ee81b10046077a290cdf300720d2c06b8fdf0c66148463a855300f21d5408c826926b2381499a90531c291d5603c834b01ae446c1a283bf13a61d54b3a907f1c2a4cd2290c03922363f7c32d8df325b6209c1a580d7068a18cc183830f04ba0c24a4c8521034a025463a8079081630541ee93388a430c24187906d04ba099c183911b068a1b9c37186e90cb6154c99080912142061c0c786b10ace18c47e9848f152500e66f981f10cb607b413281e304c608a4199837118ea154c3d187a50f221cf499d8f1f034a06b4836803907f6005400c83cd0a42042a01cc0390c1e0a7278fc121077e0d0c0c691011e3e1c148939116a67737cc131855304ca31d403c81ed03e2509c32d81e30c66132c85092b71e3e4e840468093095a12ac41385cd11621b8437183db068e0f7406b83bb19164ce66568711248e24942d05335959a491c57a4f1f82424c841df834306b6432c87e80709be737cc78f9333a2364c7e7ef834b023200f40cfc085010602d40cf4f1f8cc637cc8248fcb218e095c2f48c750aa6124c6948f8d1e3e3bbc1198a749be7198c70f834506461b8c3748fdf22361c44919855318ea01e498f92b522d221c480f95f907e201ac70a892d159a2bb455f8aaf072a37ca8b4cfdf22d2236415f8065010a1a8a98fce1f0aa6198c970c3bd25ab0d141918fdf22364c8470d808322d20194ad452c5868a0c8c7ef911b09964af678c83f11dc321c4afc4e1f8cc617a433085531c3e07ac2f48ee1222e0d1c0908325254f069408551178686039c14e8eed8c26164e8948fdd0b253b8680c870501ce0a743f3c31f0fce44a47ee4e1f8aa607cc26590a11c3e4c840d693a120da583270fc4cb03e607ac86580709c37) (q (ReplayFast.packedGroup 6 0x183c8ba498988c619da483c5531b21236e80d83210e0a43fca0a473b9b824ba46e440b98172568a378c9070e7600e40d2875501ce1bc446d81eb222a36ec86091750fcf0ba414846f18e76241c75086f08e77154c48380390242287c1a1898909320efcb0b835b18ea47ac39d967d11b6403c8c1861e8e770d0c75090fd0e76550c0f387e69313154c50f8907007247bc4c4967d0b8a403c5174989a3de048450f89891b22429c0fb801b0ba626b4ab2800b139926268f781e7060a0c344c48a53939a3f1400585d11fb926264e6834313121a9c89584d1106d28be92c90c0939b19e433d804d218526b638294b0920f26b42a986630bd207cc0f580392cfa19840d295f90eaa0d0c48389cd080630b24e6d0c12baa0f5c30349ad807226b41df86630cc212640f581f30762432c14890c0935b00e48f785530cc6198486081eb03e6432c6c849898b96440c7e383d70cf924ae7a78f49087e36fa449cd8b1d92109c75f48299b2e10946cd46138c2636723aad0192b65187e7ea86eb2042171c0fb46139dca10cc777453f8bd2256a04dc09b20a90bc61788d9b0846365a178c42b087a3b9a136c26d046608e46d6426d9b3a092c76e41df9b3a3ba42138eee83b747c41ed403983be0bc491582f11fbe00e40ef81db0a7e154c1368e051252446c1a580d7135a3434a1386128bcb0c24a0242f18072076c29f855303be09b44d681f103da0bc46868b831a1e2c0c69189c1199e32946a993750fd61ec2136d3331f9600f41788085010e02dc69186b10d6d077e01c853f135a076c319826d04ca099c88d83451fbe0d2c96d86e90dc6077c06b882722d2127430f426d83b64ccc0ed86630cc2170c82486330aa600e429f89ad1f96095c089803d218e07ac0f985e9221a0214043819f09261ac480d890701ae18c469286f5190609b437693ab10a2214c3f48aa713121ec44db882884db32941f18c6a83b71d540ed80390a7e09b488d83451fbe0d2c139826f0646035c1848307044e06844e08ccf194a307ca4c8c7884db00e429f855303b61d540f881ed04da34346a98521112634342f2489383da451c880901a8bcb14fc4d689290bca349a290c1ed04520ccc1a6901906d21e9439e852120a6018cb0b82708eaf2e4c6b0475583b61d5488d92db104e0d2c06b8fdf0c6600e44d6853f03be12743ab861f9252187a3abc3450dc61ba4184916883bf14fc4d681df26a6343c4e08ccf194a307c1f384d70e2a0e5490b475583b607c40ef81ed284e072c3198039135a343c667922f194918965298a6d145e499452e431f82ce0efa0edc55303b60c7c88d834b021a364230fcb010c2755cc2f289c1199e329426b8c8e8bcb4fb4843431f83b6154c2f2831f1b220694ad9834301ce1d540f58613106e187c266c4cd196217aa30fc5c3106e164c312861f0bd60f247ee95148eab154c0ed831f1b22179401c8d0d0de10c7e2f280390a7e154c80c80d701ce0c7c3aa86130eae041c47e8cb1106d1d5e9258d22863f40640738039063e17942a9853f03b61c143ab81eb0c26164c41b47578666343491d88931bb517962a981db0cc619842f28d91034a56cc2a981db0cc619842f28d910bd207ac4838e0b053917962f281eb0c6600e429f9019063e1c145e084d521fe3fdc49495730eae377460a83be8eaf406406b89ad1a4a273465287571255273627d87bf0fde1a34a4c8859265a2b520edc5530072076c88d834506960c8c4e686631a1a0b824e6c3450dc61ba4970916883b7076c2a9803903e6343433186f10242035c3aac6ab1a1a198c4d6853f1f0e1d7c9b9870f10a21fa447e83dd0a02329a0edc553007207cc68686630de204840f389cd2642126404480631fce3f1c3aa81da939b154c01c8d0d0cc61bc40908343143e1c143f390fd18ea376c7b284211e9d256e5e283fa92570eacab9892927ce421a483c34301ce3bb247ecf4f1bb6550c21990f51ef51d6e3338f868e9f10cc7dc8f7a85af21443f488530a02256c3b341678f06428481d84d0807300e40b382d705e212be087834a85e3041c1998fcb04ae31d42a98ef91e4a08cc17881ed221a4b6c41380192df20efc79e8119069e406caaf8b2a85e3095c77c8fcb1e4a08cc089803d077e020c04380b72c66167c35b951d14a90b5e0b38039020e1c440ef82d722363f7c1a580d70232067c01e81a125b6209c554849d12d6019463a938f2332516458083dd10a20bc484342d78072077c0b381070e223f2c2f485e504ca3f2486381f303d641240898661010202140418c75077e4434afc849321e60ed400c896b16021c3c190901b1fee421c4288eed01ae14543ee87e9095e0f6c22482d706ca273494c969f120d0b5e376871117a22e8454f874f12b1059e01c82d7068a446c19181670eb60684139826f060e089a170c10d05c11d6e01c82d70696059c08683450646446c08382e185c212661df836b8aa6274a170d08918ea154c6ed8e9d1da23be44e98ceb1e7a1ce48308bb882cf0b5c1a580d71fbe446c01c81070dda1c440ef836b18ea12640d092db104e2aa4a2c885110ae1fa439a849d12d61d6c0b388d923322c041ee82e1210d1d6e38882f306122c0440888fd12561a5c35f449d87e2466224cc03906d631d40ef82d70696035c7ef911b020e1c441db896b02ce126446c91991602) (ReplayFast.packedGroup 6 0x954265866307fa23643398fe70686039c3d38039081e302426584410a622f6c980861908d6012c0b888ee8f4f198c3274673868a091c191908889fb079c94a8537225110de6358bc5082509562658333008625ac12a82290ce6201c1a5901b068e461c82381cb03c61ba437186e707fa128432d806b0c9e10dc13891a92366219c33b8a7909fa1e9c3af8de089fb13f4a738924900f132c35d81f107fa196c112827105d60efc08d843a8d770d1413483230cd21cfa339c25525b6010c26580390e0619cc1a58347230e411c37383fd00d6549c206957b0c9e0a7445884b7022a34fa339d2db099600e43398343234d19ce13982690cb2185c28ec3fd0873044414e4255808625ac26580390a3a0d2c80d83470dd21b8c373832506460954330932923d623640f9806b0d76110429381f30cc2406c2658333125620dc327853b1b76201c14b8a0d087214fe7e78a688873375415087a713aa273c5ae89d884ab14741a383230dce406c1a58043099600e421c81f325b6549c2068d230a7e55ec12a821f0eaa024c339846c8e730d9479d46739bca0a7212ac0390a3a0d1c373834b008610e40f992db2a4e1034691853f2af601ac2fa84cb174619cc12a87389a7f0efc05f82ef219d1ce6265892b0eae3c14838907920c21e4439c929d256110e626586631d420ff45c084370a4e10e228ed2db0086147469f834301ce198499491eb11b2459c33084cb0072147c2204d3f8cc20d1437486e32bb647ac91588d989963a841fe858f12563d2a28ec043099600e407388d906864b6c3819301293621247db81b70cc618b428e844091b33f7c1a283231dc20d1419186e70dd23f7c07380390e0610346918663021a0efcb238d3f05de23648b183b49a7f1c0cb1288292c7234b608885389a4710345c04d0f8a4e10ea675c10d068e1ba4371903699771c0c98086308c2710ac7c3428d851a184a647c0452081320e24490a1204931e632a86451a391d6e7ba875b1e2100166b78dd51ac635dc6ab8dcf0186001216fc2df251531ae0498087062130b679a84331e592cae74d84271d29110641b90e308772cac21c8441086a10ec6de4c15aa864b34968929694d329a45384bdb8e06172c298862c91b707ac2e18848829f2454000ca5b1aae1084701800111b6053c71f48499092452400e44a5a51a1d3224dc4a5093637125c9cd691ad9236e72484211c951f968ae87e52152437a32fc65f11b52cee2e58886965710e421bcb2b086e10bc6ea4b2b9b8610f47a54ad5881e12fa52ac6610bd9286e341868114bd24ae49584c309922882495ca55098a286a01cc03901e224ac01c901906960d1c7e5832503525be41df4aa9a2363f7c1da492b9256010c2a94aa79f32142a536c05d09a124ae01c892981e2594a21cc92b087210c42198dda8873374421c8f7a924b24a48f289248a2b0c84a458bdb0a291d3e7a795430e9e376a01cc043007128be26284c918ad241e8f6867c91b7132c32748a19fa647c48ba4755ac16186caea44798102022c18842558eae08cc6ae8da91b56106c6d3403980720d2c0878254813719243288d168073095404d81ed20fe11e401c46f1891e1266026845d104d11e67e58c750aa609940f88499094238d437884cb07fa3dec7a7847908363d948f886b720ad1bc613281f10932128463a8553007619fc4508f7b1e9e123420d8fd31ec919fe268808d09624bd441344999f96099401d81ed03c607c412b85cb221a4b6c413849907fa19fc8cf906f031a213233fc5cb1a7e102c311884d10c1188e88486f08933172c22e92f51bfe19f48378291075e213212ac09b04aa446c96d83452a4e0c8c01c862304e609a424c81ad034a1d546f3865a8c47026c12a911b25b60d14a938323064a1b9c7ef803906120c1cab0852111b609bc1138553107e0a747e986230cfd236e01c809b04aa0d14373832506463f7c18495611052148488d92db2a4e196c2a9883f053a3f4c307867e905308dc78190c08a433c0c33e4255813600e4414825504e2154c63a852109324b6c0d681a5104e00643aa82251f2e0bb44e64755a0de085489e8463012914860f888ed0a4109563aa855301360c1c12a882903da00e40908a1f06860ee463a88db25b64c848e490c321424c8c8f688371fa619f246dc1f1276a14862508520907f132c0c092f49053026c0f681e303e200e4131827f0cb620a43aac1a5021a1d52414c3bf093220a486586f1a00e19f2146c28d1b3610dc771428d887a10bc6ca409b851a00e437893332092044c7e58257007a020405b8a970aa631d401f8ea1222a07acafc801907922fbc88782d10caa194453a403f9f0a547471a8f251ef63be474e8177093600fc165803301351bc61468663266600e4b3e828d007a07acafc910d010620fa1b5cf8d18de32a49aa8d0085c3273402593092186403cab1428d851a446c01c834506960c8c1b5915b1d420b821b5c039051a0d143318323064a08dc781866122ea184434a89ad076e4b1488d855318ea077c449822d144a29d48798a6c851b0a34378810d20350a363788829232200e480d80e72186387c1b581eb03e644546dd90c1051a28bc46d8906905349fc24c423b84a208ec4144a6d972a29ca1b5c6f1007259cc8a991bf06d529760058678945f07cc88a83111b76021c3a649ad9fa6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x193c41b8dbb0a763a8469781cb05c219f43a68c4924a1053e80d8ea1068e0c8c0fb80390dd21b8ca9386e72652072c3308063060a0c3415a8255214202f40c0883f20ca33ac29c83db0a760f741708171029e349c4da89bf29ce1a2422842e18d5a260424c8a6f29ce286c8f29087121a0e54505425580720d1c19286e70c9e36ec41b800b076d039e96d81a1044a198400f80e7018a403a073c2d700864b6c0d082252652072c330801f1d42039c12a83ed07f63f1c3278c150a76046c20391eb077e01c484982e1093a1262203cc6b2e210fb636f8ea12652072c3308bc507da47ac20384390fca126424d849da8b2214440a86252576298a24dc54d2ccd12665388a3314ae29843af8f408873059c39f44078cc210e21f6cbc500721b7c37086611d42035c9948305061a0ad452e800b07da4284b88906524f60f6c4c083dd080e05c469395ad28b221443f4850106ca2ea2203ca6f1e12434c21581110eb50fb603180e70c9e36ec247425580860b5c1a192db0342089433080e7003e00e487e8255003a40847e384e907da3054327811b21420efc7cf8ff902cd0fb60318c6b2e2212349cc8fc505c1095687e84eb250e2f1469684fd04a90b5e02192db03420894330801f00723f7c1a583450dd21b8c19295db021a403c69695271a5e0b5c1df81910f06167216bcd2f130216147508661048e02f48dc92f505ae1d7c5398a6f29ce40b418e42d79ed63d646f0422580864b6c0d0801f00720fb41a2903103c6196c413840705ae09c4112877d0cd2024c697851285af00e41f68345068e40c441381e30aae56d4183830f00c60b5c24c883f0de11266645851524f6442216bcfe7061e0c1c36f865b0942035c11491ef1a5e55c44c091f7093242840c0867f20ca059ca1383db07ba044424d82d70ebe184c7b544998cb610e60888836880f007c02192db03420fb48188827007256d487e928700e10fb601c83210646209c697821503e2196c1f68271044a19a4047809309310fb61908039064a1b8c3748827042a07b420181f10cb612840e58d2f1302360c19186e704520c1c1878fe7080e428405e81810cfe0ed429c94270d5a14ec1f6875f1dfe3c5474290451e7d101e187830703e2196c01c864f1b76148432d88370d560eda1f6d4e7124a421a1dbc1010a4625da10ac34b0d761274183865b080d068601c8703003e068410a83b7068e10e40f581bd036e25721dbc01f0342085401c86e90dce0c941908b810cc617a47da957b1a5e117422a83ed2e220eda1f6c0390e060fb4b238513909a12661df859d19d50fb601c8d992b4e0efc8408cea876f2e0433185e900c6124a11dc6fb078908561a28b81076e198a0d0c0390086007c1f6823b03da078c21c83470dce0c94a93840303424c94b4e82150a264adc24c89068a27193c6dd85210a25068601c83ed03da100c0e594390e0618cc4588695034219f495b8513a39a40aa0d0d439089211740d08d1718d2349a21cc343232908ee01c83ed0e060d2c1a286e90dce0c94191810d104e34b46978fc304760c1c18495610872193cb4e85212d7d10e62898521087108ee13483bf042a08ea289c30704ba5afc65d44fd9f9a017c24842559faa5b14375902107b2122a11dc1910769007e00f8027820600e200fc4cb04aa009c183823b003e13f428982630a390f5629883d52bf1147601c85270881144e96d8345080e54d48cc865a89fb095401392db003e00e427e81e3183a0f2413184cb1a1d13f601c84e1003e4b6c1a295350a4e142200fc23b04aa009c18384cb0086007c20381f105bd007e021823b04aa009c184830f00d20c1c96d80390c66098c32d825d1fbe0d147db86e3064a0c8cb17882923320f7401c83450dc60d2c69696bf1fbe4c1408680d704520ccc0808aa9160225ac26584fd0ebe201c6ba8e0f003e38c227ed57305af51d437682d728b1126e6d28d9f1aee41146dc4407868a09bc19182268477009c96d80390476103420381e32bf1101e96d8b248477009c12a84cb008608eca1c82df87fa193a11dc4cb04c6196428e834a804f0954021802705be0d2c80d83470dce0c9411d901b10e20d1ca9a8661099609466878038847747bc031932b080e07cc635819b1b7643043578661099610dc11d825102e237546e78dcb1ac637846cf84770bfe318221bc661099624ac29f8e2f1e1a3dc43338f8285bf095401386610086132c01c82df0686126c07384fd08f210dc8b38531088113f627e803889370d0c073840703e611e48b386610996147c41b440787fa197a16fc661068a19cc37385ed11b1009e12a80390e060b7c1a5901b068e3f9c37380270c522e0417184bb080e048443890b8880f149c01c402786960d1c01c83250646018c7f385f50996144c19986630bd207cc23c8ba32bf21a5430791110782020c04b81ad22660484898853b004d053e6ab82390ca5009e000814f1aba35e45c9873b1ab605dc0cc849b004e1db43b587c10186101c6b9414f8002053c47f890312261bec5ca42df84aa00e430c85c305be0d0c0f581f308f2212216fc039068a3f7c16f840d10e2549a16fc2550072010c3818619068a1ba416f967706463f7c2e1943f0c6246641fb8f03002a1e9c18695a9020241ba403cf8d18de130c68047a785c631acab091048ccf199c48846198086) (ReplayFast.packedGroup 6 0x2ffa357c6cb05bd1ab681987ca8c0716e4301467f897a1d32339c45b00e119c699e8df48ccf1a4454d465fa8d65912329d62d1add18a63898cf08c4b153c55b46238dde596a30fd1a922c243648f391c48527023c1498d928c3b49ec22f874c86eb0fac8c283748c3346a486a867681d703ac583868915e9184e983928c83e7174c0f9460f8b9637fc48343ed87da178a305d3eb092107ce86181f300962732304d1291fba4b4a2d9cca329ca019c041902e8a7f04e427784670ad514e6a0d8d0289fb15dc682431d89fa15dc18e8ac684f3329413c8bfc8a6705942b544998dd249b21a3c3470932344a298c8010b42485c40c92608807174420181f08a43021404386b283e71aac8618671011607ca28ed4eb023e05ba28ac29d04ca1072289d6552cad13f66559381194d13ae448843f255a372220fc7131911107620f9479083a3d2c2118f44885f1c4c5e3441fa23a107c7a484251e851076217841d1ebd12be23383da893b1a2469444998d121a3c6374439acf20afa1d4c36b0752325a21bd30b20f9104e7568d1487db478c68643d58c8e152a1dbc67d0fce19da1d4c3e307ce31721b5c3e507ce30c21a5cad3042a5a34230934c868f1a2c3448c5c864b26dc18043238dca5a5c7cc43218d121a3c638431f9e6a36dc2138f3085c715ec61f40ef8dd203bc28442e1985a36da16fc6ef27e5085600c821485af1c4c38a8c0a857b49cc802827085430e1c93983be84bf34bcb4a801c84ab22ec45f88d10a7a231a128c29114b90856233968c83ef098c39f41f38ba227347ee86b283e3117433e41edaa92159a0f5c4652271078e3488b0883430fac654419f877a05aa0b8c7151831053e0a7868d0d161a2455c414f829e2bcc3498c5a829f1a3c3488abc81e30ebc99140eb8d1a1a44689404380723e2201fc45507b500e66828cf10b0e335a00fc0390206007c01f8043209206a4078816e8087007c01c92db1b0a006c00c81a9203a010c01d80f1297e0af4b488fc903963f2c12b83bf063e05bc604900729d612840b487832ab6437c826845b2a8a509c89b83dd0b0a045ca3a8f870ebe539c2288cf5106240b468a403f803e00e401f80eb2092010c0b88fcb04ae044c01e81f303d60efc0408085010e02dc0cf95f90642406c00c85c72292047433090df201e17ac92c91750792453c0a78fcf18f210da0a7c661086e053c0d0873908461d7c7b541a19df208cc7924171a63e007a075c01f021e461a01fc01f007e03ac089803d033e043c80d414f9e4608cc77940eb803e4b6c0f683092b62411c08c83bf01d65014b3a87831c0206348ea403f803e00e483f81711f9600fc9848ea103ee2f1401e8663022644bc021811d0646020c04380b7033e256c0d084930826236488e873904a2253201fc01f02e2095c7e592db007209940f181f120360d1c37483130dc61b9ca938c09008600ec112839d200e0854a9a84092352188c08984a120fe43248d4848d12d62e0c86481170a6600fc4a6814f04a30dac15042158226128418f878320fe040408b85390b3a085469783fc844b044c1df4215873a44741ed894d096a44248ea8aa308460a820f8c10f003d05c6257801e81d70d1400f834b02323f7c01c825f04ce196c5d183bf05de06341da401f81d6408c00f40eb803e03ac0b881f3297d05c6075801f007206a402180f112525a448de86630a4e132c16f40eb803e407400f81a925b6007c0b880eb003207c41df831f01e205bc0c18169076a556c0428f5100cd07c696d801f02e203ac00c81f1201e03c4a5f8a1702dd07c696d801f02e200e40f8834b068e461c7f3866117460b8c42a816e83e303c400f4171803e46c40b892db003e00e419081a901e224a41df816f0202148c0b483b52a4e548c042913708b6019a0f3c4c90b6505c600f81712361060686a883682e305c41a192db225e0d0c1908325003e00e4183830f035204040b78095142e49ecaa34171a97e007a0b3c3e507ce30aa013c45d2181007e013801e829f56b4460955681cf25443058966803f039c021801f029e059c8d484ad1f82505a0b3c1672352122c1e48fa1082607cc043902a82cf46a49128039068a0c8ca9a95f90812505c245414f803e48940738039081a3e6c01c80e7081a103c0a7804302ce06041a188db1f4205c485084d1274202141df83b51f8e068638181f707523f547fc8b891f3d05c61a181670cc606840f381708343198c0fb81bd0a6210ea0c0c039081a2c920b3c1670686078c42486090c3a09c20b3c2730c2e09a20a7c0e7003e06c496d814f06960d1c03183252a6a12341e890dd1f6a198c128414f803e010c07381b125b6053c8d481670302018c24683c91f42104c0f98c6a830346a401c8345064654d4afc84092e22122a0b3d1a9060e0c24a4a816703e23e8424690a1216d059e8d48345042a54d4944414f81ce010c00f80390e06103c206971102ce2c940318343029e07cc87e8492829f0d0c381814f075214bca4d416781ce00e438180432872059c1a290fd03c6098c0b8c3d50875059e01c931d01cd053e1a18fb7018a187a073c2d700864b6c0d082250cc2007c073901b068e0c946c19527201e34bc0a781710072059c7e18ceb077d05c602192db0342089433082d72652039c00f901b068e360c192900f2a4e34bc0a791eb0dce)) (q (ReplayFast.packedGroup 6 0x4e2ca4789e6811f023ca6a808f003e507249bc365161d18963128ba292431a2c3468ab68f971a2c3468a7a8ecb28041b189ec88ef1c54509408f811e4f1c3c68041061210da20fcb471cf62d6a11dc39d21d906365bc8b4716c62c64388823a82bf057c1cc83971241023e047801f231e06320afca7d073624da047c18d011e107c00f836302bd107e2a78bcc82bf153c5b1408f831a007c49d801f031a14ec552808f1602248c376908d12da39e427191932356035c1f98cdb1802048c09f94c302be0d8c5b88f8f17c62044a4d883b16c21a5c3e5823115d5057e376931916f22ea440887251002526c41d876510562d5c20f91e90f9611dc0af493b9276153ca38493b8a9e2cda491c54f12a2248c1cb893a92a30e6c4a84a4f96f20e64605496d933a007c4b68711003e1bb440087e11056293c22591e916c226541ee923496c32d5c1b1854f17912d5e2a78b60949f293c1b1854f177d293e2a78b5692db2de41b1854f17950c662a3896c831b023c580801f154a06346fb812525d63c04843418d811e2c0400f8aa517b606346f4870e831b0c64428885316021bb40c68a4f19220c8a5edc01f154a1bb45ed94590e1e265436486fb129e0f744ac9145153d2f6e84686ed10a22f6c60e8afb1021307649783971289302ea538b7897b721445ed8c0990a61bb45814bdb8dda20445e3cb7106c64c62527d31928ba1ec453d4951873229fa20fcb79127636bc49e43238dda20443888c6c8633500449a418d87360e6453d408f831a456c32c808f063208dc7fd8c810b8a456c32c81eb1e061d3218cc23707ba007c552918f29ce25ac376945910a2214c3f48319064604944088a7914324b9c1b18b5a864725ac18c86ed12a2421c581898f25ce269a18cc6d309f2107a0c6c08f22b6196418c81eb064659f40c68307061e43320c6d15b0cb22f1c134818d21be00ec8ea95d4929f50d45b3484b8fba48d2191c5c51f2e379c1068a5c863308dc1f9808f0b8a456c32c967d003e2a94252809314ba3e5c18c84a9149e2f1c17980fd003a0a3c4258323129e0d8ca4843238dda1894191881110762f125e3d12d04d1293eb3e8a4f0f052f16360854f15d7131462b46258d161a3431244a98e262baa18cc08f046e0fcc2e2915b0cb212940498a5d2cfa007c55294610aa2516442887ab04ea539c5e2812509520c64527c28f2b350c660928a4f0db60c625e2c55129ce29bc2548323051e477a254c4cb210e1c4c6a384a919c529be3458a6e96071c6c3d88399151529be3468ac0864724641b18a6e811f08dc8ad86592cfa007c3848bc5011e32046fd8ffb0aa60c8c5818267224e4344414837f070a21340f64323ac220fda047c5c52cfa0fcc271922906462394047962f14b9239647281ec978b456c32c85c5046e12940488bc51ff6042a5e2c6590e121714b3e83f3178a0c8ea618322978b12940498a5d01221c24b0e962e975b4824b129561077d2ea62a7943a97472bcc3498ae0972b34ac6a184271a8d2e4e22f8d6701761d3425e809101a92e0e14484a280b3016404c4469850e41ec86086a708d12c9603285210de12c0e953812092a31c7c53c868d25ce2542579c54f18a52bae2a78ce295c3153c5754add88be359c3a68521096240aa565cc9d080a31ea55ed34b10210c8e375922906461294147809314b920d641a823108922ad21becc43186a35547c54319a2a20df418c8b18957341bc3784ab58d2a45d2559d5a9259e0a62556caad1a0619d46384aada2ca40b462b4aa98d1e1a445474aa58c66456c083463794d628d4512863714812a8eaea91750522024c9464a4f949e2a843458aac95370a1c25141c9a2ce07248734a1b94363d4a507d16721cd14362a8850c94172454511805313b528262e5966e940f116404a4a058aa61984792400f878e003c24f43d5941e281c5058a0907aa28124b3c9672975273e52f89cf144129e653c8c2f0d262b2a53cc68d0d162aca527c6930d1a2fca4d4c4c92a2101566ed80551c6924364d48a4f14bd242e631868f1a0d2416486890b120a152c4814a6f954a0e4c7064a69ac16593a527c68b1bd928e622490c094332a6c3498b9c941b26b43314907949e24344838a388b0732f42c1495d92ba2eb24eac6e50ced25764ae8bba939f28c451e863714cd26fe26e8fbc936b1a3c3448b9c93531a3c6f6499fa31647f24b8cad700a630ea3aacccf19fa14f4652422384461d548ac4911922227643498a20921315bc48449678ade15e450c495d8a7a2f3a4adca2714ae28fc29e8a328f4f1e9c55f868b160d254638b872115ba2b845ae8ab49253267c4d4492598a6311c7ca8c3892231a3434589ce920f15ec8db48ff8c9248b2477c9c10af633f246dd3530d064d9246cc92d0af62bb2461d0d108b615ac2b2945702ca43c424748c18a9216823bec77d0be122ee377905c9123094404984a490cf083c10982508343068463746c588961b1242ac4af003920fe26484c512e1209e14384388fcf1c543888c1e8fcb2c0c7c88af48f8311a433e47a78d261a34637477d90da4b723b5c70f10a220542f191e5236a4c3a3adc54f11851cee202860482f31c3c42887e9102a47948da8cc918c205e464d44afa1a212ba39cc01507f65682378c9cd0096430c877801c8d770bbc173867886eb1c543698bf706ea) (q (ReplayFast.packedGroup 6 0x212c843871306f9057e1d5828f12fd057604785c5025a08dc1f9967d2a3605540ae815f05220944174c30f077a019ca77429187e659f43c6828723b90946047967d046e171409683f32a3605542718bc102ba057c433826929d6538a0afc4e324e203fc89a81ec82bb08dc09683f32cfa023ca8d84e317823efa0acc85110ae1eac3e6815906f2300c60d8bf71f26304a0accb7516aa2d047c98b66825b023c9278237025a3fec640808f2bda0f742e2915b154a05640ae8b15094a021c0af82f3061209744488067064e0eac1af81a90dea05bc38780d710a2215c78187e90e6a45d4280869514f21afc655415f825a171404781592bda08dc0ae84a50126297413a80910c320f7400f8aa502be4f1c978919d07ee45d41e690812712494c9b9870f12a209441ce8b7684a321443d590ed14fa30920afc237025a57b404781590b8a0574640852d11210576b3e82371ff63204af685c502ba4f1c8ce86f10cfe2fba0aed66314fd056611b812d0b8a57b430c8c8107ba456c047801f154a37ec1748291215e0c242e2956509960944193941524de048c2a9937302422e540c9815b0e1e25ac0ae8721024a057c1cc815882bb1c3c4288763210e057453c80dd0f950ba6af685c5046e0ba49e38065010e1292174c2371ff632042e284a5112202442514291846e04b47fd8c812bda0a4459293c6852308dc7fd8c81011e0d7441486f105d20a441d5822486bb04b404782370b8a57b40818553003e186426583dd154a09a45ca896b06aa0d74375937309aa1c3c42887e909f229e40af9086906b0d9c0b044a3828650520aac3ab237e0a3c4c9412d846e1714b3e915b011e32047fd812d0cc2055499f883510e6128c15b88758292067a439d38301fe2ae241ad383046e59f4162919d22ea41bc3b2c1a307650556047915b003e04b43308705046e2d0c6fd81550d530ef4240d3890241055611b808f058a02bc1df8353224d04b611b8ffb190217148ad808f0cc21c140aa956518d60c44240812d251a0eac997861122e912061d29561250619f20aac08f22b6055411b8481025a14b61d58b7689030554047915b0cc208dc7fd8c8122b617141d2848116ed055611b8ffb190217148ad808f1f7e1c1429683a502aa559418883b92ac2020caea861129720d7c08188e48a5b3fec0969415030e050a0aad15b0b8a0e94382967d27c614b40d6906f0cee3c6c0aa810308ca1042296c3bf0903401c41443a58e0a0c9c1d59415265e1bac30885630ced0b9e383852c831b1f2c1b3891082e71a4c3458b0882b726f44e3899b12fa13142028d58825b17143308c8115461a9c354928d052219f2047c01f011e04b40ad81eb031a1d9458e415b831a3cec047812d074a06345c8815b154a12041b3876500821e341848f9704d206a41df84cb05ce42145b88b350d562c640b490871506047419c95551d0e3a9c7628ed31d623b2473a81730066323a3b2c367031a280a240c01f031a2c721d2c18d025a023c00f8aa5046e171499f83dd163a0e940208309278e46740d483bf0f061d321d2c36713f61d944fa89f313ee1a2c38a839110090636096808f003e0d941b1818d03d627c20c6c363003e4bbc00f836302c20634047812d06ca1bec0a58aa50e1e215c42c8735101e0e94020878d04ea2de45be85a516e90e963b289e713c221cc43a905e831b0d8c1b286fb025a023c00f8aa5046e0f740c68b370e1e2c3c0f5c78d061206a41d29014831b007c11b83dd011e04b499f967d06c60d9437d8aa509021c3c4a88b0f008207ac6408ffb0e120cc48688bec825b023c5c2818d1e761bb4047812d00a2007c0c68a7716362e4454c885f101e200439a8aa5029606765f2894f17422294451905e831b023c50c812d003e023c0288363150a1bec0a58aa502c206349778b29150a421c387819d12ca214442b88590fba1cd4407914b1132417a096c08f025a2d5c41a90131f1d2d5e0968f3b106b2a9400f823707ba04b458e836717ca20d459ad4e72bda280a41acb350e1d04b6047801f06c604b441a8b37a0262ea241ac01f06c608dc37d83dd154a1c3c5be8b41106a253a096c363090204b400f836306ca1bec11b83dd154a1c3c53f8b0e825b007c04783630df608dc1ee8aa509021c3c0968950966b2f4441a8ba0943303cc809935e92db25b450c415b97a6056c5f04b19853232042424b11a49203b41f98aa1050a2aae15f83b90cad2a86a76801d0a0e2f52541d383027233dc2f88cdb07ee0f343204a0194020e441cb955325da2aac6d08aa094032de40ce89651b422a0a4a8c8510fd255e44a8883514012c3e4f689e1106a279a55bc3f329da00742838135194529feaf685c5046e3fec6408251012629fa096c5c52cfa04e429f94c3059204b48b785350dd52a3e1ee899494ff3c0c85840ed8be203b4ae14a7d90a21fa453e883517d64b9c5f44a7d980a4b9c5fd4a7b99de4b9c65541eba47a4e0c0f5817b2b720a0c15f4a01a6ce2d1a4b2ca7b07262c7a0c6c965031906760ce8a7e906b215c39a88510fba20d23e5c7cb150e1a4c59e49d1acca2c42240c01f25dd056e340868b1735056642c880f10a21fa43ee850102b2056c2408b37099216d2240c4c509011d964e8876492db1a343458a8e928f0e641c8894692370e641cb891a92a32cc49738b349277) (ReplayFast.packedGroup 6 0x11e4514829507e63c6214ad51b261a0a520b2c1c9015e02e4047801f154a0abc184830d1e3200f41ee8c8105ce56a48ce83f7079a05941aec1a909010596ab9928102ca15ac191835d0742103c1c88bff181a304c43c8bf6881f2d2c5a08b6710f22d7a1d0cb79072230821becb7d07223092191ce6f06ce5782173c1c9011e02e405782af06123c647fd84cb064e0eacb4c94150262598cadc94bd0646170c38292b90efa4cbc173861115a90c8e1848f191902088433080570bd90abe05780b9011e0abc38283230cb2085c4ca837d1be10c8e0e480b9003e0c8c0288a8c864702e40e4805125022c0419143198df20d9c52042af8632072605780b9011e0abc0e4830d00ca0e84161804b0b8617c438283f30a5e546c9ac8e108743072415785c30be202bc1868041007a023c00f8dfb0d51072604782af0b8602bc05c81c9003e05b458082f3154a1bb4ab994611002421c39a81030df23ebc61e8edf19810df63828659042e538418392a3081e1ac2191caa52ae6007c1be42af815e02e404782af06120c34182866100ca17b4ac182c30532012c1d09166855f007c04780b9015e2a9458094610646040c157432385e6518458083ab24461bd4387885110ae1cd42088323210e58ec975441190ae1cd4a308b01024a302441f86c0852b167c2359160815f02e404780af0b86104414a82bf0be25a6c2348b1107e6546c38292290b074f8c07981a901f6551a234c70519020fdc1e683c927fa4d64ad78630852b023c05783571e32023c05780b9082211a402880f32436170c9618295052d11a605792b3015e02e4208808f0b8601441ab81a908d112a641a8a1488d31c141d983bf08d2019c8e683f7079a0f24b2344699ff63204382816f02d62fe41fb8049205e3c0c868835107921594b1c86308823023c05785c3017211a415f82c50be25a6c03284a907e6546c29793590e0a021c8e68631110e1042297c2852a6d12a664083f715660f349fe4469811e02bc1ab8f19015e11a41f9808f0172170c0e49573003e05b45808705154a12a4a8d8f07052e4772254ce791166040c84386f9119111a604780af06ae007c05c85c3039205b45808aa52ae625ac1bec35d07ba3c620b6c91902da0e6448e435d8dda217c84387ef0d9a13e49e58b4a86af1964727429786521f1214ac705200a0a5c14a8fab203e024ca3d852f18b107263828327237e50548fa900524de597a057c01f154a11a405781c9057e2c4402580ed07ba404c0798b7703524dcc0b4839d0e1e048c0ac41c9815e023c23481c901e606a40b794eb0259072605c80af011e11a402886610bda1b9437386df203e03cc5bb901701f6486c1ab81c9029102be05c808f06fa0b1498582bf015e4d641ae40af815e0b121bec0b91602023c00f8aa502060df42549461055d0df605c8b01011e007c552837d055e14b6a2e83670b0511a605c808f08d214b415f8b8b0cc22ddc1d883ab163114b623483198172007c55283191602014437693732ae61c3c42888570e6a14b494088108a5b0144500895e8a3b047428e44698172023c23482bf058a4c2c296826926b202be1d580af077d14b6330959089cf0eacaa64469863225ac05c808f003e2a942348b0109520abeab99373055e05b484344a9875646fc80284a3844a09a2234c3190aa62a942658661140a3b447bd823f12550df61d592230dbe29521aec2690cc2560c55943198206023a157c96302ab4b248434147a6b255341af412dac2e09a205cc08f22b659f411b85c5025a0fcca8d81470a760c648578155055e57b4382953717f211a405c8120855f456c18c90af025a051c29d82af01e6594a157c08f0b8a04b411b83f32cfa546c0a3853b24e20c648ad815509525594179801f154a1bb4148866114ba0c2413a862512462044400883b0f122f145708af3055e014c5db415581fe055218cc08f046e04b42e283f32cfa546c9388147003e2ea429d915b0dda4f8c0aa84a9063257b438295372a7228345fc801728f61f14234821b0e9252e434a82750c4a16cc1ce829112462044422883b0f5243b46128a132792304a18cc08f0b8a04b411b83f32cfa546c0a3853b27c605548ad8319202253b4079866109ce083c3a48a9b0b650c6604785c5025a08dc1f9967d2a36051c29d927127c60554254801f17521bb47df84a50126021c52e806504ea4f1c491815f10ce09a4112839d0c4a0a4442287a921da300c2a28c128523267418c415d8a8e33020aad27109c605540adca4703d9051e11b812d07e659f4047951b0b8a05740ad87052a6e2fe400b87c508d20a3c2d9815b011e08dc09695ed0b8a0fccb3e951b2a6e54e428187c5051e086c0ae8469002e1c145fc801f00d6051ca5c83bb1c12245c128c3671289056e047815d0b8a04b411b83f32cfa056c1288a9b23b909462e28237094a024c52e809104a24f3480b4251acfa0a3c55b415b811e1714096823707e659f4a8d927126e62a947df870f10b2203c42b873510a20574252808707ba007c3768065278e056cab88251089245d434a9461151a2ab44088a6f05a10946ab893730e1e21443fc86ed28c22a344088a6f02e624920add3730e1e215c39a88510ff25054091815b089245d434a853914de28bc35e415ba6e61c3c42b87cd10a21fe442986ed28c214e40ad8b0314de)))) (q (q (ReplayFast.packedGroup 6 0x199a32bc28f0cad027e271809f200122765be857b113a4634264902d0d8216141799161057e116c1428d368f8f2df444e87c716aa132435e869520f64c42486c6890d222a1a484cb4b26ea2d52481d28507b522ce14491572152472c8844413928e104a43cca430af62422404c8090ade15d44d7480999be15ec4d1474999f2152c650458d92ea16345f8417f803e05fa118c713149905fe118817f06c6041c0e58b9712922e741cc8b86847b08f495d4231968205fe325874904620d8c1cc858102fe2f42118c4d3101208a43479351113622645b38b7d032a04961cd85810e1e215c42c8735101e08c476f87d92c060b3c09248098b021a3c08381cb032a48523c9d0e103f51d264a2836312b118ee19687488adb2cc44b28b3284a3172ca9c410784a2023c2b6911b241a0944047810714c50946083863b0ada446c128879306ce2d023c9c9e10732240a128c56d01a2446c31d87210f260d9c364880904a259845bc8b7d02062d5437c85450e561c3c11f88570e6a3b7a128c56d0c761e4c88d836726d615b488d82510f2520261b3911b16cd1e4e2b6863b020e1e4c1cc89168f27446c4f8463b8ada446c40483671682041c2b6911b0a5a03440bf81070c7615b488d852d0f2620241b3887901a22d8c04786ed0cc6132c26291a1047e3b2a43cc7050e261c543888b790b9603444db8b5f165e0c9c914417f8a9e05fa404c107144a041c2b6911b0a5a20242a780d102fd20260838a588f2715b488d8107011e197a31dc107011e18ec2b6911b0e1b197c296870d06ce1e4c38a93192cc22cba3c9c6ed0ece205c459470d93e21c3438a92d72cc2212a386ca250f2629aa32fc87906ce2432323c93706ce0d8c4fa463b820e023c31d814f0ada446c296864706ce25e42a78a588c8f446c047814f0c762d9c2a781d383a648522b6c107003e134e9f483672839104e5868395126105fe347856c820f041c047817e820f023c083897319ea26e42a7808f0826023c00f8b6f0732317c67a8d1506c62f642698d0b162e306438a91b70206331a269c4d303262d749d6871510ae306439a83ab29f63b7a192cc4f0af625d2083c1070e1a041c32f83250c8d1b263648399072e24ba364c94507362a2a32fc01f032a0e642a789b2864b1b24083853b064a023c376854f06120c84a308d0315d60f947c88cff25e24f1c32f9571009e4952364c107003e06542a7832128c2340c57786c903b21b441f28fda90070764a6246c993660e64a308aef03b2014c16f806b1a61191e2a78c56832b153c5b34125832a418a083c6c91006041c323812490071b244018399072e4df4497967b13860d8c19c895923ca2c5c08193729007007c364894507362a2c1ca8b2f2cf62de41848b4116fa0afc9e38275261616941348b75042e4d441f2968a8d93192c401946112be1b2419088090e2a1c445fb967b18d9202662b8363236e2e840818c3c8d93257ca3086c928c2202438a8711182659ec67f495fa8c2200c047814f12be2b044bec1d92429257e047814f28c215b2401c01f28ba2d9c5a086c990121b24387880310a1134e37688bd0fb21b242694325811e257c8f083248a27007c5b7432592be023c289895f011e25f4192839913710c964be895f12d6023c20989b919320374192497d92be007c0478b6e92bf192ca6489bd13e60e644e3895f12f927ce190896b242a15b44be8c33067a0c924f4c3eb05d115b61f2856d0e1e1b2440449e7a42a076433a49bd8c96007c4dbcb671696152c5a0498f803e2d2c4198b40824b007c092495f9066263a43cc87912bd25fe9bb8b7d128a2cbc7d1885092f327fc90a4375a10e4854368833d06e925961f3854c824b0494af78dc692c727f44f44937926e27824afcb6b0d162ce2441c88306ce22724a8c6910d1e2ec455447498ba61d2210ac4e3042916be4ce85ae9203173c48049358e3226da14bc5cf052d1eee2b787ba83e317440f8493389ca2eca0a8c71302a122c64588662924b1a2c7d949238e26448a48ec6ef20a1246600f90d68f7b0e543de472b8d061caa361c4730d8524464af812492030cb449947f18afe1fc2363c6490d8d1e3e04990b08b4716142d141898f1e0622295c6f90a5523164ca92b491672d047f58b74914749ac3178d1a87ab0e441ea47d190a2215c3e888908deb1bd459e4891926a163458f48798d1e37ba43ac39907222402439ccff0a96329a425c36714250e8e97883a32706011c3b1910921521b9c861813522ed1e2e67689c30f16308241ac6fb175d1f1670e859e8efb25e42c68bf28ec70a245fa838b2b8212dc76c4129a42204a237acb630a962d1a36dc4e3145204e40f642c9859207b233acaef1582152c56746258a9e19d230cd693250915362a68c868b6739e427191ab0afb21dc96145399cf2138ca9c452f8afa15341f182e888f3021c8e68c5882e705cc56044699e064bfa208ccab25563352207c6f90dee23121d0cd3723190ba637682e910a21c3c3648c5085d31fa455e42e794820d9c5aa42af8db614e214ac0f90241072607981a92cb2538a047c0af011e0596081815c82b7138c0ad415d8a9e057205cc4e311ca48a2057c1c9015e02e40478165052a0c24588900d1e320fcc6148e7909c6459ca9c8a54852b07240b280af0172023c17482952382014443a429598d6) (q (ReplayFast.packedGroup 6 0x405490f85830c9656148c683f9260221dc35183c908d20afcb5f88b082cf3a1c7648eb91d9e169c0b3405b81e6016a325d10320de2822251c93f11d24792240c3090baa192c4238b1701f61e2c39c883509460784240825f1301128e58b830927c6085c38280fb0282380415f84a323aa553400d83fb241213cc8a093a2890331d400f80d10396078413280f910e6097c24086830d12064c7d782d127b633ea41ac2170e0a03ec9f1801f141220d483781ad113f03e4240478b8c96211c07d8b17244a1edc0ae8ac306124f8c4238705042e03ec912889d162e1edc323801f01a2175444f8269057e128c01b82750ea2045c087851107ba1e2c3448dea8f171bbc45386950c620ffc3c5968b1f2223a637c931a8f1734943c58cff0f92132422248a78dde23a449f8d25246e33fa44fc01f01a2072c43986830d12349244eca0920de38043d98dfc908f175432d464b81a2175408381cb0cb62c5c4238c7512d60c843259214908f041c12c85d50cb603ec58b830927c60504382801f01a2211c1488cf701710a462ea8e73020e072c148946110e74854591893f0e562c844cd4291820e072c14893d3248a153c59148478e0a041c0f0830927c6440c5048dfd1f3241bc8e881ad06a61a9241cd2b7273a123241ac03b01fe41ba419cfa109151ede2718d2f238d076e1f792f508ba076a3d9c1f107de11741bac2b909210c069b9870f10a220541ba8339236a0c0235dd087242a0cf449a467f86721d9a280c3390ccd0cde3f486890e3e1c5c390867f0b720cdc2ec833d0a010cde3f48795102a1bbc2ef9423066e13dc423467f999626ec5a68c9c8ceb0344843897f2cc24c621cac0d10e1e214440a91b52426479449e839516f2598459346678fd220548da85dd24261b5c1cc833b09f6261a325c01f1b8e192c9be898e8c972c8c3db85451641191e5d396612ae1152e09b80e5194514fe8378008883f07ec0dc90da876b04d41c642eb8cfe19da16dc45d00390b268bf86e50f6505fe00f80a98c9605fc0d480a92026472480a40a9815226dc054918f06c626d41648f0117560b6c5ce42c986c62e4416482eb174a20cc4f442eb82fe052c2a58835113e1a1c38742c986c62e82054c0a902fe06a4269817b80c205ac1848949129502a60bf80a9170a463c0bd419d8ece527c16f417b92ca05fc05483b5244206a44a8819d05d60efc183830f02f60b22175c0a9083e25940bf922103520eb41d782eb0a7e04e4177801d29860a3c97e42eb81522544164cb150cea26dc1cb89e6833b02a420f896502fe0ed491081a921e61c3c0ce83bf05e60c3c9af82ef01ae430c033865702d614fc09882eb1ffa1a544c4419d8152107c4b2817f24420ebc0ce813905910676879870f162a216440788570e6a05fc0a589b706c6067220fc951151a26dc94089e6876b24ec49b854b0c8d02a60548a1902fd060e0498459025e071a054c17f035205fc054818305df04d40728168830702a40bf922103062592175c85110ae1fa44af8735273e107a054c9650152175420183fa832305bc0b580e52ab502a60bf89652b4202a40c8816f02d2017409a8131218622744a3812f24ed0646054817f12ca56840728183a186251c34a894f28b63d0441c412f88b212c424540a982fe25942ea80a902d2060c1df81492b4204dc861812e8307060c84291bb076a0bac17789cd0cf2005c0fd88a709a502a60bf89652b42175407290c303220efc097918f015104bead0812f10e502a633380a883232594ad0918f0cce05fc07290c30f0640f40c886bb0151199e48683630ccd02a6ab88a8d2982542405449658baa509c8c7817f00a255cc4a78a8d12ca214438786cd27da25a441a49658dde20544088ac70aee4aec56781d91695257e3f483630db22a424a9c2d123b24a423b1c76320ed01dead38077273a531a4a5c309077d2526842924c928f4bd433c828f00392276837889c8a83289c1b38540914f09fc135489d8cf219dcaee8a068f67117c6b393450272275c3d946bb88be359c35d906f0e9904be22f8d6700fa0edc25e91b9038a04bcb8891fe90e7117c6b391730d761b84374807723fd1aee22f81330ad106460c886bb07691f7600d81f88f8f499c88447498e2a0e44408468790b2203c42b873510a21f748a5905e8caf195cabe416196f21a0c40a816116f240249318b30882721cc63643018e92319a0bfc64b02fd06567d3927482ff007c0bf830106c606520bfc30106c61bec0bf86ef08262514453894f16fa15ec387868910a2215c39a87c716f21a1c8f2968b1516072c1ee9125205a227489f47c78e1e216440788570e6a21443fc8b7d0d1215ec37785d5013e2d7c3899671210e1f1c54548a786020d8c37d8b4b129e1c3c428926516f9104e18083630df62cbc4a28b7d0e2a0e5434490870af6253a180c6cb082605fc18084d3163a2f444ac88a717ca0e642bd86892bea02a40e5830925e20afc5b88285210e4c44879430192962c744ac8baf0732037449a83008827104c365c54f17a1104e4a48413163a2f444ac8b8f0af6251c38a9337236e421c40c8bbd0d962b242ed49499296104c58e8959171e2ebc38a80dd06030c044a3c68917c902a658e945b2c3e2a7a04fc4e31cf245cc8be809f027e3f3405980a8926f27441b189e292630e644a946678d12) (ReplayFast.packedGroup 6 0x1f7420a83fb1eca3d3c05581291f9623f2055cc7501560f9c56542218baa12a432f86f506ce273a0bcc17905e60154068937300ae150438788570e6a06a434486c1098208846078061237a1f54a63924902d6039478180ff050a56e422b902e8443034434484a9136e0d9c31b417980aa015c2a080d10baa2ddc8d283ab0952197c18089b682b3244c4f68a3d169a28c20a8c0d126e6150438788570e6a214440a868901564e7c36084c102b2110c34b83dd054a5984800815082b34dcc2a0870f10a21fa41a4929f121e28ec4f58b4d145904a62ea9373039603445bb83b103f206f40dc8a5d249a12040bc40ab81a206540ac4057820601540b080d10baa015c05596830352538c079865f202a41249b98121019a061c29d870f10a220540948305056e0ee4885918d07ba4384317926b0442294c1238a64825306a480a921f16ee0eac1d8835306b60afcac28bed0d4502ae02b805501a2041c92480ab05e604a417dca7306ce2df2139d2cb14cd04a69b9815d0e1e214442b88150e6a4e7c34a812908861a5c1ee82a520f64bd469b90e882532dd41b38a6a8157015c02a85d5058a0afc824812914e60154068805726e60afc2ea82c5209204a40ae870f10a2205434480ab07ba18bc53540ab81a20a6c0b0805700aa0b1482482bf24221754094937324924f8c0ae870f10a2205434480ab04e60eac4b783bf0a12046c28742738d124dcc2ea82c520920afc09482fb04e621e4271918d24fa07b217dc33913e109ce06883190cea07fe38a884a81573acc6c68eab236a0db202bc05501a217540e58fed0fba4dcc0558305241e0ad415d80ff237e538c0a081ff077252e402b81ed14ba12049ee83dd0bc6206442b81b782ba1c3a055c5d500aa1f749f180ab2d0606a45bb901507560fe4ac294d2815701549b981cb01a207fc0ae870f10a22054055827307ba02dc068816103964dcc3878851102a07fc055827307ba175468f81b7236a598424042738bbe16e468f41b7a6e61c3c42888150baa1f7420a81cb1a3e46d424086270b320b4466140ab8396058406885d50d1206542f183dd016e06dc1ca80ab242902de824803d016e124a0dbc273036e47ac487857b14a109ce1bc87dd24020e8490891eb10f107fe9b980d10baa197c296870d02ba1dac1ca966102fb0d9c43a40ab86ce0e64487405582c203441a6822906124f8c2ec80550e0a085c58b8e4f11da08940e5803b076205f408185f5053631d42a9864b1e4a3be414c82cb1e220824420907923ca4aec3c886f910360bec85e8cc118fe203c055956882fb0c240b0805511da085c01d8e4f03961c1407d8b170bb24f8c068838f0206192c0ff817d1f5e371c13991e51a4909ce29d93d302b62024922417d82ba128c0be95f504be2b0a0ffc1a901e6534c90f858282fb128ca3095f480ab040c02a4159991a57d49ca8b7480ab05840ac830904520a6c06886ef069a4dcc63a85530e1e3c946a9885110ae214c411827300aa05f41358ed1234a07fc4c58d1f1956180c16782fd0f221e8c1b483370cfd05f602a816102b203440e5817c8427230c6fe417da6e631d43878851102a347c65585b907ce177a02ac16104e60564912847301a24dcc63a870f10ae208c428881510a6154c6a983091e4a4f8c114829b069a1a2402a81cb0616084c13582bf234a02540ff8275092a0c8431785a50c0a180c1e186950d3a1adc87890651f0a3dd422787d70eee1cc40be90bd1e7a0eec74e43218dde32343b3850116e90156344816104e603449b9815918ea1c3c42888150aa60c249f18229053647642f183dd0642052c5bb8061288e35941d8805500764192190c0d10e1e21446468667072909ce184815918ea03442a985d509960ff47a7869f0d6e47c420e4159861217640818159244a481c13980d126e60c242ec92070a761c3c42888150642072c8f28d1f0b72177c1ee90e91a6e1ecc6924321861217649038689064209ce08b827286430c242ec9207039617742f18f990b6e0f74287811b2b1203a469b83bf06b20d44304890282b30c2408193730bb203442ea832103522ddc079921f02d20e741d590e9024638f41ee853b02b21c3a190c10326e6034408381cb064a05743878851102a163419091b48b1b1754631890b0e950c9608381cb26e60344377868902ba1c3c3b588512cc220548ec874b064a16322ecc20f03c209aa2d3d2032962086c90345839bfa3314b624303821e1442109c213060510662cc89531da905860b0841882a305442a086890bb23ebc38788510fd229ea0a8d57106921504377831902a22c8a18cc97f0632421a1eac54107a9157e22e837503e10d261a483671a31120650d836716d1054698d937d169625140a88b5e87ab175432f9281136e48541b383d4882725ac0e580d10baa197c2a09215136e0d9c1cc890486f3004c0fc42a5a75e2de20b0c103090217540b0806106122ddc0d49683278e1ce40b3c3ab237a05ac0f080fb2ab6230c00e41618902007c06885d506121d945bb81a90996196c1ce83b107561c1410b80fb0b060ff42a98c750b4e4e0c13482bf0c961a8caa684d5180e043c0b481230abe059c15288510f56058419e83790d9e3952152c70f2502104c37c8faf054a31fa2d3c55303c22bc42c985148b07196c3828b7707560ec40d480f300b6))) (q (ReplayFast.packedGroup 6 0xecc5bb83ab2b0a143c1fc83cf21f10726079801f045200a42ea834d29c60dbc3d087d303a611cc569951b039207ec00b81bd03720544914807d0a7215548c693150ebe1aac32d84a1074e3dac24f8f768393074c0e485d5048e03ec0a8424781e62b4ca8d81a902d2138c09b91fb239e083c32d824683a7007c2ea829103a60562148c1a929c653ac139c12d061e019a123c11704dd08b62cc85d50072196c76a81d916fd07e637781292cb62dca03ac7e700e9074e07987932319041e28c8cd680af0f9463240479a0a15e463940298052015c02386890d22222a023c04700ae00a400f85d5002607ec9108739020d011e02b80290206011a0cac54511a5011e02494151cf222a402394e3003e22140688ac311a646dc464415f8dde41d2055c1d902be04a203ac12916f1015e00f802900ae091c02b80ab00ea126c1b3900a80eb015c03a80ab06920652055c02900ae091c081815d0155071e0ec819c8157015c03a80ab02ca065601480d10d92074a0b2c87906ce24e2055c02900ae50cc27180290206015c03a80d10d92074c1398851016e528c5b340578052071c0558057299102ae081805700ea00a40688165162e1b249b9870f10a21fa40ca890901561aec56741959a3207e44c58c8d03b206520b2c05700ea00a406886710459015e0b2805682bf156c0ce41558b5e1eec17140578052040c03a80d105221b24561815516ce2d5402b8b5e82ab00a403a829101a21b2456182a3162e057c055871302a90a8e03a802905222b0c364810301a255c41518aef236e2b62151c0751586034405542918baa040c06886c905222d9c5aa89450af646dc11092152632072c151429181a217543648291125e2bbc56c857b236e485438a871103962ac458282a3813e041a148c4e301a202dc42880ab04e71c3c37c899b0af63302123c6910d1224341b389d8833b1bbc0ce423f835203cc99894e283a725e40e941e380be0d9c70c8a5882c306a4079816915a605241d5865700a101d603a80292992071c081802900ea03440f1822d2cc650540918160845b2a3490a822101560cf456c8acf126a247a110cb6716aa2cbc38a91b683c7017c0fc81d90206078a0fccaef0aee2b3a0f1c0d1250253040f1857718fe32ac37c872b2756520c2648ca710ae16dc39a92e31acd078e6818cc10852325203ac02900e9072607981c9240e464c00b815082b3538c0d4900d00ce0eac3524075835203cc0b48123202603440ac816100ea071e34481e282c305740af816101562b64577951f16121be4816416196ce2d54a908b7c82bf2b940558b5e82b303cc809871f00ea521c0a8801721d20f743b9871f02ba05642b78b671982076437c845082b335c45af81d908a105460798ad3035205a407f902f237e057c0284075a02605740d480f302d2538c06885d52cc64634a7e9193026e0f741d39161152e167c8728067012612f403a81c728f64dcca4088a282531a4490540b7902a1b64a3492ae81571a441cb897c80bf20bc5b340599412400492e812f14d9015e38991b680ab138c3db8327239d00a600f810300be01540b080590352052c02b829b01a217540558541016e154c0948061005104a62a985410baa12a41fe84cb1e9e3dec2c7869f06ce13142b640299d3a3b4471a83b90052563479e40b780aa1754068816100ae016402f80ab0a822ddc8d283ab0aa60ff41ea91431e4902ae924968329c603cc05582b7052e3e64874961307f2473c4328355264902ae02d93e316ee054415f405f820601542ea805706f21f747f6870502c207e498094b480b3040c02b805502c20a6c06880ab0a8202dc08384732492154c768805f061a04a40ac8e3500b200f46ed4059848a01620acc2b7052e4772094ce33007a1aa202fced10e0a17d414d93e3058a0afc792805f209208fc6ed836d130a3be4166821b2bae3cf483484e6816f0154055854102c203442ea87dd0826154c1fd85d50fba02dc3a740ab80ae05840558107249204a40ac83b902f21c14a8d835f043647720bcc11115a50566924812927c60b1415f805f296e054638283ab076247543a890690d464d64a55412992660562055c0570e0a01540b085d51fda1f741bc812902b202ac15a82bb237e1edc07f95b920d24f74281951b260502ae0b080570baa01543ee8379025205649f194b7015605448e540ab82c2015c2ea80550fba0de409481590a763fb40e5870501a20eac1d880ab0f6e02548348481158648520acc7050b4d04a62ea80550fba015c382816101a204a415a91bf02b2138c43b81f882b30a442e590690f8104a602a852d02c2175432f84cb1fda072c06886ef27c604a429d921502b206b454b83bf075605040be8dc716464c1c9bb87d12a020b4a0acc5d5253605460dc81f881571c1406883ab076202ac2514129a7c6015429681610baa197c1bc87dd1fda015c06881290756056c323859902ba3e1418c817d227d04a6382920329621cfc1518510815741a404a40578206015c02a816101a202ac09481a902f2088460791bd021e29cc90882468253015c63a81610aa603440558ed100aa0d2408393730e1e214442b87e9104604a4179815104e605641b3822d0e762d42094cc750aa63b4414d8a05058a0afc82492111bb63be416589848157015c2a98c7500aa058406885d50396) (q (ReplayFast.packedGroup 6 0x31d432d84a1020e04b46a9806d03f1028e0518029005a175458b80fb210631d40218cad039206bc0fcc68911fd0726184807900e606a403091a502de078410940a3805208a41a6836f0f461db401685d5014607e403685d50aa631d432d84a11aa6081a096c5d50942196c0e4812c840f175425080eb245901b62bf857700da154c63a865b094201e40d48e9c83f31754083c55318ea196c2508ca918fa327c08381f8814700b40148229069a0dbc3d1876d003e1bbc2ea8705162e154c63a80eb195a081c84187670fd64dd41f38b532106028a103c5d50afe01e42bb81a916ca2bb403683e703b23a1c7478919079a0fea021c4cb07fa154c021414f8c7216e426b931725561fb43f7814f16fd018e0318dae830749740c18a6d2001080e26b943d123d07e663a8553192631f464f8405099223f47b290c91ef507261f38ca8829f20640a741b19fa6218c24841af805234a20a7c6ef0bb6177c38b83350db904b668e8d01195215242a98cd31e9e041e2028cb11ec9028e37785a1067a14c2031c47d05fd0156264934e8063192439184c90f8649947a085490f92202c41d9603088e16d43608031014605dc6224043875231d44038f48805b00b40148229069a0dbc3d2873d0f3e41840e485d500860c24031805506d21aac3af84a10cb61764903811d0a0e046c6f08f551d46009497b405586124f8c07480d70e0a085c58b810300aa2274a49810f0baa236c3f3801f0362025e8488c2680c7018c04b835081730a148df409786124f8c0748229069a17d43828217162e040c98080b90996201c04b406386124f8c1929661042a040c01c859900c6132c40380e78942026632d8f7e80c70a6c11485f50e0a085c32584cb100e00ec6e98ef106da3c82021c02d005208a41a6836f0f3e41843d087d30392018c02180990d561d7c081847301ae08a42ea834d0942196c083855523e6187c7b5849f1eee116c22b8d37035e083c07f8eff1ffa080c1658f2a813303a458b810300aa4c04a4980990762039c10b8705216a175407580d7029e04b40d8811d060506c610b801f11da0c2c134412da92a04b20a7c01f07ba0fbc1528074825b20e43188fd30362123204cc217297204441808508808707240168063005217541a880e90e0a2c5c081930101fe02e40214063805a072401480630baa03ac06b86ef0132040c1698107803e1b24116409981d22c5c081830100aa420c073840300e2524c01c884504a211243fb84d50ab233c2031c1c9005a01ac0148229069a0dbc3d2873d00c6175411484cb100e128432d8e2f0132038e0878dd480c7040c1c780438996201c071402d805a00a4114834d06de1e7c83087a10ee207242ea80430612018c56981070cb617648ee410784562b4c14d8229069a17d410b80fb00aa37f400e8599007206bc1038e53209e3aa2031d3e304520d34265880706a217d410b8b17020603ec0a08063012f166401c8ef11e420b2c104406389c60d2c65740438052175401688db04520d341b787a10fa6072400f806308e62b4c11590b5012e128432d86ab0ebe10547b580430aaa463424f83dd1c9a293c47781f8812f42d411585d511b61bbc58b80fb01ce0154a4980391002206404b81cb07da0f7408340978e0a03ec569951b003a3c1c14b4063805a07240148807099617541a88b1701c603ec07f8bd70282074a016c02d15a6018ca8d831923b9018e01485d501d600b41158ad304520d341b787a50e7a1e7c83081c9003e025c250865b082a02ac2cc80391cce0b8c76a80631bbe098412b8225083e3ca477e909305964aa41044063a5e6026479480631c7102ae271917308be2a5c7e6902a812f08ac569801f0e0a085c58b85cb2b320e3c07f8a0901ce0b5c319949300721a9c8378ffd035a00ec352812d01560a42016c1c9005a0c2414d802904520d341b787a50e7a1e8c3c885d50996201c04b84a10cb639842f28f2325e6375412b930b1de638bc16588ea812f0c249f1966104520d341b787a50e7a1c1410b85cb020602e401c864b0b32397c04b803b25b2374a016c1c9099600a42ea8807005a038c08184a10cb600e42cc8f7e81c708a41a6836f0f3e41842fa8217162e040c01c85991de258dc85682071e6e3c2c0d79006805b00a440384cb0baa053c114834d06de1e843a984f5003e2f5c8c68793071e128432d82a31cc23b2c709833b005a038a1c7c705162e172c07f80b886d3040c835832506b313940ed43518d56132c250865b0ebe201c7c14337a41210e2192c0e91a6e37f4a8d8fe2864327242bd8d0480871664021431983c23f8a185c633039649140ce8b7886030fbc28287b485fb138c8358247a2e6359c03e917d152e062c839422d8baa18a4a4980eb0942091c0e5822d16150b8e2ea84a103960cf41168a8885a741ac56e42cdaaea3482152c6332b3101d67c885d500ea1f920aac99d02a9091e3778801103246d40ce8b7280af07e402b86ef100220640fc91b5048e0f9455f42a392f617548c683dd0f2601ac151845303f10a8e4e48b7f1616200c63942918396041e377918d0c521d9c3fa850d0a1e144426a838f0a7618cc357810683f31bbc0fc965b15f9091e0ec85d71c8e2cfa055c6ef100220641ee85db0b6e43e42818b7f01562c2a0e9c4e303d907262ea80f3039206a4184968302d2) (ReplayFast.packedGroup 6 0x21dc0a091fb0352538c28e827282a324a40a88c40825b331c250857b0ade342ca2f8ce51372018c688812d09c620c20b8d3d5198e068458b8a8102e22bdc3468d1701a246da0d0ccc70a86128432d81a115ee154c34683971aa646dc68b41a189922bdc34683970342342c32d84a1080a345c8db81711a8a0c9c30f42038dfa4bac69285c10405084e673866f1999077625988608343331c3378ce4833b1c4c672409f9372027c5b740b98dd2239204fc0dd193100ae355875f1dfe368c1198de11f9600aa016c4ef2a8a43c42b2402b8d561d7c7954029803e00a4016802b0baa0de444b888103aa234443d808d010223c433184d109923b2a036c4dd1769015e750806c80633abc9f1402b805600b42ea8ea0805700a45bf8057013e052c14d802d005217540d48107017200c41938103282a46fc1d596612cc604d42cc828516ee236c039803905e60ad415b816f01ae55f401581d5067229c40ce8a5680573adc76a8e891c2e19740ba8fef0e0a00ac4368eba833b1bbc8d0819d0982131c0ea8a95144500c6014849d00ae027c05c81a9005a00a401894ff00e6052403091bd03aa035c0ee85771822426c3b487990b7620640d08cfc83bb2ff410987690f3216ec40c8ca50343178c1ee925c8063015c04f80b90052041c0d4802d006229c461181d507223f640ce93c1034100c601480310722309a018c029005a06a4083803103aa17547ec819d01ae46f41d440318dde28cc50883910e921c94018883b0f3a0f741f58a230faa476c8de40b983524054b4181dd1f3202e40c341dd81e600b401485d50a1e198c8708807099656fc730833d1d95061e0c39584813f00a424e809f0052015c055802d03ba040cb3091f5044a07549d8807905be491436b89c10eaa49a4652422580f224541488a3312b628fc06e891e83bb00a404f807900ae02ac37780970ece1fac400881903ba26c4397898c83bb00a403c8097005a29d40ea819d01ba32b204fc02900ae02ac24e8321013d036e52b857b122902ae84196612169027e014809f27621bbc0ce82df1fb2035c36b83dd231a27248fa850d231a00e461387bd19e1027e016802903aa29d202bc05700522dfa02bc057013e08940148107005a32cc2ea80eb069a02ac0d780da838f359c22f86e50dbe2eb433d414994ae15dc5194107a106598c31440dba426052c377819d10020b7c7ec802f0f1216f42df85b901b634a441d877f05ee1e1436082b321d610cc3a181dd04a5036e1b7887d10fe28cc3d080db0e4d02ae0148b0a813f015c014810700f200b4659834d013e040c8df80d904ea02aa083ce13293902ae65985d501d602ac58540d98daa341466b8cad139214f43f840ab8dde067440093710f121e1448a80dd1465027e03c8cb30baa03ac377814f2106067406c924510020b7c3c485b700ea4dc43c2809f26c209e204fc07910021cd43c4878505ee094203acacd01ba24b202bc02900ae2dfa036c6631d65015e014802d196617540fe8057237e0eac03a806d29c633845bb4075a84a1c1432e86ab0ebe3b5a036c06d0cba47d404f880709963b2a036c3270e0a172c91491f480af00a40168cb309ea17540fe814f00ae01b40a5901301e6538c0d481690cc63a2c0c381490aaa46341ee8fe5074e01d47658ec722c216a424b8475089a167c25c83c71d8101b602b8029029e00b41a680d9161632cc036814f0baa03ac0fe8663038d01b66fc88ef00da0ab417b89c480af00a40168cb30baa07f402b901301e6538c0d481690cc603340c381492b0a46347f290c31d96091c40340578052053c01685d503fa2c2c02b8cb30baa198c2ea80eb038e524c4bd84e3020e02aa0e3cd3b038e04a406b83dd231a14342cc80391da9015e2ea865d161632cc0fe814f0baa03ac15180d700ae524c4bd822b0155015e69d814f0baa03ac37781291002015c1ee8819224a189c20c42a39a7639440ce949312f6040c17e40d999661754075836f10fa21fc52b89db142224543d087150af604a40ce82df005e03642de85bf0e4d0a461cc8391122a598c508425184ea552c35f423d8c16132a116d49d128508960148ce884272d243a38bfc841f0f9c2d042098072398a103d40d23b107e616082c50372139a0f9c2eb22c107261948318835f13f4656412d835e04b4123410784a2172c206845d020d06be30e812da2fa04dc0f9410787de0f6a051c45d288d015626e8922805b007c01680552d322214184969a80ab00a401688f1005a0124a0a8029115e0154473801f0146225a02ac02d0052175445c810300a9028e08188c70dfa1a242dc88d10dde1c5418b80a3119a39e445f82550aee080a051c6fd0ade26fa02ac8c711e223440468081002a1bbc2ea84d1099219bc4668e79117e0fec2a983e700a901b60ec823c80631bbc7ec8767067a205c3f584fe805b00b403681af0052175405180312cc2040c32d84a10d561d7c2a98c751f0d00c600f8030814706bc391801f00521754081812d18ea041c051839716a61b1c5b940a395fa028c56b41af803e00a458b8031835e007c0a7829b0e4208a40e48391112a2d940188b7a83931c846118c11115a00c20d7cb4907222ff2018c3e70061053e0a78a8907262cb20a7c39707222aba051c3e7029d01b6081802904520d341b787a30eda00b405185d50aa6))))) (q (q (q (ReplayFast.packedGroup 6 0x3360068025021203442a78faf0e1e216440788510fd21e542cc82d10c4a31c40668c850aa616b4260812d1ec658240a2ccb1091504b6565841b146d03365be83f5235e12140e580cd21d2035c0fb874707563092084c0291a29041e2e088ce81b7138c1fa848529a619cc1d040d989d654ba066d5671a6e45aa039c5c500e61964ace4073846a066a012cd29001b0034012836716ce009400683670a9e132432a8a8b0d1a0bdc360883d10a6040c9bb4057a35e023a012cd05004a1c7c391800d0caa00a4264857700ae033403c94ff00e62b345a4966305ee0744360883b0f0e1e1413a82790b8a01f2066c00d0caa13240128579019a138c01480570e3e036417b86c110761e1c3ca80db189a068459f40db85ee1c7c39181d10f0a0acc13a804f237e538c4bd8df907ea474c28740d991b2068455f40578452198c0fe8af50c860bdc765840700ad03364d28161294100966828025001a036c0b880290caa132406680d9029e384cb31822c81b34dbc32a8b0b135205cc0838b7f03a2036206dc00d004a05c4314936f0caa2c2c4d4839716fd00960128d048057138ca10402582060034114802b0062138c0148655099203340e9802510ee2f04961832b064e534c0a04025899219541148661004a1e9c2658d4b1a92036c0a78e130db608b206dc65513522c2a012c2290cc20fd401291ae819b08a433181fd27aa2db40758af50c860bdc1cb8d3b234100ae081800d0caa132411480310c5200e42cc802b02c208fc28e87a7099614ec6e9824b103d00ae8fa8145029e00ac379885d1a722cb409589428057132432a802b0a862b5c34689a8805716b4435880b0d1a1fe44968ad715c657345574025a22a4254015400d801a009452c402d89c61c142e1942122f602ba012c103001a033406d8109004a31d467c81492756213c3f98cc1192a101428d402581b60424066802502aa138c016808f03ca5184a69854b2c3100b61fa812d033612141d083270526116c016415581b604240668025001a06dc0ac8154836f05240ad83f5033614ec24293ab1f32215ca698823132226ac17f89a081b7003406d412d89c60fd4287848529a634bc69b4025801a296400680cd02062d9c06d8109029204b449094d70d1a00945748ad115ce4eac202884f0fe6066c28d8ac4833717141fa84851f3243a40ed8d36825b2bbc1cb812c82931be437b8cb8825b042409680d102921b4438a8711198233e4609852b19fe46fc07d8695051e1bc20a4d37302ba421a096c0d10dda04b4408871319c504b64289373036d036e0148cf4819b3414006c103005200340cd856f0af2036c0f1800d033615e4512800d033604b427180cd0af60fd4a698916825b259c0b08878819b00a4006819b0ade15e406d80d10aee1c6438f8723120e29145158a1d006204b427181ed10ee03348fd40db94c2036c0a48a4b044a288a0cdc10303ce00340cd868d2865066e014800d03ce03445318213033607d451a8a410a9a46dc1ee92d708ee08c42978a2484630b2403d41f593be598c47d419b801a079c068854f042600a4531819b011e138c0fa909710ee46fc9b9847713be421a109c23113e227745208397236d066e014800d14c60fd478c90352ab2084c27183a122ce21dc0cd421383ce0344006823102c223ec8db8a4083cf003453a40638c7a018a0e3c7050cb213b20a8cdf10bd5009629d815b129900360a8800d0af215dc0848233038e0094650823518cd00962a780d1204e215c01287351b5d071e2a780d10af215ec38f871d0e4613249b9870f10ae1cd435e80250cca1a5c91f831d04260894633402581a21c7c26488570e6a1b0417986bd0d2a2164407854f0af215ec01281c70326079c2c2825103525182128c63507762ddc4e141c78d2a0efc1d883ab038e023c63691ed2ba9071e34a81c7063a08944e140258ade50dc561948719da0fd45bb80252ba908ce2bd856f035e011c67889c9044b138c0d0c3f529a500360a88109001a06843468a8a8343541c2648b7f0a9e06843838b75204e089442b8859151a1cd440794dd0d8216d417981932c2d06862a786ed09922b6c9bb902d10ae216442985850e6a203c35e86c10b6a1a541798193077e0ec41d581a1151a1d9a084c7050cb2170ca70821728fa12ec11983071ffa1ac40848df1222908ce10b85c30e0a19645ac947d25f20d5a112c54f01a2132437b9027205a421c42b88590b0a1cd440786bd0d8216d434a82f303260efc1d883ab03410036081800c82e7420c31490b5064e17149374025890a0eac803400d82a2132400680d10a9e4dcc816870f10a2215c42c87cd0e6a203c2da819302ee0894346856102e62b6457f951f0b8a10147c58add088a052c0129066844b161406886f30d7a1b0434a82f3077e0ec41d581a1151a20420d0d5732ae2575431a91ed011d00360a8834d06de1e843d187d3001a05c63468b0a801b00342a18cd6801b1bcc2648b0b072e05c40d085851a4218f466b957500c6162c2c48d27001a32b47f988a10aa60f7c1f1844f18e6117c7ab400d91ea23dc0b884e322c258248b984cb18e6350445e88d7001a46820d0c5ad10d6203436987f51a42145c66b4171807218a4435415b92663f5c97d946682a300a45b78103005205c409680fb106203fc58b870502a2138c8fc815b03a6) (q (ReplayFast.packedGroup 6 0x10847b14079869201e205cc02d013e00ac05c85c70aa61984ab385ed230605040898fcb21f20efa0a0c4cb0cc2110205cc00d013e00ac33080fb0157560c00e402d8206027c01580ab09c6050438285c30b6617bc5e088772a7214ec189832723e64b0c10a956f01723c64ab980d727c6072c179815d0a5a055419181611b8e3ebc01641618dda1b048d0883d02fa4de20aed573012e25ec40395ab02b21d9c8d0879706822dea0acc6f316fd055629686ed2ae624ac1b393771cde214440888911b8e131c5914141801a027c01580d18cc20502055c00d013e00ac05580d102aa05642be8f990a0a07a4ac18b430241055604f800d0156034487b81ad00ca05540acc1512be105562e183f32a723e640f493ee81a3027c00680ab0e0a034400b832902a2140c98140d1813e0344055403f881600fa068d2c3022243a2055c02b001a027c05580d082a317240f485f081a31984ac195971a6e2a9a055c02b015600342cc864723ea027c29d8661251e13340a88155007244fc16880d126e605f41b38b99210d055635584cb0cc20554068875f100e3e020aacf7f1ece045c9564151ab2e560c2e29115094a03ec7ee4141ab06565c8ee40ab82ca524a04fc02b0052487468b40639faa0cda015c1030055016e13a820a80570034015804103de027c63a805b00c6334c63d8ccb16a20344047927502a221444cb87e901561de2031c05b013e31d4006802b0082050406880630e461c7c38c815501a2427c1ee8c7f100a3302031c14101a2016c04f8c75001a00ac020806302ab33049b98ccd19a2069c387406383de023c0688041213e0f7463f8cc126e640b4387858510a2018c3f492e71969050602d8cd680c70724868917280b7027c2a98c75001a00ac02081ef00b6023c265880700c631bc6548d011a3a4d542028cb11eb5018e0f7808f0082018c2a981ef011e201c63a84cb008222841668f5a80b7027c006805b028205444c541418282016c04f800d00560554055c3dd213e02aa0aac0d10a9a32aa0a0cd2900b700ac04f814102aa0034020805b02a24cf20aac00d0392427c0a3c3f123b90506006802b013e31d40a080d10df21c3c42887e910ae1f340a3804100b6135c27c83dd0155051e020909f07ba4aac64a87751941050604f81af013e003401580410282018e0318d20828301040f7909f22b60f743198cad1a0a0b342648ff2815707bc2f885c70dbe1b9c242878d02a2139c0a3899323e9018e68280631a4d027e006802b03de46bc047880700824e3c055804f1a5234146908cd716fe31cc02380630de61a2c6939661213e309c1ee950a80b732546508063194d00ae015809f0052132c63a80430aa6034402d86f90e1e21443f48c990e5a317a02dc3fd196e31dc9aa8c36805700a468a809f001a00ac079805b00520c240d48b77202a0eac0c394d32c2643841fc8f032ab60f3c43291611fa21bc40aa8705042e18c2092c7130b6100ae0148d150052331c006830927c6027c0928b1701f605040e9802a824b0c2401482290cb64c5c2ec8159094200a44b9815d033a317c7568cf51a2e342c46f88e1137204945ae415da7c600a40e981552cc25a8c10a83f921d105662a18cf4813f003404f815180c20c240d48b7702ce4f1a04fc00d00520c249f1815102b2027c58b802b162e1c1410b80fb028207b405c94b908f20ec486784570ef647fa0acc30927c600a404f8705042e03ec32581ad0076227a04fc4a118ea2be468b8cc7013e32649b995c482a300340a88159162e03ec3db802b8052345c67a815d198e034437c802a82b300a468a815599ea331c68580631a21054618493e302a21c1410b80fb113905460e4836915a647720a7c061271d052613285f0828b582487a8144825b07443f8410980a21b2206dc70f10ae1cd435640d5835e1d7ca4c8024819b5264379875f004b349ca9881071a410036012800d1a05009608180248063171452e402da10e07fc110402b8e1e21443fc8cc713723064ae68ce4804b00942a780d10dda00340148faf0e1e214406680310056036c2e1802d0aa604240a4812d01aa023c0c6814f24b254a20a7c4cb0b861c141d289ad0bd2183c14e9049022650842b18cab02d64d543be412da5d604b20a4c577217e0d9c5a340d58b8603447d7870f1ace117c123906f2a52135454b83a501aa32ac02e8a48821303442a78faf0e1e216440788510fd216641688c851aa23e142d6812d135a0422096c54f1f5e24442b0908682133d8c20d8410805b00a40068025019a036c01580d10a9e3ebc3878859101e00b4168862502122cf41b38a20821303447d7870f10a21fe40b091f5055d036e52f836716d500ae0068025019a0344330810901b604b4018802a825b05242e2952908be4962015d28f03a6023caac802b212e46fc0a094e3142e0d6c5bb40db8a9e3ebc3878859101e166416886251f0a31c49478552819b00340668705042e042432c85c302a103360068025021203442a78faf0e1e21443d580cd01b6154c68f8149114204b404784cb0a2a17a47bd8f650986101461c41499a3e24445be854f0dda335465585610aee080a096c5c500fa117c56e824704ea0bac2b496630dc21ba4091886706be0df41bd8c2481b703447d780db011e079409692eb122231c45808cf2825b17140f9846723b9) (ReplayFast.packedGroup 6 0xb7403b83bd237a39dc06391670be20fc45a1801d050a07143308133205e320c9d9848e826704cc5c481b10aa651ec990407980f2058e0268081011a1344a6340a3acfa01e4b3e8163237a39dc06380a3181e08dc143911e814759f42f480a301f5058e1de81ab0346469492685e90506511c8328d6480f306a403c416184ea28e42ae41558d560bb47cb8a5c826f17a41fe4117830210ea081c6ff17cd03961b38b1281c30d841b28b52817b28fc1b189e48143040c07040598142099c02c81a9017a0034910816301ca148c9af80f30aa5039607281171afa108c6bf4117884e10ac74c40e59d2235ec21e8e92814302840d480bd00b248840b180e50207040c21684251af9040e748843f1af503960d480bd00b248840b181171fe102860d480bd00b248840b18e951d362cac2118d81022e3a7202cc30702ca0164133825b0142488407284bd237239147fe87030dc2515c2cc40e5817a016413380a11f960c24081841d01ca53aca71959107f9039602c82670142545c07292211f960554250916d026e03f42cc415580b2099c05e80a10206059412d95171f96052c114815502ce05840b783b91e7105be13380a102e2108c0b7417187723cca0b7c26707723cf20b3ceeb1de6108c77c416182c23d7c7b88f831ef600341a785ff05b2151c5ee416182ea05820aaced11d96108c7604103822e0162072c1a902a902867e58267060e0c3c05e81650612039202cc3b9029605c402c80a102ce05d4081819882cf01640b884b9012202f40b7843d08563cba02cc1710972024405e816700b205be006816f063d059e0b88091097205cc0a581752096040e3b690790972024405e800d02ce148c41b826304ba040c5dc82f103bd05ce05e8db5001a059c80985231ba220dc79d825d069e366a0b8c307061e063c47940e5897206a447995030112062c0cf816900ce03948b6883282c712e40b1416f8a46059e880935e82cb013425a8163831e3ff20b0cbb920b6412a0aec5550b310556087816880eb01d45444153835602520a6c64d029a190c6598a88829b29843218af4828f01043c6938f061207bc0f584368287196492c4141835205ea090c23529a1009e2e28289004e530c459407d8b8a4cfc1448237170601f4b3d41039126362421e84231b0d02e62b980b881ff013423383a081f707a400e40e19656360206ac00d0e11034621d8fbb182903360dc801f03f5030e8848388817316ec3408fa501c21fec3fe88170fc24c9c35a9384816b43043c791ec815f1bcc1cc8800815701042e2807d1ace117c5c982830052531a04fc5e10f5901ee22f807b0592511c0c1409787020cc202ccdb3084636d2017c2930286522a016cd57005e109c52d402989621aca006c01f001a00a444188f8805723744784029820600a40e38103001a00a4024941500961e34442967d115621ec444802b26de095406a840f210e5a549128b14805759f4025878d11122214455887b11963364015840f210e06543ad402b910a033444b4029801a00a4471400d803e040c006809f005a025c38285c30156016405c8097013e00b4006802b015e412405a908f075606a42e182c503f205bc0f48fc90bd226b407288552b2502d65bb830d007902be04f802d001a00ac04b80ab0aa60164265870506ba03ec07f80af06a6449c0a88593053902be0d4870516ee56e4057966301860fdc05a83cb079a14ca061c151003a283c2058461093102d62f48c8108d24b1cad440af98ea1c1405a816b05763384057829710522a4a05ac2c72216449c15a92b480b303ec03081b1035201e438280ff016a2ddc8d2961703f20eac0c885e900b102d60308305061a56e429f807728f6051c05a40b98bd6460c6f88355178102d611e8a948157027c04b85c3005a003401581a901e6538c80a956f2092058ca9c95370a06054204bc09f005a0034015866101a2154c0d48079099606a43309583012e412401e80b502de05ac933852116ee07e407286f10311025e33081a9088201e6ab381c3015500e62c28924805f0534738814d1c0e390a016c103005a003404f802f007201966408150807300bc006809f0172170c382802d005631d42a984cb23ba38cc01c8f190bd618cc06194dd2cbe01948248113007a3f2c704808505820a644d684af13920bec17389a7136620fc1c1406581721c14016809f0aa6170c0178c75001a00ac8ee8e3300723c6426585eb0186597ca6e80ff00f24dbc0908193035a01943259573012e050427781ec8283132c2cc83bd04da05746ec8f4d08663de204bc4cb100e025cad58e5d1cfa38ac8eb81531361030e07f8705043a0d5430882570c2e439c0908599035a4a144bb40398e0a0f2401c85e90e8900e626592b9011e2d0c4038e5d1d92374419e824513dd00be04f80b90e0a00b4006802b0aa603ec07c802f03d2560c194821b06be2d0c1dd8120805f003404f80b90b8600b401580fb01f21c142fa801d0782559c1f888c50abe0504a6e965f04be00bc15c95af036218c2017c5990aa631d48e5803d007205840178e628073166401c8209005f39fc6ec8f4d1e1e3bdc01780c3047206d20a0c02d0172027c2a985c3005631d407d801d07e2559c462870506aa185c12b90e70b3205540a08161a27e0d9c0aec2e7149a161c52c41558b3200e40a0cdd91e9a))) (q (ReplayFast.packedGroup 6 0x412984cb000a00ce2a7894e800b023c0f780052ae62c04016825d005f421c0e894e71e022e8432c8551098a3dea016c6fb04ba421a002cb8502d90006010817f0392023c0f78b0104a6007c01a94c9000255cc54690870df601ea000d4c9006a007c010817f0392023c0f78b0103ca094c0288037000200ec130826504ae0efc8c18ff5005a00cc0c3802f0bd606442e1818b000900be02890e31ff6449c781802f0aca44e41168708805b05fc8c18051299200d4580801f0dc61b9c81f85eb21c619043168005974e539c0544001803e00840bf808f039207bc0f28051005a00dc58084cb04a601aca648035041608fc2a980fd0a4e028403f8005207e196409b800129ce2bec054c6c9210d01fe11c807e814300cc8b3851e805b4d5c054948a800b03f429485230a4e044432780a1046203648938f0302ee40fc002802d1fd101fe0f281ef057a0a841c586e70bd6148c0da93a4806f044c01083bb02fe072404781ef2992132c00f8b0104a604542208259026e0a34170834f00f500ceab58870804305fcb3e82530392007c12a80370df60d8c5b3854f09921c3c428885710b2214c3f48735101e00840398035205a16d42c28177169622640198a8b213e02ac1ee92e7041100ce2da86ed0d1a1b0435e82cf014e1a54b01807f0c6a1dbc104819907360882010c253003e00dc37d836316ce153c38788570e6a0954264817f0b8a072404784cb03de1f2c35e869522ea008492c814304ca096409b8b7523521d5c121803316962a2c5a083c50736064a010c17f04a6007c01b86fb06c62d9c2a7870f10ae1cd412a84c90392023c0f787cb0d7a1a548ba86c103ca132c42c880f0f9a59f41058f9904ba40b42da817701fe059c1ee83f30bd235642238d3707fe07ec010962c82cf534c36440ff8e1e214c37690870442352c10485e901fd00de365801f039205fc1298175006e023c0f7896d00f72ebc5d08b1d153e0e5c297403782fe05d412a8253039201ec02081ef213e1e3414380ab0612379ca2c83dd041209a44288857006e1fa43e692e702ce111a03dc175006a05fc12a801f0b8a094c0e48baf163a2a7c1cb868d05d20f7403d8abb085e539c39b417582fe59f40e48073039205fc00f8253099617140ca81ef04ba25b458e8a9f17a22e8412d8175170a01ac4ac80531c5634d42a881d084bb2e14493425b970a246a12ac01f28b5094e00f865128b5072600f81c882ff094c0bf944e84a705fc289425184164fa453a405f80be29a2127c1a3277505361cb801f13dd0116022847e80f301e40a6421589961bcc6a6821516cd016e020878d00b634820fcc1f90b9642a2125ccdb29a5092609c816f080223ca118c653254208c2123c32d04ed01f6013807c848b0374a1742439a7a353c2ff8d40829f1c4c15441338266053a11fca1f052908f60f2820d04d108e613183be8293052488a4233841629d2118ce571ad610fc72c4133826617e42fb8ee6845f0224046859e845b4c9431584bd0f8906d6a0181b4844b143cab78aa084431c4c88941678992059a10ec3f30319086e27290c48213042454641fb83f6129a10bc1fb0e5101fe0fd807e814b07ec82140298a421aac01484b1014a42aa0b0c5750f521fdc095816122a1082e00f820a842b132474142139d5e2132105c00d04160d841b38be6841708a40e48b7e84130824678405783de015a104c01f16be0034a544207a7e211aa072c3d107b218c2070c00d171a2cb41b08a10817b039407080bc81cb003407289f884072cfc4a18053151104be22c812f0ced01f603e852483ff1a0418d41fb803e226c00688f706c622920fcc2890f8d07ae0f5848a83ef012c026808b011a48c20fad67d01f6209c00e41f387920fe20f6c01d29863af20f5c04d05b5079e7208b7c83c7236cad580772931077e3808cd682cb08bc995816480230044b0941db83b2081a0e9c3991f210746843800d21e5004600b8011240e42ea072c00d01ca2eea0d0c01f034106de37781b680fb59f403e4187aad6061a02fc61b00bd025e0698096807f173401f41c9801a134a0d7c581035d06ae2b981aa834f0cb40d340c98ae24482054c0c90151063e37b818e838f232c8d6415b9196056a0e1c1e1120100263538008836f1a0c85941b5a47211a20d7c6931d4906ae3429384834f173c30a41a185f629c20cfc1ef00ee023a0b8c6f3072e1a3442f407d82e201f20cec9711331066e2dd88ba832b45ec04741938af21a1a0c8c5f30bd6171c96f418f8dfa335a0c6c5c70be1062e00b89ca8313255c1b08914830f44241c34183926600720c0c2bf050a00720bec01f16fd05ee83795ce82eb2e842638be482e7072c54741718b8a02ec0f4967f08ce00720b7c281075a0e2a0b3c00d174a007c5a28363192505960b281671bc2090476b4167849e090c6c741659e5636c41248eb482c7168c2d5951c82071bdc081414f9de63e0c2ff8f5e82673bd42fd8f6081f348142cc40c78aaa11c2054c34301f1028e2aa928c80bf45647ce4035801a007c0d7805f06c600d203cc00d0152258a022c00d015100d65d7857717a1003e01a8045001d01de03c80770bd2511c6b284ab2742018403b8163237a39dc06380fb0eba01e42f494471cee35942559711249a13440c483be80ef01e40b180a3029e018460791a51cd6) (q (ReplayFast.packedGroup 6 0x1dc99f829904e61aac06a878d0645035699f86ab04e60a6403b804b064607bc18480ec8067008c80980d50dc655ac37081a7056a00cc28394d2804701dc99f80230dc655ac36f86e3026e0a340f181512ba617ac3308849036206541f1818683c70a34265813707ba3fec64081b10e0609cc3558f031ee601962258194804701dc03282fb05324cfc01191bf282a0eac0f1837116ed078e1938077051a132c2e1917902124cfc09b81e325662fe410e8194804701dc14684cb05f60a64020933f026e078c0a581a905de0c7c1ee8f03064a4e0c95c803d032a112c1598ec31ede3a5c6e6817700460904833431f851a132c0208137032a061c22583e31e8e0c7c3b082e4864b449c87185e917010bee03b933f0bea09cc35582fb0647132c146832285f74cfc2fa8273026e170403b82fb03c61e349c78275009e0a34335882d032a1f8c95243238bea19840d08f82864313140cc41b1832a112c0d587db0fee06c40c6818715be064218fc44b0d863d1c17284b701c90ace31981ab0fc6210c3608198843b112c13a8123070a21b41718e5b08960acc19f8ec281db0afc14280ed043a2a8218ec13905c20364104804d07ae07b2170c13905c10c6e105829483bb0244043808d03b9045613f867882270454089423f86c207ea0bec17d00a608fa18cc1210d1a0662067c0cf0dd50c3608480dd02e90c2e2dd88bb1f22192402242498c9206620d8c1b11f2a0922016c1df005a05fc399830789ba0642182c12305b90c0e05582dc8603495c0e442ff8156142a0d0c63d0c8a068217ec18d0b0e064217dc56f0ae608b217bc2d9076e0b7402b80172c350bc6055805685db0b6417040b989b202e2174c55509e50b9e2aa859c85cb155423642e38aaa11ba104c56704110b862b4820885bb15ac10442db88ae082216cc45f04110b5e2328208827b04f410442d388ce0822168c45b04110b362ca82088597165c104413f827e082209cc13904110b262778208858f13c4104427b89d208220fcd10303f101ceb3e8072844717441ac407dacfa01f2103c4ab040d005600a827a82f7440c0bd405f80be088a10dc3f3043505262e28148858b139484541258ade0492160d697128d0af6a6c8762857755ac4594027acfa009a15bc6330c925674000409f8b7607643508317013d0ad65a78508856715cc362409b9786026a157c4cb051a19246a542038de6080c69942ad846e0f7446042698cb612847b54239831a15ec0ba411d8a12143c08e826882ff0c5c18a817e846708cc0ec823885530cbc1da42a5841607ea107c4e10aa24d1a0cfc20f06c2067a0adc20b02b509ee00d9310849704dc1f2827b0412138c09c824a854737f476d81808003000468b402f800200ba016c00100590536000814c854300044ae405b8002016a101c0010405038600080e0831300040c441df8002077a0f1c00103c50676000819c80eb000403a4299800234820acc00102b10a5e00082cc8057000401542958002282a012c00100490a4e000836a808f000402340438002010a148c0012ae90a360008806851700041d4428380021e9a140c001068d03ae00080ea84f300048414277800252ca139c0010ebd09b600082e484cf000446e4265800254c2131c0010515098600090b484bf000446d425d800222da12dc001112d0966000886e84af00044464255800223c2129c00111f1093600088f4849300046694243800232fa11fc001173d08e60008abe8467000459f4231800231ba116c00118a9089600089b0844300044e2420f8002295a0fdc00114e9079e0008acc83a3000458341c980022bb20dac001111d06c60008d00833f00045e74199800234a20cac00118e5064e0008c268323000466b418d800234120c5c00117cd061e0008cac82ff00045c6417d80022a720bac001139105ce0008ad682db00044ed41678002255a0adc0011465050e00095aa826f0004693412180022c2a08ac6f30ece1fac3cb85a102e6508a089c001041e345a084c00116fd03fe126827081fb102422a957a81b70fc40c640d9a7ea0822055c4e3041102a68248fcb213102863848618811f1d041044001801a000203fd18d041101eead090e880af1594104403ba60e082201bc5fd130500ce7cc8224805f00cc68b9475005d00ce388803500ee2724694868122f22dfc057882b00b608ca017c17d195a00bc06b80dd27a22722017c6830e2200d46568d05005e206c40c87ef1cf613ec7d4820909aa335c93d80af13920184127824922dd00be656935b1a5100b65b38943165a57345a94021836212b49f24005935a2282000c2530392007c0bf8021178e0004016802f000a00d4a79803703ce421c37d8032806f0d8c019868117c900ce84386cd29ce2ebc90b85c307ba2aea002c01f004253cc000817f03920ac4a7383f5003e00bc129800506c62df406d8b74800b0084000817f03920ac4a73805707ea007c0178253005a2f1ca749087000a2f340908954800b539c06d8004805f05fc000802f039100b6016802f8a76056ca64402d821201040cf878d04ea00bc0168b7d07322502017cb7906c624c2016c5a5000b25845ef40018042072400f817f011e07bc00280510d92007c0bf81c90042023c000800503de014449384cb16022f1c1298033011e07bc016802e800b007c0e4802102fe) (ReplayFast.packedGroup 6 0x4b7c7818fdd00d606d402480812cfa097412c8255099e0b7409b8053098a112c713400b8016000c00580c5001a138489283f3002659f400e94c30c760a3c31f805f041a00c2009c00b00c6031409b80130b92459c024804a8027002c89283f30202043c2a88063018a138400980492986457c31f85350a6e216c2358207096e09cc1468f611bae10ac7be4013826e002c89283f3021e154403180c509c2012c0098c4b03da14d429b806b00760b8c090819502ea112c0298e291abe10ac710404b8e2244941f984e123be3c0c025825d04b20b74225805d087206d202ec05d0de60862031c0c51196459c8bd400b801a21c406284e1224a0fd41f9801d0016404c0878063011601ac31f82991f7e19840d082730d5638ec0b282948117560c78e866080c7002c89283f5068a404c9dc8239018a0fcc0318439021207d402082750de6050c00c4063801644941fa834520264ee489a8239001a21c4062916709c20a0c031808717f218fc29a85210076028c8ba808a80c744941fa828300160d14809806b277208e4087827907ba018c07f826f05e618cc35c828d0406217c8d087e3046207440d7822080c70fd480991350202003443880c522ce0fcc00e81bf0422083401880950d562fe429a853700760b8c35c84be8017138489283f5001a21c406283f3003a1b8c80980630015022e0ac802384e60092005d12507ea0a3435c8507001a21c407783f3018a459c80993b90472043c00e81c1038a043403582030116024c043878300160c441df400b850609bc319865904f200c4139800b0032008c71882a71d99022e89283f50d7200344388101202601ac087810d011602fc7fe82a481174494006887107e603148b38101021e00740e081c5012a022c8ad811520de559407f8fbe8117449408096a30dc613847b682dd05ce1384696859b0113082c03cd5ed03f5005e00b832d1ff206e46c9962880df2a3400186c880cf1b54090819903b60422032c4d50156161c2b78bb480330a6400c813680c30c04116401984e6041a001c00d00324724001405da322096a00cd0130031016611f818a80ab13849a44051839213240e8404d803e198c265807903fa3b2a021c54322e10066001818d026a048c019801f26de00d400d805100321c4c0268319024206640c38171072e13643ff806f0aba0bf422481a9218619f41478385238621241df829905e618f426491a08067007c08440198272010a001d4150036014402a824700861c4c0268003010e00640d4816924be002414c8227020600cc1c4838d0772016407982ef2b3600d486180fd07e2128432d83dd00020334075826b1cda188c0a6816c80b3006c0288009009a1c2417790c3003a2fb41e6812e8067002414c87130036013437483130dc61b9ca6181dd025e0bac1ee83f107de128400080eb0b7234b4131891c8033021c00d805108b2118c92f83bb0cad000ea0a801b00a20154021804d006605ac02c91a30006020c02e80ad116a00642e883d107960a74030851f0215018600d804d00a20154019816b00b2468c001804300ba22d41e883d701060b9c05881690dc60efc6968af08007091c001806701860cbc0f540598036013402880550066010c03082e7075e084c02c83be80c3006c0288055009a00cc0b4816b048e010c03080b3016202b403280891f32155c06582e9079a0f4c2a9829c8113006c028805524620dfc02682ef17da430c3a686770c1a18848f5827103f5019600d804d00a20154019816b02d2018405883be80c3006c026805100aa010c04a80670186530c16284d1021e122c080811107e23e8417e8c751ec63de42138dd8809b07dc02840438086013404080890116023447982e08087006c028805500860b5c17082dd097a275202ad5dd071a0e2c373966a8087006c028802f048e00cc0b480c5003900ce0d18152805f0b2416982dc8047074413688d6803700cc030802f04a6006c0b7840100460154055804280ab05bc20082dd04120b5425a816b22124f641c5402384f6008c104403380c200bc0ca83210332011c0c6801b00021bbc3898033026e16ec22594150316007c084831500aa404c0c3829309b221a40d587df102e1facaef931280ab0bf40c881df00a900ce0308033051207e41c54061806604c4030828924ce05ea030c139024600bc0ca8199031a006c000813700c2404c0324061832a061c14980b8805f0184b41802f026d00ce0648139006606540d48e768067032409c82990036000423981990642035409b8273006609f4224830305250326064813701ab006c0008061032a1a3c14c825303320c8425080d5107620548ec81cb0745035614482a90d7a1a5460b40618512018492683b90579032600d86650192065413986ab005e0a648098145052209a2064c01b089600ca032c24b032100ce3328001053216e40cc832104e612843ac401b803604e418e816f0802008c1178033096a0b7416482c703d900ce18e813902de1004011822f012a030c884824f0dd21b9c197832d07160ae416e8f030be1008e16582cd11e5006e03b828d00ee4cfc09b806500360574809933f00ee161409b8195030e0f8c06491550355006e99f813700ee008c8098033001a035402084cb051a0bf40ca844b1ede0b9417180ed0126006c10f80e481db12dc17240d58046)))) (q (q (ReplayFast.packedGroup 6 0x4dc0c3830d00a900d600d823907221c540cc8027010a061a011c01b0666079c03a8fa902e5006e011801b03260a940118035001a050201ac6f30046066400d8279054a0e4401a8027266e20ac01b8001108a1ea4184822905361924045828b07fa0a3426591a10352073c7c88e8d014e1e0411d83be806f00d40cc802700ee07bc020805b053204dc11b807923362ad2011c2a5006e008c0c34037810e0662011c18d00de1bcc01a800306662a3401b80230cb2170c013827910be203c3f785490b5a161408980d72bda486c0f2800d0bd60f7497392ab01b2064496f8331299d008e0138022806f022418b80350de60664013833300062a3413c885f101e1f3c037822902960634264818700aa152406f80370b5a16d40e5817720ce456c11b863307ba111a01bc0350de6009c1998003151a09e4392879d01121d1c06f806f001a217c40787ef0452052c2a485b50b5a05dc8338585031600dc8ad911528de02d41ee8f0325ce036201bc6f3004e217c3e78845033218cc32c88d7088a111c14c84f7006d0226001819280df0ccc03780030112022e0cc8279000200d401386f31002206432485e307ce061a044c003000207640cc81e704f20ccc0378027006a0724042c54911fd020e16c82ed05ba1b9417540818daa015c0fd81750a7a04b202bc279005f00f40c84027833251d43458195010a1a240008681026e17141338081004e0b648ba867d005e020c00e82c701a6015c37584bd01f21c0c3a640278d1200043408137010a009c0c981870d1200043408137010a099c8a6810900ee1c7c26c817502c20912043c4c9031902163468120810317140a881e9050e0202041c3f106ea036a017c02f05ba0b1c00e407d8b8a0b6411b82f709220ae4860407b8b220b7203cc28d0c7a235a033c4cb051a101471140398472217c40780d70071018e1238f988073018c11c885f0fc6035c05582ff0a1e14ec1ee828d24aa11ec0ab8449044a00e402b4063898e1f64092806280bb171403e805d017500867e9848b0042132a02cc01b02e900fe01f813d0106024406186e9075e0e2c144813704ea03c4084832d0dce04ec00d823905ba112478185f1000201249ae403f9fbe042401f800d05120afc1848058807f0424006803e80bf06440c380291f5100fe379801b02ea0e6411c818b00be00fc044800080c702aca32403f803608e40ba8199026e1a0413080af103216ec10581fb0612070c324932707ba0f941f38195030e0afc70080ab00f60474aeb803f1a6d017e0cc813703fe208434082990032080413a960103f5017616994c2807b000c01e819880ab1bcc3b387970682072c156404d8a9239ea01ec00d0472013401986f306661b24090868d0ece1e5c105803d0016061c0ba824d0316063418a8341039607640eb81cd000201e414c863d28ea13248eb85a10f7e235c8148177032e0f7c26d869d0d36085a026c03d006604840c68711026e1b4c38b871306661b2411c800b030e05d4a3a84c909f640a43f685850fc2023c0ca83e3035d00f6019800b066600a61868186802b0c540c54011826e09840cd400b801600041249125002200f400a81e104560f7406b8309003e04242a890130472072c00580012d36481c02e85e3103a1e7402694a51fb100562a884e10a160044005801f0fba0de401e86630212154480980011a6e06f40dd81b9110e015406883dd002a04dc33c8029022d015600f80a8807b007c00580eb0022072c00084e100de404c11c90d70e060a642dc82df1e2e019a00ac23900923e42008c03d051a13040089241202608e400f810900160004892822b262206341ee8085099204dc0e982208023007c01e800b000200540289013224a08e41ee81290022098200acb6709922df2008c00b01d61544809803d09820a34892801523020044920906b00be060a01ec01f00c6404c01e91250912120c89283dd045608e40058001244a4c4402a82c3010a0a1409b93b91f2101569129311224a0f7411582390016000403780eb1f2204dc835867d051e0152031c4cb007b002c01e801f0aa2449400883dd2026005411c822b0002018c9249311010a04dc7c893b929860a141c383b903010216924828720d6020616184870cf9018e01e800b003e08ac8098239224a0f74000806f1f2204dc920906b26221544008801501d6017e02a800d29860b0431d8fe102a9015611c800100de09e47ec8055000100f6892801f20260174026803c80bb002c140404d821201261cc8174807b0124005803d0cb60174107403da02608e41ee800b00023e4409b961321c21bbc0068585007a1c4c7ec88d50c461b5c14c814f16760cc4080967b0cc6011417382330452468446b849524aa0274155829f059e095c09380a4807b002c87096310aa2404c00682cb059a08ac01e802f226a14d4086967b2682013404b8ffe80bb002c0f940558212012e0ec81208093002c2a8822b224a3dec0f98f5f0856038a01ec00b00a9004e0be8166801715448c0800b01d244941f9801304a603ea009c4e10016404c11a80e9224a0fcc00985e70bd203d40359293212e012401e8085010e18fc52e86b3053209cc0d0831b1c75012600591250bd203d42709013046a03a41f98013252601ac2a8863f0532068418d8d631c6a10f42158e2f1f763892009c1e503de) (q (ReplayFast.packedGroup 6 0x2aaa012c005000608e40e580171fba3e6401280e92311009609b86f3000a000412f85bb0ece51fc5da4023800a4894a618137000608e400580c70f8a00fc01d81cb027a04fc15180fb1d424914000401b8b960a2415d81f12985004e00f8109000601240118019001e172c05d8449000a000c00f81090de608e40058199004a0644009801f00320424006800500161bcc01181f7001e172c05d95cf033200940c58315031a11240c88065032a0b4c00d94c300ba181c1578000804b1a2c0ca4023803e0064084800d026e09840a18023003b007c00c801d0211008e3798003047221143fb80050016094c0c8818d0332065400a801b05fa342200dc00304721bcc392879d000a00e40114019800608e400f800500161b2400c86e1004a0a0c017802d026e098442f87e3032206340cc8195024205d438580530892112c16e80390246006a016c025051a00bc0128003001e00b403584cb032a06641528659222a0f740c68033824205d40298d35228900b6012802c80630184112402f803e0562012c18d000a006436f86e1000608e4006800f003e002c0848191033204840c5854309920adc0128001056208fa012c005001602dc97280308033007c00186c90472003c002800b054a00640128001005e06340848191033204840ec8543099219249729213006304dc40580090b5a0bf4013402f804a00b60018029800208e400f810903320654090832102ea0764029864907ca496a012c00f054a00142e18659004a0794acb82531f32530c3754025854a57b40074019800a0a0c15880ea80270bf4036400f80261aac1398019001e00a200ec39900b1003e00980190286003c13986ab000a0a640018239054a04dc388801f042a00340a386c900f2066200cc00f002609cc35580050016000c152801907ea232c8d7899f090a07bc0a280e9003a01c416882fd02ba0a5c7b44019801e004c1398003047204dc38882a50532007c00093d504be128400c81090612441c0578058803308e438886c9248a011407b805111ad003e1528299002604dc388801f000a002c0c786ab04e60094239802f00024f5412f84a10cb60034384800f028203cc0848e6902fe0cf40af8ed709aa2462007c273000a002c14c818f026e170438882392772006442f8811108a188c93c92450ffe20841f48449036600b4300800f0156030403d402f800a002c1fa88cb235e12140f790e901e634dc00680a100e10096002801304e61aac152801f028600bc10a800d028e2a345c28239004900be00982730d5600a6265828d0942196c7c14027801602ac16c80f90051004e00682a5000a004c039800b004e105432d84a1000a002c01882fd02ba00ba018c00500164724041402f852e3d9a014c2d905e1004e0068299002618f40cc4013851a132c002800b004e10541528299003e004c1798309061e0a0c5c280690d92080c11c8035080a019c0148d41234100a60e8823100a60882009c00500161c2414684cb054a009c20a81f7053200a40498091005e06a4019865b04fe051c03580311f2e00d420280671dce004c1a78f2f2df258740674035800a002c0c84033851a132c002800b006500be14684cb000a002c0138415077e00bc019c2971ebd00be3c18093000a002c384865b04fe00c4842837f00c61baa014c28d099600140058027082a07dc14c8029005e0efc86f810500663e5c84281330076196c45a917480670a6408a86790266174c334402f854a00140058027035a069408d811f030a0254017807f07f208f46f380fe80530a94002800b004e07dc01481ad034a061404a802f01560bfc28483f91a6e046411e402f851a132c002800b116a0bf43c7809880530a3426582a5000a002c013841505320efc4e981050052058c7af8405048500a686f80050cb604540a49175210a184a013c0050016174401382230052086c33b874d0942001400584b1097a0a3432d82f105fa3dfa014c0050016077420b4027800a0a941e5802900161174169815d05fa009c84f828d01cd009e1e5800509ca534c014800b08ba0b4c0ae82fd2c120a64035828d1eba009c716402988ba132a013c4050339006e1cd9226800b00cc01a819300360e6402c80048037063400d82390de6009c01787250f3a00dc0068015000a006c199802904a6008a01bc01b04721bcc013802f0ece1fac00d8333005201340c340238682072c01f4005805e001400d82390de60ccc01386c9039200f48cb8022805f001409081870e2204dc36a86d30e261c6c00d8239066607dc0c68029007e072c1a0879b0fde152427d4005800a056c00280350666038414d802f000a0ccc01e80bc805f003426b80050536006c013819f0a7a02049348188800b0a6c02a803d006e072c0ec8001005e061c1308057031a456c29e85530cb2001414b8d42805f006c0ba802f003608e40cc81710fde061c06e8fa9031900be14d802f00a900de0c3801b02ea015414d803d072e006c11c86f30332037401b81710f621fbc3cb800d28460d0418a82a0806f1b541a0879b0fde00dc0c64055832600d60c6801b04721bcc01383910e2a1c943ce831706e60ccc01a818700520484152834103960764000805504ca57b400c403780360ccc02f4035854a00dc01a8000806f1c54379801b0472009c1c88199100220ac18b833300b6) (ReplayFast.packedGroup 4 0x1c7c1ee814b0136021c002800b03be05fc0db85bb264e204c3d4819109be205441d882501561b0435e81210316064c17c82f50d320ddc04f8fb1073e001a009c0050156534c1ee8003003e00445468279001e004c1fa800101d60c2c0048136802700340028b850023000c00f8109002600441c88192802708e4023968300090046001800f000a00440158013002a002412f4015800a02ac03b83f5038e337403e802105a234da009c1950d160662008c00f0022000402082a48023007c08486f3000609e40088195051a0f940cc92550c923f6c105804f03964f1c0fd4011801e001400880098012009a008c01f02121bcc0018279108a209439287af0ece00340bf8005015604dc2dd85e1039607540fd8309057e09d4336819308920c148a84003801a003c00f80050016000c11c80190212004c912801b003a008c00a803f05e2072c54b8fcd2006122c000825f07ba004200ac261026e001437980030472002c0ef80170f72000412f85bb002a0c1c7d64017800a002c17e8261026e000c11c81cb002e0084000825f0022491421a8277086221aa010c005244a002c1fa899f0042086c69b4023800a004c01181791265008e2248005001e000c00c8013244a006c00e8261026e007c08482390016008c16d82fd004a1ee4000935d04ea))) (q (ReplayFast.packedGroup 2 0x1c943ce807f01ae0d040e587b900960002009c0070472000c00f8011151a001413c800d001e0a0c265828d00d6080c392819503321e74084825102fe004c1ee807f005208144ca4013806600c2003c00d002200145c28013000a000c00f8011151a00340078009026e04240cc80050156534c1fa800108e6) (q (ReplayFast.packedGroup 1 0xe00181928003000c13c800d001e007c0028011151a001c11c8013001204dc2b0810902fe00541ee83f50616000200ac239000a00242b082790de6) (ReplayFast.packedGroup 0 0x5001606440018005000206340cc84c90086048c09583e102e9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37809 : (runProg 6 (evenMask 217) (s37809,get4 s37809 0) p37809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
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
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h63 h64 h66 h75 h76 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s37809 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3742,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z926,(R Z5099 u120 120),Z926,Z926⟩,⟨(R u36 Z1770 36),Z5553,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2634,Z6919,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z318 71),(R Z4184 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1051,Z5202,Z1051,Z1051⟩,⟨Z1950,(R Z5761 u112 112),Z1950,Z1950⟩,⟨(R u62 Z2774 62),Z7393,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u76 (R u75 Z526 75) 76),Z4907,(R u76 (R u75 Z526 75) 76),(R u76 (R u75 Z526 75) 76)⟩,⟨(R Z1207 u32 32),(R Z5307 u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2162,(R (R (R Z5850 u112 112) u120 120) u124 124),Z2162,Z2162⟩,⟨(R u57 Z3034 57),Z7638,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z5013,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1485,Z5420,Z1485,Z1485⟩,⟨(R u62 Z2368 62),Z6791,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3517,Z7847,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3786,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u67 67),(R Z5145 u120 120),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u36 Z1822 36),(R (R Z5583 u63 63) u127 127),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2657,Z7016,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z339 7),(R Z4360 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1079,Z5224,Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R (R Z5782 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2849 u63 63),Z7486,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4927,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u121 Z1268 121),Z5331,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2220,(R (R (R Z5868 u63 63) u124 124) u127 127),Z2220,Z2220⟩,⟨(R u62 Z3192 62),Z7724,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u76 Z785 76),Z5032,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1574 u32 32),(R (R Z5463 u63 63) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2453 u127 127),Z6817,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3582⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3830,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z982,(R (R Z5164 u63 63) u127 127),Z982,Z982⟩,⟨(R u36 Z1838 36),Z5726,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u36 Z2674 36),Z7061,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z387,(R (R Z4588 u63 63) u127 127),Z387,Z387⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5267 u63 63) u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2030,(R (R (R Z5801 u63 63) u112 112) u127 127),Z2030,Z2030⟩,⟨(R Z2904 u64 64),Z7550,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z646,(R Z4949 u120 120),Z646,Z646⟩,⟨Z1313,(R (R Z5372 u63 63) u127 127),Z1313,Z1313⟩,⟨Z2245,Z6635,Z2245,Z2245⟩,⟨Z3373,Z7798,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z851 65),(R Z5052 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,Z5484,Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z6860,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3645⟩⟩,⟨⟨⟨Z293,Z3874,Z293,Z293⟩,⟨Z1008,(R Z5181 u124 124),Z1008,Z1008⟩,⟨Z1908,Z5743,Z1908,Z1908⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),Z7165,(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4691 u63 63) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u71 Z1163 71),(R Z5289 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2112 121),(R (R Z5821 u112 112) u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2956 121),Z7605,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z679,Z4974,Z679,Z679⟩,⟨(R u28 Z1396 28),(R Z5398 u112 112),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2336,Z6726,Z2336,Z2336⟩,⟨Z3449,Z7826,Z3449,Z3449⟩⟩,⟨⟨Z891,Z5077,Z891,Z891⟩,⟨Z1720,(R Z5503 u120 120),Z1720,Z1720⟩,⟨Z2585,Z6883,Z2585,Z2585⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3757,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z942,(R Z5108 u112 112),Z942,Z942⟩,⟨Z1802,Z5562,Z1802,Z1802⟩,⟨Z2642,Z6928,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z324 71),Z4240,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1058,(R Z5206 u124 124),Z1058,Z1058⟩,⟨Z1963,(R (R Z5767 u63 63) u127 127),Z1963,Z1963⟩,⟨(R u62 Z2783 62),Z7408,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u75 Z538 75),Z4913,(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R u96 Z1219 96),(R (R (R Z5311 u63 63) u120 120) u127 127),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5855 u124 124),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R Z3069 u124 124) u127 127),Z7671,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R u71 Z745 71),Z5017,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5427,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2406,Z6801,Z2406,Z2406⟩,⟨Z3531,Z7852,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3805,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z970,(R Z5150 u112 112),Z970,Z970⟩,⟨(R u36 Z1826 36),Z5709,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2661,Z7023,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z343 7),Z4392,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1087,Z5230,Z1087,Z1087⟩,⟨(R u7 Z1997 7),(R (R Z5786 u120 120) u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2864,Z7498,Z2864,Z2864⟩⟩,⟨⟨Z605,Z4933,Z605,Z605⟩,⟨(R u121 Z1276 121),Z5336,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u75 Z2225 75),(R (R (R (R Z5872 u63 63) u120 120) u124 124) u127 127),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3320,Z7730,Z3320,Z3320⟩⟩,⟨⟨(R u96 (R u76 Z796 76) 96),(R Z5036 u112 112),(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨(R Z1579 u63 63),Z5469,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2469,Z6832,Z2469,Z2469⟩,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3837,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z986,Z5168,Z986,Z986⟩,⟨Z1871,(R Z5730 u124 124),Z1871,Z1871⟩,⟨(R u36 Z2678 36),Z7074,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4620 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1132 7),Z5273,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2047 36),Z5807,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z2938 57),Z7557,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z651,Z4955,Z651,Z651⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5380 u124 124),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u36 Z2253 36),Z6681,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3384,Z7808,Z3384,Z3384⟩⟩,⟨⟨Z859,(R (R (R Z5056 u63 63) u124 124) u127 127),Z859,Z859⟩,⟨(R u65 Z1689 65),(R Z5489 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),Z6866,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3653⟩⟩,⟨⟨⟨Z297,Z3878,Z297,Z297⟩,⟨(R Z1017 u92 92),(R Z5185 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1919,(R Z5747 u120 120),Z1919,Z1919⟩,⟨Z2740,Z7172,Z2740,Z2740⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4707 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u71 Z1171 71),(R Z5294 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2121 121),(R Z5832 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2963 121),Z7614,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4978 u63 63) u127 127),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),Z5404,(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6740,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3469,Z7831,Z3469,Z3469⟩⟩,⟨⟨Z897,Z5082,Z897,Z897⟩,⟨(R u36 Z1728 36),Z5532,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2602,Z6888,Z2602,Z2602⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z947,(R Z5113 u124 124),Z947,Z947⟩,⟨(R (R Z1813 u67 67) u100 100),(R (R Z5570 u112 112) u124 124),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2646,Z6941,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z331 71),Z4260,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1070,Z5212,Z1070,Z1070⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5771 u112 112) u120 120),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u62 Z2790 62),Z7469,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 (R u75 Z576 75) 76),Z4917,(R u76 (R u75 Z576 75) 76),(R u76 (R u75 Z576 75) 76)⟩,⟨(R Z1231 u120 120),Z5317,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z5859 u63 63) u127 127),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7683,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z751 71),(R Z5022 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u62 Z1507 62),Z5454,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2426 u63 63),Z6806,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3822,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z974,(R Z5154 u120 120),Z974,Z974⟩,⟨(R u36 Z1830 36),(R Z5715 u124 124),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2665,Z7030,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4420 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1101,(R (R Z5234 u63 63) u127 127),Z1101,Z1101⟩,⟨(R u71 Z2013 71),(R Z5793 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2875 u120 120) u127 127),Z7518,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z628,Z4937,Z628,Z628⟩,⟨Z1282,Z5363,Z1282,Z1282⟩,⟨Z2232,Z6047,Z2232,Z2232⟩,⟨Z3326,Z7778,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5040 u112 112) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1584 96),Z5473,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2478 u64 64),Z6838,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3606⟩⟩,⟨⟨⟨Z266,Z3859,Z266,Z266⟩,⟨(R u28 Z990 28),(R Z5173 u112 112),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1895,(R Z5734 u112 112),Z1895,Z1895⟩,⟨(R u36 Z2683 36),Z7093,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R Z4668 u112 112) u124 124),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u7 Z1141 7),(R Z5278 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R Z5813 u63 63) u127 127),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z2942 57),Z7562,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z655,Z4960,Z655,Z655⟩,⟨Z1378,(R Z5387 u120 120),Z1378,Z1378⟩,⟨(R u76 Z2272 76),Z6691,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3390,Z7814,Z3390,Z3390⟩⟩,⟨⟨Z875,Z5063,Z875,Z875⟩,⟨(R u65 Z1698 65),(R (R (R Z5493 u63 63) u112 112) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2550 121),Z6874,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4120 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1021 u92 92),(R (R Z5190 u120 120) u124 124),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1923,(R (R (R Z5751 u63 63) u120 120) u127 127),Z1923,Z1923⟩,⟨Z2758,Z7302,Z2758,Z2758⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4724 u120 120) u124 124),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1177,Z5299,Z1177,Z1177⟩,⟨(R u121 Z2128 121),(R (R (R Z5837 u63 63) u124 124) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7624,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z705,(R Z5005 u112 112),Z705,Z705⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u32 32),(R Z5409 u120 120),(R (R u28 (R Z1420 u12 12) 28) u32 32),(R (R u28 (R Z1420 u12 12) 28) u32 32)⟩,⟨(R u62 Z2354 62),Z6764,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3489,Z7835,Z3489,Z3489⟩⟩,⟨⟨Z905,(R (R Z5087 u63 63) u127 127),Z905,Z905⟩,⟨Z1744,Z5537,Z1744,Z1744⟩,⟨(R (R Z2611 u118 118) u122 122),Z6893,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3780,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z956,Z5140,Z956,Z956⟩,⟨(R Z1817 u67 67),(R (R Z5576 u63 63) u127 127),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2651,Z6978,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4309 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1075,Z5218,Z1075,Z1075⟩,⟨(R u7 Z1984 7),(R (R Z5778 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2828,Z7479,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z583 76),Z4921,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u57 Z1248 57),(R Z5324 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2212 u11 11),(R Z5863 u120 120),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R u62 Z3182 62),Z7708,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5027 u124 124),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u62 Z1519 62),Z5459,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6812,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3568⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3826,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u28 Z978 28),Z5159,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z1834 36),(R Z5722 u120 120),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2669 36),Z7034,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4552 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1108,Z5262,Z1108,Z1108⟩,⟨(R u71 Z2021 71),(R Z5797 u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2888,Z7542,Z2888,Z2888⟩⟩,⟨⟨Z635,Z4944,Z635,Z635⟩,⟨(R u28 Z1299 28),Z5367,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2236,Z6281,Z2236,Z2236⟩,⟨Z3351,Z7789,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5046 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5477,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u57 Z2509 57),Z6854,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3613⟩⟩,⟨⟨⟨Z270,Z3863,Z270,Z270⟩,⟨Z1000,(R (R (R Z5177 u63 63) u112 112) u127 127),Z1000,Z1000⟩,⟨Z1900,Z5739,Z1900,Z1900⟩,⟨Z2696,Z7156,Z2696,Z2696⟩⟩,⟨⟨Z446,(R Z4685 u124 124),Z446,Z446⟩,⟨(R u7 Z1148 7),(R (R Z5284 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),(R Z5817 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2946 57),Z7574,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z664,(R (R Z4965 u63 63) u127 127),Z664,Z664⟩,⟨Z1385,Z5393,Z1385,Z1385⟩,⟨Z2316,Z6716,Z2316,Z2316⟩,⟨Z3443,Z7821,Z3443,Z3443⟩⟩,⟨⟨Z882,(R Z5070 u120 120),Z882,Z882⟩,⟨(R u65 Z1704 65),(R (R Z5498 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2579,Z6878,Z2579,Z2579⟩,Z3670⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4176,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1032,Z5194,Z1032,Z1032⟩,⟨Z1937,Z5757,Z1937,Z1937⟩,⟨(R (R Z2767 u118 118) u125 125),Z7339,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R Z491 u66 66),(R (R (R Z4732 u63 63) u124 124) u127 127),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨Z1198,Z5303,Z1198,Z1198⟩,⟨Z2157,(R (R (R Z5846 u63 63) u112 112) u127 127),Z2157,Z2157⟩,⟨(R u57 Z3021 57),Z7628,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z5009 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1470,(R (R Z5414 u63 63) u127 127),Z1470,Z1470⟩,⟨(R u62 Z2362 62),Z6785,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3503,Z7843,Z3503,Z3503⟩⟩,⟨⟨(R Z914 u66 66),Z5093,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R (R Z1761 u66 66) u100 100),Z5543,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨Z2620,Z6897,Z2620,Z2620⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3750,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z938,(R (R Z5101 u63 63) u127 127),Z938,Z938⟩,⟨(R u36 Z1771 36),(R (R Z5558 u63 63) u127 127),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2635,Z6924,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4188 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1053,Z5203,Z1053,Z1053⟩,⟨Z1951,Z5764,Z1951,Z1951⟩,⟨(R u62 Z2777 62),Z7394,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u76 (R u75 Z529 75) 76),Z4910,(R u76 (R u75 Z529 75) 76),(R u76 (R u75 Z529 75) 76)⟩,⟨Z1209,(R Z5308 u124 124),Z1209,Z1209⟩,⟨Z2164,(R (R (R (R Z5851 u63 63) u112 112) u120 120) u127 127),Z2164,Z2164⟩,⟨(R u121 Z3058 121),Z7639,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z739 71),(R Z5014 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1487,Z5422,Z1487,Z1487⟩,⟨Z2370,Z6793,Z2370,Z2370⟩,⟨Z3519,Z7848,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3789,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z967 u67 67),(R Z5146 u124 124),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u36 Z1823 36),(R (R Z5584 u120 120) u124 124),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2658,Z7017,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4365 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1080,Z5225,Z1080,Z1080⟩,⟨(R u7 Z1993 7),(R Z5783 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2850 u63 63),Z7488,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z599,(R Z4930 u112 112),Z599,Z599⟩,⟨(R u121 Z1270 121),(R Z5333 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u75 Z2222 75),(R (R Z5869 u120 120) u124 124),(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R u62 Z3193 62),Z7725,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u96 Z787 96),(R Z5033 u120 120),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R (R Z1575 u32 32) u63 63),Z5465,(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩,⟨Z2459,Z6824,Z2459,Z2459⟩,Z3583⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3831,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z983,(R Z5165 u112 112),Z983,Z983⟩,⟨(R u36 Z1839 36),Z5727,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2675,Z7063,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z392 1),(R Z4596 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5269,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u36 Z2041 36),Z5803,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z2933 57),Z7552,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z647,(R Z4950 u124 124),Z647,Z647⟩,⟨Z1322,Z5373,Z1322,Z1322⟩,⟨(R u36 Z2247 36),Z6639,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3375,Z7799,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5053 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1663 1),(R Z5485 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),Z6861,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3647⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3875,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1009,(R (R Z5182 u63 63) u127 127),Z1009,Z1009⟩,⟨Z1909,(R Z5744 u120 120),Z1909,Z1909⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),Z7167,(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z4692 u63 63) u127 127),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u71 Z1165 71),(R Z5290 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),(R (R (R Z5822 u63 63) u112 112) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2957 121),Z7607,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z680,Z4975,Z680,Z680⟩,⟨(R u28 Z1398 28),(R (R Z5400 u112 112) u120 120),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2339,Z6729,Z2339,Z2339⟩,⟨Z3452,Z7827,Z3452,Z3452⟩⟩,⟨⟨Z892,Z5078,Z892,Z892⟩,⟨(R u36 Z1723 36),(R (R Z5505 u63 63) u127 127),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2586,Z6885,Z2586,Z2586⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3759,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z943,Z5109,Z943,Z943⟩,⟨Z1803,(R Z5564 u124 124),Z1803,Z1803⟩,⟨Z2643,Z6933,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z325 71),(R Z4244 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1060,(R (R Z5207 u63 63) u127 127),Z1060,Z1060⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5768 u112 112),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u62 Z2786 62),Z7409,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R Z4914 u112 112),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨Z1220,(R (R (R Z5312 u63 63) u124 124) u127 127),Z1220,Z1220⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5856 u63 63) u127 127),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u28 Z3080 28),Z7679,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u71 Z746 71),(R Z5018 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5428 u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2408,Z6802,Z2408,Z2408⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3806,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z971,Z5151,Z971,Z971⟩,⟨(R u36 Z1827 36),(R Z5710 u112 112),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2662,Z7027,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z344 7),Z4408,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1088,Z5231,Z1088,Z1088⟩,⟨(R u71 Z2007 71),(R (R (R Z5787 u63 63) u120 120) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2872 u120 120) u127 127),Z7499,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z609,(R Z4934 u120 120),Z609,Z609⟩,⟨(R u121 Z1277 121),(R Z5337 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2226,Z6015,Z2226,Z2226⟩,⟨Z3321,Z7732,Z3321,Z3321⟩⟩,⟨⟨(R u96 Z798 96),(R Z5037 u112 112),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u96 Z1580 96),(R Z5470 u120 120),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2472,Z6834,Z2472,Z2472⟩,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3840,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z987 28),(R Z5170 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1879,(R (R Z5731 u63 63) u127 127),Z1879,Z1879⟩,⟨(R u36 Z2680 36),Z7075,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4624 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),(R Z5274 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z5808 u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z2939 57),Z7559,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z652,Z4956,Z652,Z652⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5381 u63 63) u127 127),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2254,Z6683,Z2254,Z2254⟩,⟨Z3385,Z7810,Z3385,Z3385⟩⟩,⟨⟨Z864,Z5057,Z864,Z864⟩,⟨(R u65 Z1692 65),(R Z5490 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2544 121),Z6867,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3654⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3879,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1018 u92 92),(R (R Z5186 u63 63) u127 127),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1920,(R Z5748 u124 124),Z1920,Z1920⟩,⟨Z2741,Z7294,Z2741,Z2741⟩⟩,⟨⟨Z472,(R Z4712 u120 120),Z472,Z472⟩,⟨(R u71 Z1172 71),(R (R Z5295 u112 112) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2123 121),(R Z5833 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7616,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5002,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R u28 Z1416 28) u32 32),(R Z5405 u120 120),(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6741,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3470,Z7832,Z3470,Z3470⟩⟩,⟨⟨Z899,Z5083,Z899,Z899⟩,⟨Z1729,Z5534,Z1729,Z1729⟩,⟨(R (R Z2607 u118 118) u122 122),Z6889,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3775,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z948,(R (R Z5114 u63 63) u127 127),Z948,Z948⟩,⟨(R (R Z1814 u67 67) u100 100),(R (R (R Z5571 u63 63) u112 112) u127 127),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2647,Z6942,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z332 71),(R Z4304 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1072,Z5213,Z1072,Z1072⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5772 u112 112) u124 124),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u62 Z2792 62),Z7470,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u76 (R u75 Z577 75) 76),(R Z4918 u120 120),(R u76 (R u75 Z577 75) 76),(R u76 (R u75 Z577 75) 76)⟩,⟨Z1235,Z5318,Z1235,Z1235⟩,⟨Z2189,(R (R Z5860 u120 120) u124 124),Z2189,Z2189⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7684,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z758,Z5023,Z758,Z758⟩,⟨(R u62 Z1509 62),Z5455,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2427 u63 63),Z6807,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z975 28),(R Z5155 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1831 36),(R (R Z5716 u63 63) u127 127),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2666,Z7031,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z364 71),Z4524,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1102,Z5258,Z1102,Z1102⟩,⟨(R u71 Z2016 71),(R Z5794 u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7520,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z629,Z4938,Z629,Z629⟩,⟨Z1288,Z5364,Z1288,Z1288⟩,⟨(R u75 Z2233 75),Z6081,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3327,Z7780,Z3327,Z3327⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5041 u63 63) u112 112) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 Z1585 96),(R Z5474 u112 112),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2479 u64 64),Z6849,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3609⟩⟩,⟨⟨⟨Z267,Z3860,Z267,Z267⟩,⟨Z993,(R Z5174 u112 112),Z993,Z993⟩,⟨Z1897,(R (R Z5735 u112 112) u120 120),Z1897,Z1897⟩,⟨Z2684,Z7104,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4672 u63 63) u112 112) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1143 7),Z5279,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R Z5814 u120 120) u124 124),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z2943 57),Z7563,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z657,Z4962,Z657,Z657⟩,⟨(R u75 Z1379 75),(R Z5388 u124 124),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z6695,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3413,Z7815,Z3413,Z3413⟩⟩,⟨⟨Z877,Z5064,Z877,Z877⟩,⟨(R u65 Z1700 65),Z5494,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2551 121),Z6875,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4125,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1022 u92 92),(R (R (R Z5191 u63 63) u120 120) u127 127),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1924,(R (R (R Z5752 u63 63) u124 124) u127 127),Z1924,Z1924⟩,⟨Z2761,Z7303,Z2761,Z2761⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z4728 u63 63) u120 120) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1182,(R Z5300 u120 120),Z1182,Z1182⟩,⟨Z2131,(R (R Z5841 u112 112) u124 124),Z2131,Z2131⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7625,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z707 7),Z5006,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1447,(R Z5410 u124 124),Z1447,Z1447⟩,⟨(R u62 Z2356 62),Z6772,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3498,Z7836,Z3498,Z3498⟩⟩,⟨⟨Z908,Z5088,Z908,Z908⟩,⟨Z1746,(R Z5539 u120 120),Z1746,Z1746⟩,⟨(R (R Z2612 u118 118) u122 122),Z6894,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3782,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,(R Z5141 u112 112),Z958,Z958⟩,⟨(R u36 Z1819 36),(R (R Z5580 u63 63) u127 127),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2652,Z6987,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4311 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1076,(R Z5219 u120 120),Z1076,Z1076⟩,⟨(R u7 Z1986 7),Z5779,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2831,Z7481,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z585 76),Z4922,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u57 Z1250 57),(R Z5325 u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2213 u11 11),(R (R Z5865 u63 63) u127 127),(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R u62 Z3183 62),Z7713,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R (R Z5028 u63 63) u127 127),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨(R u62 Z1520 62),Z5460,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6813,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3569⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3827,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u28 Z979 28),Z5160,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u36 Z1835 36),(R Z5723 u124 124),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2671,Z7036,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z369 71),Z4556,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1114,Z5264,Z1114,Z1114⟩,⟨(R u71 Z2022 71),(R Z5798 u112 112),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2897,Z7543,Z2897,Z2897⟩⟩,⟨⟨Z637,(R Z4945 u112 112),Z637,Z637⟩,⟨(R u28 Z1300 28),Z5369,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2242,Z6395,Z2242,Z2242⟩,⟨Z3353,Z7791,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z845 65),(R Z5048 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5479 u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u57 Z2512 57),Z6856,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3620⟩⟩,⟨⟨⟨Z287,Z3866,Z287,Z287⟩,⟨Z1002,Z5178,Z1002,Z1002⟩,⟨Z1902,(R Z5740 u120 120),Z1902,Z1902⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z7158,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z450,(R Z4687 u124 124),Z450,Z450⟩,⟨(R u7 Z1149 7),(R Z5285 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2093 57),(R Z5818 u112 112),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2947 57),Z7576,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z669,Z4969,Z669,Z669⟩,⟨(R u75 Z1386 75),(R Z5394 u120 120),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2318,Z6723,Z2318,Z2318⟩,⟨Z3445,Z7823,Z3445,Z3445⟩⟩,⟨⟨Z885,(R Z5071 u124 124),Z885,Z885⟩,⟨Z1706,(R Z5500 u120 120),Z1706,Z1706⟩,⟨Z2581,Z6879,Z2581,Z2581⟩,Z3671⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4180 u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1044,Z5197,Z1044,Z1044⟩,⟨Z1945,(R Z5758 u120 120),Z1945,Z1945⟩,⟨(R (R Z2769 u118 118) u125 125),Z7384,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u76 (R u75 Z522 75) 76),Z4904,(R u76 (R u75 Z522 75) 76),(R u76 (R u75 Z522 75) 76)⟩,⟨(R Z1203 u32 32),(R Z5304 u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2159,(R (R Z5847 u112 112) u120 120),Z2159,Z2159⟩,⟨(R u57 Z3022 57),Z7629,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z720 7),(R Z5010 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1471,(R (R Z5415 u120 120) u124 124),Z1471,Z1471⟩,⟨(R u62 Z2364 62),Z6786,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3505,Z7844,Z3505,Z3505⟩⟩,⟨⟨(R Z915 u66 66),(R Z5095 u112 112),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R (R Z1762 u66 66) u100 100),(R Z5544 u112 112),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨Z2623,Z6898,Z2623,Z2623⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3754,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z940,Z5104,Z940,Z940⟩,⟨(R u36 Z1773 36),(R Z5559 u112 112),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2637,Z6925,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z321 71),Z4192,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1054,Z5204,Z1054,Z1054⟩,⟨Z1954,(R Z5765 u120 120),Z1954,Z1954⟩,⟨(R u62 Z2780 62),Z7397,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u75 Z531 75),Z4911,(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u96 Z1210 96),(R (R Z5309 u63 63) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2171,(R (R (R (R Z5852 u63 63) u112 112) u124 124) u127 127),Z2171,Z2171⟩,⟨(R u121 Z3059 121),Z7662,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z740 71),Z5015,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1490,(R Z5424 u112 112),Z1490,Z1490⟩,⟨Z2401,Z6795,Z2401,Z2401⟩,⟨Z3522,Z7849,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3801,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z968 u67 67),(R (R Z5147 u63 63) u127 127),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R u36 Z1824 36),(R (R (R Z5585 u63 63) u120 120) u127 127),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2659,Z7020,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4367 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1081,(R Z5228 u112 112),Z1081,Z1081⟩,⟨(R u7 Z1995 7),(R Z5784 u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2851 u63 63),Z7490,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z602,Z4931,Z602,Z602⟩,⟨(R u121 Z1271 121),Z5334,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,(R (R (R Z5870 u63 63) u120 120) u127 127),Z2223,Z2223⟩,⟨(R (R u62 Z3194 62) u64 64),Z7728,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u96 (R u76 Z790 76) 96),(R Z5034 u124 124),(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z5466 u112 112),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2461,Z6827,Z2461,Z2461⟩,Z3585⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3833,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z984 28),Z5166,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u36 Z1843 36),Z5728,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u36 Z2676 36),Z7064,(R u36 Z2676 36),(R u36 Z2676 36)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4604,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5270 u112 112),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u36 Z2042 36),(R Z5805 u124 124),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z2935 57),Z7553,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z649,(R (R Z4951 u63 63) u127 127),Z649,Z649⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5375 u112 112),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2248,Z6647,Z2248,Z2248⟩,⟨Z3376,Z7801,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5054 u120 120) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1666 1),(R Z5486 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2538 121),Z6864,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3649⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3876,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1012,Z5183,Z1012,Z1012⟩,⟨Z1911,(R Z5745 u124 124),Z1911,Z1911⟩,⟨Z2719,Z7168,Z2719,Z2719⟩⟩,⟨⟨(R u76 Z467 76),(R Z4700 u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u71 Z1167 71),(R (R Z5291 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R (R Z5827 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2961 121),Z7608,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z683,(R Z4976 u120 120),Z683,Z683⟩,⟨(R u28 Z1403 28),(R (R Z5401 u112 112) u124 124),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6732,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3458,Z7828,Z3458,Z3458⟩⟩,⟨⟨Z894,Z5079,Z894,Z894⟩,⟨(R u36 Z1724 36),(R (R (R Z5507 u63 63) u120 120) u127 127),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2590,Z6886,Z2590,Z2590⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3760,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z944,Z5111,Z944,Z944⟩,⟨Z1805,(R (R Z5565 u63 63) u127 127),Z1805,Z1805⟩,⟨Z2644,Z6938,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z326 71),(R Z4245 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1064,Z5208,Z1064,Z1064⟩,⟨(R Z1973 u118 118),(R Z5769 u112 112),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 Z2787 62),Z7463,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u76 (R u75 Z573 75) 76),Z4915,(R u76 (R u75 Z573 75) 76),(R u76 (R u75 Z573 75) 76)⟩,⟨(R u96 Z1222 96),Z5313,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2186 u122 122),(R Z5857 u120 120),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u28 Z3091 28),Z7680,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z5019 u124 124),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5429 u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2423,Z6804,Z2423,Z2423⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3808,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z972 28),Z5152,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1828 36),Z5713,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2663,Z7028,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z361 71),(R Z4415 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1098,(R Z5232 u120 120),Z1098,Z1098⟩,⟨(R u71 Z2010 71),(R (R (R Z5788 u63 63) u124 124) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2873 u120 120) u127 127),Z7500,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z621,(R Z4935 u124 124),Z621,Z621⟩,⟨(R u121 Z1279 121),(R Z5338 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u75 Z2228 75),Z6029,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3323,Z7772,Z3323,Z3323⟩⟩,⟨⟨(R u96 (R u76 Z801 76) 96),(R Z5038 u112 112),(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨(R u96 Z1581 96),(R Z5471 u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2475 u64 64),Z6835,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3854,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z988 28),(R (R Z5171 u63 63) u127 127),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1893,(R Z5732 u112 112),Z1893,Z1893⟩,⟨Z2681,Z7077,Z2681,Z2681⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4644 u124 124),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u7 Z1137 7),(R Z5275 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2078 u100 100) u112 112),(R (R Z5810 u63 63) u127 127),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u57 Z2940 57),Z7560,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z653,Z4957,Z653,Z653⟩,⟨Z1341,(R Z5383 u112 112),Z1341,Z1341⟩,⟨(R u36 Z2256 36),Z6685,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3386,Z7812,Z3386,Z3386⟩⟩,⟨⟨Z869,Z5059,Z869,Z869⟩,⟨(R u65 Z1694 65),(R (R Z5491 u112 112) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),Z6869,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3656⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3881,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1019,(R Z5187 u120 120),Z1019,Z1019⟩,⟨Z1921,(R (R Z5749 u63 63) u127 127),Z1921,Z1921⟩,⟨Z2744,Z7299,Z2744,Z2744⟩⟩,⟨⟨Z473,(R Z4716 u124 124),Z473,Z473⟩,⟨(R u71 Z1174 71),(R (R Z5296 u112 112) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),(R (R Z5834 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7621,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5003,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),(R Z5406 u124 124),(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨(R Z2347 u125 125),Z6743,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3471,Z7833,Z3471,Z3471⟩⟩,⟨⟨Z901,(R Z5085 u120 120),Z901,Z901⟩,⟨Z1732,(R Z5535 u112 112),Z1732,Z1732⟩,⟨(R (R Z2608 u118 118) u122 122),Z6890,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3776,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z950,Z5138,Z950,Z950⟩,⟨(R (R Z1815 u67 67) u100 100),Z5573,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2648,Z6955,Z2648,Z2648⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4307 u124 124),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1073,Z5214,Z1073,Z1073⟩,⟨Z1977,(R (R (R Z5773 u63 63) u112 112) u127 127),Z1977,Z1977⟩,⟨Z2825,Z7472,Z2825,Z2825⟩⟩,⟨⟨(R u76 (R u75 Z579 75) 76),(R Z4919 u124 124),(R u76 (R u75 Z579 75) 76),(R u76 (R u75 Z579 75) 76)⟩,⟨(R u57 Z1239 57),(R Z5320 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,(R (R (R Z5861 u63 63) u120 120) u127 127),Z2194,Z2194⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7687,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z762,Z5025,Z762,Z762⟩,⟨(R u62 Z1510 62),Z5456,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2438,Z6810,Z2438,Z2438⟩,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,(R (R Z5156 u63 63) u127 127),Z976,Z976⟩,⟨(R u36 Z1832 36),Z5717,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2667,Z7032,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z366 71),(R Z4528 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1103,Z5260,Z1103,Z1103⟩,⟨(R u71 Z2018 71),(R (R Z5795 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2884,Z7521,Z2884,Z2884⟩⟩,⟨⟨Z631,Z4941,Z631,Z631⟩,⟨(R u28 Z1290 28),Z5365,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u75 Z2234 75),Z6083,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3335,Z7787,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z823 1),Z5043,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1605 u127 127),Z5475,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2480 u64 64),Z6851,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3610⟩⟩,⟨⟨⟨Z268,Z3861,Z268,Z268⟩,⟨Z997,(R (R Z5175 u112 112) u120 120),Z997,Z997⟩,⟨Z1898,(R (R Z5736 u112 112) u124 124),Z1898,Z1898⟩,⟨(R u36 Z2685 36),Z7148,(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨(R u65 Z431 65),Z4680,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1145 7),Z5281,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R (R (R Z5815 u63 63) u120 120) u127 127),Z2083,Z2083⟩,⟨(R u57 Z2944 57),Z7564,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z658,(R Z4963 u120 120),Z658,Z658⟩,⟨(R u75 Z1381 75),(R (R Z5389 u63 63) u127 127),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2295,Z6713,Z2295,Z2295⟩,⟨Z3415,Z7817,Z3415,Z3415⟩⟩,⟨⟨Z879,Z5068,Z879,Z879⟩,⟨(R u65 Z1701 65),(R Z5496 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,Z6876,Z2560,Z2560⟩,Z3666⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4127,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1023,(R (R (R Z5192 u63 63) u124 124) u127 127),Z1023,Z1023⟩,⟨Z1926,(R Z5754 u112 112),Z1926,Z1926⟩,⟨Z2764,Z7316,Z2764,Z2764⟩⟩,⟨⟨(R u76 Z482 76),(R (R (R Z4729 u63 63) u124 124) u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1186,(R Z5301 u124 124),Z1186,Z1186⟩,⟨Z2136,(R (R (R Z5842 u63 63) u112 112) u127 127),Z2136,Z2136⟩,⟨Z3018,Z7626,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z713 7),Z5007,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1461,(R (R Z5411 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u62 Z2358 62),Z6774,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3500,Z7838,Z3500,Z3500⟩⟩,⟨⟨(R Z911 u66 66),Z5091,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1755,(R Z5540 u124 124),Z1755,Z1755⟩,⟨Z2613,Z6895,Z2613,Z2613⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3783,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z961,Z5142,Z961,Z961⟩,⟨(R u36 Z1820 36),(R Z5581 u120 120),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2655,Z6988,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4312 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1077,(R Z5220 u124 124),Z1077,Z1077⟩,⟨(R u7 Z1987 7),(R Z5780 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2832,Z7484,Z2832,Z2832⟩⟩,⟨⟨(R u76 Z587 76),Z4923,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u57 Z1251 57),(R (R Z5326 u63 63) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2217,(R (R Z5866 u120 120) u124 124),Z2217,Z2217⟩,⟨(R u62 Z3189 62),Z7716,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5029 u112 112),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1553,(R Z5461 u120 120),Z1553,Z1553⟩,⟨(R (R Z2451 u112 112) u127 127),Z6814,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3570⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z3828,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z980,(R Z5162 u120 120),Z980,Z980⟩,⟨(R u36 Z1836 36),(R (R Z5724 u63 63) u127 127),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u36 Z2672 36),Z7055,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4564 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1123 u94 94),(R Z5265 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2023 71),(R (R Z5799 u112 112) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2899 u64 64),Z7547,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z641,Z4947,Z641,Z641⟩,⟨(R u28 Z1302 28),(R Z5370 u120 120),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2243,Z6431,Z2243,Z2243⟩,⟨Z3355,Z7792,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5050 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5480 u63 63) u127 127),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u57 Z2515 57),Z6858,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3642⟩⟩,⟨⟨⟨Z288,Z3868,Z288,Z288⟩,⟨Z1003,Z5179,Z1003,Z1003⟩,⟨Z1903,(R Z5741 u124 124),Z1903,Z1903⟩,⟨(R (R Z2714 u120 120) u124 124),Z7163,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨Z459,(R Z4688 u124 124),Z459,Z459⟩,⟨(R u71 Z1158 71),Z5287,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),(R Z5819 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2948 57),Z7584,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z675,(R Z4972 u112 112),Z675,Z675⟩,⟨(R u75 Z1387 75),(R Z5395 u124 124),(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨Z2320,Z6724,Z2320,Z2320⟩,⟨Z3446,Z7824,Z3446,Z3446⟩⟩,⟨⟨Z887,(R (R Z5072 u63 63) u127 127),Z887,Z887⟩,⟨Z1712,(R Z5501 u124 124),Z1712,Z1712⟩,⟨Z2582,Z6880,Z2582,Z2582⟩,Z3672⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4181 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1046,Z5198,Z1046,Z1046⟩,⟨Z1948,(R Z5759 u124 124),Z1948,Z1948⟩,⟨(R (R Z2770 u118 118) u125 125),Z7388,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u76 (R u75 Z523 75) 76),Z4905,(R u76 (R u75 Z523 75) 76),(R u76 (R u75 Z523 75) 76)⟩,⟨(R Z1204 u32 32),(R Z5305 u124 124),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2160,(R (R Z5848 u112 112) u124 124),Z2160,Z2160⟩,⟨(R u57 Z3032 57),Z7630,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5011 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1472,(R (R (R Z5416 u63 63) u120 120) u127 127),Z1472,Z1472⟩,⟨(R u62 Z2365 62),Z6788,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3506,Z7845,Z3506,Z3506⟩⟩,⟨⟨(R Z916 u66 66),Z5096,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R (R Z1764 u66 66) u100 100),(R Z5549 u124 124),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨Z2625,Z6899,Z2625,Z2625⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3756,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z941,Z5105,Z941,Z941⟩,⟨Z1791,Z5560,Z1791,Z1791⟩,⟨Z2640,Z6927,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z322 71),Z4200,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1056,(R Z5205 u120 120),Z1056,Z1056⟩,⟨Z1957,(R Z5766 u124 124),Z1957,Z1957⟩,⟨(R u62 Z2781 62),Z7407,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u75 Z535 75),Z4912,(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u96 Z1213 96),(R (R Z5310 u120 120) u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2177,(R Z5854 u120 120),Z2177,Z2177⟩,⟨(R u121 Z3060 121),Z7668,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z5016,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5425,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2402,Z6799,Z2402,Z2402⟩,⟨Z3528,Z7851,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3803,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z969 u67 67),Z5148,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u36 Z1825 36),(R (R (R Z5586 u63 63) u124 124) u127 127),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2660,Z7022,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4368 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1082,Z5229,Z1082,Z1082⟩,⟨(R u7 Z1996 7),(R (R Z5785 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2863,Z7497,Z2863,Z2863⟩⟩,⟨⟨Z603,Z4932,Z603,Z603⟩,⟨(R u121 Z1274 121),Z5335,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u75 Z2224 75),(R (R (R Z5871 u63 63) u124 124) u127 127),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3319,Z7729,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5035 u63 63) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1578 u32 32) u63 63),Z5468,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2463,Z6831,Z2463,Z2463⟩,Z3586⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3835,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z985 28),Z5167,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u36 Z1844 36),(R Z5729 u120 120),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2677,Z7069,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z418 65),(R Z4616 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1129,Z5271,Z1129,Z1129⟩,⟨Z2044,(R (R Z5806 u63 63) u127 127),Z2044,Z2044⟩,⟨(R u57 Z2936 57),Z7555,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z650,Z4952,Z650,Z650⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5379 u120 120),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2250 36),Z6675,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3382,Z7803,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5055 u63 63) u120 120) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1672 1),(R (R Z5487 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),Z6865,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3651⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3877,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1015,(R Z5184 u120 120),Z1015,Z1015⟩,⟨Z1914,(R (R Z5746 u63 63) u127 127),Z1914,Z1914⟩,⟨Z2735,Z7170,Z2735,Z2735⟩⟩,⟨⟨(R u76 Z469 76),(R Z4704 u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u71 Z1169 71),(R Z5293 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),(R (R Z5831 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2962 121),Z7613,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z689,(R Z4977 u124 124),Z689,Z689⟩,⟨(R u28 Z1409 28),(R (R (R Z5402 u63 63) u112 112) u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6733,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3467,Z7830,Z3467,Z3467⟩⟩,⟨⟨Z895,(R Z5081 u112 112),Z895,Z895⟩,⟨(R u36 Z1726 36),(R (R (R Z5508 u63 63) u124 124) u127 127),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2596,Z6887,Z2596,Z2596⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z945,(R Z5112 u120 120),Z945,Z945⟩,⟨Z1808,(R Z5566 u112 112),Z1808,Z1808⟩,⟨Z2645,Z6939,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z330 71),(R Z4248 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1067,Z5211,Z1067,Z1067⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5770 u112 112),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u62 Z2789 62),Z7464,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u76 (R u75 Z574 75) 76),Z4916,(R u76 (R u75 Z574 75) 76),(R u76 (R u75 Z574 75) 76)⟩,⟨(R u96 Z1225 96),Z5316,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5858 u124 124),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R Z3092 u64 64),Z7682,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R Z5020 u63 63) u127 127),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R Z1499 u125 125),(R (R Z5430 u63 63) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2425 u63 63),Z6805,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z973,Z5153,Z973,Z973⟩,⟨(R u36 Z1829 36),(R Z5714 u120 120),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2664,Z7029,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z362 71),(R Z4416 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1100,(R Z5233 u124 124),Z1100,Z1100⟩,⟨(R u71 Z2012 71),(R Z5789 u112 112),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2874 u120 120),Z7508,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z625,(R (R Z4936 u63 63) u127 127),Z625,Z625⟩,⟨(R u121 Z1280 121),(R (R Z5339 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u75 Z2230 75),Z6031,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3324,Z7777,Z3324,Z3324⟩⟩,⟨⟨Z811,(R (R Z5039 u112 112) u120 120),Z811,Z811⟩,⟨(R u96 Z1582 96),(R (R Z5472 u63 63) u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2477 u64 64),Z6837,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3596⟩⟩,⟨⟨⟨Z247,Z3858,Z247,Z247⟩,⟨Z989,(R Z5172 u112 112),Z989,Z989⟩,⟨Z1894,(R Z5733 u112 112),Z1894,Z1894⟩,⟨(R u36 Z2682 36),Z7078,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R Z4648 u63 63) u127 127),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u7 Z1139 7),(R (R Z5276 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5812 u124 124),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u57 Z2941 57),Z7561,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z654,(R Z4959 u112 112),Z654,Z654⟩,⟨(R u28 Z1346 28),Z5385,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u36 Z2259 36),Z6687,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3388,Z7813,Z3388,Z3388⟩⟩,⟨⟨Z873,Z5062,Z873,Z873⟩,⟨(R u65 Z1695 65),(R (R Z5492 u112 112) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),Z6872,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3658⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4116 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1020 u92 92),(R (R Z5189 u63 63) u127 127),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1922,(R (R Z5750 u120 120) u124 124),Z1922,Z1922⟩,⟨Z2757,Z7300,Z2757,Z2757⟩⟩,⟨⟨Z476,(R (R Z4720 u63 63) u127 127),Z476,Z476⟩,⟨(R u71 Z1175 71),(R (R (R Z5297 u63 63) u112 112) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),(R (R (R Z5836 u63 63) u120 120) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7623,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5004,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R Z5407 u63 63) u127 127),(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨(R u62 Z2351 62),Z6746,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3472,Z7834,Z3472,Z3472⟩⟩,⟨⟨Z903,(R Z5086 u124 124),Z903,Z903⟩,⟨Z1743,Z5536,Z1743,Z1743⟩,⟨(R Z2610 u122 122),Z6892,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3778,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,Z5139,Z952,Z952⟩,⟨(R (R Z1816 u67 67) u100 100),(R Z5575 u124 124),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2649,Z6956,Z2649,Z2649⟩⟩,⟨⟨Z334,(R Z4308 u124 124),Z334,Z334⟩,⟨Z1074,(R Z5215 u112 112),Z1074,Z1074⟩,⟨(R u7 Z1981 7),(R Z5777 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2826,Z7474,Z2826,Z2826⟩⟩,⟨⟨(R u76 (R u75 Z581 75) 76),(R (R Z4920 u63 63) u127 127),(R u76 (R u75 Z581 75) 76),(R u76 (R u75 Z581 75) 76)⟩,⟨(R u57 Z1242 57),Z5321,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,(R (R (R Z5862 u63 63) u124 124) u127 127),Z2210,Z2210⟩,⟨(R u62 Z3181 62),Z7707,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z773,(R Z5026 u120 120),Z773,Z773⟩,⟨(R u62 Z1518 62),(R Z5457 u112 112),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2440,Z6811,Z2440,Z2440⟩,Z3566⟩⟩,⟨⟨⟨Z141,Z3825,Z141,Z141⟩,⟨Z977,(R Z5158 u112 112),Z977,Z977⟩,⟨(R u36 Z1833 36),Z5719,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2668,Z7033,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z367 71),(R Z4548 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1105,(R Z5261 u112 112),Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R Z5796 u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2885,Z7536,Z2885,Z2885⟩⟩,⟨⟨Z632,Z4942,Z632,Z632⟩,⟨(R u28 Z1291 28),(R Z5366 u112 112),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u75 Z2235 75),Z6151,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3337,Z7788,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z840 65),(R Z5045 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1640 96),Z5476,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2507,Z6852,Z2507,Z2507⟩,Z3611⟩⟩,⟨⟨⟨Z269,Z3862,Z269,Z269⟩,⟨Z999,(R (R Z5176 u112 112) u124 124),Z999,Z999⟩,⟨Z1899,(R (R (R Z5737 u63 63) u112 112) u127 127),Z1899,Z1899⟩,⟨(R u36 Z2686 36),Z7153,(R u36 Z2686 36),(R u36 Z2686 36)⟩⟩,⟨⟨Z440,(R Z4684 u120 120),Z440,Z440⟩,⟨(R u7 Z1146 7),(R Z5283 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),(R (R (R Z5816 u63 63) u124 124) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2945 57),Z7566,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z663,(R Z4964 u124 124),Z663,Z663⟩,⟨(R u75 Z1384 75),(R Z5390 u112 112),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2310,Z6715,Z2310,Z2310⟩,⟨Z3417,Z7819,Z3417,Z3417⟩⟩,⟨⟨Z881,Z5069,Z881,Z881⟩,⟨(R u65 Z1703 65),(R Z5497 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2570,Z6877,Z2570,Z2570⟩,Z3668⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4172,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1028,Z5193,Z1028,Z1028⟩,⟨Z1928,Z5755,Z1928,Z1928⟩,⟨(R (R Z2766 u118 118) u125 125),Z7330,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z485,(R (R (R Z4731 u63 63) u124 124) u127 127),Z485,Z485⟩,⟨Z1195,(R (R Z5302 u63 63) u127 127),Z1195,Z1195⟩,⟨Z2145,(R (R Z5845 u112 112) u124 124),Z2145,Z2145⟩,⟨(R u57 Z3020 57),Z7627,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z714 7),Z5008,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1469,(R Z5412 u120 120),Z1469,Z1469⟩,⟨(R u62 Z2360 62),Z6777,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3501,Z7842,Z3501,Z3501⟩⟩,⟨⟨(R Z913 u66 66),Z5092,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R (R Z1760 u66 66) u100 100),(R (R Z5541 u63 63) u127 127),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨Z2619,Z6896,Z2619,Z2619⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3784,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z964 u67 67),Z5144,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R u36 Z1821 36),(R Z5582 u124 124),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2656,Z7012,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z338 7),Z4329,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1078,(R (R Z5221 u63 63) u127 127),Z1078,Z1078⟩,⟨(R u7 Z1990 7),(R Z5781 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2848,Z7485,Z2848,Z2848⟩⟩,⟨⟨(R u76 Z590 76),Z4926,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u121 Z1265 121),Z5329,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u75 Z2219 75),(R (R (R Z5867 u63 63) u120 120) u127 127),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u62 Z3191 62),Z7723,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z5030,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1565,(R Z5462 u124 124),Z1565,Z1565⟩,⟨(R (R Z2452 u112 112) u127 127),Z6816,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3581⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3829,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z981 28),(R Z5163 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u36 Z1837 36),(R Z5725 u112 112),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2673,Z7060,Z2673,Z2673⟩⟩,⟨⟨Z386,(R Z4584 u124 124),Z386,Z386⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5266 u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2024,(R (R Z5800 u112 112) u124 124),Z2024,Z2024⟩,⟨(R Z2900 u64 64),Z7548,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z644,Z4948,Z644,Z644⟩,⟨Z1305,(R Z5371 u124 124),Z1305,Z1305⟩,⟨(R u36 Z2244 36),Z6623,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3357,Z7796,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z849 65),(R Z5051 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z5481 u112 112),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R u57 Z2516 57),Z6859,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3644⟩⟩,⟨⟨⟨Z289,Z3873,Z289,Z289⟩,⟨Z1006,(R Z5180 u120 120),Z1006,Z1006⟩,⟨Z1905,(R (R Z5742 u63 63) u127 127),Z1905,Z1905⟩,⟨(R (R Z2716 u100 100) u124 124),Z7164,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨Z460,(R (R Z4689 u63 63) u127 127),Z460,Z460⟩,⟨(R u71 Z1161 71),Z5288,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2099 57),(R (R Z5820 u112 112) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2955 121),Z7586,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z677,Z4973,Z677,Z677⟩,⟨(R Z1389 u92 92),(R (R Z5396 u63 63) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2334,Z6725,Z2334,Z2334⟩,⟨Z3447,Z7825,Z3447,Z3447⟩⟩,⟨⟨Z888,Z5074,Z888,Z888⟩,⟨(R u36 Z1714 36),(R (R Z5502 u63 63) u127 127),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2584,Z6881,Z2584,Z2584⟩,Z3674⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4183 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1049,(R Z5201 u112 112),Z1049,Z1049⟩,⟨Z1949,(R (R Z5760 u63 63) u127 127),Z1949,Z1949⟩,⟨(R Z2771 u125 125),Z7392,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u76 (R u75 Z525 75) 76),Z4906,(R u76 (R u75 Z525 75) 76),(R u76 (R u75 Z525 75) 76)⟩,⟨Z1205,(R (R Z5306 u63 63) u127 127),Z1205,Z1205⟩,⟨Z2161,(R (R (R Z5849 u63 63) u112 112) u127 127),Z2161,Z2161⟩,⟨(R u57 Z3033 57),Z7632,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z728 u11 11),Z5012,(R Z728 u11 11),(R Z728 u11 11)⟩,⟨Z1484,(R (R (R Z5417 u63 63) u124 124) u127 127),Z1484,Z1484⟩,⟨(R u62 Z2367 62),Z6789,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3509,Z7846,Z3509,Z3509⟩⟩,⟨⟨Z917,Z5098,Z917,Z917⟩,⟨Z1765,(R (R Z5550 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2632,Z6900,Z2632,Z2632⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37809 ok37809)
