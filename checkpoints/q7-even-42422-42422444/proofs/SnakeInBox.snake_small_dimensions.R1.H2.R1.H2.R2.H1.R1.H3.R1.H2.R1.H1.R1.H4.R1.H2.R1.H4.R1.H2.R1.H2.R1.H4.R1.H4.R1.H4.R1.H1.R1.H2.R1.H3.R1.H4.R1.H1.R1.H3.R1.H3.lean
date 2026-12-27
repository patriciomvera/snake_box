import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s27587 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 918826692289069096) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 128655344107626) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921869) (lf 747685509140365334) (lf 44535388921869) (lf 44535388921869)) (lf 1892521)) (node (node (lf 614411) (lf 98966516727832) (lf 614411) (lf 614411)) (node (lf 129204361732267) (lf 1080981570393604182) (lf 129204361732267) (lf 129204361732267)) (node (lf 6107603027) (lf 7969930296323065118788) (lf 6107603027) (lf 6107603027)) (lf 16174948529)) (node (node (lf 1220629) (lf 8412679151501408124952) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 9150611997831264501844) (lf 1499191) (lf 1499191)) (lf 136904298930391) (lf 2105585)) (node (node (lf 972865490711134344) (lf 981883686088294440) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 14295802051) (lf 134704671227992) (lf 14295802051) (lf 14295802051)) (lf 1585320401457315920) (lf 3440987))) (node (node (node (lf 1335435) (lf 125355869397092) (lf 1335435) (lf 1335435)) (node (lf 125905692598437) (lf 1053962171115716698) (lf 125905692598437) (lf 125905692598437)) (node (lf 8707854109071898132620) (lf 8781587010278994346006) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1630363545428901930)) (node (node (lf 6346382602072256233604) (lf 98967590469656) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 1117021362528911466) (lf 130303739125901) (lf 130303739125901)) (lf 1531272257522515988) (lf 1108019663920054450)) (node (node (lf 117110136348821) (lf 1116985077034582056) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 1103473177297993736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1794139) (lf 3326217)) (node (node (lf 8043618171440365453450) (lf 8855256902879259574312) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 1103500667370799146) (lf 1630279) (lf 1630279)) (lf 9445746396616225063072) (lf 3424615))) (node (node (node (lf 11074084997) (lf 136351522578552) (lf 11074084997) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 1053942380443287606) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198023) (lf 108863463620678) (lf 13893198023) (lf 13893198023)) (lf 16175177957)) (node (node (lf 1695903) (lf 981883685014552600) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 8486466144289054965814) (lf 11745452199) (lf 11745452199)) (lf 52232775720983) (lf 2023639)) (node (node (lf 118208171548823) (lf 125356406440036) (lf 118208171548823) (lf 118208171548823)) (node (lf 102816283967642) (lf 1103473177566429196) (lf 102816283967642) (lf 102816283967642)) (lf 15101305051) (lf 3309861)) (node (node (lf 6375596059) (lf 9150548923247225389096) (lf 6375596059) (lf 6375596059)) (node (lf 1712327) (lf 855765302187819016) (lf 1712327) (lf 1712327)) (lf 55531981545509) (lf 3252619))) (node (node (node (lf 1122313) (lf 1053958870366240852) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 1053954475071193164) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101206735) (lf 972874287676063782) (lf 15101206735) (lf 15101206735)) (lf 16040943823)) (node (node (lf 14027202705) (lf 9150404799263056248856) (lf 14027202705) (lf 14027202705)) (node (lf 1378131176212152338) (lf 1117012566838542426) (lf 1378131176212152338) (lf 1378131176212152338)) (lf 1777753) (lf 17249001711)) (node (node (lf 5972893717) (lf 128655343976554) (lf 5972893717) (lf 5972893717)) (node (lf 15235326147) (lf 1103496267847827476) (lf 15235326147) (lf 15235326147)) (lf 15101321435) (lf 3440973)) (node (node (lf 123705863938201) (lf 128654941454442) (lf 123705863938201) (lf 123705863938201)) (node (lf 113813212455107) (lf 1071953477465128968) (lf 113813212455107) (lf 113813212455107)) (lf 15504007367) (lf 819738704393715736)))) (node (node (node (node (lf 548899) (lf 1008898684836642856) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 963886880033259604) (lf 12013887651) (lf 12013887651)) (node (lf 121510062301387) (lf 972865490509299734) (lf 121510062301387) (lf 121510062301387)) (lf 2040037)) (node (node (lf 1663115) (lf 774711505085333528) (lf 1663115) (lf 1663115)) (node (lf 102816082649251) (lf 1117012566435889242) (lf 102816082649251) (lf 102816082649251)) (node (lf 14295916739) (lf 8781560015069509140550) (lf 14295916739) (lf 14295916739)) (lf 811091)) (node (node (lf 117108257235091) (lf 8634058094784834912280) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642841255) (lf 9150566962934502342742) (lf 105015642841255) (lf 105015642841255)) (lf 136903762043033) (lf 17248952545)) (node (node (lf 87421711769747) (lf 1053941280126353448) (lf 87421711769747) (lf 87421711769747)) (node (lf 125908377182403) (lf 134701986906148) (lf 125908377182403) (lf 125908377182403)) (lf 123710025212065) (lf 3408225))) (node (node (node (lf 1597603) (lf 12483723399) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 1117018063457157220) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436465227) (lf 999887088542007322) (lf 5436465227) (lf 5436465227)) (lf 131407411962027)) (node (node (lf 1187979) (lf 963864888458526744) (lf 1187979) (lf 1187979)) (node (lf 792728653582860428) (lf 1008908583326974006) (lf 792728653582860428) (lf 792728653582860428)) (lf 121510330785941) (lf 2007221)) (node (node (lf 7822230220957885309074) (lf 112161730035788) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120623145) (lf 1103489669972656136) (lf 8120623145) (lf 8120623145)) (lf 1558295504352788506) (lf 3178773)) (node (node (lf 86322065875085) (lf 7822338313941447966760) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504854511622) (lf 134704671359064) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 7181492323) (lf 3441003))) (node (node (node (lf 11074183301) (lf 1053942377423388726) (lf 11074183301) (lf 11074183301)) (node (lf 100617059377319) (lf 117660227895382) (lf 100617059377319) (lf 100617059377319)) (node (lf 16040714439) (lf 130853696176238) (lf 16040714439) (lf 16040714439)) (lf 15906676909)) (node (node (lf 1140957193) (lf 1053941279052611608) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 8855419040162426601526) (lf 16040452263) (lf 16040452263)) (lf 103367511432038939215151126) (lf 16577650871)) (node (node (lf 118209782145171) (lf 136351522717816) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819325103) (lf 1103490769752735756) (lf 12819325103) (lf 12819325103)) (lf 15101305045) (lf 3350935)) (node (node (lf 12819112095) (lf 9150620980841263448104) (lf 12819112095) (lf 12819112095)) (node (lf 1777861) (lf 855766401699463176) (lf 1777861) (lf 1777861)) (lf 195719848296484) (lf 3449251))) (node (node (node (lf 9740061028098481635332) (lf 1008923973335646294) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 92919941079177) (lf 981901279079645268) (lf 92919941079177) (lf 92919941079177)) (node (lf 16174948557) (lf 107764891648068) (lf 16174948557) (lf 16174948557)) (lf 8855513644349823500462)) (node (node (lf 3422724115) (lf 8043699234030272217112) (lf 3422724115) (lf 3422724115)) (node (lf 12148170899) (lf 1117021362931564650) (lf 12148170899) (lf 12148170899)) (lf 66526963769431) (lf 17248936127)) (node (node (lf 84122774184073) (lf 819749701456150568) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161633475) (lf 134701986791446) (lf 14161633475) (lf 14161633475)) (lf 15101321423) (lf 3211601)) (node (node (lf 1008894837821505688) (lf 954863188104085558) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 129206375243971) (lf 7674521151578461880332) (lf 129206375243971) (lf 129206375243971)) (lf 16040911015) (lf 1026904286984699928)))) (node (node (node (node (lf 1204357) (lf 1116985075893731368) (lf 1204357) (lf 1204357)) (node (lf 1315073083908046852) (lf 1080980470345105492) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 130305886871693) (lf 104465417027606) (lf 130305886871693) (lf 130305886871693)) (lf 16712081577)) (node (node (lf 1207006482650996746) (lf 7527028270378879615000) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 8633859947400709554314) (lf 1117015864970772576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430134419) (lf 8191327260602071187536) (lf 14430134419) (lf 14430134419)) (lf 2007251)) (node (node (lf 86321931657349) (lf 8634103130781108699160) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802505322663) (lf 9150639020528540401750) (lf 135802505322663) (lf 135802505322663)) (lf 16711885013) (lf 3260675)) (node (node (lf 120407060603027) (lf 7527091329569755938856) (lf 120407060603027) (lf 120407060603027)) (node (lf 15369674949) (lf 1103496268921569316) (lf 15369674949) (lf 15369674949)) (lf 123709890896033) (lf 3514795))) (node (node (node (lf 2483101701) (lf 116560313245780) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 102266796671030) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5302214727) (lf 972881983452151834) (lf 5302214727) (lf 5302214727)) (lf 1071986469458690218)) (node (node (lf 1695889) (lf 1053936881006100504) (lf 1695889) (lf 1695889)) (node (lf 1062946280693858444) (lf 9150503894947532996662) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 121510330671253) (lf 8121147447)) (node (node (lf 1237015) (lf 136350985846904) (lf 1237015) (lf 1237015)) (node (lf 991257) (lf 1103500665089097736) (lf 991257) (lf 991257)) (lf 122610245066955) (lf 3211543)) (node (node (lf 121506572181645) (lf 8265096200508301541416) (lf 121506572181645) (lf 121506572181645)) (node (lf 14430101703) (lf 1103503967650562116) (lf 14430101703) (lf 14430101703)) (lf 15369789603) (lf 3375473))) (node (node (node (lf 73735) (lf 136351925231736) (lf 73735) (lf 73735)) (node (lf 127005875364007) (lf 126456320917606) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192781) (lf 909834887606386756) (lf 62128917192781) (lf 62128917192781)) (lf 62129856929895)) (node (node (lf 10805715085) (lf 7822239225953552613400) (lf 10805715085) (lf 10805715085)) (node (lf 97318390276241) (lf 9150611981338590085174) (lf 97318390276241) (lf 97318390276241)) (lf 118211661586583) (lf 1153058410315284696)) (node (node (lf 7896026205551489900678) (lf 1008906382558887990) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 860289795624386718) (lf 1103503963892465676) (lf 860289795624386718) (lf 860289795624386718)) (lf 14832803997) (lf 3162439)) (node (node (lf 14966579355) (lf 12483723436) (lf 14966579355) (lf 14966579355)) (node (lf 1712265) (lf 8191029983444245594120) (lf 1712265) (lf 1712265)) (lf 15369543845) (lf 3219847))) (node (node (node (lf 92919001391241) (lf 1117012563415990362) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121808009) (lf 1053958873117704276) (lf 97318121808009) (lf 97318121808009)) (node (lf 132505178579089) (lf 936857585956028486) (lf 132505178579089) (lf 132505178579089)) (lf 202317723713616)) (node (node (lf 12013707411) (lf 7896161310237346398232) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 8265105231896812109908) (lf 12550824099) (lf 12550824099)) (lf 53332287332377) (lf 16577716415)) (node (node (lf 119307280507017) (lf 981879288041783336) (lf 119307280507017) (lf 119307280507017)) (node (lf 55531042021443) (lf 1103472078994309146) (lf 55531042021443) (lf 55531042021443)) (lf 122610245099679) (lf 3391829)) (node (node (lf 1335331) (lf 1026920782142144566) (lf 1335331) (lf 1335331)) (node (lf 129207314768067) (lf 7969930265536739541004) (lf 129207314768067) (lf 129207314768067)) (lf 131407143297191) (lf 12080873611)))) (node (node (node (node (lf 1204359) (lf 100067101958198) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 1053959972092461142) (lf 125905692565667) (lf 125905692565667)) (node (lf 130305886822541) (lf 7453367393773962166294) (lf 130305886822541) (lf 130305886822541)) (lf 1925227)) (node (node (lf 95118293049477) (lf 8486258962213521129496) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292645) (lf 1117018063994028132) (lf 97318390292645) (lf 97318390292645)) (lf 1744981) (lf 2023603)) (node (node (lf 117108257235077) (lf 9150666008041444212760) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220161190) (lf 1103464381204840456) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15101272217) (lf 3211529)) (node (node (lf 120409073868947) (lf 8264961092519480180776) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111747289221) (lf 134701986922534) (lf 117111747289221) (lf 117111747289221)) (lf 8302034753247350751392) (lf 3424613))) (node (node (node (lf 4630683653) (lf 123157383045216) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113757855876) (lf 981884786405228598) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7449731143) (lf 7969930273233320935450) (lf 7449731143) (lf 7449731143)) (lf 16175177963)) (node (node (lf 1302663) (lf 102266662223896) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 8634031089679745056822) (lf 11879702699) (lf 11879702699)) (lf 9003002017000365523092) (lf 2040055)) (node (node (lf 84023517546408279848181766) (lf 116560313417812) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 102816351084699) (lf 1103464381473275916) (lf 102816351084699) (lf 102816351084699)) (lf 999920078253867210) (lf 3522841)) (node (node (lf 990878240020267148) (lf 9150539916047970631720) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14027382981) (lf 1103512764146368586) (lf 14027382981) (lf 14027382981)) (lf 15772442819) (lf 3482023))) (node (node (node (lf 1122439) (lf 963886877818667092) (lf 1122439) (lf 1122439)) (node (lf 8486322024707362447494) (lf 963882482523619404) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 12396716473473078771728) (lf 999913477223727184) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16175194343)) (node (node (lf 11879456905) (lf 8412535036313332006936) (lf 11879456905) (lf 11879456905)) (node (lf 8855234388183685070992) (lf 9150666024534118629430) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 9076798002144061571222) (lf 2007277)) (node (node (lf 1677910025) (lf 112162669559884) (lf 1677910025) (lf 1677910025)) (node (lf 5033746499) (lf 134700913033236) (lf 5033746499) (lf 5033746499)) (lf 53332690034775) (lf 3293511)) (node (node (lf 88521357631641) (lf 119858848432218) (lf 88521357631641) (lf 88521357631641)) (node (lf 58829979623499) (lf 792727002032717832) (lf 58829979623499) (lf 58829979623499)) (lf 13208400242012121219142) (lf 94568201642008))) (node (node (node (lf 6198790635083801870468) (lf 1080992562758418538) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 792726454291169416) (lf 1008923976355545174) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 132506252353681) (lf 999917876343980120) (lf 132506252353681) (lf 132506252353681)) (lf 16175194289)) (node (node (lf 14161207443) (lf 8486457120597125791768) (lf 14161207443) (lf 14161207443)) (node (lf 134152566751396) (lf 8412697198885266473044) (lf 134152566751396) (lf 134152566751396)) (lf 14564384981) (lf 140753998954686)) (node (node (lf 720660063086346376) (lf 102266662354984) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11953868503918561476612) (lf 134701181567012) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 14967038111) (lf 3359063)) (node (node (lf 2886000675) (lf 116560716202068) (lf 2886000675) (lf 2886000675)) (node (lf 8634058123378647646346) (lf 7969669061156398088212) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 15504023721) (lf 136349911965816))))) (node (node (node (node (node (lf 548869) (lf 954855489308098600) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 136351925502072) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 96767761891350) (lf 42336231399437) (lf 42336231399437)) (lf 16712081637)) (node (node (lf 1155211) (lf 819740904289386520) (lf 1155211) (lf 1155211)) (node (lf 102815948431523) (lf 1117010367412633686) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107619411) (lf 8191291225207982391364) (lf 6107619411) (lf 6107619411)) (lf 9445818464107209818288)) (node (node (lf 1243006692703223812) (lf 8486466127796380549144) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 3691405351) (lf 9150621005030519259220) (lf 3691405351) (lf 3691405351)) (lf 123709622509721) (lf 2105569)) (node (node (lf 972865490711117960) (lf 1008905283852566568) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 15369543875) (lf 134705073881182) (lf 15369543875) (lf 15369543875)) (lf 193520556818520) (lf 3473755))) (node (node (node (lf 1597579) (lf 136350985674872) (lf 1597579) (lf 1597579)) (node (lf 99517145063557) (lf 1117012565899018330) (lf 99517145063557) (lf 99517145063557)) (node (lf 8707854107422429315212) (lf 96767761924122) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1630361895557480490)) (node (node (lf 7526974222789667537028) (lf 819749700382408728) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 1117024661063794800) (lf 97318390243469) (lf 97318390243469)) (lf 1531270608053633044) (lf 2040053)) (node (node (lf 117110136283269) (lf 12081004700) (lf 117110136283269) (lf 117110136283269)) (node (lf 450601) (lf 1103475376321282056) (lf 450601) (lf 450601)) (lf 52232909840411) (lf 3195149)) (node (node (lf 8043618172539877081226) (lf 9150404808059149271080) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12027664488512300269574) (lf 134703329181764) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1859683) (lf 3457383))) (node (node (node (lf 10000375941) (lf 102266796335158) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 1080963978207559734) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972619) (lf 114361021759568) (lf 14966972619) (lf 14966972619)) (lf 16175177933)) (node (node (lf 1695919) (lf 1008905282778824728) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 8634040096878999814198) (lf 12819226795) (lf 12819226795)) (lf 48934106488855) (lf 2023607)) (node (node (lf 118209782161559) (lf 126455918067814) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015911309487) (lf 1103475376589717516) (lf 105015911309487) (lf 105015911309487)) (lf 14832853205) (lf 3162407)) (node (node (lf 6375596055) (lf 8412697174696010661928) (lf 6375596055) (lf 6375596055)) (node (lf 1777863) (lf 7969660047360073564168) (lf 1777863) (lf 1777863)) (lf 195719848542276) (lf 3375481))) (node (node (node (lf 79790579942186610048679940) (lf 1080980468130512980) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2751782921) (lf 1080976072835465292) (lf 2751782921) (lf 2751782921)) (node (lf 16174948559) (lf 1071953479478394918) (lf 16174948559) (lf 16174948559)) (lf 16040943791)) (node (node (lf 7674638256168252833928) (lf 963872585039921176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282405043) (lf 1117015865373425760) (lf 12282405043) (lf 12282405043)) (lf 53332287348821) (lf 17249001695)) (node (node (lf 5972893705) (lf 136351925371000) (lf 5972893705) (lf 5972893705)) (node (lf 13624729795) (lf 1103500665894404116) (lf 13624729795) (lf 13624729795)) (lf 123710025162959) (lf 3457357)) (node (node (lf 123705863938193) (lf 131953476337776) (lf 123705863938193) (lf 123705863938193)) (node (lf 120410416455883) (lf 7969930263337716285448) (lf 120410416455883) (lf 120410416455883)) (lf 15504007335) (lf 963853892201398296)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026913083077722152) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 1008922876307046484) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082829) (lf 999887088273571862) (lf 114912724082829) (lf 114912724082829)) (lf 16711983273)) (node (node (lf 1206973497100812292) (lf 810740302104297496) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 129205167055019) (lf 1026943872423198816) (lf 129205167055019) (lf 129205167055019)) (node (lf 14295916691) (lf 8191291226307494019142) (lf 14295916691) (lf 14295916691)) (lf 1666396739890462770)) (node (node (lf 99516339626131) (lf 8412724187497681911832) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642841239) (lf 8412724221582542372950) (lf 105015642841239) (lf 105015642841239)) (lf 15101272277) (lf 3162371)) (node (node (lf 102815008792731) (lf 1080962877890625576) (lf 102815008792731) (lf 102815008792731)) (node (lf 14295867589) (lf 1103489671851704356) (lf 14295867589) (lf 14295867589)) (lf 123710025179345) (lf 3440993))) (node (node (node (lf 7158066364012550996100) (lf 112162266251271) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 1117019162968784998) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465223) (lf 7674611231267590848538) (lf 5436465223) (lf 5436465223)) (lf 131407411765419)) (node (node (lf 1187975) (lf 981879286968041496) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907620) (lf 1026922981836488758) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 117112149942421) (lf 2023543)) (node (node (lf 7822230218758660702340) (lf 116559776546900) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120623129) (lf 1103490769484300296) (lf 8120623129) (lf 8120623129)) (lf 122610379350219) (lf 3195157)) (node (node (lf 121506572230805) (lf 8043699242826365239336) (lf 121506572230805) (lf 121506572230805)) (node (lf 13893165251) (lf 134703731949642) (lf 13893165251) (lf 13893165251)) (lf 15504023779) (lf 3457387))) (node (node (node (lf 13221666949) (lf 1053942377691824182) (lf 13221666949) (lf 13221666949)) (node (lf 127005875314855) (lf 119859251150938) (lf 127005875314855) (lf 127005875314855)) (node (lf 16040845519) (lf 114361961283664) (lf 16040845519) (lf 16040845519)) (lf 15906480301)) (node (node (lf 5435957261) (lf 1080962876816883736) (lf 5435957261) (lf 5435957261)) (node (lf 16040583343) (lf 8412724203990356328502) (lf 16040583343) (lf 16040583343)) (lf 119311441748119) (lf 2039929)) (node (node (lf 6715326495144419672198) (lf 102266796474422) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819325087) (lf 1103492968776024076) (lf 12819325087) (lf 12819325087)) (lf 15101305037) (lf 3547567)) (node (node (lf 14966595743) (lf 9150638995239772962856) (lf 14966595743) (lf 14966595743)) (node (lf 14564237449) (lf 7231799291609604079624) (lf 14564237449) (lf 14564237449)) (lf 15369789605) (lf 3473785))) (node (node (node (lf 9740061028098951421958) (lf 1008923973604081750) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11342766245) (lf 1008922876843917396) (lf 11342766245) (lf 11342766245)) (node (lf 14027432081) (lf 108864403275846) (lf 14027432081) (lf 14027432081)) (lf 1974385)) (node (node (lf 1812127763) (lf 8265060162915189489688) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 1117024661466447984) (lf 12550856883) (lf 12550856883)) (lf 53332287348761) (lf 17248805055)) (node (node (lf 119307280507029) (lf 918828893258481704) (lf 119307280507029) (lf 119307280507029)) (node (lf 15235375299) (lf 1103489670912180246) (lf 15235375299) (lf 15235375299)) (lf 15101321375) (lf 3244369)) (node (node (lf 1008894837821505680) (lf 963870387358842934) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 129207314784459) (lf 882793497290637324) (lf 129207314784459) (lf 129207314784459)) (lf 16577781927) (lf 1026904287253135384)))) (node (node (node (node (lf 1335429) (lf 12081004551) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 1117009267364134996) (lf 95119098552483) (lf 95119098552483)) (node (lf 130306155323589) (lf 891809493309505558) (lf 130306155323589) (lf 130306155323589)) (lf 1974441)) (node (node (lf 95118293082253) (lf 7822176175558769311768) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633913991695816810634) (lf 1035953270701211748) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14698569923) (lf 8781623070961850581072) (lf 14698569923) (lf 14698569923)) (lf 2007219)) (node (node (lf 99516339658901) (lf 9150611964845915668504) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802505322647) (lf 9150666042126304673878) (lf 135802505322647) (lf 135802505322647)) (lf 14564368537) (lf 3318163)) (node (node (lf 120409073885339) (lf 7822239234749645635624) (lf 120409073885339) (lf 120409073885339)) (node (lf 14295801989) (lf 1103500666968145956) (lf 14295801989) (lf 14295801989)) (lf 123709622460577) (lf 3539297))) (node (node (node (lf 4630585349) (lf 116560313278548) (lf 4630585349) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 918834391621926966) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6375989323) (lf 7674728324857902694426) (lf 6375989323) (lf 6375989323)) (lf 1071986469458493610)) (node (node (lf 1302667) (lf 1080958478770372632) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 7896161326730020814902) (lf 3154468903) (lf 3154468903)) (lf 9003002018649834406084) (lf 7986798679)) (node (node (lf 47832447000599) (lf 100067639001142) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911276715) (lf 1103503963624030216) (lf 105015911276715) (lf 105015911276715)) (lf 122610245066907) (lf 3277079)) (node (node (lf 720662262378037388) (lf 8412670153098246389800) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15503843527) (lf 1103492972668338246) (lf 15503843527) (lf 15503843527)) (lf 15772475619) (lf 3408241))) (node (node (node (lf 188423) (lf 1053954472319729740) (lf 188423) (lf 188423)) (node (lf 6715398561535624495238) (lf 128655344173162) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62128917192721) (lf 936856485370658884) (lf 62128917192721) (lf 62128917192721)) (lf 62129856897071)) (node (node (lf 11879456909) (lf 7896026202248525037592) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833321) (lf 8634112154473037873206) (lf 132503030833321) (lf 132503030833321)) (lf 122609976533143) (lf 2105589)) (node (node (lf 7896026205551422750854) (lf 1026920781068402742) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1597507) (lf 1103512759985618956) (lf 1597507) (lf 1597507)) (lf 14832738461) (lf 3211591)) (node (node (lf 12819095703) (lf 112162267037772) (lf 12819095703) (lf 12819095703)) (node (lf 1777801) (lf 8781325793804024987656) (lf 1777801) (lf 1777801)) (lf 9003074083391570215076) (lf 3416479))) (node (node (node (lf 10268844169) (lf 1117015861950873696) (lf 10268844169) (lf 10268844169)) (node (lf 11879653541) (lf 1080980470881976404) (lf 11879653541) (lf 11879653541)) (node (lf 16175079633) (lf 972886382975057990) (lf 16175079633) (lf 16175079633)) (lf 24696987728)) (node (node (lf 14161191059) (lf 8043735262827291246616) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 8412679184486756958292) (lf 12550824083) (lf 12550824083)) (lf 66526426865689) (lf 16040845503)) (node (node (lf 88520954912905) (lf 1008900885806055464) (lf 88520954912905) (lf 88520954912905)) (node (lf 55531042086981) (lf 134701986824218) (lf 55531042086981) (lf 55531042086981)) (lf 14967070927) (lf 3424597)) (node (node (lf 2617548835) (lf 1053942379906416694) (lf 2617548835) (lf 2617548835)) (node (lf 8043708269824413548682) (lf 720658413683654676) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 9076870067985174806694) (lf 100066028216374)))) (node (node (node (node (lf 1335431) (lf 117659288002646) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 1117010366875762774) (lf 125906229436579) (lf 125906229436579)) (node (lf 8707854109071898132676) (lf 7674728322658879438870) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 61030076604459)) (node (node (lf 112710479093893) (lf 8633832914803465977880) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292621) (lf 1053968768722354278) (lf 97318390292621) (lf 97318390292621)) (lf 46734814781461) (lf 1859795)) (node (node (lf 117110136316053) (lf 98967322066984) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974220161174) (lf 1103466580228128776) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 136904298930329) (lf 3227913)) (node (node (lf 6862900449933387776138) (lf 8412535045109425029160) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125907840311429) (lf 1103492970520854566) (lf 125907840311429) (lf 125907840311429)) (lf 9445746397716005191840) (lf 3457381))) (node (node (node (lf 4630814725) (lf 125356406300772) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 1008906384169500726) (lf 1368103) (lf 1368103)) (node (lf 14027448523) (lf 8191291202118238208026) (lf 14027448523) (lf 14027448523)) (lf 15906726117)) (node (node (lf 1433735) (lf 918833290231250968) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 9150539923744552026166) (lf 11879702695) (lf 11879702695)) (lf 9003002018649834291348) (lf 16712130775)) (node (node (lf 100615582834835) (lf 117659825045590) (lf 100615582834835) (lf 100615582834835)) (node (lf 104466155454634) (lf 1103466580496564236) (lf 104466155454634) (lf 104466155454634)) (lf 999920078253867162) (lf 3195163)) (node (node (lf 990879889489035404) (lf 8265105207707556298792) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1630405) (lf 1103500669920936016) (lf 1630405) (lf 1630405)) (lf 15772442787) (lf 3506545))) (node (node (node (lf 1237127) (lf 1008922873824018516) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 1008918478797406284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027448525) (lf 792727004045983782) (lf 14027448525) (lf 14027448525)) (lf 16175194319)) (node (node (lf 14026940553) (lf 8486322012608304431128) (lf 14026940553) (lf 14026940553)) (node (lf 1080961229026328720) (lf 1117004870257147980) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 9076770979996205891734) (lf 2007261)) (node (node (lf 5972893719) (lf 116560716070996) (lf 5972893719) (lf 5972893719)) (node (lf 13356277955) (lf 1103472078591655956) (lf 13356277955) (lf 13356277955)) (lf 53332690001951) (lf 3342663)) (node (node (lf 123705863954589) (lf 123157383315552) (lf 123705863954589) (lf 123705863954589)) (node (lf 99739700883462732043010058) (lf 909823890879496200) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 13208400242012121219110) (lf 98966248153112))) (node (node (node (lf 106507) (lf 1117021359777448042) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 1026938374865059926) (lf 1400875) (lf 1400875)) (node (lf 8855446076609906966672) (lf 972888582937837642) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 141303419363505)) (node (node (lf 12013756563) (lf 8634031073187070640152) (lf 12013756563) (lf 12013756563)) (node (lf 134152566751380) (lf 9150566961834990714964) (lf 134152566751380) (lf 134152566751380)) (lf 136903762043093) (lf 140753462083774)) (node (node (lf 7969714099905612644488) (lf 918833291304992808) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11953940561512599404548) (lf 16443113632) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 8265145767599913156766) (lf 3424599)) (node (node (lf 11208532131) (lf 123157785968736) (lf 11208532131) (lf 11208532131)) (node (lf 8634058124478159274122) (lf 104465417011220) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1974503) (lf 98967321894952))))) (node (node (node (node (node (lf 286739) (lf 963862688562855976) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 1080976072298594380) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 104464343285782) (lf 44535388872717) (lf 44535388872717)) (lf 1974501)) (node (node (lf 1269899) (lf 102265051611160) (lf 1269899) (lf 1269899)) (node (lf 129204227498147) (lf 1026940573888315482) (lf 129204227498147) (lf 129204227498147)) (node (lf 14430150867) (lf 7674755370644922777670) (lf 14430150867) (lf 14430150867)) (lf 974947)) (node (node (lf 86321931657363) (lf 9150548914451132366872) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691307031) (lf 9150639019429028773972) (lf 3691307031) (lf 3691307031)) (lf 16711885015) (lf 17249018097)) (node (node (lf 1269787) (lf 1026919682362081320) (lf 1269787) (lf 1269787)) (node (lf 117111747289283) (lf 1103473179177041956) (lf 117111747289283) (lf 117111747289283)) (lf 193520556818512) (lf 3490139))) (node (node (node (lf 1335443) (lf 136350985707640) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 1053965469650600032) (lf 125906229469349) (lf 125906229469349)) (node (lf 8707854109071898083468) (lf 104464343318554) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 130307900137643)) (node (node (lf 7527046280383705464964) (lf 102266125352984) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577765) (lf 918836590779400246) (lf 130304007577765) (lf 130304007577765)) (lf 1531272257522401300) (lf 2007269)) (node (node (lf 6641530511650192507012) (lf 100067102130230) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 450585) (lf 134701986676744) (lf 450585) (lf 450585)) (lf 1558297154224275530) (lf 3244301)) (node (node (lf 88521223397525) (lf 1008908582387449896) (lf 88521223397525) (lf 88521223397525)) (node (lf 12027736546106338197510) (lf 134703463399494) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 6913040483) (lf 3359083))) (node (node (node (lf 11074117765) (lf 981884783385329718) (lf 11074117765) (lf 11074117765)) (node (lf 96218610196643) (lf 1116992775226589238) (lf 96218610196643) (lf 96218610196643)) (node (lf 16040714443) (lf 118759068270680) (lf 16040714443) (lf 16040714443)) (lf 16175177901)) (node (node (lf 7600842271574581133446) (lf 1026919681288339480) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 9150548930943806783542) (lf 16040452267) (lf 16040452267)) (lf 52232641372183) (lf 16577781975)) (node (node (lf 100615985488019) (lf 128654941323370) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911309471) (lf 134701986709516) (lf 105015911309471) (lf 105015911309471)) (lf 14832853197) (lf 3309863)) (node (node (lf 10805829787) (lf 8634058103580927934504) (lf 10805829787) (lf 10805829787)) (node (lf 1630345) (lf 720658412878348296) (lf 1630345) (lf 1630345)) (lf 195719848542244) (lf 3408249))) (node (node (node (lf 9739988966106397196292) (lf 1117009264881107028) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2751766537) (lf 1117004869854494796) (lf 2751766537) (lf 2751766537)) (node (lf 132506252353743) (lf 972881984525893674) (lf 132506252353743) (lf 132506252353743)) (lf 16040911055)) (node (node (lf 1543675923) (lf 1116994972370796568) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 1117018064396681316) (lf 12550840499) (lf 12550840499)) (lf 66526426882133) (lf 17249001663)) (node (node (lf 10330573011789929414664) (lf 1117018062383415396) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 14161600707) (lf 134700913049622) (lf 14161600707) (lf 14161600707)) (lf 15101321431) (lf 3490125)) (node (node (lf 123705863905425) (lf 136351522848888) (lf 123705863905425) (lf 123705863905425)) (node (lf 129206509478091) (lf 720658413146783756) (lf 129206509478091) (lf 129206509478091)) (lf 16577847527) (lf 981868290710913048)))) (node (node (node (node (lf 1106053) (lf 1026913083346157608) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 1026937274816561236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713566560397) (lf 7231871356900223533078) (lf 112713566560397) (lf 112713566560397)) (lf 1876137)) (node (node (lf 9887797105876965343236) (lf 6715371531134182948888) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 129205167022243) (lf 1053965470187470944) (lf 129205167022243) (lf 129205167022243)) (node (lf 14698602707) (lf 7969930299621600002122) (lf 14698602707) (lf 14698602707)) (lf 2023669)) (node (node (lf 117108525670547) (lf 8634085116382599184408) (lf 117108525670547) (lf 117108525670547)) (node (lf 100617327796375) (lf 9150593984532266614870) (lf 100617327796375) (lf 100617327796375)) (lf 136904298930389) (lf 3187075)) (node (node (lf 120407194837147) (lf 1116991674909655080) (lf 120407194837147) (lf 120407194837147)) (node (lf 15369609413) (lf 1103490771363348516) (lf 15369609413) (lf 15369609413)) (lf 123710025179297) (lf 3473761))) (node (node (node (lf 872488965) (lf 112162266251275) (lf 872488965) (lf 872488965)) (node (lf 125906229436549) (lf 1117021361992040554) (lf 125906229436549) (lf 125906229436549)) (node (lf 6376005711) (lf 936845489851727898) (lf 6376005711) (lf 6376005711)) (lf 129207851638955)) (node (node (lf 1302673) (lf 1008900884732313624) (lf 1302673) (lf 1302673)) (node (lf 1062946280693907596) (lf 1116994974384062518) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 121510599237781) (lf 8121147495)) (node (node (lf 7822230220957683957892) (lf 117659288174678) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 335897) (lf 1103492968507588616) (lf 335897) (lf 335897)) (lf 122610379350171) (lf 3277077)) (node (node (lf 121506572230797) (lf 7896161319033439420456) (lf 121506572230797) (lf 121506572230797)) (node (lf 14430036163) (lf 1103490773510832196) (lf 14430036163) (lf 14430036163)) (lf 15772459235) (lf 3506539))) (node (node (node (lf 13221798021) (lf 1116992772206690358) (lf 13221798021) (lf 13221798021)) (node (lf 100617059360931) (lf 123157786034272) (lf 100617059360931) (lf 100617059360931)) (node (lf 1712209) (lf 118760007794776) (lf 1712209) (lf 1712209)) (lf 8855504637150434525356)) (node (node (lf 5435957257) (lf 1116991673835913240) (lf 5435957257) (lf 5435957257)) (node (lf 97318524526761) (lf 8634085132875273601078) (lf 97318524526761) (lf 97318524526761)) (lf 122610110881943) (lf 206716307161176)) (node (node (lf 7895918115861830975622) (lf 918834390011314230) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819292335) (lf 1103496267310956556) (lf 12819292335) (lf 12819292335)) (lf 15101304989) (lf 3195205)) (node (node (lf 10671579287) (lf 9150666016837537234984) (lf 10671579287) (lf 10671579287)) (node (lf 1613961) (lf 7305586267904576503816) (lf 1613961) (lf 1613961)) (lf 130307497681061) (lf 3506553))) (node (node (node (lf 10268778629) (lf 1117010364392734806) (lf 10268778629) (lf 10268778629)) (node (lf 97318121824393) (lf 1026937275353432148) (lf 97318121824393) (lf 97318121824393)) (node (lf 132506252353741) (lf 130854635831406) (lf 132506252353741) (lf 132506252353741)) (lf 202317723713616)) (node (node (lf 10134659219) (lf 8633995044390051610648) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 8043744298613848326220) (lf 12282388643) (lf 12282388643)) (lf 66526426882073) (lf 16577847519)) (node (node (lf 88520954929289) (lf 954857690277511208) (lf 88520954929289) (lf 88520954929289)) (node (lf 8338874188302428700867) (lf 1103500666028621846) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 122610245099727) (lf 3342673)) (node (node (lf 1008894837821472912) (lf 981884785868357686) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 129206509461699) (lf 909815095054909452) (lf 129206509461699) (lf 129206509461699)) (lf 131407143526567) (lf 1116976279532273688)))) (node (node (node (node (lf 1597573) (lf 12081004555) (lf 1597573) (lf 1597573)) (node (lf 99517145063587) (lf 981902378054402134) (lf 99517145063587) (lf 99517145063587)) (node (lf 121510062301325) (lf 936845489583292438) (lf 121510062301325) (lf 121510062301325)) (lf 2039977)) (node (node (lf 112710479126669) (lf 8264898033328603856920) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633913990596238000266) (lf 1053967669210726500) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 14698569875) (lf 2023651)) (node (node (lf 117108525703317) (lf 9150620972045170425880) (lf 117108525703317) (lf 117108525703317)) (node (lf 135801968320663) (lf 1103458883646619656) (lf 135801968320663) (lf 135801968320663)) (lf 136903762026649) (lf 3482023)) (node (node (lf 102815008776339) (lf 7896026211044618059816) (lf 102815008776339) (lf 102815008776339)) (node (lf 15369543813) (lf 1103503965503078436) (lf 15369543813) (lf 15369543813)) (lf 141302345375905) (lf 3375461))) (node (node (node (lf 4630618117) (lf 117659824906326) (lf 4630618117) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 954863188640956470) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7449731147) (lf 7674737332057157451802) (lf 7449731147) (lf 7449731147)) (lf 1062978719843958954)) (node (node (lf 1433739) (lf 1116987275789402136) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 8265096208204882935862) (lf 7449468971) (lf 7449468971)) (lf 9003002018649834406036) (lf 7986798647)) (node (node (lf 84022336846697872777953286) (lf 12483723420) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276699) (lf 1103512759717183496) (lf 105015911276699) (lf 105015911276699)) (lf 122610245001371) (lf 3326231)) (node (node (lf 990879889489084564) (lf 8486457129393218813992) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15503909063) (lf 1103496271203270726) (lf 15503909063) (lf 15503909063)) (lf 15504007363) (lf 3441009))) (node (node (node (lf 319495) (lf 1080976070084001868) (lf 319495) (lf 319495)) (node (lf 8486285992611741450374) (lf 136351925567608) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12396644407632502292496) (lf 936857584882286662) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 16175194347)) (node (node (lf 14026940557) (lf 8043600154838469885976) (lf 14026940557) (lf 14026940557)) (node (lf 132503030833297) (lf 9150620988537844842550) (lf 132503030833297) (lf 132503030833297)) (lf 9076798002144061571270) (lf 2105581)) (node (node (lf 1253401) (lf 1053942378832674870) (lf 1253401) (lf 1253401)) (node (lf 4765294659) (lf 1103464382010146836) (lf 4765294659) (lf 4765294659)) (lf 8265136760400524181660) (lf 3227975)) (node (node (lf 14966579351) (lf 116560313548884) (lf 14966579351) (lf 14966579351)) (node (lf 972891882010476680) (lf 936836692550746120) (lf 972891882010476680) (lf 972891882010476680)) (lf 1892455) (lf 3383707))) (node (node (node (lf 11342585993) (lf 1117015862219309152) (lf 11342585993) (lf 11342585993)) (node (lf 11342749833) (lf 1117009267901005908) (lf 11342749833) (lf 11342749833)) (node (lf 15101206673) (lf 972888581998313546) (lf 15101206673) (lf 15101206673)) (lf 16175194349)) (node (node (lf 10403111059) (lf 8265096191712208519192) (lf 10403111059) (lf 10403111059)) (node (lf 6863008549520194945170) (lf 8486466160781729382484) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 66526963769369) (lf 140753999085790)) (node (node (lf 119307817394325) (lf 1053936882079842344) (lf 119307817394325) (lf 119307817394325)) (node (lf 55530505150469) (lf 1103490770692259866) (lf 55530505150469) (lf 55530505150469)) (lf 14967070879) (lf 3473749)) (node (node (lf 2885984291) (lf 1116992774689718326) (lf 2885984291) (lf 2885984291)) (node (lf 8634004080183119200394) (lf 6124994653782087483412) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16175128805) (lf 117658214260822)))) (node (node (node (node (lf 1597575) (lf 119858311258202) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 1008926174841929818) (lf 99517413531813) (lf 99517413531813)) (node (lf 8117504253868195217548) (lf 7674755344256643710998) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1630363545429098570)) (node (node (lf 112711552835717) (lf 8855193843688383250456) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 1117019163505655910) (lf 95119232770189) (lf 95119232770189)) (lf 48933972254741) (lf 1859763)) (node (node (lf 99516339626117) (lf 819747501627588648) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107986125593821334) (lf 134700912934920) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 16711884953) (lf 3260681)) (node (node (lf 8043492070650799079562) (lf 8486322021404397453352) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377182341) (lf 1103500667102363686) (lf 125908377182341) (lf 125908377182341)) (lf 9445746397716005126304) (lf 3506533))) (node (node (node (lf 9463472261) (lf 126455917928550) (lf 9463472261) (lf 9463472261)) (node (lf 56628540153895) (lf 1026920782679015478) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966989007) (lf 936839992696242214) (lf 14966989007) (lf 14966989007)) (lf 15906726093)) (node (node (lf 1695879) (lf 954862087250280472) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 8265105215404137693238) (lf 12819243183) (lf 12819243183)) (lf 1761367) (lf 16712130743)) (node (node (lf 118207768879251) (lf 119858848301146) (lf 118207768879251) (lf 118207768879251)) (node (lf 104466155454618) (lf 134700912967692) (lf 104466155454618) (lf 104466155454618)) (lf 999920078253801626) (lf 3195173)) (node (node (lf 1302559) (lf 8412679160297501147176) (lf 1302559) (lf 1302559)) (node (lf 13356277897) (lf 5534689829625983565832) (lf 13356277897) (lf 13356277897)) (lf 8634112179769926238370) (lf 3359091))) (node (node (node (lf 1368199) (lf 1008922874092453972) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 1026932877306921036) (lf 1384489) (lf 1384489)) (node (lf 123709085573325) (lf 909823892892762150) (lf 123709085573325) (lf 123709085573325)) (lf 16175194287)) (node (node (lf 11879587985) (lf 8633895965198249279512) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026295952) (lf 1117009268303659092) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 9076798002144061472918) (lf 1941725)) (node (node (lf 1677893641) (lf 117660227698774) (lf 1677893641) (lf 1677893641)) (node (lf 13624713411) (lf 1103475377126588436) (lf 13624713411) (lf 13624713411)) (lf 123710025195735) (lf 3195211)) (node (node (lf 123705863954585) (lf 125356406571108) (lf 123705863954585) (lf 123705863954585)) (node (lf 99740291179273090748661770) (lf 936845488643768328) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13208400238163494748198) (lf 98966248185880))) (node (node (node (lf 221195) (lf 1117024658312331376) (lf 221195) (lf 221195)) (node (lf 96218878664867) (lf 1035945574119817302) (lf 96218878664867) (lf 96218878664867)) (node (lf 1728595) (lf 972891881472720976) (lf 1728595) (lf 1728595)) (lf 16175177937)) (node (node (lf 14161240211) (lf 9150539907251877609496) (lf 14161240211) (lf 14161240211)) (node (lf 1098977826827436180) (lf 8412724220483030745172) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 119311441764505) (lf 135255903944894)) (node (node (lf 972865490711134356) (lf 954862088324022312) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11953940565910645915652) (lf 134703329050692) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1843297) (lf 3359067)) (node (node (lf 11476967587) (lf 125356809224292) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 972881983049498644) (lf 1679437) (lf 1679437)) (lf 2040039) (lf 98967321927720))))) (node (node (node (node (node (lf 548883) (lf 1008898684568207400) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 1117004869317623884) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920104516) (lf 891800697216483350) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16175112361)) (node (node (lf 1400971) (lf 1116978479696379928) (lf 1400971) (lf 1400971)) (node (lf 129205167038635) (lf 1053962171652587610) (lf 129205167038635) (lf 129205167038635)) (node (lf 14698586323) (lf 8191264204709729747014) (lf 14698586323) (lf 14698586323)) (lf 974931)) (node (node (lf 99516071190675) (lf 8412697165899917639704) (lf 99516071190675) (lf 99516071190675)) (node (lf 7986405399) (lf 9150666041026793046100) (lf 7986405399) (lf 7986405399)) (lf 14564384921) (lf 17249018081)) (node (node (lf 10404368998033136959498) (lf 1035926881616838696) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125907840311491) (lf 1103475378200330276) (lf 125907840311491) (lf 125907840311491)) (lf 193520556769360) (lf 3318163))) (node (node (node (lf 1597587) (lf 100067638829110) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 1117015864433901664) (lf 99517413499013) (lf 99517413499013)) (node (lf 1695823) (lf 936836693758705690) (lf 1695823) (lf 1695823)) (lf 131407411962059)) (node (node (lf 81605370723245044590002182) (lf 954857689203769368) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 954865387798429750) (lf 130303739076749) (lf 130303739076749)) (lf 119311307530389) (lf 2007253)) (node (node (lf 7822122132367603810436) (lf 12483657884) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 991287) (lf 134702926200840) (lf 991287) (lf 991287)) (lf 1558297154224275482) (lf 3162383)) (node (node (lf 88521223397517) (lf 1116994973444538408) (lf 88521223397517) (lf 88521223397517)) (node (lf 12027736550504384708614) (lf 134704134488144) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7181475939) (lf 3391851))) (node (node (node (lf 13221601413) (lf 1008906381149601846) (lf 13221601413) (lf 13221601413)) (node (lf 100616656707747) (lf 116560716267604) (lf 100616656707747) (lf 100616656707747)) (node (lf 14966972615) (lf 122057603154014) (lf 14966972615) (lf 14966972615)) (lf 15906676941)) (node (node (lf 1187857) (lf 1035926880543096856) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 8634058111277509328950) (lf 12819226791) (lf 12819226791)) (lf 65427317907479) (lf 16577781943)) (node (node (lf 118208171532435) (lf 131953476206704) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819325111) (lf 1103489670241091596) (lf 12819325111) (lf 12819325111)) (lf 14832853149) (lf 3277107)) (node (node (lf 10805829783) (lf 9150611973642008690728) (lf 10805829783) (lf 10805829783)) (node (lf 1712325) (lf 6124994647185017716744) (lf 1712325) (lf 1712325)) (lf 1603336999258325028) (lf 3424633))) (node (node (node (lf 9740061023700435124228) (lf 1117009265149542484) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318121824421) (lf 963886880570130516) (lf 97318121824421) (lf 97318121824421)) (node (lf 15101206733) (lf 7969930282029413957674) (lf 15101206733) (lf 15101206733)) (lf 16040911023)) (node (node (lf 1812111379) (lf 7822338305145354944536) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 1117019163908309094) (lf 12148170915) (lf 12148170915)) (lf 48934106603545) (lf 17248936159)) (node (node (lf 88520954929301) (lf 98967590600744) (lf 88520954929301) (lf 88520954929301)) (node (lf 15235342531) (lf 1103472078725873686) (lf 15235342531) (lf 15235342531)) (lf 123710025162911) (lf 3178833)) (node (node (lf 725166411895472272) (lf 102266796605494) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 120410282221763) (lf 7231799293808627335180) (lf 120410282221763) (lf 120410282221763)) (lf 16040911047) (lf 1008889888475185176)))) (node (node (node (node (lf 1138821) (lf 1053934681110429736) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 1035944474071318612) (lf 1351717) (lf 1351717)) (node (lf 121509793849485) (lf 7305658333195195957270) (lf 121509793849485) (lf 121509793849485)) (lf 2040049)) (node (node (lf 9887797105876965343236) (lf 837761899868520472) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 6862972516324592599178) (lf 1080987067951743072) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430134467) (lf 8191291228506517274698) (lf 14430134467) (lf 14430134467)) (lf 2007267)) (node (node (lf 117110136283283) (lf 9150593950447406153752) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642742935) (lf 9150621006130030886998) (lf 105015642742935) (lf 105015642742935)) (lf 123709622493337) (lf 3195139)) (node (node (lf 102814874558611) (lf 837769597523771432) (lf 102814874558611) (lf 102814874558611)) (node (lf 13758931077) (lf 1103492970386636836) (lf 13758931077) (lf 13758931077)) (lf 123710025113761) (lf 3490145))) (node (node (node (lf 1409359877) (lf 112162266767436) (lf 1409359877) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 1117024660526923888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7449747535) (lf 972874286870757402) (lf 7449747535) (lf 7449747535)) (lf 1071986469458690250)) (node (node (lf 1433745) (lf 1026915283241828376) (lf 1433745) (lf 1433745)) (node (lf 1062944631225090188) (lf 8486421108292781178934) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 119311307415701) (lf 8121147479)) (node (node (lf 7822230220957885309060) (lf 125355869569124) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 991273) (lf 1103496267042521096) (lf 991273) (lf 991273)) (lf 121510733373595) (lf 3162391)) (node (node (lf 88521223348365) (lf 8043735271623384268840) (lf 88521223348365) (lf 88521223348365)) (node (lf 15503777987) (lf 1103492972534120516) (lf 15503777987) (lf 15503777987)) (lf 15369789635) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 136351925198968) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005875298467) (lf 125356809289828) (lf 127005875298467) (lf 127005875298467)) (node (lf 62128917192783) (lf 122058542678110) (lf 62128917192783) (lf 62128917192783)) (lf 1957999)) (node (node (lf 9731940489) (lf 7527091320773662916632) (lf 9731940489) (lf 9731940489)) (node (lf 132503030849709) (lf 8634103147273783115830) (lf 132503030849709) (lf 132503030849709)) (lf 122609976631447) (lf 17249018103)) (node (node (lf 7896026202252887867526) (lf 954863187030343734) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819292319) (lf 1103500665357533196) (lf 12819292319) (lf 12819292319)) (lf 14832804045) (lf 3227973)) (node (node (lf 12819095707) (lf 100067639132214) (lf 12819095707) (lf 12819095707)) (node (lf 1777873) (lf 7969669054559328321544) (lf 1777873) (lf 1777873)) (lf 15906676901) (lf 3187075))) (node (node (node (lf 11342520453) (lf 1117010364661170262) (lf 11342520453) (lf 11342520453)) (node (lf 11879653543) (lf 1035944474608189524) (lf 11879653543) (lf 11879653543)) (node (lf 123709085556881) (lf 972885283463430212) (lf 123709085556881) (lf 123709085556881)) (lf 24696987758)) (node (node (lf 10403094675) (lf 9150503878454858579992) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 9150548943038434689100) (lf 12282388627) (lf 12282388627)) (lf 66526963769429) (lf 16577847487)) (node (node (lf 119307817394327) (lf 963864889532268584) (lf 119307817394327) (lf 119307817394327)) (node (lf 1613893) (lf 134700913082394) (lf 1613893) (lf 1613893)) (lf 14967070935) (lf 3375445)) (node (node (lf 1008894837687255184) (lf 1008906383632629814) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 129207314800843) (lf 936836692819181580) (lf 129207314800843) (lf 129207314800843)) (lf 135805726941351) (lf 12080873607)))) (node (node (node (node (lf 1138823) (lf 12081004683) (lf 1138823) (lf 1138823)) (node (lf 99517413499043) (lf 1008923975818674262) (lf 99517413499043) (lf 99517413499043)) (node (lf 121509793800333) (lf 7305793441184017317910) (lf 121509793800333) (lf 121509793800333)) (lf 1117024664420122792)) (node (node (lf 112711552868493) (lf 8412471985918548705304) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913991695749628042) (lf 1080989266974998628) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 8043744303020015894674) (lf 2023635)) (node (node (lf 99516071190661) (lf 9150638986443679940632) (lf 99516071190661) (lf 99516071190661)) (node (lf 855784546461073558) (lf 1103463281693196296) (lf 855784546461073558) (lf 855784546461073558)) (lf 16711950553) (lf 3178761)) (node (node (lf 120409073901723) (lf 8043600163634562908200) (lf 120409073901723) (lf 120409073901723)) (node (lf 125908377247941) (lf 1103512761596231716) (lf 125908377247941) (lf 125908377247941)) (lf 9445746397716005191888) (lf 3391845))) (node (node (node (lf 2483200005) (lf 123157383012448) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 963870387895713846) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6375989319) (lf 7674755346455666966554) (lf 6375989319) (lf 6375989319)) (lf 1071985919098699946)) (node (node (lf 1695883) (lf 819754098428919832) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 8412670160794827784246) (lf 7449468967) (lf 7449468967)) (lf 9002984002601856041108) (lf 7986667575)) (node (node (lf 84023517438318590189256710) (lf 112162266906700) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911211163) (lf 1103463281961631756) (lf 105015911211163) (lf 105015911211163)) (lf 120410684874907) (lf 3408153)) (node (node (lf 990879889489084556) (lf 8634031081983163662376) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8486466157489704943750) (lf 1103496271471706186) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15504007331) (lf 3457393))) (node (node (node (lf 581639) (lf 963886877550231636) (lf 581639) (lf 581639)) (node (lf 8486322021408760414342) (lf 954875283268862028) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12396716465226540220432) (lf 936859783905542218) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 132507192090831)) (node (node (lf 10805715081) (lf 8264961083723387158552) (lf 10805715081) (lf 10805715081)) (node (lf 797232803100295312) (lf 9150639002936354357302) (lf 797232803100295312) (lf 797232803100295312)) (lf 8191327264458147414166) (lf 2105565)) (node (node (lf 1677910037) (lf 1116992773615976502) (lf 1677910037) (lf 1677910037)) (node (lf 5033730115) (lf 1103466581033435156) (lf 5033730115) (lf 5033730115)) (lf 1826911) (lf 3260743)) (node (node (lf 14966841503) (lf 117659825176662) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 972865489569775624) (lf 1663051) (lf 1663051)) (lf 61029808136231) (lf 756688309341978648))) (node (node (node (lf 11342651529) (lf 1117018061242564708) (lf 11342651529) (lf 11342651529)) (node (lf 11879653513) (lf 981902378591273046) (lf 11879653513) (lf 11879653513)) (node (lf 16174948497) (lf 972891880533196880) (lf 16174948497) (lf 16174948497)) (lf 132507192107217)) (node (node (lf 12013723795) (lf 8412670144302153367576) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 9150548947436481200212) (lf 99517816152213) (lf 99517816152213)) (lf 123709622509781) (lf 140753999085758)) (node (node (lf 119307280490633) (lf 819754099502661672) (lf 119307280490633) (lf 119307280490633)) (node (lf 55531042021381) (lf 1103500666297057306) (lf 55531042021381) (lf 55531042021381)) (lf 14967038159) (lf 3490133)) (node (node (lf 3422855203) (lf 112162669690956) (lf 3422855203) (lf 3422855203)) (node (lf 8634058124478226456714) (lf 855766402504769556) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1892581) (lf 136349911933048)))) (node (node (node (node (lf 1204363) (lf 123156846141536) (lf 1204363) (lf 1204363)) (node (lf 95119098552453) (lf 1026940573351444570) (lf 95119098552453) (lf 95119098552453)) (node (lf 8707800064226900869260) (lf 7969930271034297679894) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1630363545429098538)) (node (node (lf 112711552966797) (lf 9150341748868272947224) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739125925) (lf 1080992565509881962) (lf 130303739125925) (lf 130303739125925)) (lf 1531272257522516036) (lf 1728691)) (node (node (lf 117108525670533) (lf 1008898685977493544) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974220062870) (lf 1103472077786349576) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 9150593986187843240088) (lf 3293449)) (node (node (lf 8043618172539944263818) (lf 8633895973994342301736) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8412670172895966150788) (lf 1103496269324222506) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9445746397715736690848) (lf 3359079))) (node (node (node (lf 10000343173) (lf 136351522545784) (lf 10000343173) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 1035927981933772854) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040730831) (lf 107763951992900) (lf 16040730831) (lf 16040730831)) (lf 15906726061)) (node (node (lf 1433759) (lf 963869286505037848) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 8412679167994082541622) (lf 16040468655) (lf 16040468655)) (lf 52232775721031) (lf 2023655)) (node (node (lf 100615985504407) (lf 123157383184480) (lf 100615985504407) (lf 100615985504407)) (node (lf 104466155389082) (lf 1103472078054785036) (lf 104466155389082) (lf 104466155389082)) (lf 990912328639266970) (lf 3260709)) (node (node (lf 2080595991) (lf 8486466136592473571368) (lf 2080595991) (lf 2080595991)) (node (lf 14564335815) (lf 720657313366704136) (lf 14564335815) (lf 14564335815)) (lf 1876069) (lf 3391859))) (node (node (node (lf 1630343) (lf 1026937272601968724) (lf 1630343) (lf 1630343)) (node (lf 2751782949) (lf 1035940076561678412) (lf 2751782949) (lf 2751782949)) (node (lf 132505178595533) (lf 936845490657034278) (lf 132505178595533) (lf 132505178595533)) (lf 16040943847)) (node (node (lf 14027071633) (lf 8855256894083166552088) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 1117010367815286870) (lf 1466419) (lf 1466419)) (lf 9076798001593970114710) (lf 140753864851676)) (node (node (lf 48929945329673) (lf 125356809093220) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161584323) (lf 134701986775060) (lf 14161584323) (lf 14161584323)) (lf 123710025195727) (lf 3244363)) (node (node (lf 88521223381137) (lf 126455918198886) (lf 88521223381137) (lf 88521223381137)) (node (lf 99740291233317385788735498) (lf 972874285662797832) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16040911075) (lf 819738704125280280))) (node (node (node (lf 352267) (lf 756690509506084888) (lf 352267) (lf 352267)) (node (lf 102816082665643) (lf 1053959972629332054) (lf 102816082665643) (lf 102816082665643)) (node (lf 5839167571) (lf 7969903274725300846660) (lf 5839167571) (lf 5839167571)) (lf 17248952529)) (node (node (lf 7748434236364146507923) (lf 8265105198911463276568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134152566636692) (lf 9150593983432754987092) (lf 134152566636692) (lf 134152566636692)) (lf 15101272279) (lf 2105593)) (node (node (lf 972861642219094152) (lf 963869287578779688) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13758931139) (lf 134704134357072) (lf 13758931139) (lf 13758931139)) (lf 53332690018385) (lf 3391835)) (node (node (lf 12013838499) (lf 126456320852070) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921925) (lf 6125012669280108625942) (lf 44535388921925) (lf 44535388921925)) (lf 16711999657) (lf 819747500218302504))))))
set_option maxRecDepth 524288 in
private def p27587 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bd26bec355074935ee36086f49af3074c6a5c0ed0295350e22480c48fab18f436f47d1804a03dc17d82368f9f1df429247c98e5e04d23dec63f05591ee605a835086c30d841af86a08f5f07043a547ab8dfe32f23d2c703194d1e8e38186c10aca1bd218fc0d702e600fc6984317862e1a6418f47a18e36019a386c0570e19165608b859480f3016c03c43df81020f7a03dc07b1a85029e21580a6811f01ec047406780a2019a031c05100c501a60288068847f015411f418780fa061a1d3c057074d0e9602b83a4811701ec04543dd81020f721d1c05707450ea602b83a884870154121424180aa090209bc053026d04e6029813887b702041ed408d80f60232048c07b01211e7e22884068f331f243d0477b8f921dea3c8c7c90f311d2e3e78d4a8e171f3c38547398e961ce23c7c7910f1d1e163c887848eef1e443bb47658f221d923cdc7b90f551e1e3dc87a28ec71ee43b1476d8f721e6a345c7d50d151d363ea87a48e931f543cf47478e921db23a0c7870e810b863d782e08e1f1f44387473d8fa21d32388c7d10e791a2e3de868a85c31d1c170400b8e22002a387c70f00151c2e385800a826b03ac029813499ff154467f4d77819e00f469846d18d761b42675c08719d5339e0438ce699d3021c67443f381120fca052c08301490bf635482fc84a7017412943f581120fd21fcc08907f1096e02e825a84af017412b425580ba095212cc05d04b10a5e0438296851f021c1474291810e0a42149c087052532be0438cae852b021c14a44b58d4e12d20a5c05b0295054602d815082a7016c0a940a38106028a050c0830141053e02d814e829b016c0a645d38d4a174a25dc6a7097512de35384b689671a9c25944b98d4e12e217dc6a905f50bfe35482fe85f31aa417c4c9f810a327a0cec0850339066e042819a834302140d04cd38d52334a64dc05d193535d638186de9ae70b2c6994d718c1a08ba697c1c700b6059c6974d6f8b7200aa1dbc05f076d35b632a8d6b8e021bea5edc26317b5336e0208cda9ad311a420d4d67838e03126b2c029073d358e0fd82329ac30ed426d4d5f81b209b415d82dc80f3180403c4d5d8a3216826adc43d01892bb62628aec9ab311cc2d04d5789fe07b2396c7af0e5935563a887169aa714642cb4d5199b217ca1efc35907bd1d763e8875c9a9f021c15c80c487ef02241fb4d4d85aa03121fdc08907f51d9e02e82bb01891c9e23580c4811f00b404740a780a20e92032c0a70e4e1f3c3b3845680070144001806487bf186c1ef4d4b8e4e029a035c05100d51f4e1e184d88f7f1f4c3df868a9a931a0416e4d4780a2098401880629a8b014403247c180a200cc032474f8f821d3a3adc7490eb5350e02880c9011601946a0c71b0e4934fe24185590a4d347e02e8d1e9a7b034c15182d69a7302b405c8d389a3f0aec68f477f8fa61dfa3e3c7c90f8d1dc63e987709a77092418c4d2381a2348a03cc0d702da01e2699c43f018934b60eb80c48e371f0438d474581be164c0f647238fa21c8a3a1c5c50e271a2c69687948e1b1d0c3a2870d0e261c5c3ac8d3300cd1d563e087549a7300fc03c4d37811234d621d80c49a67000c1d24d23810606bc691472f8f9e1cba692c0a71a4a1c5a09ac1bf026934c602c80788e771f4439d47518f9e1d420cfc085033d34be076814a8e571f443954d2d8faa1ef2665c089199534ae0fa8d29806e0842693c7130e891e9e163831c84731f4c3d342318462004c11c41a3810a03d40d14d258f9e1c9a691c0430141348602e82c71a3f07ec12947b780ba0b1c0fd82548e2b1c543db496f865e25ba4b6c32f12d93476226841a9a3702140d14d198e02196437b4d178d4e0e2c2a784b28da31a9c27d86d0840b081410386a09a2b050c18e4d13812a1092688c1131a1b1aa46864d0f8c220b5a686c2e305f5342e35e8cf89a1305fc1e284da9a0f33340154d058b0611fc3c587730941340e02282329a03044c35182e505f533fe0ef8115036933f6353848509fa154408a84b499f71a9c172811b05f533e635186d08ee71f243b94cf78d721bda67ac76f0efb1f543be4cf381ba0b5a3bcc7d50ef133c619e833f05e20a42677c025004e16f2676c553012a078c0db4ceb84160b1414846b78d6e13ac09984c899d30b0c1474ce785820a42672c54f0c8e0e5c20d4ce38c7a15141f5841a99c31b342c087c70f921e2a66fc1ff03fa0d0266ec33d0682021c0fe82c30521336e02c80d904e201e226ec36309b93366044844106c60fea66bc0ad016215ec36084da99ab1d5c399c7af0e65334e17282f899a31b046614ccf816e02f40154ccd83fe08043504ccb88860fea664c0f3092d331e2a58420998b1a5434d84d89987072c2bd4cc181da049a65fc54b084907be05580b903d507a60f780ad03d132f635186b90da132ee05f81ea9973037416d4595820e085c01544dd811211041f944d789ba1a5c26b45918b2a164436f4cb7891e124434f869105f232d6116821b005532ce32586911963154c36f4caf84060a3a656c7c50f2f1f4c3cb4cab8d2232a63258ca78a961b7a652c69f0d2e092c18e4ca38d3e1a5c0e681cf063532861ec852888c3118423a80c4993f03f40ce4c9d8912122c0154c9b84060b0412d4c998ab2120c2924c97864e0cbc4cc84e913293256193832f1341) (ReplayFast.packedGroup 6 0x9027a0c69b0d3e083279fc2eb06791e8609581250aa212ca3afc4550f421daa1edc42907fe0f6c1bc874f8e9e1d7a6ddc7011b753cf61ae83f29e7703740f581e70b1a05fa79cc6c30ded3cde2998d1a9e6b08141294f33814232c40524f3181a2069c0504f2f891e3cb61b586a09e57059c0a642438566090a794c32d13193c9e02485d29e4b13fc2cb8e8f08c13c8e0db8dd101de346a790c4450c4e0dac1fa4df58aca1c0c27b8597090a37d426a4f1f88de3c766ff8f0a9e371e6c3c14f1980ba095401080c48ceb19d467b46598cb23c5e35f86f49e2b1ab43664f13890a3c4636486a09e1f144468b4f0d8b4e170a785c54d0b393c260e48e849e0f0fac2114f058b5a0a043184e558b4e395430e4f0385d2043c17e4f018b4e1e543a6861c9dff19442d4861c9dfb192c04f82ac9df70e0c1ca802a9b2702240438d929df31e443da4ef78106021c3248229055d318e30d8c629dcb152c7724d198d7e346260dc089010a151c29e4be98a3a33e25f3cc1b17d20ffc5f34c1b8802100c60d4ef58266302a725c5051c953bce28b8cf88a0314047254edf8a963b7a778c4670b413b9604480830c7a3b926d0c6391b413bbe3bb849e9ddb190436f4eeb8aa61082774c51309693b762a08edc9dcf01dc0c04edf8c863b7a772c46708413b8e3628d609dc3152427b8e2c9dbf0224041846d084117162d385c49dbb022404285610a793b6e1ec861c9db30f642924ed78902128276ac089010a150c7684ed388fe139c2504dbd8106007c00780851b7a06ca768c4870a7d3b3e2ab85269d9b177c3504ecb8c8a0ab2764c5091c953b1e3b685c29b4302240438da09d8b08741574ec38aca166a760c089010a123429f4dab805a36aa3dcc0b30f713afe04180850a9a07840db4843803e02cc0a581531086214435d85090dfe33e2421c32710853af6160820304a93aee15d81fb04ce095275cc04701493ade1dd84da9d6b1b4c104c20904161a82759c6d305e23ac6350820b06813abe64c84e91d5b15643bf87890b053aae070847a84c3175c1d4421184c207cc1084ea981a60a6c0524ea7839e0cdc0cd4ea581ba3a8e0e480c49d43037474fc1cb01893a7615c829903fa0a3a74dc1c91d0d3a660138e79193a049a74bc0d7008234c2747c05b1d1d3a562468e128b8f169c2e34e939d0a031404283409d231c543e54e8f80be135a746c4490de93a2e024812a9d13186c1ee4e87857a0d42742c08705860312741c63d0c613a062a381b89cff03ec68d4e7d809a00aa73dc7030de939e62da8e778d8e1a8273ac097055939ce0e680f502a539c60e7833705860d42737c553013e06ea736c03d014934162718d049cd716942e24e6988fe138c25047438b4a1d0a733c11305f539962a484b29cc7123429d412f81de066a094c12f002204a2730c38b0975397e2438d169cbb121c2594e5b8c721b7a72cc0d508f5395e259869719f139562e18e538f221ea2728c0df03d9393e38286de9c9b1a742e94e4b8d7633e2724c70719f1391e2a184870969391617283409c871dc43cb85c30d12127a720c487097138fe11482fc9c7b0b9417d4e3b8a8a027c71cc193037138de364831a9c6b0e44719c485096d38c61c884ba9ab31c246ac4e2f80ee060a716c485096938ae3e286cc9c53142c2594e27872e174a712c6c902860c6a711c22919a5388614383409c3f12843bb87cd0d99387638486de9c3715141f585389c33151c7094e178a0e136270ac7890b01384e0c9853a9c23047c25c4e0f8b6216bc0154e0d89de127c1b78425089a161a705c4870a71382634b85389a9b0b3c6a64e078d1a1b7a702c6910dbd380e32e865b018a37fc23c859c9c0319740624dff83c6076c0624dfd82420bf26fdc115096937e616586689bef089417c4df5877212ca6f9c2870c6137c6143833a9bdf1d8c3c14ded82420bfa6f5c7c70f5137a6378833c9bcf10f423c80c49bcb169c3114de3890214a26f0c6c10df9377e04180d1018937762a2853e9bb7011c0514dd987ee0fec1ae8cbe9baf1c8c3a94d55874a35540334d5b8396037c6ad4dd58d521a9411a4dd38b6618ba6e8c54d0375314601983a51aaa35125f6cbed080a31426e7c03d014515b62b6848d0a7137360e680f50335167e32584228b33167c36b85989b9712342a0855d0a71370e07781c5034a066a01ac0cb006a10140464d8b8c76362a6b7c19b033e03f429c4c8f8e06370a643c5bb1add3216643842d086e3212643cc8f0856321a6e4c5bd0d41371e2a886de9b8b0af416d4dc389fe37062b2859686cf0d9c1b286a09b7f152c20d4dbd825615440db4dbb8cb61bd26dcc61305ad36de33c86f49b6b0b8c17c4db381ce0c4a6a4c0e11a9136c602d81d3018936be36087030aca1be26d6c02d080a36ae6a28d41011936a60ea814a9b4f18f431a4da58cc21bd26d1c6391b4319543194d6780b6359a6cfc1d706a136762a786de9b370bac1a04d998c8a0aba6cbc2fb04693656093812f01e20be26c9c5b30c69364627c84851a2d363e1aa83a29b1b03b40a94d7383a6016c6b94313806e040a185c31306161a826c5c5ad0c6919fe31c8634860b0c1409a467d8cfe19f436f42a7854e1b7a6c4c0d5036210540514d87999a08ca6c2c10b042a00aa6bfcd7f06a1360e66682369b030d443608d7f8596)) (q (ReplayFast.packedGroup 6 0x4aa06ccfc319663cac04f854507c60f9c13d83d7032214dc0c680d9058639c474282970d8607f41048eb505621a8c35286f505a20384327842506de262431087a904721e443d98f0d0cde2a5a4c4c989154128c6120818081b3027c7f18a5314620ac406c8a4694633f8c37f808903fa0a5c7fb82c5043e1bf43618a5512f20ca451840d99e56027c15c8d4f052e037406c80e100263ad4737842502561b0c360810106de39cc0c084e1094a0e343ba876d1e1a293a795c01b01760a5a659c09f0a8a0f8c1f3808903260a0c71d8e95036e14ec0798f2b0d2e1a7c659833d1fbe017418e86ff1f8d3f7e0158ea500920ac27e1c3e307ce02247fe8fdf013e15140dc81b70a7603cc65987091ff6004c7e18111052e02fc0f64ffb9fee04ac0ec8ffa9ffb02241f383e31fbe027c0c8818d1ff60a5c7fb82b90562013423480b89ca7394c3114ffb803607f46a682b09fbf15140c9853b0e0232ca00cc0191fbd3fe60fe85d29fbf3f7c49a4e059c0a14ea7fbc2971feb02ec0154fef8a8a1b7a7efc5450a761a4436f869f067a1bfc1a38fe89fa72a647e8c32714792f0e1cd822b0ba500665e1870307c602247e88fdf00323f4a7f0c32f13153f4e2a283e301121bec7f182c508da0a5c2ce801b1f9b07140624fc388e20b54212804d05613efe235842497872f0c7df8a4c9f830e342e94fbf97860f8c0448fbf106e3f327dfc28303322f0c7e0854507ce02242128837071e00aa5e1cfc11fa624e47fa8fef1fc23f6c04483e31fbe00646e68fbf08d217dc11f86090dfa37847e186c31f920f441e78bc29feb3fbc04483e31fbe00647df83d708d224e413d844d14a61bfc4a484ef128e293c2d386230f5208e43e387b30d9a19b43558ff38c9e1bf27f8cdeb1e293fbe7df83e301121fbc7e6c46b1f99324e3288c929f7f3efc49a4fed8c2608d27f5c17d079605e27dfc2830332151421283e701120e3c7df4fd39fa23f7c7e94fe992923f9e19389329fcb080c16082969fc71bec37c86bf047d3f860098011052e02fc0cd4fdf815e02b414b802503353f7635c86f89fb703bc0964fd995423f5e1938a409fab290c1938aa29fa70f8c2a28fd291e313a44784bc382f62f0a7e9c08900323ef27e8c545066e3ef27e7c38f08493f062a283e7013a3f027e6c27f032e031200cc2c31d4e073c00c80c497872f0c7e5c8cd064e22da7e0c5371f82066449a4fc181123a9c7e08cf70dfa1b0c7e3802b050624d27e4c4ef09c62a0a7e3c83f1f8b0c9c4134fc3838a07aa7e0cea71f823ef24c4c32f13113f0604486e11d6a3efe3f7802a9f7b1b7c34686f89eef13bc27888cc8ebf03343af4f238a9a3c8a6c2c2231b091f4607687d08e1b1b6438643db86ae0f6a387c63f1eed015602a870e8ceb1c1433a4f2986623ca2783c5451e0d3c4e3538f12842300c4108426188720982752c2bd1d493b0e3818ec29b5b032c6d643df88620f7a03dc02d00f538a62a48e289f6b151c7da4fa58a863e927b4c1d11ed102e62a980b89e0b18fc7824f2b838e3caa6fac6c11be93a562a38e94811f03240474fb985ca0cea79bc1d11e6d3dd62f18f748a031c1c28046598e0219626c4c0431b1133ae3148cea99ef1bfc67b4caf858232ba7d6cfad1f7202927ddc35d0971384e1fb83f500520da470982949f73004c00a829101860fd27dbc6dd0daa1bd437d8697066e14ea000c5d700013ed60c9853c9f671b747d8c1931f5f14ec34f83409f5b02bc058829100520fd27d5c61304613ea622286f49f4f1a6419d4fa583263e127d1c2eb0631395e36e86d51cad3e8627c84b29f3f141c26b4d1f804a004411a425783f6095a1d3c69f0639099e172833c84bf099c68f424386aa0e9a120c1511b1a060a11fc445058a18ac3344001800209020f9c1f304be08fa0fcc1f904853e76360848d0ade13527cdc56f1cc53e6638186f89f2f01240964f95846e0b3411a4f93866222e27c8c3730b8d2f0e5f98bcf02ae2f0a7c7c54909692ef60b08bbc84e309c47c6c0d905b93e2e1a0829919b93e2677c866e9e6f03f479b4dcf819e373a7c3c1fd04653e16243853a9f0707440974f818b6e00aa673c20319cd3dfe31e85b907d218ba7bec0dd03ce07b416b82dd1ef715347bcc7091ebd3dde14382aa9eeb1a54347869b04de081415d825497f32f0c0ac8bf89ee7139c27584ed15fd215e7b9885b09d2215a7b9c4ef09ca21a27b8c55303753dbe2a784b89edb069c0514f6b8902127a7b4c53503393d9e24b86a09ecb1c0436f4f638a1e079a6eac05f001a006c6ea8b8c8e1f01fc0fc870e9ec31a6c25c4f5f8c8a1b7a79fc1931e7d3d263618f489ebb1a2c3e14f5b8d361a5426d4f4f8d5232c26aac5a50b851f5e1f5862e8173192c04f842480131eac00480b91eb6147430a83230fad02e63d58f530a3a18543fd40098f5602e40558019001a05540f68f4f00123d4c288812a80131854192832d0ffd000600480011aa93d6e28e87de9eb31cf438c4f578e2e1d441d14dd79bae02327aac47f093d3d4e35e8f4498a30d546284f5182b62f127a7c05b17e601645dfcbc502ae2efa5f9c15d02b22fca7a6c547032606d27a5c5470dbd3d2602e805b068e0bac1904f478c9208a472682f89e8b017402d82e306391fee3ed832d0ff53d0e30182348e1b375415742418e1a) (ReplayFast.packedGroup 6 0xfd400e80151a9a0aac301861104693d0e05680c107ea005405182ad055e0b4c7a150558e02411c81a4fe9881e39d438090471fd1414e21d8596a0a3035405144a58eee1292519c32714654126302904892f70cbc4bd504f88761114341504d892a066429d504b88760fd2824c27b081e39d41eb8e539272394c4a25047868e1b0c37c4e53926e25041b98e52a08b0d8c22083f4a07f1a7c19e4e758a8e064c29d8faf0d2212541b482830dbe0fd438480b10182333c04c81b9036e04440f6440f8a8a00647d880d8881326341918a4481b3181400c80d9017a022481f86d7081e102415682af05a6347c7d3834b1cea06746dd869906813e9e7d386f8a08714640f3503f9e5640fa820c2eb068a0cea81fc019207e0d043498f64a07f03640ce80271c0e0fea81ec34120770cec0e7819c9ceb353473a82cb0d0503662a283e30032022479580d906921fbc73acd4d1cea0312745c0ad1d1540e636086a0a05f1f143bf8c98a03b0f3c05c50178112327425984b506ba04340154fdf87f610ec2124fbb811200ac0928fba9d170674058802707f529a62a783991c21292e3d4867d8f223c32194c6ff1fb9006600c8cd90652154c04f867d1c2a3efc68d81b9036e3a2c0f0817502ce135c52583d714d629a45338fdf1d5e29d2745ce8b02560ac40098ff185720a5a7dfc025004e0a5c06183fa9c2b02fc0608fbe9a5f1dfc70a4a4ba02240745254a51804e00540954a4b9a5e40bc8088fe5013e336480b8a4b0902293427790231e2a2942697d02f0d9640447f28cd904f60f5c5298a4b1a5e1b0c37e82c3052e3fc41058de50c46400c2d48a92a05f3f7c52a497d865e25f2813c015046940960128d1a8cfb0ca400c867ca00b0e3405c40bd803a02f27fec6a30e0e1b7a7f1c48f005520c60a18f9e8cfb0a0c7f186a504fe027c2a9827b011219f480287a51ffa20c481380b908760fec0138015205e062c3934ffd87ae409480c903319b23fc431185a30b523ff481bca3f064e2a727fdc74d0f613fc6240809f0aa602241eb87a90f5a1dcc3c28de3030a06e408084a306de02e421d83fb003a009c00a902e9fc73fec66c827b07ae19f47f88fe3203240cc80e8d2f206b29d4706c327146934be04f8d2f09023f442a985a70c461ea43d687730f1e38347ff4d2f8902027c2a98a990b4e188c3d487ad0ee61e146f18185037206dc0808d2f0942128c270836f09ae02e47e48467152140ce5449031864e28e27f1c27f013e154c0448445047e0fec35f801d004e00541b4836b06ba02e48178339066e1a843698fe2a05f06e40db812b01be40b60ec80c49fe33fec33e8a7115423fc4814d0191fad3fc65438481153e027c2a98cd907ae193c222823f07f61afc1b4835d1fe202e4226866d20521eca7fdc09f0aa603647038f2b066e0fec7fd81b9036e009c00a902b83be04aa814c7710efe12846f18101030a06e205ec0bd07f540661a39018a047154c81150278aa602241c3839b07f600ac05880c1031e06e40db810503d940962a986a50f4a027c66c8a8714e22a84546848109de0e3405c843b07f60dac7fe8a9b1e2a408e3e287cd0ee21e3c70650058aa61a9436f8701200940863818f16a03f0cc4464501d8e061e9434686f4a03735343414329865224d280cc6c30df9405e35f85ab0be5405625190138eee1e72808c445058a3efa801c6bf0be53f7e35c86ff1fba1bd416184451f7f0a5c01483fa865300641948fdf20063efa807c4910055403628184d4a0171a6c34a84d4a0130c6c803c1cd01ea0672802c5f7047d400e4a490030d863f9a801d0030dfa0d1c7f350038d4a111411f83fb0b560da4350832705d624ca800c7c50d0a1b327ffc32714753ff635f85f30dfa17e41a382529f7f3f7c19480191f7d3fc627084e509aa29fa7dfcfbf0a961c0c36f8fe30d1a0d2c37a844507f63fec1ae846f012e32fa7dfc27b1f7e0f5c49f8939128a3fc44a4894109de169c31187a90f8e1b3419386ab12660d1c37e4ff18da6111437083fb06d20dac35082eb1fd13cbe79783fa9f7f25141eb893f12723efc78b86f50d823f244a3894912863f0e7f88efe9f7f3f8c1a584450dde0fec7fd836906d60d7404b8fc30db63efa7fdc3fb003a3a127fbc2390f6619b2070c0e105b93fb61a2831a9fbf006433e4cb386d2009c35186bb09be3cbc175814a8cfb1a8c35c86ff0dea11141fd836906d632ca194c67d08be111470386d70d060b4c30783291b753f1e24886a09f7b1ae46dd4cf58902378c67a849e9ca7169c72985c29c0f36ec3808e069d6b03b418e498393060cbc548467d8cfa0b4c3078eb499671ae47e1467d996600641fd835d06d60da47de86a50ba60a7433e86d708121a0c7e186990dde0cf233ec67d08493ef6141801907f600547f68fbc9f871a8419986f89f7b00641fd801d0562103c044827f012e0314795c34b01b13c7e19789849d6b2524197891a996700641fd833919660a6c169860f06ba0dac1b48469084a1b6c35083298d86252448d8329126532ce00c8cb31d6a0fea727c6a31c9d3ad615882830c0a00547f64cb3866e103c06c4a478e12167206cc7011f79006606c80188c430b0c78f8e8481b302241f383e30a8a027c65980d9037206dc29d84950c420ac40fe80491fed188679582b901ba0a5c6a7801303b2))) (q (q (ReplayFast.packedGroup 6 0x41de08a855103723e2c67f801301493fd61ec90549fbf3f7c211443b88760fea675c5510d4a0bac1a386c31e1e0cec0c58ff5052233ac1044ff5868e0bac19d8ce701860b1480c8ff50af613342594ff5890a41da759c2c50ded1b8e0c98fbd07ce1b8c3758eb31fea33c2673c2eb068e1b0c6738320a0ef1a7c34b833b067a07442bd80c3089606b4839c6d50ded343e34f869b0c8e3ef471386eb19ba0cec0e881ad018615ea675c69f0d2e0d1c6f24ce5867633ac35040bd868e0c6a050c0a1079e3392050c647017a02846878e269ecb1a943208f64a0cb1a9417885b10d413e8624285511f411c162a88704a0c712147d050558ab234bc64c50298aa2045428984baa02f138425d44fb890a13ec2594fd9817e075c6784fbd8d4a191c6584529830a14a27ddc2eb1bc91c1628a87049e5717f43344f0f85d60d1c19e4eaf85d60d1c19d4e4f85d61af46f24e1d84d63e8a703c7810ef61ada6dcc6ff20c502862a784b90d4e022406180b107c210ec21280431e66028408681a9199e3acc3728cf09a1f0fec0148d70817b153c1cb84b90c8e02f434e85b106d63e2c1fd80ef018210ec7de819c881f010c0504019881e41a42078fd900320fdc2229028948f052c26f4705822a12ea00cc0190d4e150c687870520ee343c52380189a1f103c5508701208e3f5a207c60f081d291e2438f0e881f00643538d0f017a103c2a487091b72291c2cb850f1c3a0fdc1fc8029004e00541b4835d1f7612e40d286df0c8a3e2c34c8dba881f103c68780bd00320f5c7ec83f707f200a400a8701208e36ec3608a89152229145418559090632643c0877b0d6e23344a485510a26405a6f2d0650675325e36385b70d41103e68780191fb20fdc1fc843b00520da41ae87010cb2411c6dd86990d82103c2a48a471c9e12e40d28f8b0c8a381a207c3f906ba0da400a802700520fdc05e86a707ae103c64b8551202e12e436f84e1022a19147fc8f150f8a276c3bf89d91932275a64bc0c107ae06747c586450682413c13d82d31bca1ea43e38c971e55103e35383d7081e154436f864115162a147578a7a881f0d741b580270182067420786450682413c14c85d31281103e2078fd0a05f0c9c19888b69ff30cc44634fd980321a9c321854f1ec9339e673833a9e871a6c34b8f429fa70cbc4bf4fbd8a9e0224534802b06ba10940d484b89f170d0419e82c305213d8e65686cc9c3b153c32186a71c393d0e12785f29c9f03042a48e4e9ca71a7419d4d0f9a1e394c4f24eef8d8a1a82729c0191f4a0c9c4998701208d393e38480b10876291c7b185969a1f191400c85430d4e3d92310c543090e013402484b8881f19047a140198c1e00620edc6a305d61af435041ad9c9e0a4206cc4831411006682a860f0e02411c7ec8701081e06b40ed80d90d4a190431080190dbe0fdc1fc854d018236ec827802706d60d7434c819d1f16174a0edc40f1f7a0fdc32180191a1d036620781ad1b721c0472986430a96006452380d903b53a2e777879c9ca7394c7454fb7890211fc5844e8b8e02411c8394e53881e0fdc38083f91b761a3434c81ad004e03041eb86450dbe15340ce834104f6394a310c6411f6d06b63028701035a190c00c86210d4632c4491450986d21422310c40f035a3f4c2d380190c86196438080bd01120f5c31083fb00520d74745864f0cba187414887a91f4e1f1c1a580c508e2344c4a4893f09de3caa689c5531a253cae4a48f1512853a2e20783fb005206b400c86430e0202f40448d6b0dea0d241a586990d1a03141488cb11d160d02310c1ad0032036632187010c410066321840f017a022406c80191e56381c6a64fd38e02411c7e941ad8e02411c20783f71b763ef434c868d0d561b041fc801500520fdc0d6907299673ffc54841ad87ae191436f904f0aaa0b4c11a8cb30b4e3fe43d48de504f60abc0d683409ff31e442e183731e6328cc5324cb395162a645428a7b09de40bc36645099966142426a4e4f8b623fe206cc55301b136e621d8e4e8c43030c0588db883b702f404483fb1bb200540688f331e6202843498341067a076c3105067866223027f4c3731c85092e1258fe8a0bf0dcc82dd05f0eea127a00cc0d900323bf24c0c32f1301393e23683f69a1f343c72783f69f6f3d0c82d83fa9c9f152c7274db99b72413a7d9c54b20cd103e83c840e9c271b747d98e13088a3eda83cc6dd0daa1b643219077208e191483950778d723f747de86f507ea3c841b4853b066a1a8283ac27b1bc91a2e23f868a894b12943ce506199ce0c620cbc197069614ec34b86f88bb31e1c2ec440fa0c2103c2a287011c0a248a839d05913c940ae2a2904d07c6064c7d8853b0d361a7c66e833d0ba60b0c206839b052206dc815801b1e1141c6363831ca0df14dc3504e0583263812815c095036e40ac0dc506d8d92050c26c506b88da1672834c60f1541419e2368596a0cb339c7d150638d721bd2830c40f1246151c7d88e071c25417e3b68f0ca0bb1bd4327861c9f63151c7d84f2d86d23cb2687c0b11a1d2c2e27284ef16153d0e01480151e85416e06180b1209e181c16b5059864e273a82bc3730b85412622280c49fd31b1c7d14d0f8e0a030c687904e9e870dac1ae85d30c0e08ba73ac0450145103e044840f1cea41247f48e4f0a5e0d041788f431f7a) (ReplayFast.packedGroup 6 0xe6c7de86ff116621940d685531eca2c1c32386a519ba086c2e881852112430457b8c211a7e17dc22687831606106c3cd83d71dfd25ae3ec8fbd0dfe02ec4b78fbd0dfe25ac511496f8fb23ef437f80bb12de289c669822512e526ae193884692df1f647de86ff01760b946b8864707361a944b784e309de286c411838d035a174c860821b211125be3ec8fbd0dfe25bc4118f49064e20624b7c7d91f7a1bfc05d82e51ae20e6c0d690a905ca3ef437f85531eca191c0c2818f12de28bc7e086a5196a430484287830e2a19bc328902a92df063c0c282e512ea334c3528225196a43044b74975890242bc69f497183520bea3ecc60520ce43144d587d912e525b62478cb48fb326ac3ec832f218a25d23ecc9ab0fb225ae862832f12e11f664d587d9014222ce862896c8fb322cc4d587d9065e43144b547d987b213bc228905505ca0cc473382e5214a35c435287d9115206b486148b393560b94459832715923444757834719ce1b2483048b38142284450289ab09de328419888b299431204172811305fa33740c28ca0935726ac5138d0105ca37dc3d890c9112a433619188d6a1930b946fb87b1065a0c944cc49ab9356432451148f3935e0cb447950c985ca37dc3d889ed064625c24d5c9ab2191432e84f8580a19328b417287b11bee27cc1918974a18f1afc37b50b7818211ea4d5c9ab05ca028485b90c71cce23f2863c2e50f6234046fb88d10646224a85bc9ab0142182485b90c5844a334a85bc32d137126a685b89a893570b944d58609217f399c45a49aba17e0b948528d7109e21824503882307b211440d6858720aa1e2450d8771047226ac77f8a2aa18732dc81c50bfa17e340451750c1891e40e285fc60912320cb430689cc9a3b0f5c68e50bd891e0eb41b64ca1994242be857878093571a944d550bb8eee428a85cc9b7065a23ea4d5c6c50d4211f4248848f094232d408082fc91d326ac19688e8a16f0cb447350b5891e1a82859c1ab05f542c619789b092e70cbc4b950af8ee6428a856c3d706de106a851d0a3094142ae17290a999ba334a853c77d0a4d429608e822d05f9428e08082faa1431e043b98f6aa13f1e3c3dd50999d2a425602381b8a123120c2ac86b69c9f193c6dc46e38026009437147b1868e393a3a4c7490f61419e30489e50176064c7878e918c1a3f124f1c44307e902ee05d89e3151128e67488f1493c70c9c6f28a388177279405d89db014227844ea84ef13a60f6430289e31f8617dc4ef502b8bee28aa3b1c7630ee9405e24085269d2b06d40dc80d1014932862408ca09cef1a942d58e76835b16c42d79088817706b405d8d2f8ade3a5205dc647071a34bc2a9839b1fbe020c05d8eaf0c1a1024323838d0aa634bc1cd8fdf010602ec3068eaf1f893fd61c385d29f8b0c9c19789769ebb1ab42d48f5d1e293c9e66c84d48737154c323801501360e6c7ef4017867a0cfc00b82f11c4d1b8e0959092835b3ef42a98647014206b40c98fc50dd60cf419f869f0d3a0bcc043853f0dc6026c1cd8f2703713f660598fd89f8b191c8158fb4835b0e340d64017810a005c8474fada1060cea77ac1b51ce605f2713d099211135c604280211f1506b632380a11a5e06b441f8f491f891b9606f8d12835b3ef42a986471fbe06b4041809b0d321b9405d833a9a5f00a400a85af1ae106b62a986471fbe34bc041809b20ca422205dc1ad01760a248444d2f8d361a7c24b85d3031e3372050c391014133fe2a8811519fe3ae40dc40a18c120282678c55920aa16041ec878b0ef64242610cd3f0ab234ba2bac443088a36e2050d09d0aa23d9405084871daa3e940c985750ade12cc25c85570a7e3c3c6c68ff5021a045408f86e31f5a1bcc65983cf0bee33c45508a451546299454188cd153a19442288133184133c66788a330d9a1f343c7858108a2278a050c55120c60282675c4510ce502860508ceb0aa23d947fa8e270972045480b8ef519d633c4833509194fe2324520909f09061ada833c6cd0f8a27843bf89d713b232641ec89d2a02f2a4451d832b11853fd62a884e10976045484a8a91150613ac4664e278aa23d940508ceb196640a47138ef595422a245518a651fea2a0a713c69f08fa33c436687c513c6278411c9091030a0d0413d85f71ff2343e2d486510c3d33c635886af146d02866c880a08f8723341928a44899302fc1a58cf0814315440508e27202e1322050c551096629a405044c999d640a4323855108fa1a7c244848b1a1e389c7ef814f0976424c1e781a708360f5c4ed9067099223345228ef51505132685086af0d9a1f143e1877f0ef232642648a3902662302833d067151215645415067a142156483350a1866222fa84fca870ab229fa84ec2e52137048417d509981760a4284bc3311185425684a88c309da29e284ac4f509d222fa849d079067a07240da4e278c8e154434d869f0912389c66e81a91fbd42463bf89e113a632844ec508f867a0cfc0439082a11b0214043833ea117121481c4dbd815202cc0f68dbca113420c0159087831e3e2a673cf0f031e3c3c673818b029942165118d3f1435420e17882f3005542060428083037141fe0ef81bb019e05ea83ec5b10419379617583470d8637927d6ccf1067e02bc7d6907b83da06da6b8cd710ba541e60da81b901a207b27fac4511fe9)) (q (ReplayFast.packedGroup 6 0x1ec41928acc915f0f6456344198832141628287aa8e0b3e242e244eb804a421a20cc1ad13b623cc275841903161c1419a90b289d713ac40dc5110f551c1637f8fdd103615ea275c1ad13b61bfc35186df014223dc479841903160b944578d0109d606b450587051159207e04d8f708e0b285c2738a1d0902207c382882186de416a382c0850e4e25c220cc7b1035a241c2a8896b08321a7c4108a3b064a230a20cc6ff0d46154436f896f0e0a240420c907692df1a8c35c880b0aa21bfc84984a719f125ae2a882e51a02048484949078d461ae447981ad10ca0b944ed49018d721bfc0dc81b702ea33e247bc60f0c9923ce0c981ad2156276a458c101041e0bf227dc55109f5208608a85150969187e2d3861e90173ac47c547d994d20e1484146e39df219ca0d6c1ad13c21f6437f86a31962190c3d886b905ca34044e18d71017642ac0c2818f0316052c30a88f32172208428285fd0fd2202c3348cf71b72155c00486e306de28844d784f1116123ce2a9851102423982410c6b90dfe33e430a90b909c225bc0c2896b06de2082474c193215106b60d687458a3a1eaa2b9c5a90d6a194411ec23d0bb513ae37f80c30ae506b627581ad03261bfc3d88e4b0f5614444ea81850c2a27642408745117e0cb44bf481b8dfe33dc2258fdc8e8b156469f87810ef6273c35b88a08dc7062c04285530e4e206c74941ad8dfe1ae45f481ac8ae70d242bd8fdc89930eac1b64411871640a21f1c57307c614f20d6c4eb0dfe1a8c3ec8cb10aa61ec46de8e4b0f56144437182f3082213242a981ad20f207b43a2812b035e02c400a838f07f61072208c5530dc61a7c6ee8e190822155c0dc810111d234144eb48e9917a0c9451a46e38dc63e2a457c6b90d4622ba275c9c305ca34043ec86ff0d4632c432187b1014213ac8558193031623cc47b8d910c2a23a247bc18512020e2c47b8ab715f2241c57949018d72240435189c512e2116c79548f38d461ec4855818b1a02063c0a58193030a13ac4e182e51ae21f6437f8cb10c861ae45028d910a0a17f430a880b0fd223cc3348db90aae002439380c512e20dbc1dd8f0d19ae1e5423e90a6940b42ac0c5818f0326270c1728d710fb220841c5837f071e002424b82e51ae21a8c35c8a052111208635c8821120336e42bd845b088625c2410c6a3138a25c400487269037025420e47e98aee0ec426b44eb93860b946b88d010d461f643d886b9014242ac0c28193031e062c0a5881b09d61fa44108971115f27146dc88ab888615ea410c8210e4d1fa6680836f0fd2138c23f849f0ede1df469f8a1e8fd324041928abe89d7061435c86a30a0a185427587e90e4e202c4b8836f0776135c2ab88af135d202e66c8f2f0aee135a3f4c7e9065a202a40dc6a30f6242ac0c58d01031e052c0c981850932270c1728d710fb21bfc65886430d7222ac5088db910362714564897106fe0e3c24b8cd3199a20740154ac9903a1c9a4e2c4451e5a0fea393c45b0e4d206e32785a7030a27142ac881b158e0f5c4b8836f159213c44544ac98902416a563cde314ef3c6c30e481b88b611ac40d80c4938b12044e24a25a15e149a50cc029092d28463ec86ff0d4632c432182e51a0235c44e190ab030a064c0c587b1031e052c45584990d7215ec004845b088625c41bf838f2112125c502cccd19a525c62a989710839271629387810ee6271427884e31151271624090a2915714142fe89c50a0a154c35c86a30aae15dc0048f2f018a0254235841d06de0eec78684db0f2a11f43be905b202e13c445549c59b72135c1d88668915f13c445749c3869233dc1628fb8936f128c8098f0c935f428480b49a98aa2064c768497387b2101a4b7c909064a2b1a3cdc3d906e63dac67a8775030a1e6c83a834091d326cc19688f68fb31ae437f8be90fb225bc05086ff0d46183c30a864d0dbe15442a388f28fb325bc37f87d901421ae472586a30c1e185432686df19f2151c27088e9138a0cb448448e989d623a482f847f14ed25be3d887d9014225bc37f8e4b0d721a8c30786150c9a1b7c67c855109c226a42908a7314ce1144678496f93a6278435c86ff19f21384240905f13b91f66050860f0fb1241e241890692d73dac3b7877d1a7e2862432cf8b0682009443249078ab2381c69f48b386ce0eda432c029092e08223ecc2e50d461bfc32686df216642aa3c1c3731ed6404c2e444eb920e0cb44e141ad836a06dc021812a8143419c05080bb832642aa050c0a10fb23ef437f84eb01762c14197860d136d02ee2758a2109d628940d684ef017506b627587d91f7a1bfc51640bb89d602ec7a48327109102ee27587d91f7a1bfc05d82e51ae20e6c35281ad19a6337410d8185211225d48608a1889d71f647de86ff017602844b5878309d62bec19790c5135d1e0e3ec8fbd0dfe02ec4b58cd30fb23ef437f80bb01422bfc11290b089d725ac3ec8fbd0dfe02ec1728d710c8e0e6c0508783116621940d68fc101423ef437f886505ca35c40d686a50436089484489b921822bdc27588fd1a220c8c55d48b389c21f647de86ff01760b946b8839b014213a4459801b003a016c02f88571c4e135c3758fb8916725ac3ec8fbd0dfe02ec1728d71073602840d688b30c8e3f02459c2e51ae206b4352821b044a4224860832f13591e0e66982e51ae2) (ReplayFast.packedGroup 6 0x28438188d50a9a0d1c53484130d3e0cd42598cff0f85104e050854d0d4e104c25a88e9034a3562474c34b06920284381854d1f16202c00d86f111d2165a209c413014215346fa8347069613ac0a986a714d21c0c46a84ab0f8607840bd907f1cda06ea534c7031979104e050854d068e1c0c25984bb0d2e045467c87c2802f25c4050854d00161a9c38186df0c9a2bbc144869f096a12cc53483850826005c582c1a50b410a2605087030a9a35c447b833b001a0a2416286f70d2e12cc53483851c4d003600689ec95df02842a6800b0d4e1c0c36f864d12e220541a38abf0d3e12d408a87c30d3233e255fc34b069202842a686a70e061b7c6b889ed00363e2c55f81a51f1e1a5c67c883e957f1c0c2d084131cae20fa4f6c7030a9a0f8c4ecc5970b4215a46ff4971814215340058df5102a14342878ce70f8523a623284791d2521162d3861c902b4274005481387b22bba006c01b0521002e00582eb05ca416400642e1868e3462005c197108a00344ea800b064e3794520400b9ae202842d38813102a2764240905b06ee0dc455f89d70d5e1b3445687c50ee21efc25081f701d2002c19382e0908b00344748844916325bc17c48459162211419383311cce2372458c84512e235c4050832713da120445886af157e27aa4b8c971108b02841a38daf10892bce28c8d589593159432c400d801a2b245794aff8c9a35d257dc4ff1de12be617582e505e61a6434f854d0aca1e8c6d7834906960cd46768af90a0607847614af98a9a2b340a584df107e350a579c2e513c92b36007812b21012b2e2b08e189593028434c846e958f1c0c6e0400d801a35c40508abf8a9a1c0c2b288f710e23c92517c18b1fb11c1e3838a2d8a3633e2503c2e100151c4e3898e6a91ef0d2c0c5833c903b0d2432e86f68f37145c3d5400d801a065c40e86b90f362b3240ec00d103a23dc3cdca13145a1e6c50348f78142153447b8ffc903b00340cb8a23032e1a8c432818b014215347fe864d0e0635c440e89d9140a270c2b48de71bfe2afa515cdff0b412816381854d1c061bd2438c34906760b1437d47e583c2187e2338d5c81b3120406c400d8fca003430f86b913c9187e3f2800d13ca0284237c7031de5003600686b910e2208c854818b030a1afc35c80a10e061aa44868d71142628b45178a2b0b4e194482d8ac706de0f5c2378349067609ec162861f0df628143d648718902120c57b400d81421aa40cb84eb1ae2219455b800d1046028438186a91ae213ac0cb8865156e21c41a48ac90d42062c565908904020be2565c36106d611ba564c11d05f5003635486a11592006c006801d0b7a0be42ff82328fcb065c4ec88450fc921c667286f6908b344467347e5832e2b2c43888451a020c943f24acd8d72288a565c1972152288c564c18b1ae202844e182fb07c61c0c2a681a5157f145c2d04ab783161c0c34b8497003a0d841b4846f14970d24759833a88df1c0c2a683e3083a069c04a8f0b08bb15a406243e388de1174062419781421c0c6b8854d0326158419e8f8b032e3ed470283490036384c67683e301891f6634f87d89453154425a4a2583fa340a510c4e915e5242e08a8ee88143242c05082eb05ca4162485c0a105ca242a50ec6c50d42285e2da8f809423190c1c58d689417325c01549ef870a12e2050cde513de028482c49ef9216028684d80a093d313e471649cf86de40a24b7c215044600aa4b5ccdd1203069417d48af864e264a345c68b0f291e463648d148a4f123c2da8eee835b0dcc2528f908177123c73c40a1835a02ec0508de5064e27c20d6c0bb014206b451440bb8a4e02ec360879112d627ba3c8c3271202149e05d896f0a4e1e4445786c1064e3eec4e748af868e41623c8c0bb12de242c293c52713d234bc360879114423eec457479184ce06147dc84ef05ca120466981fd05220b143c88de093d30d1c4f48d2f068e22ba4f4c32713e522be27782e5115e1204669820f0b8a42ec3ce48af864e27b23c8c5571449149e17286a91a5e1b040d689e904ce3ee40c28a2d1446169c2938a2f0e02243437b88af140d149e360827b030a288c2408a2d0a4e1ecc3548a0b1bc21bdc2ab85770daa1b5c80b8f2f0f021e4478685c506de0dcc1078a0705fa06a42114a0b945a169c511827b030a1aa432789c5058a2b1c4d7866d05220f641b7844d03fa281c17e855303521072502c7851d9d22be32788ae93d306b417290bf035a0d1c19289f492eb15dc37a496f817625bc4ba89e90d823eec70649e9868e38324d7ca4b0c3d25d64b780bb0d8225ac4ba45278efe08e4293861f0aae3fca4bac2e512e30c9c1988e6711a125be0d68a1292d70d1c7dd490d8e02235205dc0bb121a379482c490d8176242e0d689e4920f196c2bd48ad8d9a32b42e240bb85ca399c05d88ad120d23fe27984e511fd22b619888ac91631b343e287970ee2171445884a0920f02ec480c1ad144d23563218cb08f9f229c19589e881770b9473387cf01760b940d68ce72156061448084ef064e2352480c90113e9235619888d512ea234a480c32511691f3e1728e6719ce06b43e788f3864e0c9447e47cf95761ec619888d0880f37bc20344198f9e1e520d6c1ad0142106447987b1159523ce20c81ad01422a2c6808325121510660d68419151a06b420c8d01121a)))) (q (q (q (ReplayFast.packedGroup 6 0x3c6a424c21d05f113ae35f86670ded090646e89f315ae0cbc5168a41133e1464424843f11ba13ac425847300ee2ae40c086bf0d82090405f8668957301dc23a8181030635cc0838daf1f3215ac0a949f38e0627ca516c7a311ba13ac381832f133e146403b8a31030215ac0e986fa9093212446e49f38d7228b2424c4eb0e0614647b285a089d71c0c42588491eca2ae467c86f51f3207241658e4915ae17fc2cb84eb0a3623722ffc0df1a6513ae0aa8e4915ae2ae467c8f9903921c0c37a82cb06a227cc2ff80b103ce0cb4520899f05ca334c10e84ea8bff0b2c33485ff065a267a67cccf915ae392619888dd03c2255267cc58d157239224f9cab90e06212c4248f810ad616344f986f71c02079467c88dc93e73e042c785690e06212c42486f31d4a1a0c32289f29f032ae4381884b10921bd47cc8dbb0596072406281e511ba0cc41968ad70c22267a569c33111b92b3e2878f8e95731a5c35586c10d722b5c35f8ad315721f143cb8699065e267c52082f9041e08947358ace95730cc436688dd09c22ae47c7811b1481380632d8e009ecb15344aa4f2b843a334a78dc33115ad33e61988cf915ad3c4615f8ea0958715842ce4ab9957213945614f0b80ee050c283817e9b8302140418dc09de7020c04484229de30214044853e96272bbc5894ee982760c72768c6970d3203fa5f4d083005604140c7849117d11f7619887dc9d9f033c0524eb9908606023e1d02f0f853ace34e869506353ac6123820c8bdf17bc3504ca1a10632826dec551210204546de4ca18aa23274650802a9d1f03cc0dc4e85838a346a73cc04b025539b60c881050371398e1778d1a9cc307240d94e578056063c8474e27891e0db25f4c13d01fd25ae36490b48cef25ac33b422d845a2fa2709c1fb0f2138361718e789c0f15747314e058712122425c4e038d8a3f1a6fbc085010e0d026f7c111009d3766812828e9b8302a4059907a9a0302246804d7183ae0cf216bc0a9016a0b5a6b4c10b032206e2411c191104535662468f1097f3030c5fc4d4385720afc3184d03839a05325fcc0b105ad2f3e5fc815d02ae2f3a588c1cd01ea052a584c1cf1a35204e5848813162134061ae802a990b039409b44338866321267ac2c3052d33c61b483f299cf1a7c17d4cd7863a0c640e9814c92db1a9466b86a5162625b2672c1430f2238dc66ec2c704a9335e1718f10997b0f9c20d4cad831a14ea650ca2b021a063c07f81b502de424a5f4ccb5160a2fa2610c31d01f21a825f4c10b05f52c4e3648fc6960f042c0154b0585ce0ba40154aef85da2bba57cc1d503012196246886495df0bbc0154acd8592095255fcf0305fa0b9c0154ab7831a07640da4a698d92124417786a09457154464e802b021a12d2504c1bb0372076468d49ed813e3baa4e1c143062d268e08982fe92ef1a7c18c497183c216624b5cf29065e222a48cc91906460c9444f491991c20cb44d148f391e62aea446c331064e0cbc446490192ee0c9444548e981e203cc35048a9816203040f648a783be40b2438c5530b3d21962a38538904b37fc06280931e45208e24a853a88133f14204467b8b5a18fc14386310cf6064c2a38faf0de60cfa33dc5ad0c7e0a1c3188635088a19ec1f9835d102a174c114822110461824204467b8b5a18fc1438635011218c404f85531f7a2f0c77e83e9055e0afc33d822104320b7405580dd0056063c0db48238b5a18fc14386310c6a11141f9835d0ba608841148fc5102b0a1c75747e58dde1a82275c96b05f1005e24983f4801b002c270800d002d065e0cb8cc687c32c1c48c84e7162500361758d7101421c0c75783471e7223dc162800c832f37641f08cca802f002c00b84e10142006c0cb84e10142153427585651b5e3b0c747834b069207844f687d9803e2b32275c7030a9a1f9427546758cea139427988a88ceb282427688a689d713ac144c28914cd13ae36584f31f950a2627688bc832f138417288f701421c0c2a684670b2e16842b481e312020a2200dce5f1609005e00b800b09c202842a6801b1046209427581970fb21a7c25944eb904a208c38184e10a9a13ac57c85650f463b0c5638871087e37fa275c54d0fca0072144c33d1f1625c41a04197957e0a2200dc0a10e06002c2708cbc802f028423382e51ae24274354800b09c215343818ac70b42078400b801b003b284c50d84e71169006e17288f70d521ae44e185fd0d4227b400d801d0b79005e0cb84eb1ae2028434b8ab710c9002e00580a10a9a005c40a869f05d619d425a811515dd235626d8da909a920560058a2b002e205435380a10e1223542a68df51bca29a481780a103c223a2534ca6901412bfe73981b49457002c35380a10a9a2bfc33a800b014228ac582c54d0716119c68b84bb09121c0c2a685a10b2e06bc665841c95df20548174a698a1e40ba209c27b082528be0c9853e945702840c98fa5067a3e2c1a08ced145e157c4b8c01b1d0923a6050854d022a41dc25d81bb1ce641fc75c46779e52233233ac00b0a160282209c3d70c45005e40a800b0d4e02842a687030dbe25c400b84130cea1a7c34c82f1096a207437b82910cee2c1419f46758142153435387030dbe104c33a8de511d21a5c25a81150f8523a619d8d7101421c0c2a6881d0df21bdc14885690cee006c51544138d4e) (ReplayFast.packedGroup 6 0x3740ef81a304c20e7c1fe8455011a2d3222ac6a30d5210ac22a84ef12910986149835306ba0e8c2158bb68347004c026825b04f1001e38b875105261c6439581010d4a1a9c0f580c5034609145db842b07460d4c003839f062601345c742458db61a94353835d1e7a0e7c29a909483471b6c34686930da60e3c1bf802b048a098420681b90a6a292c0d142618ea20a4c5cd826117720b2c5d544d3906a04041dc84e100ee134a41ac10107723c2c27090db06861a3435186a70d521a4426a84d90762435c81a86a9093a20d42778ffe906b1a8c354894913ca229c16683bb17450d6e354835b1f92130635386a914cd0ee635386a914ce0d0c351835b0d523f221adc6a914f10d0e1ad83430772117635184378d522a0a1a1c4e10686163c36d8ac687731aa41938a37069a43b21a1c4e10db61b4c2cb83c70db61384369859708ce0d6c06181e100ee055412e868d0d220ee424e8b2917620f0401784d5175a01a421b87170ea21cbc14983a309822ebc1a98b6b07e614ec6e68e73068643b21dcc6db09c21b4c2cb868d0d4e1aa434883c109aa299a1adc4e103c243640ee86db0da60d6c1dc8597078211721dcc1dd21aa01dc080858f07aa180422380c50046134c1db435b89c2078486c81dd21aa0d6c22e83b90ad2377a22ed0d90db61a3436986a90d22165c26a883508c10ee686a81dd03c243642c783b908b9436686d87f48773008c86c435b8db61b4c02f83b906b6165c2238ddf21b20312877c5670b3543b634686931a7543ae348856520d943a62bb8dba88f311e48694b0f914e03140e88b0ea1cf1a3434881cb038e1362792c5631e49439686d86db0da6166c2d0856708c1438e08086db0d5242043f850e18d461a943548a98a1bf1a34348814109b2072c0bd50dd8d461aa442050d78d26435a86dc68d0d22016c02f84da89a7134c0bf50d98db61a9435386d9001e0224210839ea1af37dc42150d58db61b4c23a90d383ca1682868c6a9117d433e27c84d8a19318fc2d98630847b1ad411e50c38b6642fe32f8630a1770b4415850ab81260ac26e3c6a71b8d3cd62f98f3506121a8279ac2c71e69429e85390aaa1730da429883faa16b23a401550b38d4e0c6418e81d318423c4c0a650b185be0be2857cddd1f0614e282ece431c5510662d383d91e1a10643ca85570e9a4172855c5fd121d42a61418340a14f0cbc300889496272c4c0154f1188963c42851c65f1b7142861f58fb4a1371b042bc86f89ae307446b84c0b891a33c20e0c1bf0382302a02bc05100a6015c5e650898dba06da843c485210b1b240a184da99c31abc2ac8ce09e931b741564ecf8aa23d223a7c35707ba1d3c1bd403d807a3b3a20cc4810b4e0dcc2e183d908313b662418ed8a0df41bc1a0507b8c7e0a1c19f833b0d3a03ec7b48634a0ef03bc079853aa0eb154425c4dbf88da36fa587c6db0369221e443832711052c0e587891509ce2c0a833c3e706d925de34b8976a0c30b1c12940018872000282dc0c900cd414e334844b0df1413e1628296a07f153c25d502d8b2e037c2cd502b84120a3a812c1cf066e35ba80bc20919d110c61ac8431074940462858f8e82a307540a842c184060b041294c85990a01040578d309a0741e40e381b481eb03d4681412b807e04aa7fec0d703d93fde2208363076d3dd67ba8ebb0ba521a631d88689fe70fac6ee4fdd8a82158429d4fd981da053a7e5c2c904b13f1e0e981508abf157c82985389f831b141da85f29f7b050c0c04faf8ab2160a7c8c42908ad3e16582802b020e0bea709c2e31c2633927c0c11b0a2612da7b2c1211a193d8634d853b0a7e0dac4f14f5388860fca00ec675003938363548e0c9e9332742594657a09e195c3174d2d88e234b279dc3f10a713c9e24884da92e314644b8461d9fee187278dcccb1e4d3c1e0268d009cb3102c72c48658ade21923b1c4e30f3e1d8c7aa4dfb851609fc0504d35838a021406f8d349beb07140cd4c8584d207ec12944c1838613046424de9886e363a4d5c42b0986363a485c08705820312149c43106b20e8a105c293051e082c317487386aa12741bc48698b5a18c242bc6550c6120a62a18f848a2b14543d547fb9052209c3fd83270e8a20fa414cf4910511fee3fd87db0662185441f48378eae1ccc09b47e3832640fa0f7c1ef09ea13a42708857106e1f8a423c6990d2e064c6f48e18906f15446fd47e78aa2242a0f7c1ef10d21f9c42386c91e8a20da42dc69d0d2a0c72403c05d00b60b8c361831c8fcf201c193887283df201c43987e7106e37d4403887310b605d40f789aa90b737d4270880710e61abc02d805902f2040408d885b08fe12843bb87cd100e1b3443941ef80b601640bc8d1103dd37d640388731bea1f9e19887e69beb016c02c818102fe20dc08981ee900f37d430a88069d3311fc70f4e5d8e023ce2724c7c50ee23d52703c6491ec2174a6f9c63f1be537d6197832310e620dc7a988469ae717c45664d699a1a08d2219c557086534ce2a38d68903b1c0440e4871813e21c2517c547145d28462a78a109787192c5e14cf98c56404256bc63d1e0d212e37f884a9587150470348238a8e208a55cc5431cb928b62a48df48e0f1af438349f380523a6220fc1c91e75107620f86dd0839237638185411585212e35c86f505963f72120c2410f36)) (q (ReplayFast.packedGroup 6 0x1a8c35386a90526138c2748a7485271a8c3548d930525342634686930d461aa46844d99827610226c9c4e51521355e0ae8d449a8f3af475d82ae9a2b00a400a870c9a130c742044cc38d523ca25f9c341039e0cea2ccc1dd0b312efe0ee859a97770744296819e977303ec0cd4bb797e62efa5dac4851ddd2ece2a681e115e52ec60908551210121ae089908090bb020c0428e8090b3216427284ef10d5216642c84e910b92ebe05980a903d52eb62288586975711fc27284a0973b020c0438ec490bf1fac279885e973715346ba4b918106021c6cc4b75801e00845ba823497131b2c33b4b838106021c3de4b7585a608da53bc3d914ee14925b5c6d71b812c6e31f8d92962b192c6584b0f8106021c7654a498c8e0e347794a43810e02146cd498b810e0214722497f8052009c17a48cd843a268a463c109027a13f40bf48c39ec63c32460c8c105063eb2460c02b0332423a439c5ad004e0a1c1798df31b160d04222819907e521b604380891b1520d6143870f0bbb0abc06980a2898313843d54343843a0aaa0d1c56f1af5035e274834280c7035c03186a30d5213040d18a828983035c0aa8063000e040435286a70d52130441a8a6714f63f4c197832716fe184c03b88c303062c7428c802f00d2180453c871714fa113c3a886ad0b4a3c543e287cb0f2e390c3c38e6b06e2083c1d182790476177241ac06301ae068e08086a30d52068c3e3c5071c5d130606b806302021f1c0c18507064e1aa451b868d0d26018c06b832f098209bc18c834714911f1e19780770983040435186a912fe068e2048143034511760a08e16886f0dcc78641a38a0e05f206bc0d70662035c0d185570981068e03186a901ae21b40d188c10ade2e0a0d1c0d70d521a9c45e8835000e120421b87810a4a0f5c22e81a2886f1aa435186770f8e10da0d1c6a90d4e22f40d186db0d1e1b6420d836f1ed63c343bb88c90f9a18bc78a865f118d130635486a30f861b4c8238f9288bb1aa435186770eda1f2c21bcf150c02231a0d1c6a90d4e22f40d185c31c86400206bc6a30d522334031815d000e2e041e98b1c80c7001c35186a900c6035c21b845d119a0574260887321ce3ff4598487387a62c92260c4ff1751117621b8063000e130221bc6a301ae10da0f7c45d14e9035e06b81010d461aa4197832710e6230c309840903de25fa461ca8113163c2c521487381ae018c00386db0d4a1a3436986a70db21aa42608fd314ce29ec03b860114fa1ab42d28f150f8a1f2c3cb87871cd6170c107836f06e609e452c823b0836176c7fb864f0ca20f5453f85190dea338c1f28cc28983141c5d441ef8286141c26040d780c6001c436833110e607bc06b80d117522e9c5928b45079236b45d148738db6323a436c33121a120d635286a90feb0cc446244c18d1a1a4468441ef8d1a1a4c35186a90f8607b40e481c70635018e0f780630d1a1a4c35186a915063f4c193826f063a28da031c1ef0fea055400386a30d5205bc0b68bbb166203340178a831fa60cbc139826f00c62e4c2608b9c8feb1a8c35490d106622a0a0f7c0070d1a1a4c35186a903de09dc139826f106a1fd443683190f8521b606e81c91aad1fd65dd8b9d16622e4c0ae87f4906b07bc137827304ee001c0aa850717762e745988b930feb03346a384c18e321c44108445d86e629920f7c1010d461aa433b85070d1a1a8c35486770d26102468a805d21d61fd20d1c6a50d5223141b988ba800f0404270800703460d0c26081ef08ba1fd63fa90e70d461aa420481eb0286035c0bf47f58db61a3434986a30d521a4484081df0812050c7128d1520da136c1638447161d07be26084e10d461a4486d87f503de21b21adc6a306b51c8e1d884da8bff03345d344d397221a045c444c18346001c27086a30d521174875840888bb001c3548fd308b911562068dda87731a8c35484088687068c27081010306068c00384e102021a8c354817d068613040a18408868712741e68b7c85271a9c3548a6a84c3193c6f941a3800e032e35186a90ced001e065800721c6138435186a91eee098441f8a8303462a42130c6a90d463ddc27084f30fb622fc0d188c28197001c35386a90195091687290e703c605820d1c6db1b5e1e8c5638ec30596439c2ff41618db61b4c79280c48197058445e400789c2040403b8007030502364398f5900d1022e206839e800f040435186a70d520ee4785903500ee001c0178037163e09cc5924007893a13841dc86910d1a134c26d813d02023c2c86b883500ee437c86d8343000e2cac59483c7165e022c0f580dd1649022e59481550202022c0d38b1b01ce023459682930ea61cac081408d88861034122408b962a023459684430116229a046c0cb052610046eb408b8db606e434686930da614d45258a08800f12742698835068601dc309815504ba138403487170e321d44391800707aa2eb406f843d08f60a4c1fe8baf1cb22d1c064808c800f0ee441a857709c201dc1a183b909a609740aa8069078e1c643958723106a040486f8007176a033404581eb03462d240d38b7501ce040a0d1c08d07fa10041228bb2811703440458b48800f138403b83430772134c12e815500d21c5c3a883c70c021c843a387190e461a4434684db027a040478590d7106a437c86d86a50d4e001c05780c701a2) (ReplayFast.packedGroup 6 0xa4e1498fe486b700cc03343598a5a06720b9c2b902e50c4e31f86de85b31d0438f42d5840a095215ac42b1af90ace2d685d285330af467942938c7e0ac2132c6ed0d4107e62f685ee83eb1bbc31486a083e71bd434a862e83e30bb47a18c96837b082414b41778e6a1d6c1d4417385320b620b7c4c302b604e20b6c3611cf9059e0ea814c825707ec1348254819b07247be4067819a019a081c4432171039e09f831a81af179476640cb812606ea053c2f91a1a0206024812680d322ec1988a6480cb121486740618a0e3b9a02dc05b17ae0564604405b82c63d4202acbf30341014e5778e36806f05040bf40358a8e32b2017c7012135001e2a9841a80070b4c001800707720c0458e868d0d2600bc01a831d1642016c0e38d4f084e118c33c8b35056e00dc223844316562cb42eb8359074a1d6469381f303f22c7c14c8b22806f2cbc59886db0da61a8c3548597166615fc4c14035805e000c0038b1d05a6342432285fb0772032c35386a91a8e01540bf830f164d00be003800305a6032c0aa8b1d07721a3434982cf02ea05bc58b831d063601740e48d4f08c6018c1e18b2b005e2c7c2fd8eba805f2c5c01b8b1901ca014c2628b3308862cb42fd810301020d6412a872903e21c2a003c6a30d520b4c20480650d461aa4169867707a600bc0b6803516b2001c5c0402f87a60f1416986a90d4619dc032868d0d261a440be831d0636136c030802f00b207246a782d30602019416a864508c60f342fd8d4700d2029a017cb9316ce2e340178b5a80d31aa4351867703c201445b1806916d9029e36d86d31b9e07ac7d98443083501a607280370d521a8c33b8155034e078408180510e521f245bb406580b2342436d868d0d261a8c35386a90d220b4c095817302d205dc5798b8108120c6c02884d909b60ec40eb8d4e80c3010402fc6a50d5207ec11a400793061a8c35386a9000e035c2718a74806b016c36d86d30b42166c23281d51a9d00162b48dba80070b4c06586a90d4e342401a800500aa0a6c04180030d460b4c16a82cf02aa1024132806502de359c0e3814300be069c0f0805117422d8c5bb81f51a5236cc396873e80bf109c13280310db61b4c0f5857d08ca165c22380611bb60ff4034875f0e321c4402f406180c20f52032c6a90d461024353805501060184346869306360c740e4876700ca107c6dd40658d521a8c204830104ca055401881a70bf6095403481f10e2e1c6439787111a522d5409a8b5680ab06bc0454005800a1b6c57986a30d520b4c33b400580060b4c13280a705a61aa43518409060219dc0aa800304ca00d414d803100c20154002817903522dbc5b2871d026900160aa8265006205ac03487190e561c440328b5d1a520014189406584ca07d46948b5880bf2e7c6958b6080ab0b4c35486a30cee1024030818102862e04028c29306b500d6001803105a60b5403280cd006a351438b872f00aa032c132805f169e029c59e80cb03c20142053c6a91235014635486a308120c04065844d13060a4c2bf806316a22cdc0e5816703d62ce40d2805080bf03340188d450e321cac59e817502de2cdc59c80e50625014609a8b3a806b1a8c35482d31e5100be26180068007039c06682d3005e017c14c8d150d4a1aa45ba8035059e19143358055019605540288003168e1f04390874708ae109c216842b16a2375475040038c8a00bc02f829905a634540738055019601440aa80cd0d4a1aa4335804d046a07ec5a0867916a610bc1dd845716921dac2eb87550e36000c05340518d4a1a9c1fe805100ff01341cf405187fa055406680510cd62d1c1ff87c116961c5c39087470cf21d445a1807f0d1e18c45a98b7f208a10bc15a8b51169211643a583550ab60e8a064c0c91b55039e017806580aa1a045a6405f805e2cfc02ac2d30196055403d402f80aa134c5bc82a305361914335802f013e19e41dd80e7171500be02a805f09a62de4151829b170e01fc041803500a2342435386a905a60b3c322866b01162d6c0178065002602740238b8b01ce11247888d731bbe2e545c28d57037a10b41598d2481cf2e1c3478631172e41142178b8f06ae1da2032c05500be134c2268b7905460a6c5c3807f006a014436d82d5059e191433580a307fa19e41dd8b97083610bc15a844100ca06f46ef40558cf20152045c0430259015626982a3171a10ac5bc829b170e00d416982d5059e19ac5cb8c5101162e3c30d835900aa0ff41ee845680ab35946ed83c90bf6069c0d78b9304aa2dc45ad815f170a00bc0738d4500aa1c62045c0470d4a1a9c0454c5185460a6c5c38b9709a62e342158b79010600d435182d3059e19ac5c583550ed22e3c69e805d170a175c6618c509a7b2df42218ea08ed30ffc6cc861b07bb1da43ae83dc96fb1a3436986f489a70a8c2694b7985460334269403585a60b3c01a80c916f234f459e4035806a366c5bc8b7d05a60a6468a86a50d461a9c354804d073e0ff459e8f291b55022e1ae808a9b370a8c5bc40358d020b4c16780349b330ffc7c84b7f8d1e2d4c318842f13c6115c1ff8b4a806b00cc35186a916f22dfc69e8b3d006a1c9438d8f291a89359635286a7002635926a7c6a50d520b543228d4d1a9e020c6c9cb75055d1c76399871d00d1342635482d3004a1a8c16780cb0bf609546cc8d088527))) (q (q (ReplayFast.packedGroup 6 0x374a610c6c10aca1be47618c1983922c8a604c3b512152fbe013801502592ef63648bbc97af050c0be8fbd007e04b25e7cf9314a92ef626d8bb58e420b1c1d347a7816a2bbc3d34bad8aca36025d0c213043e00aa3d3c6c90f4e014a5cfc4851cc922f619888bc972f0f3c20d488191020cc44a44b95891a15bc7cd86c11b9a13625c9c09d02492b0e6ed82a8930b3c8429c47d38fa6137a465c33111951676561855d1bea1672462c985065a23120d1c65503451fd63fa8a98971f1a64349869f03792e362bb8e8c8343068429f4b878ab211442034b818212046401546378b6618da5b1c0df16c52bc659f8b808d8b1b145784b778d4e2ed22afc5410abd195e31c865696db2ec46de400d8b7e0032005c5bf0015006e285801a96cb144c5bb45ed8c9617b2590c30f164123c638088f084db0aec1364a25853a28924f7c54f13dd00b6016905a921713f484344bf897e37a242bc63910ad017602e890a96bb13e471a44358e0610d20d7c5431c15028e0d780a296b31b0487449f3804627ca57dc2ef184114261b185088fa300443e84ab78a8a32f23eec7dd1081187e2a5861e9543152c57d4a9f8a8e2ada54dc2ed192d2a56118823503fa3d22546c0d11ed91cfe29a873e94ff0124683414f9b5237840a74a71824a04a40258ab886b30cdc05680af1612376407780ca83a3074407781ab06b1298629a8cca874f1a5c1d34a5387a20f3405c4259858e09624f0c37309de4172464c11b0e35092e1258b59153d14962a881150a2638c2260c5810a4a11341eb8006849713044c48b6d09822a841258a8d119229c42778f150f9a1e3c3e28bad14c227841b7838d1c862a524f0c4c11542092c54688c914e213bc78a87cd0f1e161c5d6844d14c2278405c89449193294c53f8a9b119233f44a24b358ade150c7ce90451c152a6e2608b5c94a71304550824b151a13a435786cd0f9a1e3c5298bad14c1294e4a284c11542104480f44fb889a19ca260cb8709f629fc12586a3128a294c37f8b8114c217f454d8a8d098229c45b28a878b4a2cd480990568983092c54686a3128a294c37f8b8114c2114427d8a7f0bfa2a6c4f084c11b8e14443248a950b4a19cc3d987bb0f2e1e3c2e1858106de156455c8a8689f7092c351894514a61bfc5c08a610bfa2a6c2608a8d0c1e182454f8a9508a2169433987b30f2e3fa42e184fb14e12e1e3078a9e970b19146e34b81962a02825bfc6a51dd92de624387e696ef04641c984b688df093c106424b84962a84237824b0d722a825bac38109652dc608a818296df401c19e4a418d863c3c17583472011092e3818b590d9627844c4832714a629043618eaf068e1bdc13f824b20a52db63008a9a96cf0ed4362848509a92d963048a9496c710fc2204b5b96b611b4321870903ba079470086f51ad61a0c34686c3057a0d445ad846d0a96190c3848f5f003236fc210804701a23cca5b0c50309ad2d761988aa096b71c242a5906a96b341a436586131311188624386211b0d2d5e2a2864707ce0e1c2114b5584d232125a9cf85022e34322b8c3eb0dae1b5431a86330d361b9c29c40358ae200d231bc65f1ba618dc31f8cae96a31b0c66b4b4f87d642bc24a81270096010c56b4b4d8a9e12ca5a5c0dd03d92d2626d80ed11a92d1e146820c85ab0c6c18e82c705a92d0e163825a82f300f40bc44fb86de13ea4b6c2e312d92d067098db4967f18f465842b38c760aca59ec56f091a386a59dc7b50f3208f259ccd0d1b6a045c6b14b3789d222b259ac4e30a592cce26680f4886b1afc2b486650de90fee22183fa8343066c0d081d10a710d5e21a835696632f9c60c4b2f802600940934b2d858e367a595c11d0216285a136c26d04a92c9e35f86f8964735fc37c4b2183a60b1c1a84b1d80ce10ac7ab4b19809201140dc4b1786e626da586c0f31fc521ce14388730cf640f2505c2e31c1a282a57fce0f045215fa57bc0ef03392bce02190508807315c2018bee8147034402180a28e1708a436e870b1c9a0bf2578c5071ac12bb632a86c10e021bda3ebc63d0fad0a56014828f052a0b147bf4abf804a004411949ed8c7e0a1c157490f88a219b247fc6430e12329a3b4c11d0ed123d608e83a291e3195437b48eb827e0bac7f648e7960a0bf245dc3991edd22ae171811705f91f2617182f91c6e089c0a4802a8f830124020817e8ed70b8c3c843fb86ba0fea3b4c22707451d9e17188488ebf009c00a812489e33dcc27884f309ea2bc23acc08900ba0b24824474b8112110c74f474784d23a5a278cf7309e22c323a0c467197d13c67b984f115ed1cae395890f11fa138c482473f83a222aa396c2eb1cc51cae39588ff11e91cae27788f08e53239c47584ef11dd1c8634b869f06351c7e05f82548e3b16943368ef90b85101e1ec84071db111e6381800508f2031238dc4fd1c591c2e1c4839d09622afa2f7c2e9021638fa2f6c5450bcb1aa436f45c7871640fa2bfc6490ba515f6272852c8ab7083c2e3452d88fe0dcc24f452395fe05e2269c01102163a52232c63f050e18d222cc3eb1b4d115e113812305f902ae05586e501be3c1c21044498c7a192c05044478c9627b20b1c69d0d2a0c620adcbcf02b6058c5de444185963a8a216c52315d9107e36b81ba87bb073c730435786ae3a221dcc0830136395a1d1c2e505f9) (ReplayFast.packedGroup 6 0x31b4134830703f6337413680e5078a31aa072c1fb060e09b41348ebd04ae33745668f390daa010412a80af1a6201e409886c3061a08bc15683cd0e0635a40aa80bf0602097c0728135186231340d381ea81cb09a41e6807903f60c1c1368ebd04aa337412b80411ad22b3436186fd0262016402f80b5074213c405f80c30546097c29087310e761d745fe8c6501ca0f7c63d8535186206fc0c3425f887216fc2618c6906aa363c3a9873d04be2fea278c6c909b63d6c34f84f082df33540b745a38a16152425d452f993a12e2278c96b162513ae278872a860f09a40fd80410bee08d4297830705c62d52183c04104d217dc297869f03f608d46b185e900f204c41e6820f0bfa35a416090c90d8a3e0416f8e3d03560c1c24ec4eb064e0c8c4e04307860e12745564307860e0c9c19189cb1372169c34585c4893b1abc24e832f09ca22b44cf44eb932a0cbc562449d865e264a18ac6c7061902465c084b680f3024413481fb00f233741368c10861b0b8c18d409184d207ec03c8255018602fc05a8acd19ba095c048804100be01640b48315061a04ec0a18d691c1e10141bec6fd0547168c2bd425f893a00e41be407984be01e413481fb008217dc6b4831f1ac613ac1518c028c231abc59b44eb83f609a402085f71ac601e412f8d69063e13ac1528c0289d707ec1348041012217dc11a825f00b213ac295c089018e2d4a275c25f00f209a40fd80410bee08d42f582e3063609446b185e90bf6374c1a382711fca0ab2214c70309d5101635080f7892a03da1acc6c5091e403a12fc2691a42097c03c8c1081ef124c015407984d207ec02085f7046a358c2f485e30bfa02442f583d3078a0f3402c807902d235a471e852f0582094c421869f01ee2c1486480bf0186054c71384d50176294c1fb852b0a6a06d20d5c1ab15a20cbc4cd41ab864e0c8c4e340bb81760c8c1978956817724741938920812309a4020805f03f62d5469880a9015e04ac3638091061a17dc2f1852f0a1202ec01f4091808209a469880af025617f404840c786d23832048cb55008209a469880af02561b1c05680a90e8e017c0fd805901220f142fb85e30bd208d41718611063603bc79a802b13e6124c0d583591d5e346a048c04104d234c4057812b0bd20f145aa804104d234c4057812b0baa036c0638d770e8e0f3402f81fb00b217dc6b1823505c6343435a8353017638344f9848906d202e40db83d30a9a2f940488be71662101460e409181221ca460f84290e491ca627887288e4b1c943aa83a5180d1ad65aa804104d234c4057812b0d8e02a402f81fb0bc600fa308c5f70a5d182e3258740838304c40e081c31851168e38186f68aeb139427789ba88572b6419189cc885310ac2178429191114be0fd8d968a1305a40768d39029912ae2558cc888ab16a43288a76882f1c0c7cc859b16c6165a11ec4171bb5076e49a87f112461fbc14384550d3a1a542d685b31c422fcc0ed89471b461954380823d0dea15d43088f691a9a347c3874455924624d41438df310ae197c0ed8946866b11942228df283b7076c11ec949124624d414383270a11076e49a8923050e19ac4a181db0d3a16b42dc868f0b460cd448d84550cde1ed43cc823d0a133abc499445592460a1c5f9833b1c4218fc3f7864f0c6615d41a486ff1b723a4c36f852b1ed20fcc68f809713d90cd64918935050e1a745f9833b0b721a3c31f87ef066a193c319857506921bfc6dc8e930dbe14ac16883f3012e351219ac93512460a1c34e833b0b5a25045f989430fe219bc49182870c7e1fbc3d987971cd6083c387834905a203142ba86610c65076e49a892308ca37cc222864f12860a1c31f89470fe21fbc0ed89410cde1ecc3cb8e6b041e1c3c4f68d4301a63abc062893306962fcc193833f066a25220edc923126a115411085ad01121fbc28483f107d2076c439894905d63f1222ac70f13da0acc06984548a1334242d686a5050e08ac10c90831f5a00ac71080fd0fc9076e49189350a5e1a6416f81db126637cc2328445050e18fc3f887ef127a0cd419f86f30596428c37f834b1286031435a8d4f002a0fa428488351276083c24187431282182c62b4d4f927a0b7c49a89231be61194222863f0fe21fbc1f99083012e349c5e189ed1272250410784810e850cd649a82f3066a3da4194452f8d4637cc23282870c7e388419d8bf30dd21b7c29786b9193e1a820edc6a308ca0a1c0ed86bd05d641048378c9f1c41351e06083f281c707940714c25993609e2602c63f0b760a143184bf7980a06fc6124bc182b2055c5e04bc997ee05745e44d45850e1ef269ec21d05fd1ebe24a80fe80fb01f43d74d2b8c2e0f0c3d54bb9839e0cd45dc4d298b7216ec5c04d278d4e3672692cf151bd6343a55dc019035d00fe02c803f216906ce08281b291c30c3c5a144e79576139c47084e511a5139e27384f315892aee4688ab309da2aea68ac6f71e221be255bc37f156d342614388689a0f1a7c244848b12de37f2252c373094a415a5ddcf371f062eec25a4cf3813e192c7ef4cc3850a16ec7584cbd8d8615847cc4cb1850a08325c9c48b172532b628985c6994f0a142dd820c992f144c72f4c8589c205f262bc32312352f5e2408e1e81e3141c0a1817d1f7a2f5c03b8025092203c43628ce480c3050c0304c518cbe)) (q (ReplayFast.packedGroup 6 0x27ca403c0091d411ffe0048e928ff7002475247f7801235323f9c0091bbd1fc60048dfe8fdf00246ad47ed801236122cac0090b291f960048cb48fc7002465b40c580120312230c00908c100ae004802a8fbf002464e47db8e021b0c1a390471e7e241c37b47b58d5223fa3ccc2730d051d761a38dae817b0b9435c80bc8eb716e48604757868e1d56787875381ea0c6a3a4c64b0bc91d1e17583471c491d0e2198df28e83002438189d8802f15847ee80170a791cfe00486c31f320d3c502473b8d52396a25fc6550ac2109c25f8d6d0d2e1b0c42b8e711fb91c4e2d286b30e251cd66b7853c8e67002404f8e6f017221c469a81b88d0b0dcc34287308d0f0dcc4f086858d0a1a1c74585c28e633fa4715472d8d321a7417388f119d2215a32bc701162a1a34001822f1dfa07f432b872b852e413c16186f68caf00243808b1500062c3c77e868f0d1a190c32a88f10cae0a043418d2d0de914a604f887103720f5c29447298c7a42fa392c64b013e0aba35ac7150cdd082e0048701000a379c80d41358586082c09a9016874b368c1d288568d170f6472a46278d2a23c22f5c69d1ccd167e0128a18826b1a5c67881351b49166635f865f20e631422b9c2871ca6119229ac7e3145d14c634f8a2e866f14c419b8ff28a6318f41f586f30c65143670d90a10d361432290c20f02020e8a286c54507d61164812853c8987002407b8f3b005512fe2a085610d361a5429c8627084d10e635c85430a1a10c2219c009190d10c600485611dba105c213442f820e100a216c1e511b9109e2b08e7a8807002445844018a8a1f521ffc009042a25bc2dc840487bf1cfc31743a98692198c37b43a58b723d4a1d0c65f1e2d0de62b087030b350d5e2b784d88367063c0d943538506154c04f835306be0da42cf43538012395c01583371d1d0d160048fb11c320a0c07b41a78b66197c0d38630862b3a140dd4311870a2d32186c009023a2c1a184c0dd05720b72183c0ed02990a8e1aa8378853f190c693425384a60bf2149c1211bfa1a7c83a426d8d4e09a62a48d7484bf048483a42578a863902129c69f0971090e328824a845f027c32582b0838307043ba41878e06431a004c18700120c9c197822f104e1ffc3f988cd103108be3618f450ff5070e2728e988013002441f8009038638f442741c38012061c08987f6830f00240c381c30662201c41f41c38012061c40387da8383169476341bf8242339c83a4187830e0c9c19887de830f213419287ec801300243d541798c8a17920bbc6510cd9002628b800882e71a7c07b816f851a0d0209cc487193d04de3178635058a40aa098c2c3171d040e0dd8e7302f103ae75e8fa281cb03f474a40db8ae61d2433740798aa212ea02fc2ef1c4901761a7802e80b30a4c15440558a061662020c0851f9900fe13481fb026233742fd8d5f01b6039413481fb008204c466e85f7046a044c2f485e31a420c2418883d1063e01541e2807907a60f3402f80591e6a00fc08181fb0bee08d42f1805f01d601740b940eb886617540e18155185a31c407584c5026d04c602a8557026217ac2f486fc8263036c1e2807900aa070c072815507a609a418f83cd03f609b412b83011882131409c8735188a061c61f4055878a0f4407283d304d20c7c03c83cd0082017c0fd805504da095c75e825519ba312c0988bb5017e02d418f816f17ee05dc62780ef0a6a06fa0b7c301063e31146208c3f02de26aa02ac05507fa09a4020805f079a039418f80db07a217ac2f181fb0bee08d408982f71b9e07041178bed007f02243508369007d08be20083ff17d507061fe8c5318b21a8420181358a62110c678405580aa04d40728269063e07ec0b98acd189106fe396833b1a3505de0988eb306da1b0c01f41738bd2312209acebb057617ec1384055878a039406d83d304d20c7c03c83cd008207ec02c822f0bd617dc2fd85e3046a01546af82f70c9e04c402f81fb00ba094c69080b5017e030c1ac84050546311a02ec42f022617540aa83010d4214ac081805d18820ea421882b5098631fa081c0851946101457b405d8eae1ccc09a8c2280ab039413481fb008208bc2fb823505ee036c08981071ac6178c2fd85eb0baa193c1e283d100e605541e9831f00f204c41e6805f00b20154043817305820a7c01f8301062a14ac31783531d4e3f941a2805d084e31c41d287570e6604d461340558baa193c0fd90c90206021420280550339040e0e08103037e090a081cc39185630d461984c308721a841d481030ea605dc61b424381d6315421c81370986320463386a106aa040c1d28c8d0ea605de3ae8356826f05dc09b41c1991632446418c3b0382130c12180eb106d08be02081fb04d201e409880db04ae33740728eb3063e09b41e983c504aa2ef45da80c3017e02d4180864f07a205541e6805f0d861bf401f82a306da14d46218c23026a1cd43ad8c45188226ac61f41878eb612fa095c32712d1036e5aa804104d234c4057812b0d8e036c05880a901ca34e46bb8cdb07a601e409883cd00be07ec02c83c50bfa17dc2f185e909e2358c11a82f70636101479a803f193a0da44f98187068e20920c3c5e90bc615ec2758187034f1b5478b4187883a0ab43178fe5066e31cc6378c7918ea31dc61783ff085903961e981fb04d20c1c1368cdd159a) (ReplayFast.packedGroup 6 0xb9c5fb88bb1161355e27085a109d51ffe1a583490ffd306660c8f9892db22c44b64d4f864e139a0cac3270329353619388d0996f2ec465b4d3987260e045fb87df2021039636e86a111d2039269bc0a113a114a61b785289a6b02844fe4cbb8aa232ea696c5b5075e0dfc249906692db25b401284029a53046c7704c118a163042454c1b91152010250bc561086a1c0c8108667142d349e27f8c3496cf13e45b34cd5804e0fd2217c42f1c792ad651881d303012ace35f843091a3335427784f511a10656559819515692ace27784e9156528d651d84ef1469348627784e514f134562ab8697082d342e6d78df90f4534260c180ed0301341e27c8e329a032fdc17d4cf18726012425d4b758fbe12d4092802b070214ba25ac513096a144c5ba8ac484cf099c7dc818b1bf603120eac1d519b7074c37c4abd8af235ea0cac4e51579051e193899881ff0bcc2488147032a03fa1dfc3bf06d92c2e36080c51b6215e426c498f864e263a01ac0350ade2c8a510cb0b144100be1a5802e8d631ab43584cd591ae13cc55a4cbb824227a251fc327147d32de09081bf05f60e4c1c088b0996b40bc03b8cfd1943045428987e70916282264fc4d70446085464e4a47806a12344118a4691ab1a7c17488d489af0be417f811d1161075e0eb81d309ad3276458830d05f5020617c82fb157e0202560c51315711ac635786b1158126162a089848fcb1f9415549858d2a2612648c0d1055932360d08e46977315845dc8f9897db1a9c5f64c8b89fa12142a783110e372b1438d46478d4a191c3d24c8996b606342b08b22990f07ec12a4c8398e21c04361854911f2143c23c49858d3615844c28426828b051418d4c81807a06ea073c34f01cd21a64348d8b18ff19841f94c6d9d7a31b2627c6c3068e3abc75e8c4e98f723a40934c79808a01240dd4c75977e15a420b4c738d3a0b525b0c14316c131c61a6865d1cb931be3ef84b28f5f04ec08287ae98db095415d82aa936302bc061847a8aeb15d44d84c6b958a2b3a634cebd159a18c2633c14905a91c8e283872298cb09545668f0495eb3fdc20e490393c600623f2ce75055911c63f285af1235117e238845f018907ae05880c103d523e6361834f0ad61be2276c90315ea13b447c490389e613944814a6999de29a2619c5131c8e30cc55c4c598702241a62bc029002a08ca07ac0f5062d2bf64148443034100d624680348343121c2a181a101de14fa23bc34f069a118e2318477018928865108afc936326b427489b098ab04fc18b4c53869a03121fcc3f9071e02747ef4819802a2062627c2e3064203d41334bf782462fda626c54f09121f7c56283990975312e04a80c48eab0bac3aa45f18be2135a624c30d0375311e1868d0c917f07740c042898512139427988be988704444394c4183ae03125b8c1e116e130fe21a8429177d30ee2a8869f10e60e4c7084c3983ca110261bc4ff00ee07847de4c358aca105a5fbc10f00552efe28c8703177e11845fb44318a8210c2619c381158930c61778ee8882f1c0c20b41738e0615340b9859b0ad61182617c7030a9a14640b98bbf08c130b61a38f3e8f5f06443d74c2b8cce19940624c29821a14ba1ffc6c3068e0ffc5204c2795f6335a455c223115516561718d0d0b2a0be2247c48f1409308e0778126983f1f7c18847338aa61cca5cfc2e50ed238840c7874289ef13dc5cf4c1d87e218ba608c121161a3e3a601c09f0aa606da5fec6431e9d1d262a587488a53154c2944b33a00e0c8205ed047068e342c05e8b3304cd04d638086550c7204d447843df8caa18e457688f11ada1a6434a83df06792efe2b58bbe957712fc2b08aba826b04d41d24bfba0a61bda5fbd0d301892fb62428a04882f105c37a4a71a0ee29c21ffc3ff1f752fae35f8a0b0d41094e25c825309161224113821700552fa616682d101892f9e0578cba97cb1afc32f86fc974302c406081e6970315dc0624b638aa2391c25a848b06292d6e5848d1b0ad63e6218ac31503712d56330874096a70b7415444fb89f602e2214c34d08512cde35c84171b7128260c1817f03b2054a20fc09f14110f7620f8b2307ba1be2598c2ab055e034c16e4b2b81ea340a291c2750a452c4e5888d02961b04846734b07848e00aa3a0ca170fe2031406a8dd082e715343a04009801205ca297c0090a5d0106004804089e3002427844058012101207bc00901ed105e00484168a5700242954091801202421acc00906b12c160048d2894ff002453f4aff8012341a577c0091a292b660048ba0958b00245c047a780121e9a515c00916b51c2e004870a91cf00244734a1d80122bfa3a5c0090e951f2600487c8943300245864a1780123c72505c009142d28160048a1c93e7002459549e18012282a23cc00908f10ee600483b893b3002469b416d801205b24e0c0091e0d1106004844080a70024029416180120582460c009118126ee0048e0e848b002412249b980123b3a4d5c0091f5925be0048d3492db00247c2496b80123c424b4c0091cad255e0048be8914f0024453493d80123282490c0091a0108b6004822c923700244b64907801228aa47fc009140922c60048b0487c700241f1487380122bba412c00910491c9e0048726909f00244b7484d8012420a41fc009211d20de0048efa904f002478448198012))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10b63618430882701dc23385f887eb152c19986c31dbe31c423c419b86661b0c2a084130ac2109c39a844507ea005c013819a88270d1c65e439d8d86109a120c79704723c34856884483870ccc21a842907c610b4062403d8d863482017c02f064e2554005c02f064e0904193802f001600f41ce88cd065e267a01acd2f006900f67eb802f8876104c01e81c3005e002c3f085030e061b046d785650862202c3f1898b0f7110ee005803d1af600ba01ec327007a249420987e1038500f620981c3005e002c2a6803c88271b2c204860d03850b2616486f6838710ec0e1802f064e002c2098d7b124910ee0e18327001610ec20989f088770c9c0e1849d005e002c21d8413124922b623f8b16887707842a68113134606d41078e73190a22b20e1c43b0d9640d4017832700162364519854b0386140c499c467158d070e51b86af038624ca46ccfd1086e1e74499877703c215342be8a370a063b0a21dc02f001610ec08d8ce7159d10ee193843a8bf30f5432586011fee106a21dccb5126500be193839d005e0c9c00584138d960cbc209894b1e5602ea209c113119a263a1cec8d9124900be74886cb073a349c204802f064e104c3e28f150bf10e760178327001625341cb854f073a306c08a88710172381412b843a929b00bc19386cb19662544274894c92a300bc19384130f8a1b34357894d9b2228da209c2390f2e28f460d85a71e1a17141b7820f082624ca2fcc601147d00be4a68327001600bc2fc89251c46252a2fccccb11b100be4a8894d064e1b2c51d8a35081228cc2fc802f147228fa24ec6af0d96127430086b0805f1b2c204802f0bf23f545698a3e92a32534193800b0a4a0e76492839d1265253e4cc89910d0e264a4a6cd93064e002c553894d19f6252a4a6c951129a254c343894e954f002c1938d9302262364466832f131f38f44c74aa5954e2aa455586871549364e1938933196a1b2c6598a331fa21a1c81a4cb58d9632d42044d8f810e361604180a9016a1a2616e82ac86f315041bc4357891a1b041ab45c38f2e1dc42e18689094535fe2a381931ec135f62728730972311fc81145299dae3dac0808528903b021c04182ae8caf08a432582fd0cae1a747fa465784523bdc17e88e70d3a2f0a22fc36f09f506ce0ef80ca806b1b0401a402f8c0e1022001c09f0aa6190c3608657121a2d6440e802f00062e44453845f1dfa31e40d981fd05bd202e36086a909b205048038b2305ca202a6bdc50303c215347614d778c8a021c0418d93055934de4fc84ef13f5349e3658cb309de40d2690c7010df1332e11489a297232e443fb90ab0189299e036804e945324e43988936807b078408981b51ce600f2496c92b09ca24b21cec11b073923463818c8882631a6482781310ded20de6908a6709d229aa323c1151bee191c56247e184523bdc7a382f907060e54458470b96061a8222bc56120410e763858ef70452115c71f8e05073a22c2323c2f1050617be1a08bf315ed070e36584090bde32d408081c3206900f6089854d03c206ec28c84e702f6191c01e45ef8a9a078428c8ef489cf3bdc11485ef1c7e1a7417388370afd13062ac84c080170cc4193888306620c9c0058a2911a21b2c27387e115fd28a619383311106002c2708a29205d32ee1b9868a96ef08a41c884568b5711a4802400b801622321c4c5ab16ed0c2611783090e4906fe0df8bb1071208b261ac2af1fe20ac24f3cccb0031221e08f810d13751ec634b8f9885bf02e449084468017221c16f902f0c021ec4309800b044a30d2005c3271976279c00589f09977184c16f902f0f62180410e8c348f630c9c3d888d98142279a3d8ccbb064e40bc3068f2b0f620cc46b788d911ae1a1c4674cbba05e32ec16f4ce199de40e261ac6c10e06159468580c117fb334c5914b818e022ff2579c4ff15e505e6380817895ff15345dc4af3971a02dc6854ad38ca2243a4f5caf30d05236e34c88d5075a22c2469c57917010b7e16f832715a50b7e57f902f0c021ac436687c5064e0b7c4f5847f0c1a27c445685a7041e42c43df42dfa05e2bfc30083270662212446988db05be11fc7ae4aff864e1ec48178cb7110d097e57f825e98671f7c1418f40943b1c045c248878d960cc444344579e0628742bf869d08ad22ee34f88ba983734dc4914a179dba285a5dcc6c11a4d10be172842e973f262c5cf4b718a1e2dc25c6c6c1186902f637f80bc868b306c1a2468789de1a1a5a7c4e919c12c0e34c8bb88acf3b5461944ab8a8e38e202ac56700a90d7e1af84aa95ff2ec457f41a38e02068a47cc6c117190cce38188f882630ccc09849ef891227ba055c095015527862a28b4e906b1aa44f040a785c6029a310c6a70c4113b631f8834848b13fc12242b789da2c0a000c2b700012c361718ce48e173bdc3854a1d9dee2872460d08d118126ae84689aa845b08b426b44138e4a104c43848a580963652279c9f909e62292514c121161a28a2195c94b065622126bac327124935ce3258097217535be325821d1a7a21241738d731b2a02741588d6f055d35ce392822f1adf0b3414b4afd83420fd4060812f15f92ee634f8bb91fb935ae1b0839f80960e7a6b4c0a9016a0b6a69ccd391c5135963658d4e940b3b042468a049ac3043c2014d5f9762327c1c281be9ab72fdc42782fe9177) (ReplayFast.packedGroup 6 0x2d346ca445d8d5203643b3802f0c7e1e9410e8d73173a0cae04f822f0e4a0b34142832b061a0fa41a1c37f10e10cae2a988a91ee109a606c8767005e08746128342832b03643b386a9005e18fc0ca8b9b043a37b43068cd3154906564aa80d9043a0be434e86990d3e34f43b3802f0c7e2e740ca8269022e25b45348be90af21172134c0d90ece0874017863f173a18344aa82cd05a206541348cd306563534201432b81b2087417c82e71a7a1d9c017863f173a048c433426985f21a7c507419581b21d9c10e8d3d19a61834134832b02360654201432b81b21d9c10e8cd306552a9e02d888484d303644aa821d05f21a7434c8d3d0ece00bc31f8b9d04d2045c4b68a6917d215ac0ee8f9904ee146455a42698d5203643b3802f0c7e09a410e8cd30c1a1b2c6a7840292ab03643b3802f0c7e08741588955068529a61f686610c5d28e6276804313d9287e36b909a941f1c0c6d784ff10ea2c2a4d6c6f7131f367c37a492d86c23d9a06cc60d01b123563768f530c5d22ae0918c1f17ed06b669b81ac8e6b1b0c5a88cef184d13ce222873481eb03d419e41f581ee263a0d1c909010e10cc60e802a81b318040fa80d909e63d94354892d11aa085411189ad115629a40d18926935b290c493492d81b20b8c36181f509e626b446a892d04d642ca496c6c319de24b2506c10f02461aa40158361147126b60fa80d909e61b0c17188d5042a088c455801f125b09ac66b48ab85c61aa43cc8027129907d606c86c303ea138468888ab125a068c4d6492d85c6041c49682fc93ff1b0c1a68d3a89e703642798cd30d860d1c70e44f383ea13cc4d6c0d91a22249a496c13b186200fc0bf4675886600ac796862f0c6a198c14741f58c0207d406c82e30d5219d44c58e3d19f61d4c6b0492b8236343246acdb501b11e6636184330d4242cc12387de83eb180406c82e303ea0be410a8d110d5219d44c58c470ea71b0c6f28f0f068e1d6c3a9467581b20b8c17c820f0cea1ab44ff46758d9a1f143cb86748d631aa429f89ac8ceb27f473589fe83eb03640fa89270a4729047878199014d0ffe0bb8d1d1f850bde2d285da83eb036445589271c7a041c0d1ccd313160b8c35483fe81b31aa401782f713160b940fa909d193e399c3ad8d65005e1aa417b82e5131607d464f875b19a62a9c358909d042a036411187991c7a040410781a30d9a1f1429187971cd617241938aaf06e6283a291ca0d17ae287a0fac2f719a6085471e898b01b2235429182f705ca334c10a802f01b2262c11187991c7a17bc35486751846049c19e80f303ea1e8c6b246758a460bdc172802f13161b2c354842f0eb624b2291c2f719a6085406c898b1c7a235417b81a312550bde06c802f0d52249c29f82f7196e1aa433a42f79cce268c17b852293f71a5c6e18fdc81b300bc36580d9155627ec49789ad8aa621ac4d641a78b66197c35f8caf034e18c45969072958f0f3c1e48ce286af15bc3608b9506ae1b5c66d8b22954b0c9c5524aab996e27ee01786cb01b2249a0d1c02f0d961aa429f80d8826b1c0432a86c1034604d24fbc7010caa04d609a86f48ceb1c0c017892713fa27e429f854d13ee1a142708c210ce924be4fd89fd13f21a1c4fb47998ac2150449784c28a7f18f43d243df87be0d2c4c583490caa18e43808cd308c61e6206cc2e513161aa46ba8e67213a334c71e8c9f020214fc3ad84eb01b22a9e2dc86bf0cbe0d9c135900294ff063c849425f844608544c5825f070224f2133c0ab04cd0026423819300121a82148cf8b15ee02fc1488bf2948f13ec1b78d54947f0dcc80a905692b7027c1bf860a868718fc1a1440392b6100c4af4a3d878e168246ac12311a90b6e6a182da9473048c6374a3595f228c2459cad1064a244a2aec367199e22ca17bc223043a153434f869905d20bdc2ae8e95014b029418a4a1597822f22052c0a513e302b468d45238a9a044c4d181e10a4515762a68ef11b96157464f8363201a291a29fc1930a8e124c1f8853e90171a7c405486b90d637024d6cc9f052b16e414a87ce80e301c40c141ad9a6a27e450081ad13ed267e038899383ca0602145c28b0f9d24b64968930931f0fc41b6497592b613944ae45dd8bba0aaa4aacdcf184924be2a0904c925724bc49486851255254e233863d197d23563ef8d3888071a144ac4385870a100a458c2e511620a5443748a5962235e419e43b7876e0f5243ac6c10cc225d2437c69d0f9e22c2433c6a909f2253446d875a90b32164433887509c621ba1d5c37f0e4e22947fb83ab18961072452c27507a91f3e1f48da687df0fbc2b640d98d621f3c70f847f01b22852407c699079e0f0446a48019002203440781ad100518b626b8217044e327230dc61b1149103620682ad0c5a3efa247ce03091e00aa4a8c0a1051a3ee2154c0a3055125364588d008847153c211494b81120fa44b649119f0e24263188633011210ca47dc049199a1a8453f85af0465186e131861a91db31841318bde8f0723ec48889090f0623b2492c027002a049a46ccd9505fd22ee78085c48c372f6c5f0861b17b1229662d8c6318b9012e025804d05fd100e45d840290171a741b647e3932604cc4d640178a82005a3dcd0cb0ce51cfe06f847a8bf30be417d80491981129645282fe893b2cec48744798b4a129221dc5650e7d)) (q (ReplayFast.packedGroup 6 0x2b745708ae515d21b041b98418826b0a4412f81130256040c15b82fa82570a4409a81310522040c5c0825f02261aa4095872d03d104c608187010522097c0898641029e38fc114869905ce0adc09882ab059e19e44d6414f820619041488b810d522e6c09581358016280a095c135029d040e148825f0226040c2a990810256107c0a3c0270c59040e148825f03861afc0a381b5020600240958253042a00242158ae915b62b8c56e8ae508a21b8c21b42158b6618fc10a42538256040c148825f03861afc0a381b5022633f45d88551075e094c1b78aeb15d22b6c5718ae1170e2b7a0dac11300121aa4381854d03c237440da8c8905d20bf41538abe842b1afc32f81a718a213742f941c3851e051e148825f0226139c095ca0302070a4412f8113005e040c17d81130aa64204174841f0429040e081825f05220024095814703560cbc193894e828f33f4004832f064e051c185899682570a4412f81130012139c197812a820700bc148825f02261aa42a68b9b03c214fc0e181b50c7e040a0e1cdaf0e06070c5d6439f84121caa03fc39f00fe0bf20d3c65f058243240d3441d86462b5220ac3510c8a02bc16782c30fca0ab420a8682875f1afc00485b30c7e2c6c32f8c510c62301416085f307760f0c1d78ab917ee171c26e43e1878617ca1efcadf15d22b945718add15b611fc271905e875711842d0437d924e00241b2c7e10c2d0cae393841c856f1a7434c89050502215a148c009056e0a42185c99513422644164c451169d0ade0048327065e2472154c37913f610c214cc32f115d0a464d3832315590a3e0048616829f18e432a89f70d2a215c317814f1ada110c7a9857b005202fc14741e98e0200246d086390caa07a42a5846d0d062fe430f8bbf0532189c6a141e98c721c0400486a913ee1a540f488571f0e0bf2145cabf122109a6004802f1231097e004891900122232112c12317d9088e2a98cf2838702cc57f419b9dba0e740e1865f033508762d9865f0616400c1b284968013180430a80088297160400ed09f0ce100260a580090ece0b944c586a90552399c3a98c9e8013052c1728849003a052c35480090e02190c36f8545053e2434172898b043a38f4148886f005210ba10ec14b001200743da83de8013052c1728849003a0aa42a980090296087457980a0843b0b94733855313161aa431e853f0eb62cfc06c884f0fda29fa06cc98b074623d4085830d12a20a3437489088013052c172884902960b941548e67044a0364004801d001a22ca004c14b003a0aa4004821d013e27b2004c14b05ca0aa473386a9003a14fc12f851f11ee262c004822304d2042c3f6843305160eaa134ce3d029500261728e6704be13ac4c580d90d520e8c47a8101021610cc0048a1314463edc250876f0ef227d450d82691169097e172825f1bf90aa6498814a844b43140a5c14b11aa007411288ab119a35ba112c8d5003a1aa429f86b10aa621ac10e88cd1ae60caa10ac63d0aa61aa434f86990d3a0ba4458813701360fac18a414b803a357c46a40e78d86039a00ec61511b20aa471e810b19a6088c10a82e51cce21244c58c9f0d5223dc3a9814b003a1b0450c875b06ce02842b284de803b236415482e51cce1aa4424898b193e334c3a98e3d01b20894080909d003a0b2419288f315a22ac423c8ad48553185446c89551a7a0474080884905d20b9c10e8ded0c2623343b3894b01b21834154885111b623f2154c1010d321a7c2a68703094a0df4098880f10a213841f084170ad615a45f482a9056d263e4258668929723644aa8767043a212469e88cd0c7e040408e8b9d0c2a23646f6894b01b2183446dc8db09c2203a4b6c54710ba15bc261494b8c1a25b44a580d90c2a23f24b6c8d90d522e6c31f895581b21854501494b996e236630a88d892630b9442480d91261236606c88d905ca2124498491588c20f52482c7010caa263c47848fd95ce2b7c56d8ae515c62a1c56e48ef8a3231d20fac1f50055068657e8f2d0341059e361831b02ce1be246cc61511ab03644b148ad930a3b7420248ab81b2280a454cc7f0c69129638184a490df2cbc148486789223382407c80f15c9204e2b088230d3e1a641be42c991de245447e84791225096e12d8b43059115e666a8df4856f15e4572880f056e355c2d2844d15d205dc32887b30c3a1dc44098ed315b9203e5738adb08f22b722bcc8ef120a23f448b88ad122512966858daf0aca03046c0445d8d2a1b8431743858e02396a1bec70319123f7213bc5a5147d09a68488a2683e70a3c67480bf0186198c1be41e9802a1a5446a81e903e618c40a786fa83d3005400986630cc20a3c1f98634832b18c431985b907e505460a886f8829f33a416183510052351a06cc60101b21d9c017863f173a08740ca82f91a7a053c08b896d129621bc0f4829b06fe202c1e0841c83d3053c03b8268829f03642bc82cd032a117410e82f905d21a6434f8d3d19a61aa43b3802f0c7e1e946b98b9d0d9609dc1c288d9094a278404e82af029e07a446984d9101e352c6bc8a1f084907a60f48fd9154d053e28f83cf0786234c20e84df19f235e40a74385832a036410e82f905d20b9c69e8767005e18fc5ce854f1ab622ac1c283e9172d15e60ca845d01b2087417c869f1a7a1d9c017863f056209a404e83cd07a6) (ReplayFast.packedGroup 6 0xb9c11985070f8104d63d185650a0617c2079c37d001600f400482e701e6066c4938d0d042e08a4113811b020e048c04380b505f6216432583a281e700f400581d11a1a046c173822906fa085c295820f001204d401f863701e6258c197895d12be2584308891e81e717a407981870a3240842c48b21030104d601e800b03a23434083811b02020b9c1138229042e083c1be86c305c60024354831920e20d3410e816b02d233d41038225026a02a417d885905ba192c129c8ed1001089601e800b03a2343408d86a90d860b8c18c810706fa41c40b4816b069a0b9c11480e70bbe035c2f3892d05860f5439382530745081e17381d1042e002c36182e3007a0c643548d0d0236041c1be9071043a05a40b5834d045200240808227041e039c38187491ad6081c09a80a905ba0a3c1128810851f094c4764225900a200c2728800826b041c3548a0b026a0d9c801420781ae179c161891483a30b9c1be803d00161b0c0e1811b022e081c0e88cc8840f0b8c100ce77059d07461be82e7001217dc62b41a18bee0df2091c0f7106903ce00586c305c61aa42f186a1058630fa053c7270849013631d804c810326ec202404d90da19d201ec00b0d860b8c00480f3009a0d1c7878eaf0102346401e8ebd0ade2cca040c04d0016262c78780f305c6070c0778081044a148a040ceaf1e1e0d1c36182e300121aa475e8321200e35642b79019208e0b14314823f0dae15b4334404d814e1aa400580f301020134173822703861b0c09185e318f5048e17185e31e25029e04085fb0102002c17180a70bf241c2053c00901e60204173804d0292089c10b86a900160b8c29386c3145a070c5fb8319010e022405480b505ba34c43fc8b6709f21bcc0538961110a186c27a8808814f02cc05481e7016a0b74622404d85ce0024079808102462afc02680a70015048e2fb8080809b002c36182e3071212141678123009905262d9865f1f810206079800b0d860b8c004820103420b9c0fd8c870f6e02d40a48081038624943e4414985c611c40a4831a834300241008ebd01e6002c36182e31e26121410381d104aa337405a80af05761bdc36a86d7051e06846c887e48343002c07982e31e26081c00481a11ac6048c4f441a1801603cc1718f130b5e2fdc0d0428f80161b0c17180f31e26081c24281d10012337437b86d704aa02d417f84f914190806079800b0d860b8c35481c3051e01743808c7116b20b9c18c831d0bf23c4c14f820106860a5c1b281790c8a08a425685bd05ca0d9c3fb900b055a1bcc4f543658402012400485cb04650a3e0048365038603cc00586c305c60b9c024831d0bf23c4c24285cb059d01360268d0683432d74079c00b0d8603cc171875681e7070c00586c305c60024354828f05ce01240d0812718f617e4079831d0bc60b520d0c04918e21c0436182e300121aa4087829f19ae059c1a18c8703f60d3c0d086591032333c2bd85490bea05e41194295852a1a821a1c123021e1c043548da10c7210cc2f284a90d410a3e0e1800b0d860b8c354828f06860b9c0248c7b0bf2178c83843a38806258a1a1c00b03860a3c59786c305c600241a1825519ba02fc183831a8687070c004800b0d860b8c354834301e603b416a434380161b0c1718cd685f7020c0548688851f1aa400582e303860a3c40c89270246043c17d82e7042e2d444a6803f015202cc0a681e7154d0c2e0438083015202d45a942fb851e070c087800b0d860b8c35484a705d31a842f18b50851f249c5bb828e85cf36d400542e58042008c2de42cf80121aa46c342c3803e008c24b42b788e60f5214ac20d0fbd0a4e43681a285231a6c17180090d52309c5da825484d3162c1f1834d1f31097e23483d484a725d44b141d180121aa40e84215936203820e8c1f91599070e686800b80160b9405d8e6704bd069e44e84511121053e6e78a8d02f502060048080828f28e41d141378caa1c042318682826b041c08b802a8177002405d404b867a074437c400b852204d45c0800b0a8e002402585ed013e1c0c699886b026e044c7378309042e089c01583e7068504de09b804b8096069a098cccd1b91012e09a82910016151c354853f080221ac2b88295001204c426b8f87144a012c56b4135826a002c148825f10ca051c82285071f39051e0058291026a15bc411825f006a1b5424686c10226217454f85470d520fbc1348ccd12da31e40ef88a703461bf416185eb0c6104d60a781c3042a04d40a3825284d30a444d1825e84a700bc1ef41478522097c089800b0a8e1aa438181e11026374415382f8826b053c148800b04be044c42e89a3028e1aa410b822702690856148825f1996053a0e1c29100162de412f41358a8e18fc09a8f4a829f053c0d3c02f1405053e005829104be044c54f81b502a621742a380090d520e140a781c320fe068c14785b3034e400c1e28a0883d32c6474a41c3829e1aa4148800b0a8e0e14004828f0d7e16cc32f81a707c1053e148800b029e097a0dac5470322134a0d1c6630cc203120a7c11310ba04c209bc2690522002c2a386a90c7e2e6c7a58b6b0c5a00a40138015026b130c37381a282631aa431d85ad045a3d2c1f8849308ba04da095ce952132011414941038ca20f6430e400b85221aa40818701170204c40958f7b170a04d400583df15b6))) (q (q (ReplayFast.packedGroup 6 0x197c2cc8be50dee031c31284431ea61b5c1dc8c4904ce0362011c081001600f468880230aa6370401e80230aa62e04026800b0d860b8c00486a9007e027c022810b023a2fac03f8309045e1c9402d81b705720b7450289f080ff042c17186a9042e0c340b680c710e1016e04f8553061208bc39281b70572038405c84470a6e0d7a022c023007a00fc04f864b0016154c0408d110d860b8c35482ff1c7e39bc0dc8217038a07b405780ab01ba34cc07e8efd022e06f201fc03d0046002c2a9804d0d860b8c00486a9007e149c09a81c30202048408e89f3061a28145f5824f08fa0b9c2388fc102920c6418e86650cce1ba41a78b091b62132c2688f4f012a4224393831f07aa0dbc50089f9136e27f201fc04d001600f468886c305c600fc0e1810b023a048c1278cd6807f00f4005804d05c60024354803f02160484083403f801600f401185530102344436182e300120bfc5958137157e0c540958045069e358c19040238102002c01e8d1100120394011854702f200fc005804d007a039401181c30216047417186a917d6124c3164023809a17ec0728081001600f46888009004600fe0438dc10dba3612011c00b007a013407280230d520b8c293862c804701342fd80e501020134005803d1a221b0c17180090d5200fc0078023015202dc5d88ef7058601fc698847b0a3e1a842f083d4807f0394040804d001600f468886c305c6002435482e7041e08a410b80f30a3e070c0858d6b061a2d440638367007e18dc1ea816b00b6062605690b680b70534728805a82d713ac3c190a711ca059c30888e282cf0cbc44b40f380163d9401e40e5807a03cc0da80e5007a151c026800b05c61aa4502811d1a19039601e800b1a22020407985471b8206d402682e30012059c17381c3023a03920b3c2e31cee124c11641378bee013209ac00b009a00f436182e30022042c248820105fd03ce040800b009a0b8c01e80f30bee24bc5014107823a2fac2cf82e70bee08ca079c009024215446fe81bf157e03e2040c00b007a3444171870301020d1c787875d031e059a040c70300161b0c17186a901e61d240838227042e22b40048081007a1aa45cd80f30c7e3dec083820f009a10d40058333085220941718d110e0615341538f23003e008c5d89081063e1d2409a87a30c9e05ac08082a501ae17a423e8c8f09fe113409b825282d721f443d870510ed04de42f81370cda1ecc3cb85c90b8a214c1b98860826f21e442a8b1710c504d6361849705d1041e354803d01e63dec0268435001610a4199800906161fc4412846111b903ce040804d086a002c2148333007a002407982e7157e041c0428d1b07c6285a083c54d163233b41198021018903ce3548b9b0a9a1b0c0048db5020e315c55f80f30c9a19645648561092e2d6c58c82ce810300f43548b9b0b9e0b9a026c00b0d860b8c004804d068e3abc75e8318809b020401e8009009a2e0430b40e59ac62d42040c03d009a154c173800b1a2229240e1810b01c9013602682e7001600f468886c305c6002435480810e0231c464381c302160c6418e8cd7069e2d6409b8135042e05e439581b11e921fdc0118131099e36da09ac1c3007a0484005813705ce0204080804d026a083c0d68a02826f18140404135801231c464387011a221b0c17186a90a9a0ccc7bd8b7f18ae2afc0988135023a08cc39a8021087504d62a6908103d203e429988fe8103002404086168257346c83c4081809a0b9c005803d1a221b0c17180090d5202040e1810b01ca02d405b8b6b190e19a418e8cd70dea133c2e586a081cb086c11486c305c60024354847111f62d4438f812a81030b9c10d8229007a002c36182e3214a013468886a90a9a2e6c19985cd0d4203940408af302570c1c148408181f24204040404d85ce002c01e8d110d860024026898b068e3c3c62788f1031e11c430b404d85ce00f400586c3009a1c046388b810e7623c431c8da10caa151c1a786f5026e3a741d2404d807a002400582e7009a185a08bc6a90aa61f5431e81071a221b0c1718009022e39bc04f83150372062407e81ed0d421b9406e80df081a111a08bc5531b8218f43618abf062a02540228d6305161ba40d18321039a340a07cc1e9062a0114052404d820e344436182e300121aa48528229043618ec2d6886d009a101463486a11236009c08580f9064203f40f9834f20f2154c43441079a221b0c17180090d5215345cd853f0c7e18ec55f8107023a08cc6b182cf00420c7466b84cb1719041e199854d0e061b0c84081e916b615841ce866316a903ce0048abf0a9a0484310831516b604aa01ec00b0d86002401e80f313160d1c7878cd31c7a29047578fa3033207ec08b81231d7903ce07985fb007a002c08380091681041e07985fb001603cc638870105c600f407386c300121aa44938d0d02f2191408d8107022e0be41148c87042e0c6418e855d02d605a409a819b034217b46b583d508ee1a0458741a1807a002c36182e3001231c4643831d02d205ac08d86a90aaa097c1af83610261066e380800b0d860b8c35487491ad60ada09acda10caa04dc74e890881e7002c01e82e300121aa41be80f312561dac0a1852704a204d40cd859505f2021c77b82fb175e00fc3258fbd0ff21384201419b807a0df4079800b0ed6050c12780090342) (ReplayFast.packedGroup 6 0x154403b90290a261f9c08a839307021a6c34f848b2102241c56c8247041a09e46198ea906c905ae3ef84b4828b18043098009036a153c3258d910292051464b8e5f11963fe42708ac7079e1b3412587c50ca209020a2c1b50c96153c1c58ef30d4e180430980090d8605ac4658ff903a213841e7841b084a0f5c04b809d1f86092c1f283e910e627fc3cc80c5069e05120e8c16b0d86192c2a7838b1de636443538009096609342e3869b0d3e122c613812515b209bc0fc416b8d86192c2a7838b1de61a9c03b8513195a12cc126810902321a6c34f8c4d15b205ac12382951fbe0a6c13c41b58c020024008820f0426087c13581b51daa150c2b38b751ff20bbc3568e6b0eda1f2c36684e11c8e074407683170de20c720dac00903690df628586010c260024365837d070a1f744658ff907120dbc1c983811876241c1238213194e092c3288f891aa90e261c28e290b461a5c34d869f0916122408f8b0721650e1603b8b7086fb0df42858549001236441c58d170b8e182c2098b9286fb00441358011043e084c0048375066628b436185490d4e2dd43ef8afb18624044183885a86eb290c49a43678a9a07846ae43658a2604545b143618c7a0fa41bf80068623027c2a98e6f062206da1aec55301363f3a1a9c2850e49087611b859f04390d0e1f4802a866f09342a9838b1a2e171c19b811f0e4a0a143ef43378426087c6148ad8866b11ac6894327888a110c37a43218e963ea218fc61707660f52188c0ef1cf10c365288e791fbd0bfe1e4901c85f73dfc741828d00550be6014902685d30dbc7d042c5858a25a209bc13719d6295a173ca7914d615f452d42d58c7a0a1c4f6809d012e0944041884d13562fcc3ff81a307ca18ca167c7010caa2bb455e841507090b1614689aa854b0a342f741f9813a0ac20f9c5b30cbe430c1da86010582400a0edc3eb08ca15cc34d81f282cf1b2c0058fe682730bc4145404b8662059a008c04b0022002402d86cb1b6a06aa025c01100b6250201fc2470f210046008803f1b6a24da01fc0111b6a004449a81db128a169c025893b0d5e0aec01f893f09d2230c36683750f8a1f343bf82390f1e3c3c757818504f634fc31183db0b0d00fe15d89390d4e076c49a82eb124615247bc86c306661c0c02383471e1e292c79c803f17f604e40fc404b83b6004449a82eb1246016c162893f054a121478984f91e1e3abc0258b35200e0a0c1c08ee30b790b1600882c38eba24d215dc6af1af904d66048134856f0d341248f39057e09e214fc7030d8623bc057820b86661b0c0d186f51e7215a4629414786e6128a05dc6a7090e2a6c2b340378e121b0c19986551b4200da025c3470d860bac8318e330dae012a023c6a7090e2614385403798e2082c37a40118d9602ec01781470d96248c7e289350f8618fc4f68a390e1e13b416680470106373c069801112721a1434384e1196601fc0bf8183006e05846b3859107620a7a0a3c9371252051c4ac42a7864e28da152c9390d0e24da14fcdcf1bb60f52148c48308a90a3e1638278851716ec5a3426780122c32079c5b701e509962d9872884bf1a9c84542538daa117205ec0bd001509462dc87ce849b1224188420b8c8a082a116cedf1455089e00a83f8844b154c20f421d859e360a103c5410b3908060438352819b0af406641f3866e14320f4c97b14c907462a18a711c8d04de09b8a62839b0a1c83d8fa6808f0a1c27680471472004400a8257037e1a7481d8e20837f119419a83f2835b1a0c6c483cf096d04de547868714e504d635384850d92050c4858b6505aa038e1d6887281b311d403980e280b717dc01e86cb026a016c292813680b706b406c813700b600f430281cd0c9218342bf81bf008a06c434a8c311375073601e80d90566016c6f289d081b300f4365813503a20364324805b007a0e0c1ca86050c1a06c402281cd0255074601e86cb026a0e541c180d90c920dbc02d803d0c0a18344be81b1008a21cc3c881491fa6392436641cd90e61e4206cc03d13a203646f2805a81b300f44e8813700b63abc436834701b1071e1a68249138501e608a8078838702646f741bf813204445334045808a31b20daca41126904de09b81ad807a1b2c09a4137826e016c01e89350d860bac1a38a43063606b45b741b1865e1ff20d6c4870a86419425a41a18d860bac1a38f3917f60b1419d419b868e2304520416d890a13f4048416b848e32c209bc05b007a05ac0b68605026e05e649a8eaf04f625144a18d25128d03ae361834701d63aba0b6c03d0d96016c49a82eb068e389409a416b807a05ac49a8047056505ae01e892282a71c0c685856511f22d820a4c6af0d5a29f209bc60d025504d63068676825b0cbc2ba412b92fa13947e941238a160eaa090c69b18e5045e0968182820f174c636816281f732347238ab906ba2bf2079c2ed08dd036614680d881cb0f2451e40d9872a0e0c4b440c7851a24f2055c5510afe221c703408187d61f5c22c8285005603dc6ee8e1b01f60992023c4ed008e27b203fc18302fe071c0a9405b807a3a42026c1eb02f9011675e824d166100fe599833c807b1b2c00540238a8214ea005c6a900160b8c01e804d0102008c4c58f0f1d5e063c01f87690506282c24786c3068e34443aa403f9e1e063c7578c2d068e262c36180a112a2)) (q (ReplayFast.packedGroup 6 0x1b2c2df8617013a004408a855120521f9c5bc909907020e4c34d869f09161f7c0528247041a031c050409d8b7e1b2c30b80770a26000c135809d02fe391c3e880970aa21f9c07c834712ed027608a80978006248a036c37f04a20fa414e828106550176197898680ab1b0c477834d0631014e19986c304d1013e2a4816a806f10440da4003807a03cc365800b006e000c02785bf0362014c28181430d8a0ed43488721074e2ed441881d7049e158c27880c500da264a029c6cb026a140c0a186c90c2e014c38484731766004402a80f1012e32ac0f280e90e46031201bc03d009e3f4c02e812b006e25f435781b100061b2c39881e90a9630fa04bc09d071e182a01bc04f12fa11fc00185bf0d96013c28c861707ea00dc0f4905f1311017602781b1000601742a48c3e80bb000c02781b10d9616fc6418616800700f402786cb0cee013c04b81b10b7e04b409a8137036204d4001405382860be43e0805310e61edc3c840038a0e050c322800300ba31c45ac80f1018a1fdc0688073056205fc68f8f96825b025c2fd8097025a04dc027846912fa3f4c23f883702921b343e28771093e0dbc05c817981d624d209bc04f036504b604b85fb009e025c0758a1d1269025e01e809701e7013c5c44097809e16fc3658617012e30241da8507028642145de8721074e075c12780f3025a192c40e83590e4e01b41c783d4825b36d40d940f38f82002c11a4097825a36d42df86cb009e04b409b80970c96185c079809f106e1b2c7e9898312fa1abc07acb910d9903ce363893511d620dc7e9897d0d5e1b343e287711eaa0dbc521864b14823abc1a38d2d0a8a09fc460809d014d025e32586170d8e144c656854f049a0e2c64b8d171de61a7c626864701e6080c13e828520e203d405385090e4e025c18f80c4826f04b402785bf0d96185c0088d1103661a9c2898115026e40a42a89081079a0eec1c9816b02fe07c409f8c2a825b013c2df86cb0c2e05e436381bf001604b432586cb041e16fc68f8fd3130625f4357861108fe1b344c4819d013e408a0cec93505d623ac0ed819d1c4106fe02785bf0d96185c0bc820f195a046c08c8fd3130608d430881fd04ca26220bcc6cb02f2002c0d9c6cb03d2260c343897c82f324ac365820f0b7e0be47e989830d5e184427489890d9a16cc3e280bb0f2e06fc2e489cf126905163648503028632942b284d8826f154408a81b281eb02fc09f8b8f063901a61a78c54809f01a407a804f0c02184c00486cb026e154c0a288bd0fba232c7fc81791772425a0bcc4ef1e2a1f143e58e430e2a117a0a2c64b0aa63c2c0308105022207640ef814500423bcc1e382de826f002409b854d186e1f645dc413780121b2c0fc80091e160184080811103b2077c0a2882f026e20f423c8832828b141c0a180e90fd2031209bc83909de20ca074c7a7075a2ef2034c0f5009e1804309800901d21b2c0a488bd11963fe414487310d9a01a43e287cb0f2e1c5452340e980ee03d407485190a9a3afc0f08d09030604440a280e901ca03d2074c0090c2618040a480f5009e20dc36687c50f961e5c38a80e90c96027c09b8e4306de13ec5408b91151d04de5398a4714dd03a60a488370d9a1f2c38a87c50ee21e5c18082e7026e1cc47218a5914be20b4415837706e22eac23f85a51cd61f143df81f701d2281a0a2c64b013e119c4ad8413198e06dc16f897102f221cc6618a6081cb01dc28c81e11a123afc2a68703185e0a7c216836701ca030c15b89ff07ee0f044058ad880bf090402f40f581ea05140e882418a9613fc49941d181ea051402780090d96220402fc64b001203c47858baf03d60664137826b05620aac6b9808b104e017a0ccc00901e201dc0e889c30ff609e20cbc64b033209240cb40f581ea00243008145009e184c14a82490a96052432586cb0e0609040cbc7030d86119c2a5851911de10b42cb80831dca065a14ac0f50c02051402786130a9600240a4864b0d961c0c0cc8241917a1f744658ff905121b343e287cb1c861c541b7860b07fe025c105824a83330ccc38186c308ce152c325851900ee30c430f84130b2e07941bf856902f20adc3a587f3198d05e6325821313822b640418cc681eb00243008149028a013c30988370d9a1f143e587970f0e05e4107819911963fe42d280f5047624d42ed82d5048503d6004893505d60d1c07a41998d86090400481450c9609d41378249048e24d452188eb1e1e29046b982b10e4e03140cc809d156e333a13ac6c3001224d41a38fa2848300243008149009e20dc36687c50f2e083c0bcce6b1285051602786010c260044139826b04ea00240a282c300121b2c0a48179117a01a4144873082f30514004801104260dd428c801104821c0c14f8179034225d2120c5410dae1b743618a4118623e5c0c181e504161cac3f2414580120044365814503a207e645e80690d0e425a0e8c6c900123c2c6188f96828b052441b8a28809f05142a8804f0c960bfc1c5824d1cbe3bcc19b8222809f05141be86010c2606d400486cb16da232c7fc80690d5a425c228804f09c21b34037c7cb0e2a33aa027c04f0aa200240e882ed048e084c653824b0ca201bc38e82e903f101be34b8695096608341b7827b135d013e04c821f00de0e4c08f804e83f30094176824719ad074662c89b8836b) (ReplayFast.packedGroup 6 0x260c03980a30c0a025c079800505fe07a4075810701d2031c01e8609006e260c07980730146181404b800505fe07a402e845101d6041c07486c30792013c1e180f90456172c02c80f703ea0db44c4812387ae19442d4861c820f11445a78a5481f3192435285d3024226ec0b881c281eb009c04f8b57044903ce7e98a8281e3263c6dc40a3807a17dc05140e993022a22072c983012e07a4228805d18ca095456689891362324a071c983106e03e206cc03707060e543618058814700dc0bc405d80ba2a7204bcfe11545022e32482b318690166439805880e700dc33b86090079018607184f080ab1a9434d85af00a9017e0278649020d0166015813b1862337418d40558d9221cc633802a809f19242d882190ba500fe64887e4807b00dc0018f1f01e600dc0018745118900de309860d006e00f42808003012e1fd201ec60d006e0014001803d0c2a1fd401f8f0b00c203a405181eb009e06641378058809f242c1d68ac4807b00dc00186150fea00fc07480030c2a00dc3fa803f1916017c00240378c2618340788005000600f401b804f0e06180407280550416068452740558a3201dc16881e501b2060c684808a809f03c4027803780062a5c30a8037007a000c300807314f6000c02a8a930d6603cc366806f14b903ce0018a9880ab28842718b00806f03c400280370c2a00f4078800500062a5c53d8a8b00aa259452e82c915090156560856707260154079403d81e200140cb800501e2180432580030246027c2088a7b15262a2c359803d106e03d4536412380062502055c397015504562ac8a7681e3183400186150fe9025e0a18503133e0514381809681631524091403d8006185454c4005800a00f40584005800a2792039c003151500f6306800313b900163a2860900061854462400381e2002c0788003108203c401e8003026a045436183330a3210b4544814d1906001463883f514ea03140f4848103ca01cc2fd8183153a040413b414d81e2045409a8519085a000c5448703007a2a8c4a481e10a9a2bfc30f859b187e0a7c54181e90aae2a741488988822b03c401e8003022a295417080ea822b04d40788003152205340b18115185a3c3c3a38a89030a2a0c08c8ead1a7d0456078800315222a8c67e811502a62a0c00180f115462a4433987bb0f1e161c2c284e10ab2391c5444163800603c452a415388a21044532414d800603c44a4413581e200f433b410b85c6042c6868135042e36d20a4c6a30dfe2c52078c745007a03c40a486bd1a1a36d410b82e30bfa141409a40f1829a1bfc72580f1065a22e20a6c03d0dfe392c078897882931d1440d85fd0d7a052401e85bf0a0a042e171810b026e0bf455f811d99ae1edc643831b017e0532085c2e31b6a343408e810b1ac6335a0a4c03d11420cb44b34137965e04d609a8cdd1d6a335a09ac31b06321c7c183412b91220dcc449403d8c2600f40048615179e04ac3ae80f08257000c004803d0c2a27945e78815049618040018009007a2f3c4f28aa312922a743288eaf04f6343c4d7823906de1ecc27d812a80ab0bb402a412d87da0e0426440e787d221c204ec24d120e0e6408f84ba807b002401e80030c2a210201ec003001200f438389490a9a2954175809c818f0bbc3d7403d8c26000c01e813506de04b4004861513ca2524300887101722a741eb844d0b4a039c1758137018e2ba209bc2eb05de21c404f8ad707d2310c11240e781ce27fc39341358012185455140c78ca2187201ec615007a002400189490c022a746aa879d0eee031c53a81191eaa2a0a096c03d0012000c30a81ef00061854300800915462a746aa87970f6604ae5488ceb14c90166135874700b1046654880f99f9229d2038c13f117d013e03881190a920274176804e80e3143c2a48acf0d2e1a7c199841713fe15a406281e500e100f601e80030c2a00244a440f38a26159c07d8029033501561098cc2807b00dc00480030a2a2792001c03d001e008400185bf00aa08cc6da81b080ab000c01e8009102d00f601e805500060cc445040f18d860bac3ab40978416054a02ac055000616fc04b80d18ed6002459c4097800602c4068809681d3050c3648f0b0a0e0414088802b14320eb426d403f85da00fa068c055018f050c0e380610a0e1fa44534055807a0152058c32f12cd015602a832f0006259a04ec6c313fe23ba02ac05500060274233870306ce248a04ec6130006306c001809d0c0220dc0a486cd0f8a1e5c05880550f96275472185c106de1e1c03b863d018e08ec12389df0bb6193c7bf892313b627444eb8b91068e0ee2063c63d041e000c13c8275066a37140b182da816339ac4ef409d8006027449140a5816211ac1db409d8822015601e800312460154052809d000616fc0f0851900ee060c08886c30e0630bc21882b713fe1a4c10e40a58d963f4c0f482bb12f9027601e809d0c0206ca04ec149000620dc4ea873113a5015604e8003014a00442a4850f19e2013c17681fb00a902962a481e1022a32045b8409d9256000c2df809d1f56000c04e8011022a154481487e716f20e4c67f848b19461f6c05240bb921218d42228440813b027436580030b7e02ec06380110c0204542a890290fce260c7e9836f072633fc34f848b0fbe1abc27488c3014a093c1458988818f1804118409d8006)))) (q (q (q (ReplayFast.packedGroup 6 0x6860ce85610652054a0cec5610e0615040ce81e5036106760e48edd0ac215040d0844105961bbc222819d06a106862b08db9004e1e8c21386971fba39cc2a085611b72002c0d081ab80ee03420d0c1a10b2605fa0d0c7031aa5066e76e870301ba066c74d81c90ff60af40d084270d2e211c821855e8343072476e85610a821bbc222819d9f6a23bc0f3419b81ba158438185411f321bec34b82bf0a7211140d5406d8c0a15843818541033601b429e8539038a1a5c37c8b2301c6109c73881931b1619a428c8ba0833715840ce8db90335067630285610e061504222819d0cd206840d581b1a05a145c01341ab9dba158402084410f623f720d0c1e503ba0a4a0cec5611096066e005816a833312cc25d869f09120a945624179951205e4541419784862a8a0c8c1a30e8505e60bc8a64829b05344f3418d8a22144c013418395ae121c12b80431fe505e676c824a82e3146451a416b8c1a03420b1c0031e61054e0f28026829b1c040a64151865a24020a6c64302863fba0a2c6a30d5203420a1c6a90d4604fe30980d0824f14c41a0412582aa009a08ccfc702a1044e3658026820b35b400c40fd80063f52021c04301de06a409240a381461854040c081111503d624085288157302c05540b38f5602ca06dc65101b5039e07187f0816f1ae405b40e38ac2109c1658f9881c304a4093804919a502ae26e84d4811720dc08c408180060c8c45b4059800640d40048298809f000c0058cb2808b064424a8ff2802b005439282290299005602280151cde300c0778081010a027c352804f01c60e1c5ab88711e5a0ce470a8e7e809f00547378c0301de0204042804f073626ec2bf838700560a0c02c404f845e0ae400a8c03010a39bc07780ab008a16ac04086a50326063414b81bd009e123429b83cd088e0384004808b079202fe0018a30808b1a54022838d0afd016668d8e15028501162d58045002a39bc60180ef0102021404f80e3070e2d5c43880591c2a346a02cc0151cde300c0778085043216ac022827f031604fa022c69517861a6400a8e6f180603bc042809f0e4a3bf410c822101c6016416f8b5701c2011468d4015817e005404086a50b5a23a408285ab028a154c3ea86cf0145020604085ad178621b40718353005502061c380e6802b044c05f867b0cae020407a80148103154c04f81b9038a195c05f886d0b5a2f0c35287d50cf6182404083151cfe03f435086e104a63c141f288a70145044e3528649173502fe05f81530226195a0a9c0bf0aa616ac524815302c618341844163813e154c2e880e31cda088a0a9c3870b5e15fc0a6c2210c1203420a2c00904520c2205fc149004f002c0514015828619240138015070e0da437281ed05fe02fc3d08732811739bc60180ef013e154c3248311061a013c0c9808a82870e34438400d85060a340064135800640dc09a8009139104fe325872706ba0b7a09dc727088d04d6001841c8247000c0d54115822a0486307800a823b000c81a41158c26183c068410f805e2102085c517166d041e0018fd081f3235c467845111bd03de00182a7150503ce21e8c4081e312bc73c40eb89060452074c11f0fbd03965fd867b0399038e1158219005503660018fc481a3000c20440c78c0e180c05bc0030167002c20440ad938a3542054c08301121082053c00302cd028e00187c2812f000c017407b800640da039ce210d3a1192036ce09086101a632886b480c3142c2e3405f815e02b41a8405d9622141c739405b8392072c1944059817e02b416e40238b1a37d401140559e5a412a025cb4b017e00f2022c2bd067500f606e82dc806f09647e58cf6800b129c1af83d4800700dc00187450015000e0028003007a20ec30481b1108100f63068005000620ea01bc037007a17dc1718009000a00dc43680b7016a02cc054801f1e32002c36187ab16a2180c18e84cd01e100f600287dd0c1200de00280030fd60cb441d8009101900160258005007a00dc0228d0d0012012410d8055123500f601b8005007a099c014859501a100f60018005001200f42828037806e012e00285fd001500de002800b0c12001401b800a808b36d40024037800a1d140048003006e00f602589c7065a244a01bc2e300121af40858d0d021e04746da40058006001401b803d00e61c1c02286a50c922e6c05140459e3e2a6201ec05900e6050c3648005007a192435280370bee141c0908045009e174c672822b00c1011628386050bee050c32485d10776421402283a680b301642fb803c80b301cc0aa803d014600dc00286090a4a18144c180e3012e016402d804f00ba337402f81e908a203ac1a680691a920b747c6809317c601ec5f840698c12260c30280e5012d017e01e807301460014324809f0aa601a41a680a680bb001401e805b009e016401b8609130601cc05185250c0a025c071805d0c92017c11580c71eea0c5c09f813b00da07a410a845118f901b6015806d05be21c44c4844d0245031e01e8005006e016c051804f00b218244c180730a4a181404b80e30c92031c18b813f01b207a407580e581d20f4407240e988a231da072c8ed12f1036604f855314a6029c77e88ed04fe25e2063cebd1dfa039202dc037007a18240398605000a19241ca85d1071a0e0c06c804500b621cc83e828314a9016601b803d0c12) (ReplayFast.packedGroup 6 0x9fc07f814f056205f45f487f70079007e02f8381072212145b28cfd09f2000c353801f017a20fc42688c1200e012c7718866817b000c02f801f070212145b284f90d4e02f4666802b158a04f402d817e817b33f427c80fb017a04f40848ed11776067c7cf81c5077a05ea05ec6bb0006017c00f8381090a2d940158ad9042e034200fc381072213e42428021003e42344218ee30d821214353813100020bd202fc391090a2d9400186a700021b0402f8ccd046a1854087800100be0e442428b650d4e1b04666823500ee0e044638ad880bf0eec67e8d91002213e459a86c100020e041c8848516ca136c09e900700be03840108d77017a18544a440e180562134854405f8d82121427c84d50dd6075c67e8d9100061a9c1cf805f1d0e2b0a025cdf7009600aa067c2e50d4103364f48d070dba0e4c40e802a817b08d4185407d96da2eba036c0890685019e454863080b70ef41e58f2680af024c067855509f20f52025c1ff03fa40ec66f403787822bd200eca950561002e3fd8aee8003002c3cd800b0e8a000200cc7ff0675000600585fd029a006400180bd02420074000832d064603e4451800b0292220a000c00b0dfe0024725851109c204ac00081570fc600dc1928994806f00240058e690ee21e242c185571c9e012a000c4e10012002c01b86ff0d72048472581190a220f2469583d300ae04ac0008bc717962f3403381011c7a2edc02d806d0aae2c8a036c4e10012160c3c5877b00da26744df89b509361ada036cbd10202175c5e986f31429019e00586ff0d7200247258119025605945e287370e72016c3cb87710f26052c2c1820f0aae2ff2000c009024201b4227845308a204ac0ae8159019a00046008c0d17ea0d6c019835501c21c5c38c8b1d17fe1d4439e82b505460dec3598ed30eea1e1c68282f70ca601f2000c0090256002c37f8e4b00021e5c3b8814b0062019c16c813280030024090806d0f66114c000866e819b0024090812b001634ac37f8e4b0d52303c60b8c0706b61c6438881330f12160c2ab8329019a304a070c0ef1b860694070413380121e5c3b882110295012e2638133098a3b4c4ce899b0eea16942ec401d80160534090800907a60f3c37f80030d72392c08c803700321384354804b0aae0ca46dc864f02a601b400e858682a7054c066815a8297052c76989b51cd626ca0a5c9bf1cd626f2025c00b029a048400483d3079e1bfc00186b91c96046401b801909c2054c025814b0f7201b20a5c0090d52002c3278cf7019a00dc0ad404b829a0064270814b00120484036800b000600dc37f86b91c9604640a683cf07a6054c025815b97aa098c61e415397ba317c60a826302b204aa05ec6090015006600c8153017a0cb486641538012054c001899882a70024192812a829b1eac00541278326049a09bc61700ee141c1ea412f831e094459f84330c7a26ac374863081f7121c68b80fa825704ac44980a3196e21fa095c12b0226227a095c88910fe1264051812f112e1e6c44a8149112204ac44781370f66183c2fe806d034e226448781770c9e2e7c44d41378f2e170c29085c8825f1824013406d80062684097806d0e8a2732097c325113904b60a689028167000c059412980062402085c489025902762a8809c820b000c15340f180060a62073c0031465038e001903081af000c81940978dba06b2036c003192901962d48eda80ab1dc43bf80f480a7011c3a280a300060c9451d4047800632ca020c6c100c90066526800900062aa419189a4802f158438180190742025c00b80470047002c4a440178046006435f8edd086a039c7a68a1715661584020801700a6102c1ee40178032008c22b86670ac21c0c1d08b27086a3b7400b81cf0e81010601180190d7e3b7421a80e71e9a15844118541008214f2011c0470016006422b806d00462c0c09486a7090e035a011c0e300061584381801907421afc50b80230d221a7c233805481c701b400185410ac241dc023800b00321afc0d7853d0252064c468406d803214645594023808e002c00c84570cce158438183a1164e2acc35f8edd1fba073c59183e31596008a023c0190a2e2aca020c00311a1006602080190a2e0de2020c01903620de2011d04b0ebe143c5f740199dba158438185410032008c0f181a51fba14f434b80e30642039a011c5410ac2006483b87030082011c60c82a90d2e008a023c019008201b400585410ac21c0c02386970a723f74078859712de0d2437d8105047e3e9a078c019008201b40ba8026808f0064020806d001615042b090770862038c2138175174204a40788abb008e060c334406d8a82158483b8edd0e061ae459b84390a36016c0708b2280832c0c2a08561003241dc3818333085a1b0c8238041025e164c10388290252002409b4041997a0e742b08703208e0ccc76e854103c213cc61c401980063b742b08541021601b402080190082054c03640198392002c25f85610a82109c34b85391fba00641a880c3004e006411681e10af1054e76e865b1872009a020c06d0ac21c0c7cc86fb0d2e196c32e8fdd02a60102036c06d1dba15843818541033606741948f990df636bc34b864f0a723f741eb8e73038a06840d187590366164c017861707a209e40bf815b041e245c45d891283671c0c2b085410b2e0ca40d8c519004d)) (q (ReplayFast.packedGroup 6 0x68c09c87fb01a606dc0dd8e71031e2c4402e81110c6a01bc05540c382861a8c3528617017a02dc0548273012a1b6c347868d0da61b6455e86f51d0e15dc469880717d2034c0db80a11ce218c205ec68d0da60af415f86f6816f026435186a9129102a635186a50286185c139809509fe02f405b80a8817b1b6c36990e721dd026635186a50286185c139809504de1b4c04c80bd048a13fc0088aa121ce02dc65c40bd8d4a1a8c354809681331a3c34686930db20af404c40b785a20b340b040a98db61b4c65c83aa8133350c18c802e812f010400f40958db220746b440938d46009a042ca4b01c901f604380891b4d01ce178816e80df025431e806d08d63baa022c2870c7e01f41578d4505a2087c037807301120112037c2870c7e01f4157821f1a8a0b44042806e80fb020c0498099008a01be0c7818b0321012e025804100d3000408380010d9605aa025c0030046029c025800100b200bc36580270c7e1534381801703c223bc30f80c30cc60a040ca40598a9a3afc3ec404b802e000407186cb014e012c6bd8026809700044e88003005e029c381802300020ea4025848100b21abc08240598a9a000408284e51c3e040484088ef0225013e2a584670151008e34686c300461c0c027806900b200e40b340598046013c34680590c7600045cd892280b301a40008059012e1b044ee89d30576275a034c0010d72013c52a80cd13c9016634680230a7e013e361802f016e008c00b86b90d7e04d438180010d1a013c3358a991512092c0cb89e5195207bc3458a64809f1ae4000813f01f900e62a6831280471ae4011805900021ae435f80bd004601a402780390d86014c0378a3280d3008c02086b9000201a400081068073008c0208001020e00e435c800100d3031c07e404f9e2a01ea01cc04f0d86008c017806907fa186402080bd00021b0435586cd0f8a1dc43bf810517563d5401c807d169e3264227874e80fb01f401140978d72025a066c6950d320332011c6b9017a00040298a75019e03f405b802313c901a634a86970fae1bb470d40238d721afc09a86c100022a0c54c80d706de2a1c5328a5500d2113405c802280d3000435c86bf026a1a54034878d0b0d01a638a80690cda098412540d783823d5205bc60d016d033e30980b6819b37c43778df2809f1ae402740bd8d821ae4000808a8167342408b40af8df2112c37b40a3812204a2025c04b001203c204bc00102390246191800104ba000c01e80a30122291428e80b28123097406c407d8d9601f2040c18d071609347ef407d8002035a02fc00101ae000401e87ab0c2a000402f406786c60dac2f9405f8a3a020202dcffb121d015e0c685c680971b2c08e40459c420a1c179833f06960642020c6cb0006009c0b3802f0002011c02080f719fa047434384ef01ce2cf431e80d7008a1f3478a81f300f5011600186cb02ce009c67e811d09de1ddc3c280f520b1010600080d90d96009c03b8047000600bc0b384bd0d5e13a436687c50f9a1dc43bf878f194204745d58f550d0e11fc080836f01ce18f402084c1158e035a020c4bd000601fc0228faf01ad00fe2088026800f154c31e8007084a026c036403d807a1854092403d800605540a8401f820e2a6200ec01f003a009a00fc01f003a13e400184850d76392c36b89e907762d2200fc01d20c61b5c7258026803b007400f90630dae12147c08cfd00063b240178948803b121400f8f81007e183c00e82d301a1007600f8d071b222b0401e803f0c0a12147c08d77160a05b485e83ad20c61b7427b8cfd003a18ac3de87e51b12015a00ec01f007e181483186d70dba12147c08b65012e184c00e403d805200f201fc01f09ee13e4001803f0082021404480b5170601f403982711d71010600f8ac109f236442428041007a0242020c01f20c61b5c36884851f0206ac00f84f709f236441d68d07160a042c83184851f02000c1ea8d891d5635144bf825e807f007c83186d70da2341c08486dd090a3e0427b8b6519fa364400186a7056628e440e85dd160a0a04142816d05ea149c1d690bd1936185c09b807704f20b440c489d8803f12145b28cfd1b22000c1c0801f009615242a184b1007a017c020803f00563fac0f58cd100b6231a01fc03f009612c42a4801f0c7e363c03e87c680bf04f4803802b124201cc421403f803e36846c88381003e012c2a1803d096212145b284f9005604f40be8381090a2d946c8801f0096150c01e802b027a152467e84f900061a9c0f58f3d007e0a1c167403f8c7e19fc0ca803f12d6331201ec63f0b7600f2025c9e902121a9c00f83130c7e0e042428b6519fa13e46c8800300962c1438d8285180a019c37488c106ad012e31f8003010a021c04480731212210c3738040807b0a14033401f803e0e042428b65007a0084025811b11cd012e36084f9090a3adc67e84f91b2200f4010801f090a2d9435381410d82082410285dd0daa1b744f481690da2012a026c60101a1012e068827907762fa42bb84d4807b017c1c0839109f2000c24286a7007a3b846358d290212423442182f51dc61b04067403d99fa017c1c0803d11921c6c8468934807b007c02f8381090a2d9467e84f91b221b7425885dd019a04f4025804d0079012e36e8c35052e02bc11e403d827a20742428b6519fa36442ee84f9107e) (ReplayFast.packedGroup 6 0x4114300806700260b04015401b822a03f40b1800b00a600f40048003003e169c00388450f5a1d943cf836f0062007407b80eb00be063455c4007802e1afc0b1803d001200e41eb83d900be00bc6bf8535145e3ed42a381270dd61a7c00382a10506006c2558111004d005e08a80fd02c6002c0298451007a0024001801f0b4e00ec328871d02061874018805f07ae26a4017400b8006007c0b1803d0012045407e8039002e017c1ec8025007619440328cbb1caa1eb408e836f0f0a00742a4800b031a3454714402582c600f4004801700be0f64001801f007210d401286dd005a193c3338845005e1ea43f88773177205cc07b84e1031a14b408e402d807a000c00f80250dba10d40b1801700be1c0c01c87a3030e408407b83490696155c24180c500161e0401787730fe2032c08080b1028e0472012c025005d000e01f81630006183401640038006008c08a80fd007a002402080db0069010632885d5022a0d1c1758eaf010a09ec3818d0f00b6014a001c11501fa00f400486510b52192413680530c1a00b424e8002807f17dc01d403d805e205402284088007000c01a402b80020cfc0c9802e8043192c0104009812200ac004824a8017002c0bc403b801604d201cc00b108100de0058a54806b002c522403380162792017c00b129100b6005898c8057272c005c0690056000c020802f02ce1c0c005402b8002000c82c401f8246002400f4013891216d4009400b801600e2014c00b015900960058b9a8043002c3d2401b80161012009c00b1e69003e0058f2e800f002c36f40059036009c0028cad023600fc49a400580260014003800f00160e2c22483350a9e3bcc57884b913de1a6c245801b0a5e008404f80a1058a1ba417d40219de63dc47ef82c5051a02ea00dc54f0716112419a90290136207c0dc818b03d9003e2a7838b000a001c2248ef30026043408f800f013a03a4015801b013e02841f4836108660efa00dc0050a9e0e2c00384490026003c08f810d084601b40404011889237ec3928f950559003e005811f071611242a78ef30052003c7ef828d025e01ca007c09f035201cc0504007800a0e2c814801b00c2119c6088953021a001c0218072800b0004009838b0a9e3644013818d00ae12cc12686970d3e191c010801101a2003c03b840f1fbe1b545258601006e2fec002845b0ffd0086009854f0716063425980270d3601f40cc4013831a397a008c12d1421003e1c58d9100ea1804052400b8126002c35186a90355002e0a18011001e002c5d38b2500421a9436986a30d52024c1b3801f01fa011c02084510192058c4f2809f168900460128145001e002c5928013173217fc010825d00221c5c39786a70d5209e40248f971fb603b45b9830516d100960058b5f0126009401686a30d4e1aa408e402da1c2051400186a90d462914007800b00262e64031830304f211fc10786010e2604d2012c00f0d4a1b4c35186a9014e0d9c04b40118d520042009c013006a000c64d800b0db20aac00780930d4a1b4c35186a9003e01740b383670081004e00181fb006a1a34369825a802300f4035400f879e1a34369800f087e10f437a400f805a003c35186a9009a0342007c3c10baa003c019800b0d4a1a8c35386170022004c275885904f20b1c012818101be0724062402583a6238418780251b1a01fa009c0110066003c35186a50baa185c025868f0d1a1b6434881d709b600ec470830f0026080c31840138026003c019800b0d4e1b64354804f13621cfc23d80d50562024c1a880a10165013e35186a50baa185c1e3800f0066002c36d86d91de60a3c39340118066003c35186a50baa185c025800b08ea2df4008828f01e5012e36d868d0d4e1a44379804b09aa014486e8416809b180403d403b801609e2007c00f006b1a8c354804c805b002c5d4400f801e02a2008c6a30d4e1b643548010801f1a3c34686d30db2003c0438089016a18d45fd4011809e016400887f8801f003c0058b7a801f1a8c352861704ba0f3c1e08033078e003c00587ef0b1e26c41fe8ba3174a2c945d4803b16be00d45a2802d1a82023a01dc15f0119003e0078b2900762c7a01acd230b1e1fbc04f8be680670514107844d0d4a1a8c35480fd003e180403d86e31cd500c608e837302c50086354803c801f00cc0188b8a80171b640058035001e09cc40e400f8d52002c00780210d4a08dc01a8613012900d600780870042020c38682d6801702f4049800b028a01dc300803500e2026427083c9079e01bc01a86db0d4a1a3436986a30d4e1b64354804b026a03dc00f811d01ae0dcc0b184250836034c19380c480df01bc34986a30d4e1aa40548d7100962952054c68d0da61be204cc68d0da606040ea8035017d01c636d86d30a32166c0b880710755002e06e8093006a1b6c352868d0da61a8c35386a901ee007c08e80d10c26180403d800b15de02f40608dc511de0c840f5804702762a1c0b1406f8d4a1a8c354801f00820d2c52a405d8d461aa44f24035828a180400186a302861a9430b809904e6025434686d30d5200d484d80af17d2279201ac143017a02dc05486db0d1a1a4c34880c30de61f4c0e98e87006a19a41d884d50a0e229458940358d221a940a186a30d1a030c37987d303a63a1c369861704de02dc01a8273012a1b6c34786d910ea))) (q (q (ReplayFast.packedGroup 3 0x116c2358957109a003400c40178e9a1df402f800907ae33646f18eff10621354805818500761a7c1a0833d00520a0c3009060802700bc003811d00060084029803d00be002400a801f00aa1e2404f85530c96161c240844d10421092005c007023a000c010805301ee022c01780550f123eba003c005000700f4004811501fa058c001801f0016014c228800700be0f64009801d01ee41542ac84e1080e009c1b78079005d004e0b1800900be03f4228803112e619f43b04007800e34bc0174007800e03dc00580530006007c0b1811501fa004c08e80310ec5004e00b801b0c9e00f401784870d7e28bc6168fa513c6) (ReplayFast.packedGroup 2 0x34143c485570b0e0d14226835c800f000c01080530c9600f4004811501fa00e402f8007023a008c005801309c23ddc01780150aa6027c00f800d044e003c05c836f06fe0fec78d801704021e542ad82ae801f154c325822719b2027c00a802108b611ac007869f05e2135400888d2801b21c4223837f071e)) (q (ReplayFast.packedGroup 1 0x28a001c7ab0005001e28e8002800b1854001c003000200da001c0010066000401780030042001c002811d00a6192c71d8d2f020203dc0458e690ee2) (ReplayFast.packedGroup 0 0x140018001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27587 : (runProg 6 (evenMask 217) (s27587,get4 s27587 0) p27587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h64 h94 h96 h100 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u31 := (R u32 (R u30 (R u28 Z1607 28) 30) 32)
  have u24 := (R u32 (R u30 (R u28 Z1617 28) 30) 32)
  have u16 := (R u32 (R u30 (R u28 Z1618 28) 30) 32)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27587 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4148,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R (R Z5231 u22 22) u29 29),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1928,(R Z7189 u16 16),Z1928,Z1928⟩,(R u116 (R u100 Z2702 100) 116)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4735 u14 14) u26 26),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,(R Z5387 u26 26),Z1053,Z1053⟩,⟨(R u57 Z2089 57),Z7808,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u116 Z2923 116)⟩,⟨⟨Z440,Z4870,Z440,Z440⟩,⟨Z1341,Z5777,Z1341,Z1341⟩,Z2274,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R Z597 u92 92),(R Z5080 u26 26),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u100 Z1740 100),(R Z6334 u16 16),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R (R Z2475 u46 46) u64 64),Z3737⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4230 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z903,(R Z5288 u22 22),Z903,Z903⟩,⟨Z1974,Z7286,Z1974,Z1974⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨Z294,(R (R Z4768 u22 22) u26 26),Z294,Z294⟩,⟨Z1112,(R Z5413 u26 26),Z1112,Z1112⟩,(R (R Z2159 u46 46) u58 58),(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z485,(R Z4919 u14 14),Z485,Z485⟩,⟨Z1393,Z5978,Z1393,Z1393⟩,Z2295,Z3359⟩,⟨⟨Z650,Z5099,Z650,Z650⟩,⟨Z1765,Z6478,Z1765,Z1765⟩,Z2506,Z3787⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4308 u26 26),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z940,(R Z5323 u26 26),Z940,Z940⟩,⟨(R u71 Z2016 71),(R (R Z7437 u16 16) u24 24),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 Z331 71),(R Z4791 u26 26),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),Z5476,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2196,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z526,(R (R Z4946 u14 14) u26 26),Z526,Z526⟩,⟨(R (R Z1498 u94 94) u125 125),Z6050,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u126 Z2377 126),Z3495⟩,⟨⟨(R u7 Z720 7),Z5163,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z6739 u31 31),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,Z2570,Z3854⟩⟩,⟨⟨⟨Z141,Z4576,Z141,Z141⟩,⟨Z973,(R Z5369 u26 26),Z973,Z973⟩,⟨(R u100 Z2061 100),(R Z7584 u24 24),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u127 Z2865 127)⟩,⟨⟨(R u71 Z370 71),Z4811,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1256 u26 26) u29 29),(R Z5564 u29 29),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,Z2242,(R u127 Z3242 127)⟩,⟨⟨(R u28 Z562 28),(R (R Z4975 u14 14) u29 29),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u65 Z1695 65),Z6150,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u127 Z2430 127),Z3674⟩,⟨⟨Z797,(R (R Z5204 u22 22) u26 26),Z797,Z797⟩,⟨Z1898,(R Z6838 u24 24),Z1898,Z1898⟩,(R u116 Z2642 116),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4164,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R Z5268 u22 22),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1952,(R Z7198 u16 16),Z1952,Z1952⟩,(R u116 (R u100 Z2706 100) 116)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4751 u22 22),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1060,(R Z5395 u26 26),Z1060,Z1060⟩,⟨(R u121 Z2117 121),Z7822,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2945 57)⟩,⟨⟨Z470,Z4879,Z470,Z470⟩,⟨Z1378,Z5794,Z1378,Z1378⟩,Z2278,(R u126 Z3304 126)⟩,⟨⟨Z626,(R Z5084 u26 26),Z626,Z626⟩,⟨Z1746,(R Z6358 u24 24),Z1746,Z1746⟩,Z2484,Z3759⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4258 u26 26) u29 29),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z908,(R Z5301 u22 22),Z908,Z908⟩,⟨(R u7 Z1981 7),(R Z7304 u16 16),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2758⟩,⟨⟨(R u71 Z318 71),(R Z4775 u22 22),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1123 u94 94),(R Z5424 u29 29),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2169,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z489,(R (R Z4926 u14 14) u22 22),Z489,Z489⟩,⟨(R u28 Z1403 28),Z5998,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R (R Z2320 u46 46) u61 61),Z3412⟩,⟨⟨Z683,Z5138,Z683,Z683⟩,⟨(R Z1790 u36 36),(R Z6518 u24 24),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u57 Z2518 57),Z3805⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4354,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z948,(R (R Z5331 u26 26) u29 29),Z948,Z948⟩,⟨(R u71 Z2022 71),(R (R Z7443 u16 16) u24 24),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z335 7),(R Z4795 u26 26),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),Z5485,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2212,(R u121 Z3060 121)⟩,⟨⟨Z535,(R (R Z4950 u14 14) u26 26),Z535,Z535⟩,⟨(R u127 Z1594 127),Z6074,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u126 Z2386 126),Z3613⟩,⟨⟨(R u71 Z739 71),Z5185,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z6755 u31 31),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3861⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4594,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z999,(R Z5374 u26 26),Z999,Z999⟩,⟨(R u100 Z2068 100),(R (R Z7697 u24 24) u31 31),(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2874⟩,⟨⟨(R u1 Z395 1),Z4851,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1271 121),(R Z5582 u29 29),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2248,(R u127 Z3246 127)⟩,⟨⟨Z574,(R Z5058 u22 22),Z574,Z574⟩,⟨(R u65 Z1703 65),(R Z6190 u24 24),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u127 Z2435 127),Z3690⟩,⟨⟨(R Z807 u96 96),(R Z5212 u22 22),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1903,Z6912,Z1903,Z1903⟩,(R u116 Z2646 116),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4184,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z5274 u22 22),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1960,(R (R Z7239 u24 24) u31 31),Z1960,Z1960⟩,(R u116 Z2710 116)⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z4757,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1072,(R Z5401 u26 26),Z1072,Z1072⟩,⟨(R u121 Z2125 121),Z7843,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2952 121)⟩,⟨⟨Z477,Z4890,Z477,Z477⟩,⟨Z1385,Z5812,Z1385,Z1385⟩,(R u100 Z2282 100),Z3323⟩,⟨⟨Z632,Z5091,Z632,Z632⟩,⟨(R u100 Z1752 100),Z6382,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2495,Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4274 u26 26),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z912,(R (R Z5313 u26 26) u29 29),Z912,Z912⟩,⟨(R u7 Z1990 7),(R Z7366 u31 31),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2767 u125 125)⟩,⟨⟨(R u71 Z322 71),(R Z4780 u22 22),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1128 u94 94),Z5462,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2180,(R u57 Z3022 57)⟩,⟨⟨Z493,(R (R Z4935 u14 14) u22 22),Z493,Z493⟩,⟨(R u32 (R u28 Z1413 28) 32),Z6014,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,Z2332,Z3424⟩,⟨⟨Z696,Z5150,Z696,Z696⟩,⟨(R u100 Z1796 100),Z6618,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u121 Z2542 121),Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4416 u29 29),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z961,(R (R Z5335 u26 26) u29 29),Z961,Z961⟩,⟨Z2044,(R Z7462 u16 16),Z2044,Z2044⟩,Z2826⟩,⟨⟨(R u71 Z362 71),Z4803,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1220,Z5497,Z1220,Z1220⟩,Z2230,(R Z3120 u92 92)⟩,⟨⟨Z544,(R Z4959 u14 14),Z544,Z544⟩,⟨(R Z1600 u96 96),Z6090,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u126 Z2393 126),Z3642⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5194 u22 22) u26 26) u29 29),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6761,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u116 Z2602 116),Z3868⟩⟩,⟨⟨⟨Z184,Z4642,Z184,Z184⟩,⟨Z1008,(R Z5378 u26 26),Z1008,Z1008⟩,⟨Z2072,(R Z7713 u24 24),Z2072,Z2072⟩,(R (R (R Z2903 u24 24) u52 52) u64 64)⟩,⟨⟨(R u65 Z421 65),Z4859,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z5754,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2255,(R u127 Z3256 127)⟩,⟨⟨Z581,(R Z5065 u22 22),Z581,Z581⟩,⟨Z1720,Z6238,Z1720,Z1720⟩,Z2440,Z3708⟩,⟨⟨Z811,(R Z5216 u22 22),Z811,Z811⟩,⟨Z1914,Z7027,Z1914,Z1914⟩,Z2658,(R (R Z4060 u14 14) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4194 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,(R Z5281 u22 22),Z897,Z897⟩,⟨Z1969,Z7266,Z1969,Z1969⟩,Z2719⟩,⟨⟨Z290,Z4763,Z290,Z290⟩,⟨Z1103,(R Z5406 u26 26),Z1103,Z1103⟩,Z2136,(R u121 Z2957 121)⟩,⟨⟨Z481,Z4901,Z481,Z481⟩,⟨(R Z1389 u92 92),Z5962,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u100 Z2286 100),Z3352⟩,⟨⟨Z644,Z5095,Z644,Z644⟩,⟨Z1756,(R Z6406 u24 24),Z1756,Z1756⟩,Z2502,Z3778⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4288 u26 26),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z916,(R Z5319 u26 26),Z916,Z916⟩,⟨(R u7 Z1996 7),Z7388,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z2800 126)⟩,⟨⟨(R u71 Z327 71),(R (R Z4785 u26 26) u29 29),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),Z5469,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2187,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z518,(R (R Z4942 u14 14) u26 26),Z518,Z518⟩,⟨Z1490,Z6034,Z1490,Z1490⟩,(R Z2342 u125 125),Z3439⟩,⟨⟨(R Z703 u94 94),Z5155,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1845 100),Z6670,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u121 Z2550 121),Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4556,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z968,(R Z5364 u26 26),Z968,Z968⟩,⟨(R Z2055 u36 36),(R Z7480 u16 16),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u127 Z2856 127)⟩,⟨⟨(R u71 Z366 71),Z4807,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1231,Z5506,Z1231,Z1231⟩,Z2238,(R u126 Z3204 126)⟩,⟨⟨(R u28 Z554 28),(R (R Z4968 u14 14) u29 29),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u1 Z1672 1),(R Z6110 u16 16),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2402,Z3649⟩,⟨⟨Z785,(R (R Z5200 u22 22) u26 26),Z785,Z785⟩,⟨Z1879,(R Z6818 u24 24),Z1879,Z1879⟩,(R Z2634 u52 52),(R Z3982 u22 22)⟩⟩,⟨⟨⟨Z188,Z4712,Z188,Z188⟩,⟨(R Z1017 u92 92),(R Z5383 u26 26),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2076,(R Z7727 u24 24),Z2076,Z2076⟩,(R u116 Z2911 116)⟩,⟨⟨(R u65 Z428 65),Z4863,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5762,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R u100 Z2270 100),(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R Z593 u92 92),(R (R Z5074 u26 26) u29 29),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1734 u36 36),(R Z6294 u16 16),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u127 Z2446 127),Z3716⟩,⟨⟨(R u1 Z823 1),(R (R Z5225 u22 22) u29 29),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1922,Z7049,Z1922,Z1922⟩,(R u116 Z2696 116),(R Z4116 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4152,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R (R Z5233 u22 22) u29 29),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,(R (R Z7191 u16 16) u24 24),Z1931,Z1931⟩,(R u116 Z2703 116)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4736 u14 14),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,(R Z5388 u26 26),Z1054,Z1054⟩,⟨(R u57 Z2095 57),Z7809,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2928⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4871,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R u28 Z1343 28),Z5781,(R u28 Z1343 28),(R u28 Z1343 28)⟩,Z2275,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R Z598 u92 92),(R Z5081 u26 26),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u100 Z1741 100),(R Z6338 u16 16),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3738⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4246 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z904,(R Z5290 u22 22),Z904,Z904⟩,⟨Z1975,(R (R Z7296 u16 16) u24 24),Z1975,Z1975⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z295,(R Z4769 u22 22),Z295,Z295⟩,⟨Z1114,(R Z5415 u26 26),Z1114,Z1114⟩,(R (R Z2161 u46 46) u58 58),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z486,(R (R (R Z4921 u14 14) u22 22) u26 26),Z486,Z486⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5982,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,Z2310,Z3373⟩,⟨⟨Z651,Z5100,Z651,Z651⟩,⟨(R Z1787 u36 36),(R Z6502 u24 24),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2507,Z3789⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4316 u29 29),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,(R Z5324 u26 26),Z943,Z943⟩,⟨(R u71 Z2018 71),(R (R Z7439 u16 16) u24 24),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u71 Z332 71),(R Z4792 u26 26),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),Z5477,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2198,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z529,(R (R Z4947 u14 14) u26 26),Z529,Z529⟩,⟨Z1590,Z6054,Z1590,Z1590⟩,(R u126 Z2380 126),Z3498⟩,⟨⟨(R u7 Z723 7),Z5166,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6744,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3858⟩⟩,⟨⟨⟨Z162,Z4580,Z162,Z162⟩,⟨(R u28 Z978 28),(R Z5370 u26 26),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u100 Z2062 100),(R Z7587 u24 24),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u127 Z2866 127)⟩,⟨⟨Z386,(R Z4817 u29 29),Z386,Z386⟩,⟨(R u121 Z1265 121),(R Z5570 u29 29),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2243,(R u127 Z3243 127)⟩,⟨⟨(R u28 Z566 28),(R (R Z4977 u14 14) u29 29),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u65 Z1698 65),Z6154,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2432,Z3675⟩,⟨⟨Z799,(R (R Z5205 u22 22) u26 26),Z799,Z799⟩,⟨Z1899,Z6874,Z1899,Z1899⟩,(R u116 Z2643 116),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4166,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R Z5270 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1954,(R Z7199 u16 16),Z1954,Z1954⟩,(R u116 Z2707 116)⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4752 u26 26),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1064,(R Z5397 u26 26),Z1064,Z1064⟩,⟨(R u121 Z2119 121),Z7824,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z472,Z4883,Z472,Z472⟩,⟨Z1379,Z5796,Z1379,Z1379⟩,(R u100 Z2279 100),Z3317⟩,⟨⟨Z628,(R Z5085 u26 26),Z628,Z628⟩,⟨(R u100 Z1749 100),Z6370,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2485,Z3760⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4269 u26 26),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z909,(R Z5305 u22 22),Z909,Z909⟩,⟨(R u7 Z1984 7),Z7338,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2761⟩,⟨⟨(R u71 Z319 71),(R Z4776 u22 22),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1124 u94 94),(R Z5425 u29 29),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2171,Z3018⟩,⟨⟨Z490,(R (R Z4927 u14 14) u22 22),Z490,Z490⟩,⟨(R u28 Z1404 28),Z6002,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2323,Z3413⟩,⟨⟨Z685,Z5140,Z685,Z685⟩,⟨(R u100 Z1792 100),(R Z6578 u31 31),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u121 Z2535 121),Z3806⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4356,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z952,(R (R Z5332 u26 26) u29 29),Z952,Z952⟩,⟨(R u71 Z2023 71),(R (R Z7456 u16 16) u31 31),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z338 7),(R Z4796 u26 26),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),Z5488,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2219,Z3071⟩,⟨⟨Z540,(R (R Z4952 u14 14) u29 29),Z540,Z540⟩,⟨(R u127 Z1595 127),Z6078,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u126 Z2388 126),Z3620⟩,⟨⟨(R u71 Z740 71),Z5188,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1859 100),Z6756,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u116 Z2590 116),Z3862⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4596,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u116 Z1000 116),(R Z5375 u26 26),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u100 Z2069 100),(R (R Z7698 u24 24) u31 31),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z2878⟩,⟨⟨(R u1 Z398 1),Z4852,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R Z5584 u29 29),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2249,(R u127 Z3247 127)⟩,⟨⟨Z576,(R Z5062 u22 22),Z576,Z576⟩,⟨(R u65 Z1704 65),Z6202,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u127 Z2437 127),Z3691⟩,⟨⟨(R Z808 u96 96),(R Z5213 u22 22),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1905,(R Z6938 u16 16),Z1905,Z1905⟩,(R u116 Z2648 116),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4189 u22 22) u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z891,(R Z5275 u22 22),Z891,Z891⟩,⟨Z1962,(R Z7241 u24 24),Z1962,Z1962⟩,(R u116 (R u100 Z2711 100) 116)⟩,⟨⟨Z287,Z4758,Z287,Z287⟩,⟨Z1073,(R Z5403 u26 26),Z1073,Z1073⟩,⟨(R u121 Z2126 121),Z7845,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2953 121)⟩,⟨⟨Z478,Z4892,Z478,Z478⟩,⟨Z1386,Z5814,Z1386,Z1386⟩,(R u100 Z2283 100),Z3326⟩,⟨⟨Z635,Z5092,Z635,Z635⟩,⟨(R u100 Z1753 100),Z6386,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2498,Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4276 u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z913,(R Z5316 u26 26),Z913,Z913⟩,⟨(R u7 Z1992 7),Z7372,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2769 u125 125)⟩,⟨⟨(R u71 Z324 71),(R Z4781 u22 22),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),Z5464,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2183,(R u57 Z3032 57)⟩,⟨⟨Z503,(R (R Z4937 u14 14) u26 26),Z503,Z503⟩,⟨Z1484,Z6018,Z1484,Z1484⟩,Z2334,Z3427⟩,⟨⟨(R Z699 u94 94),Z5151,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1797 100),Z6630,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u121 Z2544 121),Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4540,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z964,(R (R Z5336 u26 26) u29 29),Z964,Z964⟩,⟨Z2050,(R Z7463 u16 16),Z2050,Z2050⟩,Z2832⟩,⟨⟨(R u71 Z363 71),Z4804,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1221,Z5499,Z1221,Z1221⟩,Z2233,(R u126 Z3200 126)⟩,⟨⟨Z545,(R Z4960 u14 14),Z545,Z545⟩,⟨Z1659,Z6098,Z1659,Z1659⟩,(R u126 Z2394 126),Z3644⟩,⟨⟨(R u71 Z748 71),(R (R Z5197 u22 22) u26 26),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6763,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,Z2611,Z3875⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4666,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u116 Z1009 116),(R Z5379 u26 26),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R u100 Z2073 100),(R Z7714 u24 24),(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4860,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z5755,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2258,(R u127 Z3257 127)⟩,⟨⟨Z583,(R Z5066 u22 22),Z583,Z583⟩,⟨Z1729,(R Z6250 u24 24),Z1729,Z1729⟩,(R u127 Z2441 127),Z3710⟩,⟨⟨(R u1 Z814 1),(R Z5218 u22 22),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1919,(R Z7038 u16 16),Z1919,Z1919⟩,Z2665,(R Z4062 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4218 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z899,(R Z5283 u22 22),Z899,Z899⟩,⟨Z1971,Z7267,Z1971,Z1971⟩,Z2735⟩,⟨⟨Z291,Z4764,Z291,Z291⟩,⟨Z1105,(R Z5408 u26 26),Z1105,Z1105⟩,Z2145,(R u121 Z2961 121)⟩,⟨⟨Z482,(R (R Z4905 u14 14) u26 26),Z482,Z482⟩,⟨(R Z1390 u92 92),Z5966,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2287,Z3353⟩,⟨⟨Z646,Z5096,Z646,Z646⟩,⟨Z1757,Z6426,Z1757,Z1757⟩,Z2503,Z3780⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4292 u26 26),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,(R Z5320 u26 26),Z917,Z917⟩,⟨(R u71 Z2007 71),Z7389,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z2803 126)⟩,⟨⟨(R u71 Z328 71),(R Z4788 u26 26),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),Z5471,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2188,(R u121 Z3047 121)⟩,⟨⟨Z522,(R (R Z4943 u14 14) u26 26),Z522,Z522⟩,⟨(R (R Z1495 u94 94) u125 125),Z6038,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R Z2344 u125 125),Z3443⟩,⟨⟨(R Z704 u94 94),Z5158,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6674,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R u121 Z2551 121),Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4562,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,(R Z5366 u26 26),Z969,Z969⟩,⟨(R u100 Z2057 100),(R Z7567 u24 24),(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u127 Z2859 127)⟩,⟨⟨(R u71 Z367 71),Z4808,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1232 u96 96),(R Z5540 u29 29),(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2239,(R u126 Z3205 126)⟩,⟨⟨(R u28 Z556 28),(R (R Z4969 u14 14) u29 29),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u65 Z1689 65),Z6114,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2408,Z3651⟩,⟨⟨Z788,(R (R Z5201 u22 22) u26 26),Z788,Z788⟩,⟨Z1893,(R Z6833 u24 24),Z1893,Z1893⟩,(R Z2635 u52 52),(R Z3986 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4716,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z5384 u26 26),Z1023,Z1023⟩,⟨Z2080,(R Z7783 u31 31),Z2080,Z2080⟩,Z2913⟩,⟨⟨(R u65 Z430 65),Z4864,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5766,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2271,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z594,(R Z5077 u26 26),Z594,Z594⟩,⟨(R Z1735 u36 36),(R (R Z6306 u16 16) u24 24),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2449,Z3719⟩,⟨⟨(R u65 Z840 65),(R (R Z5228 u22 22) u29 29),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1923,(R (R Z7119 u24 24) u31 31),Z1923,Z1923⟩,(R u116 (R u100 Z2698 100) 116),(R Z4126 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4156,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R Z5265 u22 22),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,(R (R Z7193 u16 16) u31 31),Z1937,Z1937⟩,(R u116 (R u100 Z2704 100) 116)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4737 u14 14) u29 29),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1056,(R Z5391 u26 26),Z1056,Z1056⟩,⟨(R u121 Z2112 121),Z7818,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2939 57)⟩,⟨⟨Z467,Z4874,Z467,Z467⟩,⟨(R u28 Z1349 28),Z5784,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u100 Z2276 100),(R u126 Z3301 126)⟩,⟨⟨Z599,(R Z5082 u26 26),Z599,Z599⟩,⟨Z1743,Z6350,Z1743,Z1743⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3739⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4248 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,(R Z5294 u22 22),Z905,Z905⟩,⟨Z1976,(R (R Z7298 u16 16) u31 31),Z1976,Z1976⟩,Z2755⟩,⟨⟨Z296,(R (R Z4770 u22 22) u29 29),Z296,Z296⟩,⟨Z1115,(R Z5420 u29 29),Z1115,Z1115⟩,(R (R Z2162 u46 46) u58 58),(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z487,(R (R Z4922 u14 14) u22 22),Z487,Z487⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5986 u24 24),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R (R Z2316 u46 46) u61 61),Z3375⟩,⟨⟨Z679,(R Z5108 u29 29),Z679,Z679⟩,⟨(R Z1788 u36 36),(R Z6506 u24 24),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 Z2509 57),Z3801⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4338,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z944,(R Z5325 u26 26),Z944,Z944⟩,⟨(R u71 Z2019 71),(R (R Z7440 u16 16) u24 24),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 Z333 71),(R Z4793 u26 26),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),Z5479,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2207,(R u121 Z3058 121)⟩,⟨⟨Z531,(R (R Z4948 u14 14) u26 26),Z531,Z531⟩,⟨Z1591,(R Z6058 u24 24),Z1591,Z1591⟩,(R u126 Z2382 126),Z3505⟩,⟨⟨(R u71 Z733 71),Z5168,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z6749 u16 16),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3859⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4582,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u28 Z984 28),(R Z5371 u26 26),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2064,(R Z7656 u31 31),Z2064,Z2064⟩,(R u127 Z2868 127)⟩,⟨⟨(R u1 Z389 1),(R Z4824 u29 29),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R Z5575 u29 29),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2245,(R u127 Z3244 127)⟩,⟨⟨(R Z568 u16 16),(R Z5045 u14 14),(R Z568 u16 16),(R Z568 u16 16)⟩,⟨(R u65 Z1700 65),(R Z6174 u16 16),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u127 Z2433 127),Z3677⟩,⟨⟨Z802,(R (R Z5206 u22 22) u26 26),Z802,Z802⟩,⟨Z1900,(R Z6902 u16 16),Z1900,Z1900⟩,(R u116 Z2644 116),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4168,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,(R Z5271 u22 22),Z859,Z859⟩,⟨Z1957,Z7219,Z1957,Z1957⟩,(R u116 (R u100 Z2708 100) 116)⟩,⟨⟨(R Z269 u14 14),Z4753,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1067,(R Z5399 u26 26),Z1067,Z1067⟩,⟨(R u121 Z2121 121),Z7833,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2949 121)⟩,⟨⟨Z473,Z4885,Z473,Z473⟩,⟨Z1381,Z5800,Z1381,Z1381⟩,Z2280,Z3318⟩,⟨⟨Z629,(R Z5086 u26 26),Z629,Z629⟩,⟨(R u100 Z1750 100),Z6374,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2487,Z3761⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4271 u26 26),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z910,(R Z5308 u22 22),Z910,Z910⟩,⟨(R u7 Z1986 7),(R Z7348 u24 24),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2764⟩,⟨⟨(R u71 Z320 71),(R Z4777 u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1126 u94 94),(R Z5429 u29 29),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2175,(R u57 Z3020 57)⟩,⟨⟨Z491,(R (R Z4928 u14 14) u22 22),Z491,Z491⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6006,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,Z2325,Z3417⟩,⟨⟨Z687,Z5148,Z687,Z687⟩,⟨(R u100 Z1793 100),Z6602,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u121 Z2538 121),Z3808⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4362,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z954,(R (R Z5333 u26 26) u29 29),Z954,Z954⟩,⟨Z2030,(R (R Z7457 u16 16) u31 31),Z2030,Z2030⟩,Z2821⟩,⟨⟨(R u7 Z341 7),(R Z4797 u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1209,Z5490,Z1209,Z1209⟩,Z2222,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z541,(R Z4955 u14 14),Z541,Z541⟩,⟨(R u127 Z1597 127),Z6082,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u126 Z2390 126),Z3633⟩,⟨⟨(R u71 Z742 71),Z5190,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6757,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,Z2593,Z3863⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4614,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1002,(R Z5376 u26 26),Z1002,Z1002⟩,⟨Z2070,(R (R Z7704 u24 24) u31 31),Z2070,Z2070⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u65 Z415 65),Z4855,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z5717,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2252,(R u127 Z3254 127)⟩,⟨⟨Z577,(R Z5063 u22 22),Z577,Z577⟩,⟨Z1706,Z6218,Z1706,Z1706⟩,Z2438,Z3696⟩,⟨⟨(R Z809 u96 96),(R Z5214 u22 22),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1909,(R Z6940 u16 16),Z1909,Z1909⟩,Z2652,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4191 u22 22) u26 26),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z892,(R Z5277 u22 22),Z892,Z892⟩,⟨Z1965,(R Z7243 u24 24),Z1965,Z1965⟩,(R u116 (R u100 Z2712 100) 116)⟩,⟨⟨Z288,Z4761,Z288,Z288⟩,⟨Z1074,(R Z5404 u26 26),Z1074,Z1074⟩,(R u121 Z2128 121),(R u121 Z2955 121)⟩,⟨⟨Z479,Z4896,Z479,Z479⟩,⟨Z1387,Z5954,Z1387,Z1387⟩,Z2284,Z3335⟩,⟨⟨Z637,Z5093,Z637,Z637⟩,⟨(R u100 Z1754 100),Z6390,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2500,Z3775⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4280 u26 26),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z914,(R Z5317 u26 26),Z914,Z914⟩,⟨(R u7 Z1993 7),Z7378,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2770 u125 125)⟩,⟨⟨(R u71 Z325 71),(R Z4782 u22 22),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),Z5466,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2185,(R u57 Z3033 57)⟩,⟨⟨Z514,(R (R (R Z4938 u14 14) u26 26) u29 29),Z514,Z514⟩,⟨Z1485,Z6026,Z1485,Z1485⟩,Z2336,Z3430⟩,⟨⟨(R Z701 u94 94),Z5152,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1799 100),Z6634,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u121 Z2547 121),Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4544,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z966,(R (R Z5338 u26 26) u29 29),Z966,Z966⟩,⟨(R Z2052 u36 36),(R Z7469 u16 16),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u127 Z2853 127)⟩,⟨⟨(R u71 Z364 71),Z4805,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1224,Z5501,Z1224,Z1224⟩,Z2236,(R u126 Z3201 126)⟩,⟨⟨Z546,(R Z4962 u14 14),Z546,Z546⟩,⟨(R u1 Z1663 1),Z6102,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2396,Z3645⟩,⟨⟨(R u71 Z749 71),(R (R Z5198 u22 22) u26 26),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1866 100),(R Z6788 u16 16),(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2613,Z3881⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4668,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u116 Z1012 116),(R Z5380 u26 26),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u100 Z2074 100),(R Z7719 u24 24),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u116 Z2905 116)⟩,⟨⟨(R u65 Z424 65),Z4861,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1282,Z5756,Z1282,Z1282⟩,Z2261,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z585,(R Z5069 u22 22),Z585,Z585⟩,⟨Z1731,Z6266,Z1731,Z1731⟩,(R u127 Z2443 127),Z3712⟩,⟨⟨(R u1 Z817 1),(R Z5220 u22 22),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1920,Z7040,Z1920,Z1920⟩,(R u116 Z2693 116),(R Z4086 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4222 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z901,(R Z5285 u22 22),Z901,Z901⟩,⟨Z1972,Z7278,Z1972,Z1972⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z292,Z4765,Z292,Z292⟩,⟨Z1108,(R Z5410 u26 26),Z1108,Z1108⟩,Z2151,(R u121 Z2962 121)⟩,⟨⟨Z483,(R Z4906 u14 14),Z483,Z483⟩,⟨(R Z1391 u92 92),(R Z5970 u16 16),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u100 Z2288 100),Z3355⟩,⟨⟨Z647,Z5097,Z647,Z647⟩,⟨Z1758,Z6434,Z1758,Z1758⟩,Z2504,Z3782⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4296 u26 26),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,(R Z5321 u26 26),Z926,Z926⟩,⟨(R u71 Z2012 71),(R Z7418 u16 16),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z2806 126)⟩,⟨⟨(R u71 Z329 71),(R Z4789 u26 26),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),Z5474,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2189,(R u121 Z3048 121)⟩,⟨⟨Z523,(R (R Z4944 u14 14) u26 26),Z523,Z523⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6042 u16 16),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R Z2345 u125 125),Z3489⟩,⟨⟨Z705,Z5159,Z705,Z705⟩,⟨(R u100 Z1848 100),Z6731,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2556,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4564,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z970,(R Z5367 u26 26),Z970,Z970⟩,⟨Z2058,(R Z7582 u24 24),Z2058,Z2058⟩,(R u127 Z2860 127)⟩,⟨⟨(R u71 Z368 71),Z4809,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1233 u96 96),(R Z5549 u29 29),(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2240,(R u126 Z3207 126)⟩,⟨⟨(R u28 Z560 28),(R (R Z4970 u14 14) u29 29),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1692 65),Z6122,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2428,Z3663⟩,⟨⟨Z791,(R (R Z5202 u22 22) u26 26),Z791,Z791⟩,⟨Z1894,(R Z6834 u24 24),Z1894,Z1894⟩,(R Z2637 u52 52),(R Z3988 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4724,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1050,(R Z5385 u26 26),Z1050,Z1050⟩,⟨Z2083,(R Z7787 u31 31),Z2083,Z2083⟩,(R u116 Z2916 116)⟩,⟨⟨(R u65 Z431 65),Z4866,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1339 u94 94),Z5768,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2272,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R Z595 u92 92),(R Z5078 u26 26),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1736 u36 36),(R Z6318 u16 16),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2454,Z3733⟩,⟨⟨(R u65 Z843 65),(R (R Z5229 u22 22) u29 29),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,(R Z7141 u31 31),Z1924,Z1924⟩,(R u116 (R u100 Z2700 100) 116),(R Z4128 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4162,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R Z5266 u22 22),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7195 u16 16),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u116 Z2705 116)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4749 u14 14),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1058,(R Z5393 u26 26),Z1058,Z1058⟩,⟨(R u121 Z2115 121),Z7820,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2940 57)⟩,⟨⟨Z469,Z4877,Z469,Z469⟩,⟨(R u28 Z1351 28),Z5786,(R u28 Z1351 28),(R u28 Z1351 28)⟩,(R u100 Z2277 100),(R u126 Z3302 126)⟩,⟨⟨(R Z621 u14 14),(R Z5083 u26 26),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1744,Z6354,Z1744,Z1744⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4254 u26 26),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,(R Z5296 u22 22),Z907,Z907⟩,⟨Z1977,(R Z7302 u16 16),Z1977,Z1977⟩,Z2757⟩,⟨⟨(R u7 Z317 7),(R Z4774 u22 22),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1121,(R Z5421 u29 29),Z1121,Z1121⟩,Z2166,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z488,(R (R (R Z4923 u14 14) u22 22) u29 29),Z488,Z488⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5994 u31 31),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R (R Z2318 u46 46) u61 61),Z3382⟩,⟨⟨Z680,(R Z5113 u29 29),Z680,Z680⟩,⟨(R Z1789 u36 36),(R Z6514 u24 24),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u57 Z2512 57),Z3803⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4342,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z945,(R (R Z5330 u26 26) u29 29),Z945,Z945⟩,⟨(R u71 Z2021 71),(R (R Z7441 u16 16) u24 24),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z2815 126)⟩,⟨⟨Z334,(R Z4794 u26 26),Z334,Z334⟩,⟨(R u71 Z1172 71),Z5484,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2208,(R u121 Z3059 121)⟩,⟨⟨Z532,(R (R Z4949 u14 14) u26 26),Z532,Z532⟩,⟨(R u127 Z1592 127),Z6070,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u126 Z2384 126),Z3559⟩,⟨⟨(R u71 Z736 71),Z5181,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6751,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R (R Z2585 u54 54) u58 58),Z3860⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4584,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z997,(R Z5373 u26 26),Z997,Z997⟩,⟨(R u100 Z2067 100),Z7678,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u127 Z2869 127)⟩,⟨⟨(R u1 Z392 1),Z4849,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R Z5579 u29 29),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2246,(R u127 Z3245 127)⟩,⟨⟨Z573,(R (R Z5057 u22 22) u26 26),Z573,Z573⟩,⟨(R u65 Z1701 65),Z6178,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2434,Z3689⟩,⟨⟨(R Z805 u96 96),(R (R Z5208 u22 22) u29 29),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1902,Z6909,Z1902,Z1902⟩,(R u116 Z2645 116),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4176,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R Z5272 u22 22),Z864,Z864⟩,⟨Z1959,Z7220,Z1959,Z1959⟩,(R u116 (R u100 Z2709 100) 116)⟩,⟨⟨(R Z270 u22 22),(R Z4754 u29 29),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1070,(R Z5400 u26 26),Z1070,Z1070⟩,⟨(R u121 Z2123 121),Z7834,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2951 121)⟩,⟨⟨Z476,Z4887,Z476,Z476⟩,⟨Z1384,Z5809,Z1384,Z1384⟩,Z2281,Z3319⟩,⟨⟨Z631,(R Z5088 u29 29),Z631,Z631⟩,⟨(R u100 Z1751 100),Z6378,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2489,Z3762⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4272 u26 26),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z911,(R Z5310 u22 22),Z911,Z911⟩,⟨(R u7 Z1987 7),(R Z7349 u24 24),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2766 u125 125)⟩,⟨⟨(R u71 Z321 71),(R Z4778 u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1127 u94 94),Z5459,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2177,(R u57 Z3021 57)⟩,⟨⟨Z492,(R (R Z4931 u14 14) u22 22),Z492,Z492⟩,⟨(R u32 (R u28 Z1412 28) 32),Z6010,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,Z2330,Z3422⟩,⟨⟨Z689,Z5149,Z689,Z689⟩,⟨(R u100 Z1794 100),Z6606,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u121 Z2541 121),Z3823⟩⟩,⟨⟨⟨Z87,(R Z4414 u29 29),Z87,Z87⟩,⟨Z958,(R (R Z5334 u26 26) u29 29),Z958,Z958⟩,⟨Z2038,(R (R Z7458 u16 16) u31 31),Z2038,Z2038⟩,Z2825⟩,⟨⟨(R u71 Z361 71),Z4802,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1212,Z5495,Z1212,Z1212⟩,Z2228,(R u116 Z3102 116)⟩,⟨⟨Z543,(R Z4956 u14 14),Z543,Z543⟩,⟨(R u127 Z1598 127),Z6086,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u126 Z2391 126),Z3635⟩,⟨⟨(R u71 Z745 71),(R (R Z5193 u22 22) u26 26),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6760,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u116 Z2599 116),Z3866⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4616,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u116 Z1003 116),(R Z5377 u26 26),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2071,(R Z7708 u24 24),Z2071,Z2071⟩,(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64)⟩,⟨⟨(R u65 Z418 65),Z4857,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),Z5723,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2254,(R u127 Z3255 127)⟩,⟨⟨Z579,(R Z5064 u22 22),Z579,Z579⟩,⟨Z1712,(R Z6234 u16 16),Z1712,Z1712⟩,(R u127 Z2439 127),Z3707⟩,⟨⟨(R Z810 u96 96),(R Z5215 u22 22),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1911,(R Z6941 u16 16),Z1911,Z1911⟩,Z2657,(R (R Z4058 u14 14) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4192 u22 22) u26 26),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z895,(R Z5278 u22 22),Z895,Z895⟩,⟨Z1968,Z7265,Z1968,Z1968⟩,(R u116 Z2714 116)⟩,⟨⟨Z289,Z4762,Z289,Z289⟩,⟨Z1075,(R Z5405 u26 26),Z1075,Z1075⟩,Z2131,(R u121 Z2956 121)⟩,⟨⟨Z480,Z4899,Z480,Z480⟩,⟨(R Z1388 u92 92),Z5958,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u100 Z2285 100),Z3351⟩,⟨⟨Z641,Z5094,Z641,Z641⟩,⟨Z1755,Z6398,Z1755,Z1755⟩,Z2501,Z3776⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4286 u26 26),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z915,(R Z5318 u26 26),Z915,Z915⟩,⟨(R u7 Z1995 7),Z7383,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z326 71),(R Z4784 u26 26),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),Z5467,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2186,(R u57 Z3034 57)⟩,⟨⟨Z515,(R (R Z4941 u14 14) u26 26),Z515,Z515⟩,⟨Z1487,Z6030,Z1487,Z1487⟩,Z2339,Z3433⟩,⟨⟨(R Z702 u94 94),Z5153,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1817,Z6654,Z1817,Z1817⟩,(R u121 Z2548 121),Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4554,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z967,(R Z5363 u26 26),Z967,Z967⟩,⟨(R Z2053 u36 36),(R Z7474 u16 16),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2854⟩,⟨⟨(R u71 Z365 71),Z4806,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1229 u96 96),Z5504,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2237,(R u126 Z3202 126)⟩,⟨⟨(R u28 Z549 28),(R Z4964 u14 14),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u1 Z1666 1),Z6106,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2401,Z3647⟩,⟨⟨(R u71 Z751 71),(R (R Z5199 u22 22) u26 26),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,(R Z6789 u16 16),Z1871,Z1871⟩,Z2632,Z3978⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4688,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u116 Z1015 116),(R Z5382 u26 26),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u100 Z2075 100),(R Z7723 u24 24),(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z2907⟩,⟨⟨(R u65 Z427 65),Z4862,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1322,Z5759,Z1322,Z1322⟩,Z2269,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z587,(R Z5073 u26 26),Z587,Z587⟩,⟨Z1732,Z6278,Z1732,Z1732⟩,(R u127 Z2444 127),Z3713⟩,⟨⟨(R u1 Z819 1),(R (R Z5224 u22 22) u29 29),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1921,(R Z7044 u31 31),Z1921,Z1921⟩,(R u116 (R u100 Z2695 100) 116),(R Z4114 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4226 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z902,(R Z5286 u22 22),Z902,Z902⟩,⟨Z1973,Z7283,Z1973,Z1973⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z293,Z4766,Z293,Z293⟩,⟨Z1109,(R Z5412 u26 26),Z1109,Z1109⟩,(R (R Z2157 u46 46) u58 58),(R u121 Z2963 121)⟩,⟨⟨Z484,(R Z4914 u14 14),Z484,Z484⟩,⟨(R Z1392 u92 92),Z5974,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2291,Z3357⟩,⟨⟨Z649,Z5098,Z649,Z649⟩,⟨Z1763,Z6474,Z1763,Z1763⟩,Z2505,Z3784⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4306 u26 26),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z938,(R Z5322 u26 26),Z938,Z938⟩,⟨(R u71 Z2013 71),(R (R Z7436 u16 16) u24 24),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u71 Z330 71),(R Z4790 u26 26),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),Z5475,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2194,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z525,(R (R Z4945 u14 14) u26 26),Z525,Z525⟩,⟨(R (R Z1497 u94 94) u125 125),Z6046,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R Z2346 u125 125),Z3493⟩,⟨⟨(R u7 Z716 7),Z5160,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1849 100),(R Z6733 u16 16),(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2560,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4568,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z972 28),(R Z5368 u26 26),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2059,(R Z7583 u24 24),Z2059,Z2059⟩,(R u127 Z2862 127)⟩,⟨⟨(R u71 Z369 71),Z4810,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1235,(R Z5557 u29 29),Z1235,Z1235⟩,Z2241,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨Z561,(R (R Z4973 u14 14) u29 29),Z561,Z561⟩,⟨(R u65 Z1694 65),(R Z6126 u24 24),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2429,Z3665⟩,⟨⟨Z795,(R (R Z5203 u22 22) u26 26),Z795,Z795⟩,⟨Z1897,(R Z6835 u24 24),Z1897,Z1897⟩,(R u116 Z2640 116),Z3990⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4733 u14 14),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,(R Z5386 u26 26),Z1051,Z1051⟩,⟨(R u57 Z2086 57),Z7804,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u116 Z2921 116)⟩,⟨⟨Z436,Z4869,Z436,Z436⟩,⟨(R (R Z1340 u92 92) u94 94),Z5772,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u100 Z2273 100),(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R Z596 u92 92),(R Z5079 u26 26),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u100 Z1739 100),(R Z6330 u16 16),(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2459,Z3735⟩,⟨⟨(R u65 Z845 65),(R (R Z5230 u22 22) u29 29),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1925,Z7175,Z1925,Z1925⟩,(R u116 Z2701 116),Z4130⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27587 ok27587)
