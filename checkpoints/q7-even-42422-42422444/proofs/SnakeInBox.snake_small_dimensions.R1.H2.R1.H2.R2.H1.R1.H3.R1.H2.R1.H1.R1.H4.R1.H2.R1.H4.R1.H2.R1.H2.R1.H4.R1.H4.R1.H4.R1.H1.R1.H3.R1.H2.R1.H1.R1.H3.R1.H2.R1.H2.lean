import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s23699 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125355869110316) (lf 57349) (lf 57349)) (node (lf 8633913990596238000266) (lf 1103483074916057126) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314768067) (lf 7969930297422576746566) (lf 129207314768067) (lf 129207314768067)) (lf 2007219)) (node (node (lf 1400971) (lf 128658162139236) (lf 1400971) (lf 1400971)) (node (lf 12148170915) (lf 7969786148149640167432) (lf 12148170915) (lf 12148170915)) (lf 1728595) (lf 3293453)) (node (node (lf 12147990661) (lf 6715425585324827770924) (lf 12147990661) (lf 12147990661)) (node (lf 34638576050203) (lf 7010510428015306260502) (lf 34638576050203) (lf 34638576050203)) (lf 1117012018962530504) (lf 3211591)) (node (node (lf 11208532131) (lf 7527172407557188288576) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 7969849213937586257956) (lf 125907840311429) (lf 125907840311429)) (lf 15504007335) (lf 1138728))) (node (node (node (lf 1335435) (lf 128655075131446) (lf 1335435) (lf 1335435)) (node (lf 792728653582860428) (lf 6124994647185017716744) (lf 792728653582860428) (lf 792728653582860428)) (lf 130305886871749) (lf 7986798679)) (node (node (lf 7527046286980775231620) (lf 85769423945756) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416622757) (lf 7969903241739952013320) (lf 12416622757) (lf 12416622757)) (lf 186922882998354) (lf 3326235)) (node (node (lf 963870385950048390) (lf 8486529189186280128556) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575611) (lf 7010483408616565243930) (lf 12953575611) (lf 12953575611)) (lf 14832853205) (lf 3342673)) (node (node (lf 88255274378863047984037892) (lf 9150639008433912496192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7896134315035445444742) (lf 7231952430489609371686) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 136354878750920) (lf 900805696709787676))) (node (node (node (lf 1155205) (lf 128656283091016) (lf 1155205) (lf 1155205)) (node (lf 11879702699) (lf 6493974564656153624584) (lf 11879702699) (lf 11879702699)) (lf 5302214727) (lf 16712130745)) (node (node (lf 5435957261) (lf 100063074762792) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 6272631652368769122316) (lf 101717107859607) (lf 101717107859607)) (lf 14564384979) (lf 3162411)) (node (node (lf 10805813403) (lf 963869282746941492) (lf 10805813403) (lf 10805813403)) (node (lf 869299194036617376) (lf 7969732118148251156512) (lf 869299194036617376) (lf 869299194036617376)) (lf 7181492323) (lf 3514795)) (node (node (lf 88858040197222780681601030) (lf 112157703012428) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12101460473106039095364) (lf 7969822195638356869162) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1071986469458493610) (lf 126450683084811))) (node (node (node (lf 9740205138888510980100) (lf 14362083414) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62125695639569) (lf 6494001586253917896712) (lf 62125695639569) (lf 62125695639569)) (lf 62127843418185) (lf 794689)) (node (node (lf 14027202705) (lf 1026932871938015272) (lf 14027202705) (lf 14027202705)) (node (lf 66524279136297) (lf 7674728317161321299980) (lf 66524279136297) (lf 66524279136297)) (lf 53332287348821) (lf 3408183)) (node (node (lf 4228112407) (lf 900819987475267638) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 6789149506826970382372) (lf 1613893) (lf 1613893)) (lf 195719848296484) (lf 3309935)) (node (node (lf 31339370061833) (lf 119854284406874) (lf 31339370061833) (lf 31339370061833)) (node (lf 13490495625) (lf 7453367412465659838520) (lf 13490495625) (lf 13490495625)) (lf 16040943847) (lf 12482723880)))) (node (node (node (node (lf 548869) (lf 125356405981236) (lf 548869) (lf 548869)) (node (lf 26941055131661) (lf 6051162634893771505672) (lf 26941055131661) (lf 26941055131661)) (lf 8634058123378647646346) (lf 1859795)) (node (node (lf 81000833945388945089052676) (lf 15435956326) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388627) (lf 7453313342881852227592) (lf 12282388627) (lf 12282388627)) (lf 14430150867) (lf 3244303)) (node (node (lf 98966516678788) (lf 8412535047308448284716) (lf 98966516678788) (lf 98966516678788)) (node (lf 105015911276715) (lf 7674593214670058078230) (lf 105015911276715) (lf 105015911276715)) (lf 136354006204616) (lf 3408201)) (node (node (lf 11476983971) (lf 918839884616663104) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 7674737337554715590692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577781959) (lf 12886040640))) (node (node (node (lf 1597603) (lf 12483035194) (lf 1597603) (lf 1597603)) (node (lf 1062946280693858444) (lf 7010438362724686807048) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 114912724033677) (lf 16712130791)) (node (node (lf 1187975) (lf 918828887084204072) (lf 1187975) (lf 1187975)) (node (lf 31339772698647) (lf 6051207673089068548108) (lf 31339772698647) (lf 31339772698647)) (lf 119311307530437) (lf 3277089)) (node (node (lf 50031738724379) (lf 9150638997438796218412) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 7453223280784909303834) (lf 12819325103) (lf 12819325103)) (lf 14832803997) (lf 3473749)) (node (node (lf 125906229436579) (lf 918844282663174216) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489704943750) (lf 7969822193439333613606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 61030076604459) (lf 900825483422728203))) (node (node (node (lf 1613957) (lf 117661435084876) (lf 1613957) (lf 1613957)) (node (lf 11745452199) (lf 7674566185375712411656) (lf 11745452199) (lf 11745452199)) (lf 14027448519) (lf 1941725)) (node (node (lf 3288604689) (lf 102262098051112) (lf 3288604689) (lf 3288604689)) (node (lf 135802505322647) (lf 7969732107153134878732) (lf 135802505322647) (lf 135802505322647)) (lf 14564384919) (lf 3457325)) (node (node (lf 14832345243) (lf 1026919677798645812) (lf 14832345243) (lf 14832345243)) (node (lf 5033730115) (lf 7453232291282698944544) (lf 5033730115) (lf 5033730115)) (lf 15369789603) (lf 3457381)) (node (node (lf 1035923583015338118) (lf 963886874932985940) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512069) (lf 7969930282029413957674) (lf 13490512069) (lf 13490512069)) (lf 15906726093) (lf 126451354222603))) (node (node (node (lf 79174032212100) (lf 14362214486) (lf 79174032212100) (lf 79174032212100)) (node (lf 106114751766673) (lf 7453232278088559411208) (lf 106114751766673) (lf 106114751766673)) (lf 101553901283135817486237712) (lf 3547567)) (node (node (lf 1237139) (lf 1026937269984591912) (lf 1237139) (lf 1237139)) (node (lf 66524816023593) (lf 7969930265536739541004) (lf 66524816023593) (lf 66524816023593)) (lf 66526963769431) (lf 3211577)) (node (node (lf 10625612834976808796176) (lf 954863184077553718) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55531042086981) (lf 7674593222366639472676) (lf 55531042086981) (lf 55531042086981)) (lf 125909316706469) (lf 3359091)) (node (node (lf 58827831877675) (lf 1117012562409291866) (lf 58827831877675) (lf 58827831877675)) (node (lf 14564270217) (lf 8781541992974418231352) (lf 14564270217) (lf 14564270217)) (lf 16040911023) (lf 786472)))) (node (node (node (node (lf 548883) (lf 105565330604086) (lf 548883) (lf 548883)) (node (lf 97318390292645) (lf 7231754255613330292744) (lf 97318390292645) (lf 97318390292645)) (lf 44535388921869) (lf 2040053)) (node (node (lf 112710479126669) (lf 1053928081825529884) (lf 112710479126669) (lf 112710479126669)) (node (lf 1482805) (lf 7969849198544423469064) (lf 1482805) (lf 1482805)) (lf 14698602707) (lf 3162391)) (node (node (lf 954862087519223940) (lf 900814489917128748) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 104466155454634) (lf 7674674279463350894614) (lf 104466155454634) (lf 104466155454634)) (lf 1558295504352788506) (lf 3244363)) (node (node (lf 15235113123) (lf 1026926274868412480) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 8781623046772594769956) (lf 56630687899719) (lf 56630687899719)) (lf 9076870067985174806694) (lf 1106016))) (node (node (node (lf 2483101701) (lf 125357211287616) (lf 2483101701) (lf 2483101701)) (node (lf 4228259887) (lf 7674521149379438624776) (lf 4228259887) (lf 4228259887)) (lf 8117504253868195217548) (lf 2023639)) (node (node (lf 1695883) (lf 94565516541992) (lf 1695883) (lf 1695883)) (node (lf 65424633159703) (lf 6051252709085342334988) (lf 65424633159703) (lf 65424633159703)) (lf 121510599237829) (lf 3309861)) (node (node (lf 120407060603027) (lf 864790090944610356) (lf 120407060603027) (lf 120407060603027)) (node (lf 35737953509409) (lf 7231871359099246788634) (lf 35737953509409) (lf 35737953509409)) (lf 1794255) (lf 3178841)) (node (node (lf 125906229436549) (lf 9150548940839411433544) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 7969876236634862157862) (lf 40136939708425) (lf 40136939708425)) (lf 1630361895557480490) (lf 981894679258415176))) (node (node (node (lf 319495) (lf 13691125836) (lf 319495) (lf 319495)) (node (lf 16040452263) (lf 6789140484234552836104) (lf 16040452263) (lf 16040452263)) (lf 1695947) (lf 2023615)) (node (node (lf 10805715085) (lf 1116998268757737512) (lf 10805715085) (lf 10805715085)) (node (lf 9076626847213796245654) (lf 7674611223571009454092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14430134471) (lf 3309873)) (node (node (lf 121506840682637) (lf 1026919678603984948) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161584323) (lf 7305739403486046912544) (lf 14161584323) (lf 14161584323)) (lf 15772442819) (lf 3457383)) (node (node (lf 31338833174565) (lf 1117009263874408532) (lf 31338833174565) (lf 31338833174565)) (node (lf 14564270279) (lf 7969822198936891752496) (lf 14564270279) (lf 14564270279)) (lf 15906480301) (lf 109961632350236))) (node (node (node (lf 109960827576454) (lf 14630649946) (lf 109960827576454) (lf 109960827576454)) (node (lf 105564995960976) (lf 6494019600652427411464) (lf 105564995960976) (lf 105564995960976)) (lf 114912858317001) (lf 3227913)) (node (node (lf 10403111059) (lf 1117012562409111592) (lf 10403111059) (lf 10403111059)) (node (lf 106115288719541) (lf 6125039690877872898070) (lf 106115288719541) (lf 106115288719541)) (lf 66526426865737) (lf 3506491)) (node (node (lf 106113677893777) (lf 100063075106870) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111478853827) (lf 7969759141945038684196) (lf 117111478853827) (lf 117111478853827)) (lf 9003074083391570215076) (lf 3252619)) (node (node (lf 102815948431523) (lf 126451354222688) (lf 102815948431523) (lf 102815948431523)) (node (lf 99739700883462732043010058) (lf 8781623057767711047736) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 974947) (lf 917544)))) (node (node (node (node (lf 1597573) (lf 117659958689846) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 7969624018563054534664) (lf 97318390243469) (lf 97318390243469)) (lf 114912724082885) (lf 2023543)) (node (node (lf 112711552966797) (lf 7527091322972686172188) (lf 112711552966797) (lf 112711552966797)) (node (lf 169328549208100) (lf 7969876220142187741192) (lf 169328549208100) (lf 169328549208100)) (lf 14698569875) (lf 3162395)) (node (node (lf 10256777044239291965446) (lf 9150566939844758159404) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564735) (lf 7674737329858134196246) (lf 1564735) (lf 1564735)) (lf 14698569883) (lf 3178833)) (node (node (lf 55528357437477) (lf 1116998268757999680) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023060679) (lf 7305703377987562766374) (lf 127008023060679) (lf 127008023060679)) (lf 16711983305) (lf 1106032))) (node (node (node (lf 9463472261) (lf 116561655005256) (lf 9463472261) (lf 9463472261)) (node (lf 7449468971) (lf 6051225685288554807304) (lf 7449468971) (lf 7449468971)) (lf 8707854109071898083468) (lf 16577650871)) (node (node (lf 1187857) (lf 98963563118632) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 7305631306099873546252) (lf 101717107957927) (lf 101717107957927)) (lf 9003002018649834406084) (lf 3260711)) (node (node (lf 981886983818403978) (lf 900818889037381684) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 106115288670369) (lf 7010501426313609642016) (lf 106115288670369) (lf 106115288670369)) (lf 6510223393) (lf 3440987)) (node (node (lf 1026919682161262724) (lf 1117002666804510792) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933703852101) (lf 8781587019075087368230) (lf 48933703852101) (lf 48933703852101)) (lf 131407411765419) (lf 116557561462868))) (node (node (node (lf 1368199) (lf 125358553464916) (lf 1368199) (lf 1368199)) (node (lf 35737416605737) (lf 7674584199774221926408) (lf 35737416605737) (lf 35737416605737)) (lf 1958095) (lf 991329)) (node (node (lf 11879456905) (lf 1026930672914726952) (lf 11879456905) (lf 11879456905)) (node (lf 35737953558581) (lf 7231952416195958210572) (lf 35737953558581) (lf 35737953558581)) (lf 14430036119) (lf 3473717)) (node (node (lf 2214846487) (lf 864791190456238134) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 7674728328156437577760) (lf 15235342531) (lf 15235342531)) (lf 195719848542276) (lf 3457387)) (node (node (lf 31338833174537) (lf 1053959967663194198) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027399365) (lf 7674737344151785357360) (lf 14027399365) (lf 14027399365)) (lf 62129856897103) (lf 10469900316))) (node (node (node (lf 352267) (lf 15704342624) (lf 352267) (lf 352267)) (node (lf 3959857203) (lf 7231916385199915925512) (lf 3959857203) (lf 3959857203)) (lf 941365585509941392) (lf 3178765)) (node (node (lf 14161240211) (lf 136347495694376) (lf 14161240211) (lf 14161240211)) (node (lf 105565532897460) (lf 7969732112650693017622) (lf 105565532897460) (lf 105565532897460)) (lf 119311441764553) (lf 3195205)) (node (node (lf 12886220944) (lf 900822186498523194) (lf 12886220944) (lf 12886220944)) (node (lf 117111747322053) (lf 7969786163542802956324) (lf 117111747322053) (lf 117111747322053)) (lf 13208400242012121219110) (lf 3187075)) (node (node (lf 129205167022243) (lf 136347495825504) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206509478091) (lf 7969885260326791331908) (lf 129206509478091) (lf 129206509478091)) (lf 1666396739890462770) (lf 105564659515436))))) (node (node (node (node (node (lf 90117) (lf 128654404042796) (lf 90117) (lf 90117)) (node (lf 8633913991695749628042) (lf 5534653800828964536328) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8043708269824413548682) (lf 7969930299621600002122) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023651)) (node (node (lf 1663115) (lf 15301738596) (lf 1663115) (lf 1663115)) (node (lf 12148170899) (lf 8781442887394336833544) (lf 12148170899) (lf 12148170899)) (lf 5839167571) (lf 3326221)) (node (node (lf 14295474309) (lf 810742497369554988) (lf 14295474309) (lf 14295474309)) (node (lf 1414164371814629418) (lf 7231871356900223533078) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 119311374647496) (lf 3227975)) (node (node (lf 11476967587) (lf 900825485033406528) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 7305793448880598712356) (lf 125908377182341) (lf 125908377182341)) (lf 16577847527) (lf 12080734260))) (node (node (node (lf 1597579) (lf 12214730806) (lf 1597579) (lf 1597579)) (node (lf 1062946280693907620) (lf 6272568599774962565128) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 112713566560397) (lf 7986798647)) (node (node (lf 647199) (lf 819749693805658152) (lf 647199) (lf 647199)) (node (lf 1098979476296319140) (lf 7969930263337716285448) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 186922681647172) (lf 3178785)) (node (node (lf 117659959222406) (lf 8634103141776224976940) (lf 117659959222406) (lf 117659959222406)) (node (lf 12953575607) (lf 6125057707475405668378) (lf 12953575607) (lf 12953575607)) (lf 14832853197) (lf 3375445)) (node (node (lf 88255274414891845003001860) (lf 1116998268758130752) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486430125394151096454) (lf 7305739406784581795878) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16644882632) (lf 900814492802809900))) (node (node (node (lf 11074117765) (lf 13422690376) (lf 11074117765) (lf 11074117765)) (node (lf 11879702695) (lf 6789122469836043321352) (lf 11879702695) (lf 11879702695)) (lf 7449731147) (lf 16711884985)) (node (node (lf 2214731785) (lf 1116992771199516712) (lf 2214731785) (lf 2214731785)) (node (lf 135802102669479) (lf 7231862344203410636812) (lf 135802102669479) (lf 135802102669479)) (lf 119311441748167) (lf 3195179)) (node (node (lf 88521223397517) (lf 963869283820683316) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115221553312) (lf 6494001599448057430048) (lf 106115221553312) (lf 106115221553312)) (lf 15504023779) (lf 3375461)) (node (node (lf 88859811084653856798556166) (lf 1117004865827766348) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101460473106039078920) (lf 7305793452179133595690) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1062978719843958954) (lf 9060614240))) (node (node (node (lf 79791760605864921497911300) (lf 125358687682646) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 91880723694654925561987088) (lf 6789149491433807593480) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 62128917192781) (lf 3318163)) (node (node (lf 7674638256168252833928) (lf 1053954470104891432) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737953542185) (lf 7969876222341210996748) (lf 35737953542185) (lf 35737953542185)) (lf 48934106603593) (lf 3473719)) (node (node (lf 1318945) (lf 900819988549009462) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 7231871364596804927524) (lf 46734412161093) (lf 46734412161093)) (lf 15906676963) (lf 3408241)) (node (node (lf 10920724719606218145828) (lf 1117012562409160794) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14564335817) (lf 7674728341350577111096) (lf 14564335817) (lf 14564335817)) (lf 16040943823) (lf 12885426216)))) (node (node (node (node (lf 155659) (lf 128654940913716) (lf 155659) (lf 155659)) (node (lf 24741897609229) (lf 6124949611188743929864) (lf 24741897609229) (lf 24741897609229)) (lf 8634058124478159274122) (lf 1859763)) (node (node (lf 81000834017446539126980612) (lf 15704391786) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824099) (lf 7674674271766769500168) (lf 12550824099) (lf 12550824099)) (lf 14698586323) (lf 3260687)) (node (node (lf 116558702723204) (lf 9150404810258172526636) (lf 116558702723204) (lf 116558702723204)) (node (lf 105015911276699) (lf 8781397859094644441110) (lf 105015911276699) (lf 105015911276699)) (lf 1794139) (lf 3490121)) (node (node (lf 12013854883) (lf 954868681635692608) (lf 12013854883) (lf 12013854883)) (node (lf 8412670170696942895236) (lf 7969885242734605287460) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577781927) (lf 13422911560))) (node (node (node (lf 7158066364012550996100) (lf 12483166266) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 7231799291609604079624) (lf 1433647) (lf 1433647)) (lf 130306155323533) (lf 16712130775)) (node (node (lf 1433745) (lf 954857684640038952) (lf 1433745) (lf 1433745)) (node (lf 65424767508503) (lf 7231799293808627335180) (lf 65424767508503) (lf 65424767508503)) (lf 14564368595) (lf 3326241)) (node (node (lf 85231410240267290920763402) (lf 819754094670823476) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144299327662) (lf 7674584209669826576410) (lf 864796144299327662) (lf 864796144299327662)) (lf 14832738461) (lf 3490133)) (node (node (lf 99517413499013) (lf 954873078608461896) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 8781478932684030279718) (lf 1646665) (lf 1646665)) (lf 1630363545429098570) (lf 918839882200645639))) (node (node (node (lf 13221798021) (lf 13690994764) (lf 13221798021) (lf 13221798021)) (node (lf 12819226795) (lf 6125057697579801018376) (lf 12819226795) (lf 12819226795)) (lf 1712335) (lf 16376496348)) (node (node (lf 5436088337) (lf 105559559241768) (lf 5436088337) (lf 5436088337)) (node (lf 7010591510958326464662) (lf 6789149493632830849036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 135804250415303) (lf 3522861)) (node (node (lf 121506572230797) (lf 1035926877187604532) (lf 121506572230797) (lf 121506572230797)) (node (lf 5033746499) (lf 7674593220167616217120) (lf 5033746499) (lf 5033746499)) (lf 15772475619) (lf 3506533)) (node (node (lf 1035927981061849222) (lf 963886876006727764) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514274869385) (lf 7231952435987167510576) (lf 110514274869385) (lf 110514274869385)) (lf 15906726061) (lf 10469310492))) (node (node (node (lf 900799099506311300) (lf 136353804124246) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 864788446912544912) (lf 7674593206973476683784) (lf 864788446912544912) (lf 864788446912544912)) (lf 101553901350691461298487312) (lf 3383707)) (node (node (lf 1269907) (lf 116555749425192) (lf 1269907) (lf 1269907)) (node (lf 11511056563710617616424) (lf 5903651740395191353366) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 66526426882121) (lf 3277113)) (node (node (lf 10625756950164884652048) (lf 963870382258569270) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 97926090784102505085681668) (lf 7969741127546529169444) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15906676933) (lf 3424627)) (node (node (lf 90067113590792198824411146) (lf 125351842578528) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7969930299079227113608) (lf 7674755362948341383224) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1076488969238724782) (lf 15301640232)))) (node (node (node (node (lf 1138821) (lf 109963377180726) (lf 1138821) (lf 1138821)) (node (lf 130304007577771) (lf 7305541231908302716936) (lf 130304007577771) (lf 130304007577771)) (lf 42336231399437) (lf 2007269)) (node (node (lf 112711552868493) (lf 85769423487004) (lf 112711552868493) (lf 112711552868493)) (node (lf 1387139475112869924) (lf 7305793433487435923464) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 14430134467) (lf 3227927)) (node (node (lf 116560313417860) (lf 8633995055385167888428) (lf 116560313417860) (lf 116560313417860)) (node (lf 104466155454618) (lf 7305793441184017317910) (lf 104466155454618) (lf 104466155454618)) (lf 14832853195) (lf 3293515)) (node (node (lf 8338730055520019054755) (lf 1035933474257371200) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 6789167522324991524902) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16711999717) (lf 1138784))) (node (node (node (lf 4630585349) (lf 12885819456) (lf 4630585349) (lf 4630585349)) (node (lf 7449485359) (lf 7969669054559328321544) (lf 7449485359) (lf 7449485359)) (lf 8707800064226900869260) (lf 2023607)) (node (node (lf 1695879) (lf 1116987273641295912) (lf 1695879) (lf 1695879)) (node (lf 93696104730989123407855654) (lf 6125039685380314759180) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 14832836821) (lf 3326245)) (node (node (lf 120409073885339) (lf 864790092018352180) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691389105) (lf 6125057710773940551712) (lf 106115691389105) (lf 106115691389105)) (lf 1761487) (lf 3227993)) (node (node (lf 810742502000967812) (lf 1035937872303882312) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933703852103) (lf 7674737338654227218470) (lf 48933703852103) (lf 48933703852103)) (lf 131407546245323) (lf 1026930675532202056))) (node (node (node (lf 581639) (lf 136353133035596) (lf 581639) (lf 581639)) (node (lf 16040583343) (lf 7231862342004387381256) (lf 16040583343) (lf 16040583343)) (lf 16040714443) (lf 1958079)) (node (node (lf 11879456909) (lf 918844280247222312) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651826838) (lf 7969759128750899150860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14430134423) (lf 3375413)) (node (node (lf 14832345229) (lf 1035926877858742324) (lf 14832345229) (lf 14832345229)) (node (lf 15235326147) (lf 7453313356075991760928) (lf 15235326147) (lf 15235326147)) (lf 15772442787) (lf 3539303)) (node (node (lf 22542605918217) (lf 981902372954128470) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125705) (lf 7305793455477668479024) (lf 119310502125705) (lf 119310502125705)) (lf 1067481769849749676) (lf 10469769244))) (node (node (node (lf 109960827576452) (lf 136354072559706) (lf 109960827576452) (lf 109960827576452)) (node (lf 105564995944592) (lf 7674611221371986198536) (lf 105564995944592) (lf 105564995944592)) (lf 114912724066449) (lf 3260681)) (node (node (lf 12013723795) (lf 125351037239336) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297269) (lf 7010483406417541988374) (lf 136901614297269) (lf 136901614297269)) (lf 66526963769417) (lf 3350935)) (node (node (lf 10805805200) (lf 1116992771199860790) (lf 10805805200) (lf 10805805200)) (node (lf 117111747289283) (lf 6789194542823244169252) (lf 117111747289283) (lf 117111747289283)) (lf 1892455) (lf 3375481)) (node (node (lf 129204227498147) (lf 1117019159478976608) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291179273090748661770) (lf 7969876249829001691198) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 974931) (lf 16643981352)))) (node (node (node (node (lf 1335431) (lf 12214599734) (lf 1335431) (lf 1335431)) (node (lf 130304007577765) (lf 5682272789415183171592) (lf 130304007577765) (lf 130304007577765)) (lf 121510062301387) (lf 8121147495)) (node (node (lf 6346382602072256233604) (lf 8412634117704157593628) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101716973740197) (lf 7674737322161552801800) (lf 101716973740197) (lf 101716973740197)) (lf 8043744303020015894674) (lf 3195163)) (node (node (lf 118209782145171) (lf 1026915279752134700) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356211759) (lf 7969930271034297679894) (lf 35738356211759) (lf 35738356211759)) (lf 14698504347) (lf 3211601)) (node (node (lf 55528894308389) (lf 1026926275673751616) (lf 55528894308389) (lf 55528894308389)) (node (lf 127007486173379) (lf 7674638259462424887334) (lf 127007486173379) (lf 127007486173379)) (lf 136354878750920) (lf 1138800))) (node (node (node (lf 1122437) (lf 117661166649416) (lf 1122437) (lf 1122437)) (node (lf 4228243495) (lf 7231817306008113594376) (lf 4228243495) (lf 4228243495)) (lf 5436465227) (lf 2039929)) (node (node (lf 1140957193) (lf 837769590141796392) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957911) (lf 7453205258689818394636) (lf 101717107957911) (lf 101717107957911)) (lf 1761367) (lf 3408169)) (node (node (lf 981886983751221386) (lf 918833286473154612) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115624272048) (lf 7231862355198526914592) (lf 106115624272048) (lf 106115624272048)) (lf 1859683) (lf 3473755)) (node (node (lf 8412526040113556504708) (lf 1035937872975020104) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 7969786166841337839658) (lf 44535120437257) (lf 44535120437257)) (lf 129207851638955) (lf 1117009265149542484))) (node (node (node (lf 1630343) (lf 126458065109076) (lf 1630343) (lf 1630343)) (node (lf 62125695672361) (lf 7969732104954111623176) (lf 62125695672361) (lf 62125695672361)) (lf 1712209) (lf 991297)) (node (node (lf 14026940553) (lf 109958679560232) (lf 14026940553) (lf 14026940553)) (node (lf 31339772813353) (lf 7453313345080875483148) (lf 31339772813353) (lf 31339772813353)) (lf 16577650839) (lf 3506485)) (node (node (lf 4228128799) (lf 864791191529979958) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 7674737335355692335136) (lf 14161633475) (lf 14161633475)) (lf 195719848542244) (lf 3506539)) (node (node (lf 31339370061861) (lf 117655261151318) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912455598217) (lf 7969885249331675054128) (lf 114912455598217) (lf 114912455598217)) (lf 110620845065368920025317422) (lf 136349911810076))) (node (node (node (lf 614411) (lf 917600) (lf 614411) (lf 614411)) (node (lf 3959873587) (lf 7305703361494888349704) (lf 3959873587) (lf 3959873587)) (lf 114912791199888) (lf 3195149)) (node (node (lf 12147990675) (lf 125351842578472) (lf 12147990675) (lf 12147990675)) (node (lf 136351858475188) (lf 6272640665065582018582) (lf 136351858475188) (lf 136351858475188)) (lf 136903762043093) (lf 3227973)) (node (node (lf 2617548835) (lf 102262098362426) (lf 2617548835) (lf 2617548835)) (node (lf 125907840344261) (lf 7305739405685070168100) (lf 125907840344261) (lf 125907840344261)) (lf 13208400238163494748198) (lf 3219847)) (node (node (lf 6862972516324592599178) (lf 1117018059967430756) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410282221763) (lf 7674755369545411149892) (lf 120410282221763) (lf 120410282221763)) (lf 2023669) (lf 109962706092076))))) (node (node (node (node (node (lf 155653) (lf 11543642156) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 5682227753418909384712) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 8781623070961850581072) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2023635)) (node (node (lf 42334217805837) (lf 136354743648356) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550856883) (lf 7231952413996934955016) (lf 12550856883) (lf 12550856883)) (lf 6107603027) (lf 3162383)) (node (node (lf 14295670941) (lf 810742498443296812) (lf 14295670941) (lf 14295670941)) (node (lf 1414164371814629402) (lf 7305658333195195957270) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 136354006221012) (lf 3260743)) (node (node (lf 12013838499) (lf 900825486107148352) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167502018) (lf 7674728330355460833316) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040911047) (lf 12214951990))) (node (node (node (lf 1335443) (lf 136351656640566) (lf 1335443) (lf 1335443)) (node (lf 1062946280693907596) (lf 6493929528659879837704) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 121510062301381) (lf 7986667575)) (node (node (lf 81605370723245044590002182) (lf 864785690750451752) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 31339772796951) (lf 8781587002582412951560) (lf 31339772796951) (lf 31339772796951)) (lf 186922882998340) (lf 3211553)) (node (node (lf 1269787) (lf 1026915280557473836) (lf 1269787) (lf 1269787)) (node (lf 12953575599) (lf 6493992588950267789338) (lf 12953575599) (lf 12953575599)) (lf 14832853149) (lf 3391829)) (node (node (lf 99517413499043) (lf 918844281589432392) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466154191170060422) (lf 7453313359374526644262) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16644866248) (lf 900822189384204346))) (node (node (node (lf 13221601413) (lf 136352864600136) (lf 13221601413) (lf 13221601413)) (node (lf 12819243183) (lf 7231844327605877866504) (lf 12819243183) (lf 12819243183)) (lf 7449731143) (lf 1121531563521802424)) (node (node (lf 3288473609) (lf 864793387331960872) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841255) (lf 7453223273088327909388) (lf 105015642841255) (lf 105015642841255)) (lf 119311441748119) (lf 3309867)) (node (node (lf 121506840682651) (lf 9150548929844295155764) (lf 121506840682651) (lf 121506840682651)) (node (lf 1597507) (lf 6789149504627947126816) (lf 1597507) (lf 1597507)) (lf 15772459235) (lf 3391845)) (node (node (lf 127005875298467) (lf 1035940071998275660) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912455614661) (lf 7674728333653995716650) (lf 114912455614661) (lf 114912455614661)) (lf 1071985919098699946) (lf 9329049696))) (node (node (node (lf 9740205152083120300038) (lf 126458199326806) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 91882494649641645491191824) (lf 7231871349203642138632) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 62128917192777) (lf 3350935)) (node (node (lf 1204243) (lf 112157702848552) (lf 1204243) (lf 1204243)) (node (lf 66524816023605) (lf 7674737324360576057356) (lf 66524816023605) (lf 66524816023605)) (lf 66526426882133) (lf 3522871)) (node (node (lf 35736342749213) (lf 918834385984782390) (lf 35736342749213) (lf 35736342749213)) (node (lf 55530505183301) (lf 7305658340891777351716) (lf 55530505183301) (lf 55530505183301)) (lf 15369789637) (lf 3457393)) (node (node (lf 10920724719606218129416) (lf 9150621008329054142554) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 119311039013001) (lf 7969876246530466807864) (lf 119311039013001) (lf 119311039013001)) (lf 16040943791) (lf 13422362664)))) (node (node (node (node (lf 548875) (lf 12080513076) (lf 548875) (lf 548875)) (node (lf 26941055082509) (lf 6272523563778688778248) (lf 26941055082509) (lf 26941055082509)) (lf 1679437) (lf 1728691)) (node (node (lf 95117487743109) (lf 136355146301546) (lf 95117487743109) (lf 95117487743109)) (node (lf 12550824083) (lf 7969822176946659196936) (lf 12550824083) (lf 12550824083)) (lf 14295916739) (lf 3293455)) (node (node (lf 116560313417874) (lf 837764096207568940) (lf 116560313417874) (lf 116560313417874)) (node (lf 105015911211163) (lf 7231952421693516349462) (lf 105015911211163) (lf 105015911211163)) (lf 190221619183690) (lf 3162443)) (node (node (lf 15235080355) (lf 963875880890449984) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172896167501956) (lf 7969903257133114802212) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 15503777959) (lf 13691347020))) (node (node (node (lf 1089541) (lf 109964048269376) (lf 1089541) (lf 1089541)) (node (lf 3288719403) (lf 7305586267904576503816) (lf 3288719403) (lf 3288719403)) (lf 130305886822541) (lf 16712130743)) (node (node (lf 1695889) (lf 94564442800168) (lf 1695889) (lf 1695889)) (node (lf 30239992635415) (lf 6272586616372495335436) (lf 30239992635415) (lf 30239992635415)) (lf 121510330785989) (lf 3195173)) (node (node (lf 85232590831888008332066826) (lf 8412535051706494795828) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581121) (lf 7969732114849716273178) (lf 1581121) (lf 1581121)) (lf 995415378645057692) (lf 3359063)) (node (node (lf 125906229502117) (lf 963880277863219272) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 7305793449980110340134) (lf 44535120453701) (lf 44535120453701)) (lf 1630363545429098538) (lf 918844284475113544))) (node (node (node (lf 73735) (lf 125358016593996) (lf 73735) (lf 73735)) (node (lf 16040452267) (lf 6272631650169745866760) (lf 16040452267) (lf 16040452267)) (lf 16040730831) (lf 2023663)) (node (node (lf 5436219409) (lf 1026926274868150312) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 7231889365801174908940) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 119311441649815) (lf 3211569)) (node (node (lf 10805813389) (lf 98963563479092) (lf 10805813389) (lf 10805813389)) (node (lf 13356277955) (lf 6789194540624220913696) (lf 13356277955) (lf 13356277955)) (lf 15504007363) (lf 3539301)) (node (node (lf 1035927981531652230) (lf 116555749523540) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119311039013063) (lf 7305739412282139934768) (lf 119311039013063) (lf 119311039013063)) (lf 15906676941) (lf 94568469331996))) (node (node (node (lf 900799099506311300) (lf 14630518874) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105564995961004) (lf 7969741112153366380552) (lf 105564995961004) (lf 105564995961004)) (lf 101553901350691461298454544) (lf 3178761)) (node (node (lf 1466515) (lf 117655261069352) (lf 1466515) (lf 1466515)) (node (lf 94300641436780481776877608) (lf 6125012669280108625942) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (lf 53332287332425) (lf 3359035)) (node (node (lf 87046201075363972919820304) (lf 963870383332311094) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97926681079912863791333380) (lf 8781397866791225835556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906676901) (lf 3506547)) (node (node (lf 90068884478223274941366282) (lf 1117018059967332448) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 7969930289725995352120) (lf 1663051) (lf 1663051)) (lf 62129856716849) (lf 15435874344)))) (node (node (node (node (lf 1204357) (lf 112162400469046) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 7453115184498247565320) (lf 95119232770189) (lf 95119232770189)) (lf 44535388872717) (lf 2007253)) (node (node (lf 95118293049477) (lf 7379508363183486566428) (lf 95118293049477) (lf 95118293049477)) (node (lf 169328549208114) (lf 7453367386077380771848) (lf 169328549208114) (lf 169328549208114)) (lf 14430134419) (lf 3277079)) (node (node (lf 10256632915856606773254) (lf 963864884700430380) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 104466155389082) (lf 7674728322658879438870) (lf 104466155389082) (lf 104466155389082)) (lf 14832853147) (lf 3342667)) (node (node (lf 1351717) (lf 1053947873035288640) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 7674611237864660615206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15504023753) (lf 15301959780))) (node (node (node (lf 2483134469) (lf 136352327729216) (lf 2483134469) (lf 2483134469)) (node (lf 3154468903) (lf 8781325793804024987656) (lf 3154468903) (lf 3154468903)) (lf 8707854109071898132620) (lf 16577781975)) (node (node (lf 1695919) (lf 864790088797028392) (lf 1695919) (lf 1695919)) (node (lf 93696104703966975552176150) (lf 6789122472035066576908) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 14564368581) (lf 3162407)) (node (node (lf 837755303000948874) (lf 9150449850652492824628) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115691389089) (lf 6493992592248802672672) (lf 106115691389089) (lf 106115691389089)) (lf 14631485646) (lf 3277145)) (node (node (lf 1026919682631049378) (lf 1053952271081799752) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120453641) (lf 7969885243834116915238) (lf 44535120453641) (lf 44535120453641)) (lf 131407411962059) (lf 1053952273296474184))) (node (node (node (lf 1122439) (lf 117661971955796) (lf 1122439) (lf 1122439)) (node (lf 1450033) (lf 7305649318299359805448) (lf 1450033) (lf 1450033)) (lf 1695943) (lf 16510730430)) (node (node (lf 14026940557) (lf 954873077803057192) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 6789194529629104635916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 118211661586583) (lf 3391797)) (node (node (lf 990879889489084556) (lf 1116991671688364084) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13624729795) (lf 7674674284960909033504) (lf 13624729795) (lf 13624729795)) (lf 8634112179769926238370) (lf 3359083)) (node (node (lf 31339370061863) (lf 1026938369496318038) (lf 31339370061863) (lf 31339370061863)) (node (lf 13490512009) (lf 7674728336952530599984) (lf 13490512009) (lf 13490512009)) (lf 1957999) (lf 125354795368476))) (node (node (node (lf 106507) (lf 15301640288) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 7969759126551875895304) (lf 1466419) (lf 1466419)) (lf 114912791199944) (lf 3293449)) (node (node (lf 14161207443) (lf 128649974775848) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184567) (lf 6125057705276382412822) (lf 136902151184567) (lf 136902151184567)) (lf 12691792317210438565960) (lf 3547567)) (node (node (lf 12886220956) (lf 1116992771199991862) (lf 12886220956) (lf 12886220956)) (node (lf 125907840311491) (lf 7305703376888051138596) (lf 125907840311491) (lf 125907840311491)) (lf 61029808136231) (lf 3408249)) (node (node (lf 129205167038635) (lf 128650377511008) (lf 129205167038635) (lf 129205167038635)) (node (lf 113813212455107) (lf 7969930293024530235454) (lf 113813212455107) (lf 113813212455107)) (lf 811091) (lf 98967589650476)))) (node (node (node (node (lf 1597575) (lf 125356540198966) (lf 1597575) (lf 1597575)) (node (lf 130304007577741) (lf 5903633718300100444168) (lf 130304007577741) (lf 130304007577741)) (lf 130306155323595) (lf 8121147479)) (node (node (lf 7526974222789667537028) (lf 8486421093999130017820) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416622771) (lf 7969885227341442498568) (lf 12416622771) (lf 12416622771)) (lf 1744981) (lf 3277083)) (node (node (lf 100065692762246) (lf 94565516967980) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115691405495) (lf 6051252716781923729434) (lf 106115691405495) (lf 106115691405495)) (lf 120410684874907) (lf 3244369)) (node (node (lf 55528894341157) (lf 1035933474928508992) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 7969786164642314584102) (lf 127008023044291) (lf 127008023044291)) (lf 16644882660) (lf 16644104312))) (node (node (node (lf 11074084997) (lf 13422559304) (lf 11074084997) (lf 11074084997)) (node (lf 7449468967) (lf 6051252706886319079432) (lf 7449468967) (lf 7449468967)) (lf 5436465223) (lf 1693419988264353848)) (node (node (lf 2214731789) (lf 864791188308672552) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091751) (lf 7674566187574735667212) (lf 105015777091751) (lf 105015777091751)) (lf 48934106488855) (lf 3457321)) (node (node (lf 1286173) (lf 918833287546896436) (lf 1286173) (lf 1286173)) (node (lf 106115624272032) (lf 7453223284083444187168) (lf 106115624272032) (lf 106115624272032)) (lf 6913040483) (lf 3490139)) (node (node (lf 1026919682631049348) (lf 1053952271484534856) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933166948361) (lf 7305739408983605051434) (lf 48933166948361) (lf 48933166948361)) (lf 1071986469458690250) (lf 117657073090646))) (node (node (node (lf 1122313) (lf 14227996756) (lf 1122313) (lf 1122313)) (node (lf 62126769446957) (lf 8781388844198808289288) (lf 62126769446957) (lf 62126769446957)) (lf 62128917192783) (lf 925793)) (node (node (lf 11879587985) (lf 954875276826345512) (lf 11879587985) (lf 11879587985)) (node (lf 66524279136309) (lf 7674674273965792755724) (lf 66524279136309) (lf 66524279136309)) (lf 9076770979996205891734) (lf 3522869)) (node (node (lf 2080595991) (lf 9150449851752004452406) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 6272640672762163413028) (lf 15235375299) (lf 15235375299)) (lf 1603336999258325028) (lf 3162479)) (node (node (lf 26940786647049) (lf 1117010363385905238) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564270277) (lf 7969930285327948841008) (lf 14564270277) (lf 14564270277)) (lf 13503521126143666798638) (lf 11543085096))) (node (node (node (lf 1155211) (lf 16643981408) (lf 1155211) (lf 1155211)) (node (lf 12282405043) (lf 7453277314084833198088) (lf 12282405043) (lf 12282405043)) (lf 114912791167120) (lf 3244301)) (node (node (lf 14295474323) (lf 1053968763756265512) (lf 14295474323) (lf 14295474323)) (node (lf 136352328261812) (lf 6494001593950499291158) (lf 136352328261812) (lf 136352328261812)) (lf 136903762043081) (lf 3342661)) (node (node (lf 2885984291) (lf 1116994970223116346) (lf 2885984291) (lf 2885984291)) (node (lf 125908377215173) (lf 7674674287159932289060) (lf 125908377215173) (lf 125908377215173)) (lf 16040911075) (lf 3416479)) (node (node (lf 8633859947400709554314) (lf 1117019159479058534) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206375243971) (lf 7969903274725300846660) (lf 129206375243971) (lf 129206375243971)) (lf 2007267) (lf 117659287601196))))) (node (node (node (node (node (lf 286725) (lf 12080382004) (lf 286725) (lf 286725)) (node (lf 26941055131685) (lf 5903588682303826657288) (lf 26941055131685) (lf 26941055131685)) (lf 8634058124478226456714) (lf 2023603)) (node (node (lf 80999653353768227677749252) (lf 128658296356966) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282388643) (lf 7305739390291907379208) (lf 12282388643) (lf 12282388643)) (lf 6107619411) (lf 3211535)) (node (node (lf 14295670917) (lf 9150395803058917769260) (lf 14295670917) (lf 14295670917)) (node (lf 1414162721943142426) (lf 7453232285785140805654) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 136354006221000) (lf 3342663)) (node (node (lf 15235063971) (lf 918839883542921280) (lf 15235063971) (lf 15235063971)) (node (lf 7822338331541218279556) (lf 7969876235535350530084) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040911015) (lf 12885426183))) (node (node (node (lf 1597587) (lf 117660227125306) (lf 1597587) (lf 1597587)) (node (lf 1062944631225090188) (lf 6789077433839769534472) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 130306155323589) (lf 2040055)) (node (node (lf 1187979) (lf 900814488306286632) (lf 1187979) (lf 1187979)) (node (lf 34638441930775) (lf 8781623031379431981064) (lf 34638441930775) (lf 34638441930775)) (lf 121510599237843) (lf 3244321)) (node (node (lf 50029859676187) (lf 1035922479812231212) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325111) (lf 7231862351899992031258) (lf 12819325111) (lf 12819325111)) (lf 14832804045) (lf 3424597)) (node (node (lf 125905692565667) (lf 8486421118188385828936) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489772093574) (lf 7674674288259443916838) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1925227) (lf 1053944576715079738))) (node (node (node (lf 1351813) (lf 116561923440716) (lf 1351813) (lf 1351813)) (node (lf 16040468655) (lf 7305631303900850290696) (lf 16040468655) (lf 16040468655)) (lf 14027448523) (lf 2007277)) (node (node (lf 5435957257) (lf 1035930175722176552) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841239) (lf 7674584201973245181964) (lf 105015642841239) (lf 105015642841239)) (lf 14564384967) (lf 3440941)) (node (node (lf 10537361549) (lf 9150566944242804670516) (lf 10537361549) (lf 10537361549)) (node (lf 4765294659) (lf 7231871362397781671968) (lf 4765294659) (lf 4765294659)) (lf 15369789635) (lf 3424613)) (node (node (lf 819750800901554310) (lf 1117004865827897420) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502125765) (lf 7674737340853250474026) (lf 119310502125765) (lf 119310502125765)) (lf 15906726117) (lf 136348770959456))) (node (node (node (lf 110510650499205) (lf 128657222615126) (lf 110510650499205) (lf 110510650499205)) (node (lf 106114751783085) (lf 7305658325498614562824) (lf 106114751783085) (lf 106114751783085)) (lf 101553310987325458780586000) (lf 3482023)) (node (node (lf 1812127763) (lf 1117004865827602472) (lf 1812127763) (lf 1812127763)) (node (lf 66524279119913) (lf 7969903243938975268876) (lf 66524279119913) (lf 66524279119913)) (lf 53332287348809) (lf 3178809)) (node (node (lf 53330676293661) (lf 918834387058524214) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042054213) (lf 7453232293481722200100) (lf 55531042054213) (lf 55531042054213)) (lf 15369789605) (lf 3482023)) (node (node (lf 1400875) (lf 9150639022727563657306) (lf 1400875) (lf 1400875)) (node (lf 14027399305) (lf 7674737348549831868472) (lf 14027399305) (lf 14027399305)) (lf 16040911055) (lf 14362001448)))) (node (node (node (node (lf 286739) (lf 136351522422836) (lf 286739) (lf 286739)) (node (lf 1351106279510458404) (lf 6493884492663606050824) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 44535388921925) (lf 1108019663920054450)) (node (node (lf 95118293082253) (lf 16643981424) (lf 95118293082253) (lf 95118293082253)) (node (lf 6863008549520194945170) (lf 8781478916191355863048) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14295916691) (lf 3326223)) (node (node (lf 116560313335940) (lf 9150449846254446313516) (lf 116560313335940) (lf 116560313335940)) (node (lf 102816351084699) (lf 7305739397988488773654) (lf 102816351084699) (lf 102816351084699)) (lf 190221619183642) (lf 3195211)) (node (node (lf 12013887651) (lf 981890279399964736) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 7969930278730879074340) (lf 1630279) (lf 1630279)) (lf 127008828350631) (lf 14228217940))) (node (node (node (lf 872488965) (lf 12885688384) (lf 872488965) (lf 872488965)) (node (lf 3288719399) (lf 7453160220494521352200) (lf 3288719399) (lf 3288719399)) (lf 8707854109071898132676) (lf 2023655)) (node (node (lf 1433739) (lf 1053936877918584872) (lf 1433739) (lf 1433739)) (node (lf 34638307581975) (lf 7453178237092054122508) (lf 34638307581975) (lf 34638307581975)) (lf 14295916741) (lf 3260709)) (node (node (lf 102814874558611) (lf 819754095744565300) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356162593) (lf 6789149501329412243482) (lf 35738356162593) (lf 35738356162593)) (lf 1794263) (lf 3490135)) (node (node (lf 125905692565637) (lf 963880278936961096) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964805) (lf 7674728331454972461094) (lf 48933166964805) (lf 48933166964805)) (lf 1630363545428901930) (lf 954873081494143048))) (node (node (node (lf 188423) (lf 126457528238156) (lf 188423) (lf 188423)) (node (lf 12819226791) (lf 6493992579054663139336) (lf 12819226791) (lf 12819226791)) (lf 13893198023) (lf 16577847487)) (node (node (lf 9731940489) (lf 105560632983592) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 7453250294686092181516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 135804250415255) (lf 3244337)) (node (node (lf 14832378013) (lf 1116991671688233012) (lf 14832378013) (lf 14832378013)) (node (lf 13624713411) (lf 7231952427191074488352) (lf 13624713411) (lf 13624713411)) (lf 15504007331) (lf 3359079)) (node (node (lf 26940786663461) (lf 1117009263874277460) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027399367) (lf 7674674293757002055728) (lf 14027399367) (lf 14027399367)) (lf 15906676909) (lf 100066027552796))) (node (node (node (lf 109960357789828) (lf 125358956118106) (lf 109960357789828) (lf 109960357789828)) (node (lf 97318457409680) (lf 8781397851398063046664) (lf 97318457409680) (lf 97318457409680)) (lf 101553901350691461164236816) (lf 3211529)) (node (node (lf 1728659) (lf 119854284357672) (lf 1728659) (lf 1728659)) (node (lf 11511308769138242388008) (lf 7010456384819777716246) (lf 11511308769138242388008) (lf 11511308769138242388008)) (lf 66526963769429) (lf 3473723)) (node (node (lf 10625756967207516225552) (lf 1053942375477149750) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 97926681115943859833552900) (lf 7674611236765148987428) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15369543845) (lf 3539315)) (node (node (lf 129204361732267) (lf 1053968763756265568) (lf 129204361732267) (lf 129204361732267)) (node (lf 58829979623499) (lf 8781587028970692018232) (lf 58829979623499) (lf 58829979623499)) (lf 1657386792661942320) (lf 15704342568)))) (node (node (node (node (lf 1335429) (lf 116560447045686) (lf 1335429) (lf 1335429)) (node (lf 130303739125925) (lf 7674476113383164837896) (lf 130303739125925) (lf 130303739125925)) (lf 1495239061920104516) (lf 2007221)) (node (node (lf 112711552835717) (lf 7527082315773431414812) (lf 112711552835717) (lf 112711552835717)) (node (lf 169328347856932) (lf 7674728314962298044424) (lf 169328347856932) (lf 169328347856932)) (lf 14698569923) (lf 3326231)) (node (node (lf 10256777031044682629126) (lf 9150548925446248644652) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 102816283967642) (lf 7969876227838769135638) (lf 102816283967642) (lf 102816283967642)) (lf 14698569931) (lf 3457357)) (node (node (lf 29140078370853) (lf 105560633245760) (lf 29140078370853) (lf 29140078370853)) (node (lf 118211393167559) (lf 6789194543922755797030) (lf 118211393167559) (lf 118211393167559)) (lf 16711999689) (lf 15704612970))) (node (node (node (lf 4630618117) (lf 112163608428616) (lf 4630618117) (lf 4630618117)) (node (lf 4228243499) (lf 5903651732698609958920) (lf 4228243499) (lf 4228243499)) (lf 8707854107422429315212) (lf 16577781943)) (node (node (lf 927837190414745734) (lf 98962489376808) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 105015777091763) (lf 7231844329804901122060) (lf 105015777091763) (lf 105015777091763)) (lf 14832804037) (lf 3227943)) (node (node (lf 981870491076804746) (lf 900818887963639860) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115691323553) (lf 6789140497428692369440) (lf 106115691323553) (lf 106115691323553)) (lf 53332287299617) (lf 3359067)) (node (node (lf 1026915284114751620) (lf 109958679756872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 7969930279830390702118) (lf 48933166964745) (lf 48933166964745)) (lf 131407411962027) (lf 963886877818667092))) (node (node (node (lf 1237127) (lf 14227865684) (lf 1237127) (lf 1237127)) (node (lf 62126769446959) (lf 7453223270889304653832) (lf 62126769446959) (lf 62126769446959)) (lf 16040714439) (lf 991345)) (node (node (lf 10805715081) (lf 109957605818408) (lf 10805715081) (lf 10805715081)) (node (lf 1515577) (lf 7969786150348663422988) (lf 1515577) (lf 1515577)) (lf 16577650887) (lf 3424565)) (node (node (lf 2214846491) (lf 837769593765707830) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 7305793446681575456800) (lf 14161600707) (lf 14161600707)) (lf 1876069) (lf 3441003)) (node (node (lf 26940786663433) (lf 1035945568885276758) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311039013061) (lf 7969876242132420296752) (lf 119311039013061) (lf 119311039013061)) (lf 62129856929895) (lf 126454307012636))) (node (node (node (lf 221195) (lf 15435874400) (lf 221195) (lf 221195)) (node (lf 3691421747) (lf 6789194527430081380360) (lf 3691421747) (lf 3691421747)) (lf 941365585509941392) (lf 3326217)) (node (node (lf 12013756563) (lf 7516979240) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184565) (lf 6493992586751244533782) (lf 136902151184565) (lf 136902151184565)) (lf 12691900403601495457864) (lf 3178821)) (node (node (lf 105563922071696) (lf 864793389479493690) (lf 105563922071696) (lf 105563922071696)) (node (lf 125908377182403) (lf 7674638258362913259556) (lf 125908377182403) (lf 125908377182403)) (lf 13208400242012121219142) (lf 3449251)) (node (node (lf 102816082649251) (lf 1117021358502264928) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410416455883) (lf 7674737355146901635140) (lf 120410416455883) (lf 120410416455883)) (lf 811059) (lf 100067101294636)))) (node (node (node (node (lf 1204363) (lf 126456051843126) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 6051207670890045292552) (lf 130303739076749) (lf 130303739076749)) (lf 121509793849541) (lf 8121147447)) (node (node (lf 7527046280383705464964) (lf 918820093407363100) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170917) (lf 7674755336560062316552) (lf 12148170917) (lf 12148170917)) (lf 1531272257522516036) (lf 3293467)) (node (node (lf 117657878806662) (lf 1116987273641721900) (lf 117657878806662) (lf 117657878806662)) (node (lf 106115691405487) (lf 6125039693076896153626) (lf 106115691405487) (lf 106115691405487)) (lf 990912328639266970) (lf 3293521)) (node (node (lf 88253503491431971867082756) (lf 1053947873438023744) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023109831) (lf 7010591501604692099110) (lf 127008023109831) (lf 127008023109831)) (lf 15436906696) (lf 16644137080))) (node (node (node (lf 13221568645) (lf 125357748158536) (lf 13221568645) (lf 13221568645)) (node (lf 7449600047) (lf 6125039683181291503624) (lf 7449600047) (lf 7449600047)) (lf 7449747535) (lf 16712130777)) (node (node (lf 3288473613) (lf 100062001020968) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091735) (lf 6125057699778824273932) (lf 105015777091735) (lf 105015777091735)) (lf 12618104419557713788998) (lf 3522857)) (node (node (lf 18143888236557) (lf 954862083492184116) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115624206496) (lf 7674584212968361459744) (lf 106115624206496) (lf 106115624206496)) (lf 7181475939) (lf 3318163)) (node (node (lf 56628540153895) (lf 1035940071327137868) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933703852041) (lf 7674674290458467172394) (lf 48933703852041) (lf 48933703852041)) (lf 1071986469458690218) (lf 1117010364661170262))) (node (node (node (lf 9740061023700435124228) (lf 136353669906516) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62126769446953) (lf 6272640657369000624136) (lf 62126769446953) (lf 62126769446953)) (lf 53331750395977) (lf 925761)) (node (node (lf 14027071633) (lf 112156629106728) (lf 14027071633) (lf 14027071633)) (node (lf 35737953558569) (lf 7969822179145682452492) (lf 35737953558569) (lf 35737953558569)) (lf 1777753) (lf 3359031)) (node (node (lf 4228112411) (lf 7527172402059630149686) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 6494001601647080685604) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1603336999258325028) (lf 3285391)) (node (node (lf 31338833158153) (lf 1117010363386036310) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502109321) (lf 7305793459875714990136) (lf 119310502109321) (lf 119310502109321)) (lf 13503521126143398363182) (lf 12080021544))) (node (node (node (lf 1269899) (lf 126459138850916) (lf 1269899) (lf 1269899)) (node (lf 12550840499) (lf 7674638242969750470664) (lf 12550840499) (lf 12550840499)) (lf 114912656949392) (lf 3260685)) (node (node (lf 14295670931) (lf 128650377510952) (lf 14295670931) (lf 14295670931)) (node (lf 1531963) (lf 6789149499130388987926) (lf 1531963) (lf 1531963)) (lf 136903762026697) (lf 3162439)) (node (node (lf 2886000675) (lf 1035930176393625658) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 7969822192339821985828) (lf 125908377247941) (lf 125908377247941)) (lf 15504007367) (lf 3383707)) (node (node (lf 8633913991695816810634) (lf 1117021358502314090) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314784459) (lf 7969930296323065118788) (lf 129207314784459) (lf 129207314784459)) (lf 2007251) (lf 11543511084))))))
set_option maxRecDepth 524288 in
private def p23699 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1afa39ec7410e791cbe3a0872e8e571d04395470b8e821c2a3acc7670eb11d463b387508e2f1d9c38b47498ece1d223aac77f0ed11d3e3bf87548e431dfc3a746f38de61c8237ec6f30df91cfe39f87608d631cfc35847358ebe1cd2375c75f0dd51aa63af86a88df31dec37c46ad8ef61ab22fcc76f0bf11db63b685f88ed31da42fc41c180a2070208ac0e7009e0452647c059191d320e3158c8298d70204635447f810211fa633c08118cd315e0238c569a13037c61244038106100a050c07d0141027e03e809e838f01640e3440581061012204c0830811072e02c81ca839301640e441cd80b20732101c081040507ee04081fa83fb02040fe41ff810207fa60ac0811829080604082008747016c1d1412380ae048a038c05500e1027603e809c813701f404d412180ae048208fc057023d15c630985708973185425c406d80aa01b2151c617054519163088644982301fc608413780fe04da09ac07f02690e9602d83a4874f016c1d343a180b60e8261fc617187d30e61aa8c38984300f46104cdd8a6e0efc66e4d078aa200aa682c5c90c951b2636c87670d9110be2e8842e8753016c1d447158de61c5234cc7790d3122f615481d51179340e03a80bf041a00d40434d0180fe33da67fc65f02dd33f606e824304dd33ee0c081b699f30e6426e4c178102305a64dc05500d11a2e22a8590814b1a2c05240398072015464d4cf781c233d622580b699e71a3c0454073807e01ca678c24704e133be2f6846899db0cbc0b44ceb8dfe19b20e0c235038133a6380870f8ef61c3a203c083080d339e06e817299c701346714ce589920b42368c0a50da2045a671c06100120e4a205c0830815338602c8243016d337e1dd846699bb019465b816e99b702b405a826e99b300bc0454cd7815a09c266ac71908d1334e026811699a319c438e46858d0a029261ac0471869333e33886ce993b029464e816e8d8b1cfc3624ccd80ae132408f46fb8ee21bea383c6f30e0d1a3e34780a48d0f1a1c05242bd83020af208ec0570239332e02680bb010e0184664c6710cf907ae18081ea8efb01643be4cc780f207aa65cc055197132f602a8cbc998b1c84379868299871b1439f8680995f01f40698219195d19963328720991f090c0e346bd8db21d9c35e477d8486323a346c68d01491c963be8724998309e414a4cbf84f20c1265ec0d900d132ce13c8292992703446494ca184f232ca361c1ed014a328436146c18ef21b0262cc03d18b132ee02a80db07ce01c235bc7710d6d32e606b8068996f1a9c338c7710ce1328e02b8ca2996b015c15f8ca299670a4c63c83048ddb1dfc376467b8ef619ea658c55b192f17e464b8742995f010c04d4cad82ae04fc05280890d1f1a143bc86788ccb0294332868e8d131a240524cab814a0e5434487038ee21c0a4bfc1e912fd23fe47f81e9119101a601d8068995300ec0354ca78106111c05b46938ee21a4a368c6930ee21a22331c6630da1324e03e814d19251a463bc8690992b017c0528c950cd90af61278059057a071a34ec75f0d3904560ae8114994b093c1684ca381d2047235ac7790d691a6e3bd869a8dff1de437f4ca18ef61a1a64fc6a302d5327664a86a2827301fc09c4c9b819e01a264cc6910ef219b264bc77f0ed106f604081bc986f020c61b41bd849607fa0dac1b5002e06f21efc3df00dd04ee03f813a838305fc0e0413b81e204ea64ac7790d09324e020809a992301641278c8f8302071a037c05500dd1d9602c824f03020722333c6670ec9323602d834d19090f6e01f83da991703641374c898ffa13ac3fd4c8780fe04ea642c45507451b9630a83790a4e12e2334c6690dc931e663c86ec9907185427d8644831b062c0c6860e98d314ac6344c81812210e236ac77d0da931fe3108391097d31f6316861105ea191263dcc3b00551b7e3bf86de98f31dfc369476b8ed617e2393c7770e4d1cde31386548cd719ac39b850c8de31cf43a086f098ef1c8c63ac77f0e6d31ce28785f90e721ddc3b5472d8efe1cb2638c313062a0a2c0fe46d78eee1b5a637c4870a1d31b601280270aa931ae0c8824d03f931a60b8809102a9319e12581fa88ff09240fe447588ea02b423f4c6589c6318e241849e98c30054013838698bf2b8c1068bd698bb0c4c18b80810306092c0fe4c5b86420c4a62cc05507d201ba62bc29f01da042260ec35518393156041844f06aa102a629c0e9021131462bf860e989f042401281b8989b115426c8534989702b40b94c498a6a30f426e4c4780b60e8c31a83a080d7015406b806a988b00240028001087a0ecc25e8393022e1c1434ac75f0d29310e1d18c418afe16243074c3f84fe0a8a61ec6310a6902ce05880b3005530ee0c281870c1d30e602d844f074130de228840a986b0a840844c3388b202da618c0ef093530be2258534985b035c0b94c2b80aa01a2614c0e90215309e30886270c893096225847c984716942cf86290c89308602a80d900d9307e02a83e100d93076041844f08050f6e02a80db07b601aa2ffc493092a18342ff82a3183706c40d4802a983314ac3254c17849a07fa60ac18903f51d163be874498270fbc2884c1181f204da4e5c9cb139a13944ed49cb89d213bc4e54c0f891a123c0154c0d835a22e2605c4870a1930260df82df03c5301e23084651385) (q (ReplayFast.packedGroup 6 0x1c4a007c301041207ac0958005001e330a0f5c69f0d3a1b1433f81eb000e021a661c22d198538e62498db786ba183a4edc0ed002e0a0408440a98152029c1a780490055228628d8c1c8f8b051c08947c38706011c2b8461b8c1e16d622985b506ba101230cc7590e7517ce08f82d48be3186c30e861f0c3217cc2f886590cae196c6db875b0e7a1f143e189f112e2276c4cb83230a5e14cc32a89e10bd21784287850d016e27d409283ef138231a4450812912f60a141894db78f8a1f0c4f8897113b6265c191852f0a6619544f085d50bd2178405b89f50b5616b41f781e7138236dc48e81e91b5a25ea71bc057023e007c05b405980b2072401080b69c6b1fdc04287ce9c6709ec0948c729c631224717c6390c1d38b601d806e9c5713fc3724e2986ce389e29f85589c4b0d942ac4e2387fe10da710c53f0e861d3c2d54e1f8bae15042d54e1d808a0282698c083010234c270dca6317420ec45d14e1997262e942d48baa9c2f14fc2ad8d9d9b3a1d3270ac07d0102173c0d682269c270de423e4e1186321952707c59f1c1b13f46ef4e0b9a720d0a704c26f0685381e395849e9c0b175432a4e038ab638063a486d89bff09dc14a4cf98c6a33e26fec53f03d216b26fdc7930cba1e6a6fcc3ef0a1937de041807f0a4237d2627c07d003e004c03f8c4e9beb122c28f457d8afa183a6bcc07d00260204010864b1af2089a377c7590ddd37ce3a485589be306646d54def8a7e156a6f6c0af014e09ba6f5c021036d37a630b864a886b11f421a4de7805e0184664875c9bbf18ac32248e9849206240e448dd8486377a46ac8e911ba0d9446a4de588aa1dc26f1c18f0322183a6f0c60f03220c5a346c079045a1a326efc18103913776070847a9a8f0d346a34ddb861a04d26ecc0dd016d2f965f283bb17d9375e22b83a69bab09041088dd3830607ea6e8c245066e0caa6e7c0271b76303c085455f8a7e157a6e6c46106ca0fbc5fd4d719ae20e4a6e5c02f08220222661c209198537261df83bb162d371e023810e9987021c6618cc69b8b09141954dc38102092c05b4dc181ee0c2c2978c869b7f03dc64346d1809e1b426dec04b005536ee2a68db98c6e183a6dbc2690ba2024c11241ed845a05f410381ec9b6b131c6d9c455074d36862278da09b630c3463342738c5a0bcc322409f843a034c04f426d84e602ac1364daf829e192a6d6c31d050a0c426d5c53d0ab536a624184e10941369e3908742996314f4658411381d604d2086c113002a04326d2c48b0dc9368e24584b89b430d541d1438d88c22ffa1c2c38500320e326cfc04508460d3c1c34d9d8dba0a4a6cdc60b0ae1366613f83169b2f1c943a285590bea127a6cac639059d364e1bf85709b2331e46604d8f8a8a16f23e4c5490a8e00aa3e0c7c90f8136360fa85be8f9319743e44d8b830607f26c4c4590bd5361e03e80d1016d361600a81b29b0714ac63480b700fa05521e3c34d078e0e82694c1691a52021a6c0c045013935fe1508d7d808e06e26bdc67b0e0133d606f8cf49af3185c30981b89aef152c2de4d75817e104c01b808a9ae700cc1d883951ae333ac0304bdb9ae22f6c1de8bd29ae30ec41db8bd69adf03c409a4d6d8ba210da6b5c519182135a631886549acf021c694816a9acb03dc13f8134983f00fc60f4d6381d6050409a4d61869a13646924cd3846a05fc6694d5f818200dc20a808a9a4f171c6934d5d84de02d423c42198432356e0a6817487cb0f940384d5981c209ba683c5531a0d086619c80dd19260534020821d043202746998d578a4e18543254d558a52192a6a9c35906ae183a6a8c2470ca9353e13e82a29a9b0f4c0364d4b81c209c26a4c4550751351e1e483a29a8b09141374d43804a04226a0c02f0776105469fc0611992022269ec5c90b8534ee37586ae9a73091c1374d35866e037469c423984721a2261ecc3d0ca909ae69a826a9a7309141384d37848a33da69ac21d0c9534ce085811301da0a8a698c54b0b8534be27c84890dc934b629b84669a570d1c1c94d298cf61a92619cccb07150456154811484a7094c6194d278a8a170a692c45507411ae635c81c09a4700bc02f4d2184f20c0a68fc4150111347622483a09a3714dc0b54d1987920e8268bc0290711345661d81b69a2718443254c9f8d0a327a66ac68519a9344626481229a1f149c3254c85818a0efc6424d0d8eaa1b4a685c34707291ae635c86eb05d533ce1a683c90715337e38c84668edb094c05b472f8e5e1db266ec34d071533662e5822499a7021c66181ec82a305443254ccb86a60d443074cad8086087c216809e990b17b421f8468989f043c29481549887037c23b477f807a30aa169c63905990b2e165860705a51dee0268cdc8ef301d46794777817a32b23b8c05b188507ae03c81ea8edf031c66f476b80ea332a3b4c05b19091d9e29581728ec3011c627475f82b2334a3aec07519b1018e026806280bf013402f4061809a0182032c04d00c904ae03b812a811701d404541ed80f207b2096c07702590e560298394810f01d404343f380f60fca1c9c0530725070e02881c2822f013c08b4119809e04621f8c07b07e1022603a808880d3015c03447478eee1daa3a0c7770e8d1cce3b887328d0b1de4342470d8ef21d7237ac7790e191b7637a86dc8d971bd436546bf8dea) (ReplayFast.packedGroup 6 0x3d5a4c9c3271e5e02d47ad8535099212e24acc5291386122c6fb81330a62147c79e83ed1d0210140148f2d04ea181c6388959052a1b644ca87590cb621ec2c9865f1c3e264a4e1c5291eca12e407e8ccd1e5e270c16b895906420cec19e814118b60c5414589f3848207f24accefd12b1270e7ae85291eca12e407e8ccd1e5e3a047b083211ed2278c4fb89f912e6270c1f78277052a1b64369875918ea387c28689f30bea18bc70285aa9ed31cdc27d8f6788b214d27b2cf5b1ec70c847b0c87b1ebf197c417495992e2197c4ac4efd85b23bf217cc2f90c893d7632b887a9eb712247ad4c71864231c418a861f849a195230ec61d0c3e25aa797c285064e18cc79782d49eb7181429a84590ca93d6605a85349eaf123c3068605064e0c4421285f29eab0c4460a860e9ea70dfc1a784049ea30b7440d4f4f8c260a2c2a4860e9e9b05c419f4f4b863a0a142f94f498a92151c7794f47832e0a4a7a2c5490a8639027a1c48909f612e27a0c45707413cfe316828506220c4c212812f0be53cf6142832706253cee142832706213a7e3178e9e9e7300ac1458e9e8137010404d472f8a8209dc3974f09833a3c2279bc0270032042279ac6371e67153c3074f3181a6026a797c42506213c9e30486051e4d3cb618b8313049607f2795c1d715153ca61428e309e4f07142c84f258a42122c25c834f1e4701241c44f218c6a183a78fce030531381e1b38e291c0e1d2a640c52b19013c7616d82929e370da4785cf0b0e52127a78cc62b0c1d3c5e77f874a9e2b0a146d6831d0c5a0bd421282cc9e270da42ac4f118db21d246d5490b921606746f74f0f84ee0a4a786c63705a13c2e3a48e269b6f0d6c6db4f09833622b2783c6dd052d3c16142831d06253c0e021809c9e0306fc1b18ba09dff1cac2524efd85b6232a468c2db11a13bee0cd8daa98c70da46314ef98c62183a77bc6290b213bd60b388749de703f401549a38eae1d04713499981d60422183c6f1060d265e4cb865d0cae273a4cbc9cd0cb2274232dc9970cbe196c33089f8932f266432c8657132d26664d1865d13313bc612082029ddf009c00c810e9ddb00640dc4eeb88e602da774c49300553b9e1ae840a9dcb18bc2a1859098f331e46904ee38e561d2a76fc453049a3b7a770c62f0b213b7e101802908153b7607881369817302c63bcc771b513b6e06f847c9db30c9c0e34ed79c72102a467c8cf05c60b6446048cf919e0b6c4ad4ed5892a183a66ac0cd19a92f965f28a8c8bf717ec3254ed3802e043a768c269045124c6498865f0cc22532498c9310cba24ca767c5910b2e0e824cac9950cc2197c4fa4995932a19744cf4ecd835e15c2765c65713e93b2617d833c9d8f03ac08849b189da13bc27089b09d8b13b4270883a8257110c095400f8462003a6b3c0bd1acd1dee063877a9d4f031c7534ce3818e338a388c3490e21176e03a85da9d87030c0b54665806a19925b9c1d916e5388e2918e229c6318547184d1f8182347a6a0c0c11a811dae017876a9d63062c7584b9988762e62736c52b1cd91d7605d875c9b1f09fc1884c6b8b8e363a02bc4fb00ad30562db8c6a978f092460a4bc5978e2f141d88a729d83116412680b6878f115426383c69d7f06040e34ebd8336156a75dc7410ab53ae627c84b89d6f0c8c34f4eb584860732759c025002a06e2758c2b903953abe0c081ca9d5b114c12685b90bd53aae02381109d530da42af48d3910621441b4885c86030da41b388d281f303e41804ea7877e14dc2364ea5807630a2751c56f1d43060c0db4e9f8c1e332c74ec54f005538fe1a68d1c97330d2420783f088ff161471f4425831211fa10bc56f009606dc10b864b084a11d2523cb9903ae291a726c0d71c993a6e061805e9d3317242a883fd0b793a5e00c834f1c7209f47224e9581d20aec08e4e9381b23932748c485093d3a3e2858534998f146c09b46c582b20324368468d998e1b143464d29817a34a2523c1d316e929165228a49075a291a746c3ad14611996106808a88d719942354e8b833a3a2614c8e879c021582742c4270c951b3635686cc9d072a7c2098a1696b32d541da8b5096af2d5c1da8b589d03184c73fc5cd183139f60e98b7c8ee718f43aa877280171c1438186950d12002c08b4e7b8c12180c26e4e798216185c60c4e778b4a168c2a185708eef01dc3bb4e758ade35fa739c6d505312c7e0ac8b1e9ce30ec45f14e6f8ad6192a736c5d1013210e2735c34b07e139a65ef8a869ccf1b5c1494e65806601841b686f90cdd398e29e855897bf0ed41dd8bde9cc3148c6f44d7b9af6022272fc4670cba11a272ec5cf0c95396e25e8af49ae70d1c6b94e598ce61cd427b4b9996ca07745cc40578c56015a686cd0d0525395e0cd8d9c9cab073c0e98a809b3b36746d5405780b6015c24484dc9ca71be41b54e5186420cfa6cdc5250c952dce0eb81d316e531fe2e781ad0f33366c15147918f3219743c8472f8c421cbc63f4e4f86460b2a726c3e900e1338e3398705076a338a725c6090c1a064a724c4cd023d391e1a383af0725391608781091c8714a425c43df807e0f7a388c43b081e0fc41b586fb0e21390605983a29c7f115c1d14e3d8a96171271dc0ad02f1330e1a784028d3f18cc32a45db846602fc34443018a32321a0f5c18d038d04ae1f985db0e7e))) (q (ReplayFast.packedGroup 6 0x14fc4f48c6f0e721d043a3890a922f196442f4729928a251c63b8c6e893716bc77e812f0266049419080570c2e363c4fe80290936378c317886b1b521ca4391874918ea245c63788f11be22792468c6dd11a20a4a488c4e510c116be32d8057893e015c2afc875028b197444140579f0e127c02b89a910f23e1c7b683211e961cdc77e8125093e16bc4888ed7135218442e9886d0c96051419f82470bd6165c40388571e1212144d2850f1316157a488c9a910f23e1c78a89a91eda127c2d7853f0a5e21b477e8125025e0474624880710ae121428787390e823aec0ce8e29122126a67c3849f1352015e7b680571dfa03f403f8e671a5e3e024d4cf6d0a5e19747c3849f1dfa0c8439b8f4b1f1226a262ecf4d016d26a609286110ba6192c0a2833f048e17ac2cb887110ba3dc462e836906ce26a27c4cf871dfa3db478a812f023a0494297865d189221c442e8f7118ba0d9c4214f6d9f0e3bf40998f6c934b0da41b389a49f0f270c7b0466b8cd61d0a76bc611093e14946fa474784ee18943a345af8c56184413f82f7020a16bc1518e0d0266051c080814102920d0c19e864b048a35640db85d304de00a4056838b1dae10c27c2c5291e853e0e29f85ac9bc337847964f818c2214ac31384891e86040c1b98f390b3d31560cc87de98930c847a58737026614ac27e85970bd616c41238311067e18340a18c49079e0f2462a84309ef3067470b4f75849a1cda7b4c5410c46175c7b2c1bf0af13d2e22c87369dd7114c6db840a88e311c47754f2f8c3216aa748c3290e6e09346c74e2789463b8c7134e678c2214a46fac5d30c9531767ba8f6e987b14a40998df497fb140c5ff4ae38e961c2c1e149ff89da381a4e8c62705f1262e63a87428e5f354c1d4472786d23a4477185608ccf005c012810e8b5f09fc17b8c5c893f16bc39786130cce127c13f898b1dfa0c8409281331b1e27f42d8819102820cfc4cb826f015a30f42f5862f0c1e12042ca89d10a1e1ce439384a109e227224e8cf4b13c51cee1b18bff17fa104457146678b5e1cbc42b86131e5e16bc740898b1dfa0c847bc812502661cdc22c859910961cdc2ea886d090a143c39d86670b2617ac123833b05ae274443d87ff0fd2118412d85ee93a326d448888d712c224dc7b2819704ee399a4cfc155131f010408749839306197c4db498b8b5e3d824c2c65f10f516be32e872f10ba3e042d7849f0cba3a042cc888b0cba214432e8871082e210a2d7c6610cba196439785af13a23de44c545af8e5e3a047c08f69024a197432c89850cb60c846c781e713d216bc4ff49859d023e04330865d1ef2267c4c48985131d3da6330865d1dfa3da44cf8989131e262c4c2c4170b3226127c0c6610cba04cc77e883290ab215441c4f779eee20f27bfc48109063be44e949fd8642363c2d881fc938f124c60d45b1816a093461e45af938e0fbc2d789d10c323d922d7c5b10b5e15042ea89fd0c5e19527bec4931df13dee249860e98bb31741514f7984fe0bdc1518c5d0ada05246f44f7789c6218242ac4e710a93dd639c87271d213c7613b8f1c9ee313b44214f1d832e3c7279fc46308be2612797c285064e3cbc79d87371e7e30542698ef8893f127c0998f698cb63bf61908efc9eb71144202449f893e3d6c7b4894e9eb7127c32c8f5a893f127c7b889e31ee719744f44f718cb23d2e32b89e0893f127c702ce0510f9399e7338738893f196432b89f51e963a0424f848513820fbc28687390dae25c448e827705ba0a4c0cb88f68e2f060c4f9449f8e5e265a20bc48507de13b41b1845f093e105c38b87289e973cf40978f4b0cb53dbe242850e9ecb12146094f4f802e00a41c34f4b9b5a109414286331e5e3adc7a5853309a609342f58db98c26150c6dc44f189de13c441e4e1f84b6083a4e7c9e3090a273a4e4c87d108a13b442f443580fa020c05380b1086926e64ac83109363006c0c981f7016d26ae4d589b11076217a4d5c9ab1c3e26e24d5c9c9139e13ac4d54e1f89ca13c44d649f980fe008479648d193f223424dcc9b909c627721fac3f5087131c608f82ca8e5f04146388f6506ee0e0c3978f6f0912015c3158f4f0f06387a7b7cf6518e23dbc294848b0266147c2288f5298e304147b286270e5e3dc46fb813318e13dc62948f651e863dbe39789311edb0c847b3cf670e6d3dae22884069ecb04147b24c7198e224c27b2c72f1eca19647b4c65d12a93d964a78f5b8cae25327abc5410bae16b21fac3f508f93d2603f808106291cbe3978e6f8a52184c737483b89d213cc41d4f29814e05e46274e1f92b200ac0978f2c93273cf40978992933b20f427588609327047c797498d815a14d248bc91918de245a4acc28b051a00aa397c52912b21cbc2458df7026614c428f8e81080a00a4796860718e2270a4adc17902a91cbe294829113261cbc7a1865b0c620c847648141062a0204638472f9c3e189c3c8872f1e9e14d408180fd0162114422a80b31e920d7a397ce1f0b32189c4c98959052212047ad83210b260be426f86610cba26544ad8985131a1cbc4ce4e1f8cb60c8470f8efd862a0c4c040860718e1387e0a0853519b60cfa4fcc2e513f1381632e888e999b0c8419e49f985b22092468c8d112b9270e330865d1065264e2948613050a0c9c3198311132607f42a48de31e52) (q (ReplayFast.packedGroup 6 0x273603f80830a3d258e08d89629397046c1684929921624a2007c0bf001d271e3058603059d2716245848f190d2706024810e937f0a2464349bb89260d7a4d8c6391ef526a613e8dba934b07a410749a3808e06ca4d0c6351da9256e053895a92e3020c4b8499d932e2eec56b820b16f1265e4cb8207041a2b4a4cbcac904122dc24c5c90b1315264e12081fe931712447174989848207ea4c3c1e90605260e01f806e92eb00dc68f4973804a36124b8c34f005525ae7a8880692cb092c10149638ed213724aec35b0805255608f82d092a7184c4a586131252271a4a7ca8d17a2075c5d4494d849e07224a5c27d1c5d251e53f8bd507622f624a2cb59148524fe7ad851e927b03ec60d493b8c6e242c3074939869a246247cc8f914a22dcc5b0483b9076267249bc19703c524d60cb8cb2925f0b4407ac0f50c1d24a631c8ed4923b03ec015491985020a0c015490b850e2462267c4cf098a183a47cc90b11f12466144802a88ef112c23b491784a20722487c83909de20f2098c1310a3d242e0ee81cf14c52156762885491f32e5c5b98a76919f03b4077860e8dab172c325464f85120b3217cc52b1ad90b6607984dc8297190c5f1413388be245a00ec5450b9607d42df801d0266194c18a401d8c2615142e581f50b7e170c2298e8108060d6c1a7890b0ae206b40ca801d0052052c04185d5027a169c2f285e111f2193c0e380b9011e09d411282551bba192c294865b0b320be432182d90cba06b40ca82050daa243c4678add174e2efc5f1803719a5243e0d68933181a254c487892e8dab24dc467892885b309d448c893905b224742f787630daa0a5a16cc965130e0b6449a493992e223dc4db89f1138227344678f0085f3181c0d682f8925324dc49c898912ce239449489c492733cfc22f8963137624a446d4937927a117c49c493592ca261c46f89bf1253302435e8292923b11844c14919916e252c49b893f125624ec48c894c921f0b7c4874919837e0d8c2308bae922f0d8c2768bfe921f06fc5d3490b83ea3cea327c3110c9e183a47cc5e5016d052e2e588f90296184c2e58c1891f3184c6cd414b83ea15142e585c30b7e114c0418613080600740fa85cb11f20c7c18a80b704ce08940a5864a863f0c7c05b49078cae272a47cc08f04d20892468c62705ee19122f8c01f0be122ce20e864a911b3a1c1494873962a28ac1da8b128f3b0b6c3f94775823a13723b9c63b0b4919465b88b8d0b522e4231ec34d0749187e29f85aa8c3309dc7bc44a18eaa12822f8c013021d16be32f8842893f317c5c3449b85ee0cf2212c70f0e350ca630b8df483ef0ca430f831080af006c24f842500ae07dc4f644258cb2006c02b849f0cba27ea00dc01b00ae16bc142827f06423bf40a08ec88037186400d80571d9627da00dc01b0b5e185431e84250cae18644c9891d0936109430c8f51093606742d7829100ae0c8418881e70ca21b1c107825505f60cea212c01b0b5e185431e849b0c32015c48f819d003617c44f1853f13ba121c4c989730c4a09dc21247298c6a183c391c54d1d39128639184a08937006c24d86570c3204144a6449b8c32015c24d894e8d1b00a40db46198cb2006c30c85af0c2a18f2328c6d7053118664c985af0c32015c24d8c5b101e197409289df18de1ce444684870a7e1d1c4ba463d89120c843188f551ad1186602b801b10e617c609983130c2a122c3288de08937041400d44258bf21b7414982db11f106461b48f171d5104be2498dba8037127c00d812f032207de32b89ea83231964097c01b093e015c442401b832214bc212849b0c3216bc77e8125003604bc765853f03ed16c664b8daa83ef195c4f085f1129a25c4242827718e5006e77e807f0a5e127c4fe801b029237a42e98ecb064235a477e86310baa14bc02b849f0c2e09fc4fe8d8f1dd607dc0f3863d028e0d842d284710861126e0c8852f084a18c402b89f70f8e247c4f189cf0b6216bc77e8d6909360494299894f025e143c0ce89730e7209dc36b829305ae1dca2d8c3210b5d109632c81910c32109402b868d120e16c4494853f0a5e246477e81251ede1ce43a08ebd11651a362d7861903221a34394848500ae109477e812f1ad201fc09285330a1e1ce436b865d12aa06743b982d7052609dc4ba477386760cf4123879d1bb11ca602b852f1ee51a3602b83210b62015c0c88619084a19841938321126a26844ae819d04ee37bc468874c884b14bc3188057093e185c13f89f90b5e3bf419081250caa363c29989fd1eaa093460a84250036060c4d8848109a213040b8833f197a33dc2d283eb0cb20d842518e270e46279c63a8f6e8b631984487412f86423bf4097852f1b5a16c476981fc8c7b268c7c1461d845a1a3230cc057132d126e13f86171dfa0c8409286551b1e17547aa81e709023e0c30c850e832316bc77e81331326126c39489170c3a064431e89d9122a25044b589d30a7e067413b82dd090a343231ec49b122e195c4fa849b0e52245c32b8191129a120c27289930c3a14fc4b8827705ba1dca0c8c5af1326126c48b861d0e523bf409983210c2e09fc6c789fd030606444888c3f05ae18f43ba87251215245e24d805710f9242e25084851efd1ca642b849b8b5e264c77e8133024a015c32c865d122e126c394886b1dfa04cc092888d0906) (ReplayFast.packedGroup 6 0x1e443f4819904b637bc3a686cb134a20a400d8e911ebe33341908c4b1bb20cea107c2bd0ba21ffc2e4887910f63cfc43a819d0b563d7443e8f791bde1fa417182db0e9a096c417881b0d96083c78a81e91051156679f8875057a17443ff85c910f20b5c2ac88071ef216ae15e85d10b92191c79f88750c5e09d413c82771052206c00d8f3d1e7607dc6b58de303f9156643d8f5d10fa0f0e17b8f5e871b175470842bd90f63cfc43a862f109616ac42b8369057a1c2c41e8475070a0e3423087390786137c32287090ab221e2384c7e90c8e21d42a585cb0c1e1ffc0cc8f73053606d21e1c5ab1e7e21d4425885706d21c2c23a838510f620f42308739071a1fa46cb8bff0e12190c1e18be303be1c9c39ec52f10d91ce642b873d17f91c2e7ae87388ab314bc2ac886c857b3cfc43a884b0b56215c304870b0926124443682bd071a1d1c2ac88788e8f0e6431785e10b96195467185910b8a06241278ed9178d0e3643e88751096215c1b4887b107a11d41c284f10a120e3215ecf3f10ea21ec385849110da124c304884b0b56215c1b4862f0b2e20f423a838508c21fa43a388790bc2172c32a87ff09a213040cc85910c8a0af47b947478b4e0fbc2048bfa8e17120479f8875109616ac42b83690e1621e4785873d9eee244439cc59710f91c2e304887b0c5e17842e586550e1614c428b84970b8a3d8c5e38ecf1e2d1c2e31785e10caa172c43d8f710e8d16ae425887b0c5e1c2c304848909161cf440385ab0e7221e42f085cb0caa1d1e29a84510b8a319c1908f5e8e733cfc43a853f10da21846fc875b0e7116ae39e88070e16122c436848910c2212c30484811e7e21d47b888790a7e0fbc60985ab0baa14d46fc84550e723c9c3a3881a98273cfc43a853f0eae1d6e3a08ebd0fd11cf6385848b10da122430686090902212c79f88750f261e440838105181e1f4c7b888790ba60fbc71985d50c3e1d6c39e8c13024a04a441481f1062d38ce79f88750c123dc443c853f0fa621b4430860d090218bc6b5853508aa3c9c2c8881b03121894719831710513dc631785e10a6a1154228859103121712385c87b1e2e1c2c0248f3f0e16165c68b884b10f620f423084750c8e21d43178389069a332c7b884df0c8a39d414e87e91c5a201c0cd8b8994b20edc5c44f7190f6165c41e84611e7e21d431784b50c8a39d414e87e9171e066c4034d17802e345a385c6490c8e21ec79f88750c5e12e47b8854f1876183c14088070cae21f427f870b1e123dca7b8c64909723cfc43a8f711ef61c2e2e588790a7e137c425887b09fe20f423a836508c238943a586430e162f8c3f48e2d07820f0c1c781df03c23dcc10d89469ef73c5c43d4f718c9212e443d88750ffe3dc40828103100e06ec0ce8f730b2e3c5a7b9c84b10f620f423a836508c22e127b8c7ff109621ec3e980850cae21f427f883d08ea0d942308ae11edf01040504f6d8bc23ada7a8c28105453cfe43d85931e2f195c43e4f0187762f5a775c52706fe12e2494c92900553b7e1918eb7067a0cec4efc45913bd3b5e22c84511aed3b560df827b05651b36026804f00a628b20cfc15d02ae28720bec0c5045a05f4018820703ba098c366819e9da319240aa4181830235fa667cdcf03ba333a765c6150a42192a764cd370e6d32de3248224922714a465b466b8826082c4894559890a14fc1b4855907de19aa762c049097137e62438df8862b172c0fa83150622182c07b8cc70b853ae62448eb89d77093c0e34eb1849a080a496c449074d242600c806c920324044968197121124060cd81991201373e0188dce9d5300c4030476185421d82161c1cd03920b0c0c64e9d80460e2274bc02f010d399e07381169c8f233c0844e3f987635fa717c0e70259389e6f181fa9987114428d8cc29c4711446614df582b22eea6f0cde318cd333e667826295df056c5774ddd8712009c0844dcf83ba017a6d6c6a902dd36a611d86849b470f1471f4d93805e01825c8cb9102dd36364228657108535c600a8d709b0b09ec1824d71804e0e226b6c029004e0a3c6654d3f8dfa1a0a1f2c0db07c9346e0658d1a8493062412481c69a5b03c408f4d218076043a227c44f06aa0ea268fc3b31a5934361a78f5a97b3171c5ec4cef84a20732234c43b08d10d76304851f06ba3d6a671c52f19a7114420149a98c2e26a265ec5c91a2532de60784b8992f16fc0f38d2098ef125426e4c7585e2353a378c04b12e1143e378850e98e703346774c6f828e04da62fc18d0395316e75883a90e5e00a416181ca83830aa40ec81c0989310f425e8e46982b11041a58392981b0ef42098d3e981303c46634bd98a8a16fa392c7250e112d662a58b589777030c0b48b91996e01825c6ca630aea2a1a5b9c4ab0c1d2d662e58d8c962b10f467142f981320be2589c5b91dbd19962e68d92817f02fc3324ad78b92388a569c5211b4527f6074811e93f700a46e7443386b63a5a10bc3d9042d002e027800a886310cc324843093f30eec01980608387017c00381c293ef338c1da86950ebe00440028d7093eb00f463d49f184d2099c05b49ed8092318408549e98e8a15824f3c62f0bd219524f2c049070d278e4ee8655067a278619d89df848e37624eec325016d2766114822704ce080a4e9c08f1da1256e03f807d12b5273e03e8083086d)))) (q (q (ReplayFast.packedGroup 6 0x5c08445f98a7a18842fc4a9584f222324efc58719dd24e619e833b11c3277c32a405b80b624e246aca9708222a52180c30111aa23827c4c0491dde0e2a7c0c02f006a00dc5294f7f9aa60e8246cc017004a042a46ac8d506020d8c46c4f7b809230ca7bcc2a11b8d0c0618088d49ee730747b983ea8657093c1954f73888e100a7b8c04102a93d5e055832a9dd3029c0bb4ed583d23d5a377c0ef1dd119a676a86690ead16b62d686ef06053d962e58d129ebf1f240d68b269e3f03ac09b4e9981a20276020809c9687066c78f4b35805207ec100824d1d3129060cd8f5f053128fe59a8a3f1482074c5a14a3f83ba073c51f4b35966a28f40eb8b3297ff009400a81b68297052c5ff4f63808e31d27afce010ab93d560cd8e1699fb174411442cd84fa0bc419d833d19fa0b32483c08308a202da42fc90710fa217c270886a937f0a144df4a9d89e60eec54e4f3f8a963cf62a2859a9e7703846124b3189123baa593c5cf0ae128ee51d8b3103a62c9a799c2a301da01040a9809d0a4e042a637c0eb18dd3c9e0648f269a9b00ec6a64f2f8b9235da68cc34d1a31375e1a683a08d6316146eb45158a2a04da23cc41908f1018e1da80628343074c0bd803100c606843588674831b06340e44f2784661a2278bc43d02b20ecc25e8f17001a1b4278bc3b302b212f40054f15807a01ba685c43d075a342a6a3c5450ae10d662c28d4708fe17ac2cd83590b8e15c2766c15b1d99243e1a6890e9e17091c67b490388a2240a784c3cf1a390e56222857507293bfe06180608017002c1c94d2b875a34aa773cde30405373e0628dce9dbf16340e443a988ae0ea276cc43b06920fca766c32f02dd33562f68cd481eb03cc07a4e9182b608c43424e5d80f208dc3444dbd999636f26c8c4c91a5932fe1f0898280c7031c031471f8e7e1c7a2c1cd91197d15f62c1857c939316542e78e76921f0f2423f44f389e62a641da8bfe89e70eb41d88aa289e3272448784f109e6215a71ec2a31c67011c0854e298996130c307457b8a7a15ea708c90b1b29379e21e8537076611b2668c14d02212b3e05d8de6822301040884aad80920442234c40f08d11f2e06383bf08da334403047bd85fa3652368c6d1001600441c947b98fd21f8c0b387ca8f6f03dc09a44ef81b201c220fc41f0a26388a274c4891e41139627484e509de1ef2274c7b709d21ee23c4c5cd0f111e9e0f4808300fa020403f8085159e2ab41f781290f4d1e26293837f139d0b963c182e50f11381e0098021037137e603e808119b114361f78f2f0a1937362e58d309b33174460c4a0f8106020471e4a0d80fa0204112807d0026020401085cf03720882364c0b11bee13ec29a4435926a1b244d2437b8b9a10d41bd89ce840f28346cc8a09040e283a6ccc2090416293a537ca5f0b5229ba6cbc13f02d535ee25a838a9ad7020403f8d98941b2834526820d14e135560148027051d343e3178f3299d702040418d2699c7173c1c18ecc992f089c62ec0d3013925263098e5c83eb30fc02381f49237197443e49038a3614d245bc8b71292066448147539e12246c0cb88f28cd319a43a94c1393e231725fec01b10ed2fee6758c1493f31bfc37b49e1818230542088d7a926f031c4fc41f583ea07e40db491193be3ada3adc52719791d5e3118f648e970bdc20546bd8d7a24da205c3211e96102c39b4747861e35ac7aa473d8e421b4a205c9e119990c9e2a585e10b7d0af60758cc68037006c2f088791ef60c9c40d8f3f10ea1fa420582bd0ab2201a00dcf7b0c5e195418c8327103621ec79f88750fd2102c16b801b0cbe20bc17b8321100e20a40cd8559196621e4369854b0dda325a39cc6151aa90c9e79f88750fd2102c193819b0e710c9e20583270e73201c30fc2f305e2196a193c87b064e21e42f08eb71ebd0c9e1488f3f10ea102c16b853f1bde1d0c3a6874f0dba32cc41483271e76079c2d685d50e6e3adc17e440b80363d7443e86110816192a2acc19b05b609dc70b44a5894a1642205cf5d10fa165c31786450c22006c20588790a96178439b8d771dae1c2c28985350b221304252c709058a183a205cf3f10ea3d7443e87e90816201c0cd8597107a18bc32284df1bde1d2c395855910ae0d9c25245598b4e3d7443e8597107a18bc322887b1e7e21d425885270a42212c23a886d1ed63732205cf5d10fa184400d840b0bc2187c43c864b0ab2149c290884b07de21b22acc62f1e7e21d47ae887d0c8a137c2cb883d0816178443c88570a06381c242873c8817102c7ae887d0b2e20f4317864509be184400d8f3f10ea35dc43c85590c16192c1518195096637bc42b874b06ce3bfa2accf5d10fa165c31786450036156477b84c708aa140c2d5cecb0a6915667ae887d0e6e21ec3c987910ab2062e1278c91038e062c151440b9eba21f42cb862f0c8a006c1f685ab0c3e1c2c205854b0b7e09242c8440b9eba21f431786450b2e0fb430f870b0e6e16ac22886110036102c3848ef70a9a3b9c73084048e17131c61c4709849e07aa30fcf5d10fa165c41e861100363cfc43a85d50bc221e429f861f0eae1d047148e2510ae343c42545ab90f61e443c985599dbe3d7a205c35b0a2e102a1e1c32106750af61e1887a841f0c64181401b9ef6083c4038559057a17443ff85c910f221ec79f88750f26) (q (ReplayFast.packedGroup 6 0x236e46d865d11ad2b6656e8a15942a10442078ad8942b2f8420a8ada91ab2354741840f082a285256ecadd17d6104c5f14fdd9bf627727edc33f06860c8c17d4f2584e2088261ecf2518793ed66aa8f7e8f2318243068fb48ea71e443a94ec18f223b02655c7911955278e3c889e297a31e445e84b218f222c824d2c791134924a63c889289f5f1e447d74c7b8f2231ea470c79111c132963c88ca49a8f1e446a3440b8f22102a771c7911dc53e9e3c88fa692731e4449c4f5f8f223d7a483c791120d1bbe3c886ee8e471e4439147298f221ca2653c791194d36f63c88dbc8de31e443784f0b8f223c2a3b6c7910ed9304e3c88c1292771e4449d47c98f221f22488c79112213b263c88ec88e971e443a549138f22244a4dcc791137127c63c889f093bb1e444ee49718f2225c24c5c791131524f63c8893c92a71e444a9431f8f220c7a779c7911de524663c8891892171e4448544718f2211c24acc79112b13a7e3c88e9e9e731e4479c49f58f2227d26ecc7911bb1370e3c88dc29b0f1e446c34d838f22360a67ac79119e9094e3c882529a6f1e4469b4d018f22340267bc79119ed306e3c88c1a8bff1e442ff40b78f2202da015c7910055303e3c88c0e9fb317446f44f1b8906138478d4fd7987216422d8c53d0c4216c22d6c1e90b593f5641e865d108526b632e89ac9d631744689424b84063ac41258654997b14ac65e46cb8d9637ba166c633059938762e88099044d1b2e365874c89c71e4431984e28bf3121c2fc4043814238740218f929fa7341c307428d851a09fc084435d8a4237dc683835c9fa3059c41e4d078f22341a5acc5e116b134162918d0482231e4403e81110056303c7e7c3731f4924763c88101123933860708ce081eb03d408f48d591aa2842578c1d915e13f361d88bae9f970d1c1b54fc9835a08a25adc3b116b53f1e0e98afc9f8b0b5430684dc9f8710f41c94fc18b9e1ce267ec09919f9326664c8a9c9f7f07545274fbd8c5219127cac1dd14d93c1e2458c109c4f183c1878e26934b0c847a48f94849b16f42e1824d1c4d24ae1258f28916f09ec13c892a8ea7185446784af18f51b463a988b68d971b2c4d2400d882a00dc1d683471a1627e41b6400b8da200340054aaf80ea01ec557495d8a2e11444ae4eab8622321a38fc46d0e3e3aaa694c13f1a513aae21f82330bda177a662c5a91d9d32ae31c84dd1cf618344944c31887610442338cc5011526c61a38bf0925326c44944bf180a611146554bd18c1e2c8624c8497005526a65f885ed17a10d6e1ad89a888db10fc2f6846c963f352c579c0b51f6d2bbe2578c308a1b15042eb850c955b3aac556857095db066c78385f8946f11d45c74a1b896a04322dfc5bf02ae057457845bf963e2bb20cfc19f146e056450d41f38b96154c0f985be95d72bac0ae815902c22c82575caeb02ae057c5794aeb95de2baa760c0811d812dde2cf859d07a2309a185c30b0f6d2dbe5b78ac704122dda2aec53d033615727ddc32106213ee6456865d1161335621f8cd48d1301e411686889f6f038423e4ce990762112632c19d1b391c967358ce91829138e19182f112710f062718c650e4a0f027dacf7f0b213ece24781089f633bac3048664966313ec5984f458cba3d124bdc65f12f53ebe485802b0aa638c274ec0131d393eae0608faa9f5b007c0844e118ed239ea287c129090a143a6c2c19b1529143e2878d84994b02bc4858ca499e7012c2b78cf2994b18e46528e109a4702ec6914fab882210ec3bc4fa9857613727a2c8330fe20b8c4064237847608dc5c94f3590f620cc0b387d89e53181c300860d1dcd3c5e07981209c4b04d428f4bf982ae2fe25e3c54b178d306660c8e249e27032c78b4de78196379a274c61509d11d2e6b5874a98e710fc6394ed9820a3ca2007c15f001d39ae2208e6a9d9f103c76c444d81c21132695c43d1a553a662e88e609b2702ec6c94e97829a3a624fdc1411e3d27d601189fa886718e421942178306085a02ac05513e924be144892e929718a4767479d8c2e252a172c2e50f3d0b7616e879c9ccf151c7a24d97850e3cd263dc04718f52fe605e8d9697ef0424086804915a52a760ae8e668a2b082474b4479888e11e20a4c0eb0292145254bc24d0b72362a549ca9309e713cc1db83b3075e2a5a549ca9d15260ef41dc8a9a95272fdc1df8a92953b2a745fc4e699cd22f9a771c10301fa1c8a127c24f0399318e29e8c631dc63c4a1a9c4fb06a6320a712cd9900ad38062948eb895c738941b28ae28eaf14f43ab4a9d953a30022adc1870ace35fa14bc55b1c020a5a226c44d08f93e9e29880b692a3065c0cc8950978f17846bb85c50b962f1a7bbc63312a9215642a8f7710ad3e9629384b88d8701e43614d7b809235ea7d1c5431e413e8606e81789f3f1374074877483f307e40c94f9d809212d4630810e852f09e414b4f119e220a627cdc2cf05a2093c0c64f9985e6353a7cbc56b0b3d3a5617b82a30c0e19126a3c5c7091a123c60d84af1a8d1c9e0cd8726859b0c8c1664353891212e40248389004e0d4c1a684dd023a3a54718495384fa254a60cc5c918313e5619089389f27171c6a34bb98ca62ee27c8c1e114d534fe01b836b1a7e0222631c4e118c53e3e1f184748b5f16bc41649f7887a27da7c6c15902d53e2e79b855518da) (ReplayFast.packedGroup 6 0x295452e8a09149629645298575001907060ef81d916662afc5b48b63164604fc6a041158382280c1a78a69140a05ec0e882ef0dd21b9c3568691034600d408a4a0594ae29742d48a4c940728445418f810d6a05ec0e881a31a760bba35aca5514b20eb452941c194060d3c5ae8a0505de00bc01886e715522b0455f86b50381280e50b8a05005e00c45014a83950629aa5b2cb65076a2da25aec1df03b22db45ae85a916cd2c662bf88ce95cb38846f74a8394ca0eb45334a71950616a45384ae18162409c22a84a4942f0764509ca1307760ed45d64a139f9a2eca508ca11142e0eb45094aa794ea2a9c2d48aa094df29e41d68a7a94d329bc5344ab9818605ba02fc2ef0dd619cc02f8d23018e2b941d88ae0953f0eec1d88b18940b0bbc37586731d36348c55c4a0380662b0a08aca03141604545024a73954a2a7c2d48a7295732af41da8ab897c7137c1de83b717b607745c1497d92fa16925dfcefd182d2ef60708d5c87df246c2d683ee950b174c7988430935311547bf497d8ad637a2448ce69150a39c454543ef87de21ae43e84e710d5223e32a83211351179e5f78beb0b522efa1f7c507112238b42d1888f12fa179c2d285870b0a2ef423a8c0715262edc551856b0ade3d4c7658b8f1806074c1f74bbd8b9a355a4bec62f0a0e38b41788655064a0c844d4897d0b4926a661c84551c4a14d24bec5430c5e185c77290571d7e3bd4257891f88ea2a4a448c50720b622444d4905917da301c232852712fa3f644c98fed123d16b617b904d0b592dce05a8b728b5b16b47ea4b73815a312c70445ad85ee185c2d68e950c8a18147758c2293b71df464789db054525fe30b8d6b04fe153c5b94927a08a167a3c8c2f70936175e673833a860f185c18386c90a9d16b617b8e2d0f221d2c30b85ad20b2006c2328a8b01fe12d45f183b117ce15fc2c2858d026a0c1a2d6c79105ee138c313874b1bf636cc2cf8939208a0c6419285ad0bae249c2f580ad1896382a493cbe90722209a2ebc5d7104f197443b479185ee138c313874b0c2e1e6c49c81130316209c2a78653060f189c7708c3908aa1e4418385348a9f15342a78fe8904f167c82281bd104d23c64bf8926904f21a44158805111207a41c88db317790fbe47383ef11e116b643287fd1032209c2a085d70b59246e82e82f7111e0bdc48d505d8a06416c613891a93530cec1a18c4b17be194c4d4505b984e223a82cc44b17bf3edc76d8342950b2f7c1d68a848cd315042eb8668a0af194c252505587762d3a829c0df08f5414615180471851163e2c782d0a09f091c2f5504d89be309a4dec65d1379412e4a682d0a05715bc8155049a082222a823cc4b1db53bae2b78eeb1e2a11d45f25045896a31fa821c61704fe30fc2b38b72a083197443c43c198fe06b4814436386c60f0281fc581129940f61b18391078140ee3e4890b1c6124fe245893f069e147a6ddcdbb0e4624ea573c40f082a2b9a280c501175140e603e80a7015e09c411244a38bea128a81bc08100fa089a81ac0c700c140ce1ba8918a063173473b493f891624fa817c19b1e1d40b62a184e8a057404c1515009873a401e2848774a003142480c4ef1844e3bc41144d8f992209246c74f178a5e14b277ac6650f12401a748c7d51dea20c2606c0bb181911b62a19000819b033423645158176145268fc0cb1a3d27de06189f695df12bc804435186a22bba557c077155d24ae184892a992b0b1c78b4747861a1d1a334c6230cd1115e0268c948867009c21943538c560d4a1acc45706b133561198cd4981b00dc60640c981923a427afc2430585333e0628cce9a3f10f468f4d4799d6351a7a4ce151ebd26e67a489b8927b24f480b5029809234ca811c6350c16408c48c4ff99c4a3fe4202484786ce0d944234ff38c5e3fca813c5e713c540963078ccb095e27927f9c7231fe5408e1ce8590a04311f4218501b804e0e7480d501f9ad2333629989dc92af15344dd48e384ee255a448cccd19ce0f0a042c891115e0214471501d89123e7a80dc4930ee9406630682830ee9405e151810112311c7e066871e9c6b38d440a4e3385462ffc71945ad84f616b2094c27b025140562e88d56a0270ddc1408fe89d0718547415011892a306a802c049021535b66b6838691d309f40d481b12009072647481c8a01f233c08545f38c6617ca806c49512c5402e60784b891ff23fc458500981de27027e4c5cf1f91401e2a385491fd107260e48243044540166078db892c718e44b150039836151c4a950018a8e38427ffc11f059d3ff61b88ef29ff700a400c81b69ff311447124ff798ea3d8c0db4e258916148471280eb0a3d3fd64fe82d09fe7303c3074ff19d8a00aa7f7c659003527d602082288fcf00644fa44eb89d61f9a7f4c1071fd13fb60f48bc09fd7116475b4e3d9c7a2364655c11b19553fa607f802a9fcf116460945e98bd2179c05b492f925e2552790c6ef1e413f9624987289fc703ac08549a993522fb27f0c0990a5605527ebcfd71aed3f7e6f1820090273b7416a45119aa61dc2183c5210a3d04a61f7848702520c1c28844e385ee309c36484e285c3204c17087e49f07362432a474f8e861d3c7c14e8389121ca26a2c62f0e46183a5f0c171066a3d2c4f380b695bb0d0c6a2833c866f0cdc47040f981f2055256dc0e313b9))) (q (ReplayFast.packedGroup 6 0x3e4c32480a105de10dc56984b9081212ac0c4858d13be2a4c5de8c11062e04a41fa8be3040e32221fac99d07ea2a6453a8aa7154228643358a5a87eb2f6c0ee8651100504a61fa899d115e04a445144ab80460bdc73b86490cae10dc25c8605065200a42d28f9315a6168c4e485630502064c2558f41111d12ae302859118222efa21bc02305ee195c19485a30502185c2558d0e86e7210c41b846310790ca632b80ff004637ec17b86170b46041c14e8ff285df008c16b82ee804738b401140438f1a21ec230884a8047010c011865706521694675902b1f250ca632b82a30502182c303860d187e31d430b8e95061612d42598f931eca344c2cf8dfb1fd20ca461c85850b8a07ec6f086b709350ca6305860d06be16cc77b40438652008c32b80430ade16942cf8fbd06e612c47b240438cae008c6fd80430b4a3cfc2d18d4703522d7c7f4835f07fa16942d18b5f0a0e11d420eca931fa90dbe12489df17b1010e61380230cae0ca41b783730b3e06a45b983a70eb611d402188c90c76048c19682910c7e410c21b833b18ce107221bc4751baa10767ea805f91220704476805f055238d450843739192152c2c98ffb16e617844a5436f8652008c2e581ad0b4a167c2a58629119217847eb43298046195c194827d0b4a168c6a38db8865309f430b8c7d0c5a12cc255860f18763d942a28ff683472d740d181db09d50c2e30b89db0e120cea176cb6314c50b86170884485d70aa40e0c873153e10da0d1ca7114f905ee3b288dd0675008e32b82eb05460a040118dfb1fd205ec80984b706e60ca20bdc2eb0546183432b817b1d2a12e43248e7682f70bac151860d0c16195c1408107004631d461f8dfb1fd2141c30b84b30c9610742a7863b068a0804091849d065a0a445b985ad0ba602842ab8593074e072c0bd87fb0346081c37387e483472dcc673833d048a0c2c2f588db001b0704356800c82f723b402f86b5142207440bd8f8103461abc35986eb0dfa0bb41548873146210541b745ad85d60a8c306860b0cae0a0408380231bf63fa428386170966192c20e8ef50b5a30e42188a8519262bca2d6c2eb0cae141c77a859f05460a0463a860d0c16185c30384a50ca61e4221bce8d1459107623a8bdf083a11241af438980960e2202fc8ed142e017a175c2eb0cae008c5b9856d0b550bae2cf82eb086e15bc3b943ef87de33a221bc2eb004616b43b981a90cae041c14f80ff1f7a185c2b684370cca280c5498ce9129e1f923d0cfa50f12303a332c54315a6185c2c6858b1526183c6078d6b0f121e822d6c2eb0cae008c7de81070b4a06a42a1829f01fe185c2d68a030c5e16443078d39014e303a2d6c77d048609bc05388e889c723b40ea8a1714f6251c1d68a7885d7195c01185070b2618a430b810709563452011c65705d6008c4938e950b45008e32b82eb0546138c2e785d10b5a141c0118af306763a5c49582208b5b3a542d240238a0e008c3c8454f8cae16b482444eb96ba2812011c61704d20bac151860b0c0e183457084eb0742008c4ee44eb8c16181c306861720ad138e15182810c0e183461f861713b2138c111892b1dce1adc1a044e38546041c305826918ba3ccc3328eb10b490fd627587f285d70bac0d6859e85d70bac32b81a501063fa41a784e3195e0fd2271c657034a06ac0418fe9069e303c41d850709c62bcc324854e90772b4c7d2840718960d0a1fac269043606940418fe907ea3b2c7b543f58a4e0fd2175c1ad0ee60bac25a86568f1b117c232885085d70bac32b878d0c920d0c2a7c1ab034a185c0b980a70a9e303c14f84b90c1e18a4283478d85d6069427181ad0ee73ef42d244e38cae141c579862906761adc6258d87044a25fc4b244378cae411c23a8af30a4e273c283900a87df20ec43543078a4e10da175c1ad0cae16943148645096a195c10d8269195e06b42d286290c8a0bac26f877304ce0694218874b09c63f540e3811305de0c1c00d90270b0a1e6c3c087970f2a1e342328a170a7e2b8a177c3ef20910bae23a8527096a10da02fc2ef0dd619cc175805f1a462aaa532ca67075e29925b6c475089a329c7974b6b9f2625c46934b6796ce29ac1de8bae96cf0efc1dc8a64894b3bdc2528c8f06752d8e5d183b5174d2d7e61c858518d52aae01982a915552bce17b834295a32a4c6c64acd933a1f72560cc8f1d760cfa55fcabf1caa296c0eb8b78957f2e747ca8b6a9507296c5c783b5171529b6024838a94d33c045ee47b185d60aa46e48b1a8f4f29a453647a596f60ed45be47a3808e30ec3078c7b0a8e06da3d0c7b50f5a1e943d187a10f4e1ec2534cbb107762eda35cd05516a90bae0ec86b905d61bac3398d23159a0eec5684a5f8ade1a3205ec0bd1939284e5098a6b0766299a509c3b7077e2eca4d3c1bf134d253e4a78a1303aa07645404a1394da07845ce46cf8d9e29b248dca6d176a0ed45db48ff979a2f2c1d88a7691db284c541468d8d1a0e2a464c77d19220cea449c5891efd1b3e5d883b117691ade05581728caf246c31d8fef0b4504a632b88ff11da23bc44988c9025223920e1c0c5045e098c36786710d6e070a52bc415159d1c5e1088716949b18dc7fa4a0b807632a403680d90685280e2c480b39aa602cc7bf46e995e63562373c1e103be07645af46ad83a2297c1058a0a801b) (q (ReplayFast.packedGroup 6 0x360118085013e003402f8ca31192320c23a80dd070a3f5444888ed03820a7415488c10cba22fa06ecc830ada037202fc0231906017c10d80dd9e2e344a02fc0230c56320c30b8ded00be167c0d885ff0ace15b42b7860f1a26246429685131375017e464862b1906164c719860b01661642006c09f010a008c6418475065a0a4461f88d91a6640a400c8041062e04cc2cf8c7f1f262dcc1008405001a2bcc35b8ca30bd6017c3f28841034623e202fc89111da070414e817d0552228a006c09f0046320c814859f18fe2dcc7c982a3050630fc09a88d904020c5c23a82910166003435b8245093500366418d330032167c7c984050aae010431d832d04de0374651805f0ff61f94420800d0bce386450a846082670a8c305860d190623643158617094a04cc170c653067504ce6418d33002618ac0598269204d02ce69c80dd0ca6126a042c5a30166008c30b85a50a860214023829f035206b46f68f20810b185c01186350166027c151860d0536169409980848387077c0ec8b64834329640e88a6a810b0a0461f855708ea142427889ed1a660f0480c8f930032010466d898908fe101404282e1034102160c48be5010a07440ec8a5a810b070c6028ae91792300c2d480848267168c059802302660c0614f82f1a05a1692099c09f0b4a0a8c140802302660e746fd8fe882670a8c07f8107004618d44ed84890eea41146f6813312710a7627188908167168c01186350166027c30b850909e227b42d28c7f0a8637ec467900f0bfe011c02087750c1e3e4c2c6833b1256253c56640b3813e0a740598281013e008c30b8fe90b46182c3038489073a0d42150c1ad0b490a760538173068502ce07f8107004637ec05941fd84fa185c2848e3c832718d4391859080b7012402d418996ce1e9a07cc84b0cb2214a050c0a101f20ef41df8bd481f329fc1dc8a78814329a4540409f813e028474081fc813f008c17b8dfb0142027c30b80fb020a040414e89e51fca168a04fc02305e20bdc0508189067207f408285090c2e03ec08082a1053a3d247c985a31cee015c1808649013e03e20c4c18903fa02846fd82f7004604147a78c610c2e040414e87c90735062605081fd020a37ec17b82f10046185c07d810105420a743e48f491f26168c1fa8fe503260cd40b8818908fe35a20c4c5a30c6a06244ef8d688327015c23a85090b460cfc0de81930b1a2b421f7c88306ce21721acc4b513d90a6e12181ea814337ec17b80230c2e028414d83ee860318d4307857f0ee902860fe8dfb05ee008c14e84e911b2028428483008143008c17b81fd053a185c05085a30c6a150c10340a183fa008c17b80a1053a13a44f683330b4627245de8d69048e0d6456844e9a05a168a260cbf507762fca255c63518a23e7a24fc6171df23df48084461934e257a21bc54b1e4110260d483f58a863c821f7c1fd036206a42b3839a81430a84050439b9e42168a1c5c3bb076a2f4a1bac54b09d10d5e263863520ad081e260860e82fb081c1ab83bb076a2f4c5e1817d17050d5e1038947178a05f45b740a19bf60bdc01180a103fa3bd428488d90603185c81883750702246401580e908da26842d142ef804e0e2a0fec2f70b49070e0e1845f08ca23920e1c8f708c2237a099c653204502866fd82f700460a74050850901fe041c059ce830b4502860508c4b18863a5c1788ca30d6e0cd417b80b309e223644f68317157e070c7e48f9303fa267445588ad115204cc45341c3957e0c045f98b1717620abc45f8659118502ce6fd8023091203fc08380b30f92070c2b58023091202cc07f8dfb020e1f240e184b71bd1070e25c86490ae102ce08380ff00460a746fd82f71d061682050c2f70142142408380ff0046122414e8dfb0165028619f8cb505ee0bc4011832d06ae13c446c89ed062e2afc0e1804101420814177830108da2c9a177ca9917622f5c5c3822f199d070e17b84f1157e27b446c8cb5053a37ec011832d0c2e070c2368f93164e168c23a86351e42183c00c849108120bbc633899d115222ac39d88a683872afc2d083010ae62a645d88bd7093e070a1abc10701fe008c244829d1bf60bdc059c6170e52168a011ce2d004602cc082850286a3415c19d40b391a202ca0ffcb1b1b9228ca059c0b3004607fc1a8852b0b4a15bc1ba837b202d0d4605981ff0092008c2d28105070e0d342b7847507de3634541804317da2a8c0ef820b8fe219743f441ff8046169474080230b4a0414059856b1bd2149463086170b4637ec080829d06a23a7a059c5a5016631d40d682cc8167008c2d28e81016636320d0ca8d17da2dfc5e08adf1752082c0d040b38b4a008c0598c7f1bf624f41fa8a9306ae04144d58be50032009c0148123065a185c14885a3140616342c48b5f073609fc3d38fdf13c605c41a180d30f62010c55140b39b1a16942d1854300460fd430b8a930b1a16245af84371292192c02b856d0c2e03ec080829d1efe02cc05a81ff032510de2d18a930b12185c3248e77053626a21fac02308ea14ac2d285cd1bd10ca6224847c804738b4011431795821adc0e342ef84fe04a678f8f2c8047008c17b81291b1906260c98ec10b2104a6011832905ee04a40d485a48253195c0118129096e0bdc4be412986520a04014801700460bdc17886570b4a168c73b89c91dea) (ReplayFast.packedGroup 6 0x3c1c762899885971324165454d89123b1479b896302110c7618e89648a27193c6384507864618cc49c44eb81b208a2274cf371ff1139632c896a85b318c416c8ef8840707f404e80ab04050c4e409831289c71fbc3ee87ed0fe23b543f044e18102256c324903885d31fac174883089ab15fc73d44c5807232ec21844c18ace38c2252c08100fa029c0578f24893f185c68a449399d61022243c65f114911f666d853488c3291c53381cf14f5114e20485c0886f1d3c6f7441798223cb2204c5e50bc602da203ceb5067d1016740859c88030c944f343fd8a26192a1fac59500190f060e58eaf1ea10e6e15181a51fd10e2e0428e0487032b6c19f4331820e3a0a148c29104422042148c37305220cc44484373928e0e2c537436989223be21afc35f0cbe19844f54201840200aa1afc9910cba266a1abc6331ffd0d4632f865d105d0c5e60b81bd0ca90c2e467802a8603010c1b940638062018a100cb2104010bc6683892885d70f8425c42a18a7a15e214dc5c91aad0a465228b5707762d6a0e1c1c30fb509fe1c090328347290c0d18b4e84d3206440b881f102a2074631881a8447124c78c40dd8aa22cd406e422191220bac476420188020d7a0fecc970445070e43e8167106904ae2f6812a83470ec45a841939fa220b20c8c4c11521062e35c8a42829f121c2d8413589ca1eec3e384e10f7d03761fe8d3c813f15442e240858cb23d7202dc2210452172c773400d9c5a0032011c4c505a1003602d8c75032a008c31c800d013e041413e8f630c2e02140d68c3301ba020c17c85a51bbe137c2cf8dcd026a1eb43d987af03221ed209ac27d026a16043ce84810f261e3c3ca89ff0f2d04d631c8ce481bb016c13e8023001a027c30b8c75010a06b4059812f0b3d0216006805b01f6008c04f810518ea185c04290031bda0374579856d1b5d037605380b108fa18e413e85090ace15bc2d1879d0f162a4c2c684d505a1021602d8f6318ea37ac02d8f6304fa008c31c800d013e185c07d8c750f4633ec30482d1099e31f42d2405b801a027c011805b01ba04140d680fb0b9e31fc70a85ff0546405c4e9834d0c0e401c689814f010903766fd800d00461694082805b0c2e36641c2809f0c5602cc01480270032124c2cf8723073a12944dd845301ba05c43b689f106750376579849b04d2094a059d017034a247202dc05b1bf6003404f893d0a8e006401380230bfe185c059827f1fca183c31585a2816737ec006809f00b624f40c580dd068605c401186170bfe18ac2a380b30c1d0456232896681bb016c0c58dfb001a027c49e802913123a0401186170b2617fc3158c5f0a8e183c00c8027020a155c09a833719b6413c14f8029131211d4011809f1bbe18ac6fd832d0522126c18c8ca313c614bc0698dbf080e131c08a8193137a236c06e83730bcd064e4da89b712f225844d988d701ba19a208accdb080e413c014898908ea18ec0c9865d1116068c08a8201038607f2100c53914e5045631d81151289068e47788eb082e23920c9c19305da068c0fec0430bcd068e4f788f5037e25ba0c9c11510f1062e6fd800d013e016c49e80230bfe04142d180270c6a402209acb6b053e127a02dc00d013e04d4080810501f60a8c02d8dfb0046185c2d2862b1bbe2bcc6198171029e05346128d13031631ec2cf88c90986409c0c9418b892638e430784310aa2174a09ac60b0c0e183402d8dfb001a027c01186170b4a167c579833b02e2062c570876d2046006402390168167181c29989e280b7016c059877d001a027c0118617026a04040db868d0dd2061c2d28ddf099e38a47ea81c111da224415481a1903605ee32e8822826b0a7c02d4133907220dc1b4883e81670414006405b813e003415186070c1a040407d8dfb202e0414011861700b60a6c2cf80b320450216666849a80b7181c3069007073a166a006c09f0046185c02d862b190600347b1827d11b2403c82889c7207e0b42006c09f0046016c6418085078200340248a5f2051003604f805b010a008c641800d0b9a18ac30b87990362159c80740858b3e027c011805b0c56320c00686170b2605ec2e88e9903420a8c7bd88d9035605f479081350a9a30dc0998af3208e02140b941a1801a016c011809f02f63a642e8862b1bbe1834305827f05020c2c0d081ab0092025c4ec8227045209041348b6d08622c4c2638ef68343008c315860b1906185c807417b8b26320c6ef86171c66183430583570f2104d6698843680b7016c63a82a10046016c7b18c75001a027c31c827d0c2e06840bd9051026a403a0d0c617091203fc61d87a30f1206da0bec07d0106029c058902082f709f4719408581a210c202dc5a31bf6008c042800d00b6011c14f85a50c2e102202dc09f0546016c81885a4826b14242364133995e3cec21840859bf6168c0118085013e04d4151804711b204ca09ac0230c6a4002099c6350dde14247cf4085801a168c01183011dea1692006c09f0046185c0068c751ec609f431c80851906403c82882d10b0205ea042c023001a18e413e8617010a354c3b48023013e00347b18085026618e413e8617201e41442c7413384fa38c407f8e670b4902162d18023001a3d8c04f808504fa0bc2042c10b003e07f2006c09f004602146ef84c70019037623a837300bf06840ef81d916d1))))) (q (q (q (ReplayFast.packedGroup 6 0x2d6476b865503e63d5c6e1416f8e321a8c062853702de097c753433b8c223062107c5311b0507a613c819d1bde07a43658e170e86095416b86ed041e0cea0c1c18306751ebe2cb800c82632c84098802a8f5b190c3c4c855157d069e0d385991e9d0b4e48582d28e57166400644a38e56128a1cdc2f30c5a003423c85970f120e6a23cc00d05ee3832054c41908f2345c6b880a88f4f224456c88368f4715bc1c247a183ba2afa3cfc51b19a51e7622580b68473005c6a1407980f208e23ccca1312351d060b880b683e307c402b46d798f233021a9c52906a51b1e24484fb0c563e141bb86bd8ed23e7a31bc2f50a0d0c564d689ae803b007418a443584b606fc35e8f1c8617096c185435b8336387c36386d70e823d1c2fb8ebc8617065c21a41f38a9618dc30b81f306b63e64023830a8f2f2a0c5c483bf07662952301ca4f16ea0edc5bc45ad8c06182c2d689c68f23047c4c5811c8de3183c61d80f70de11e3e06180648b0f034478142c384a2161c161478d8c723f123c1c0e9199631ea3c0c15501d63482195c9df0655076e0ed88f884b309643b6477d874616243b884d11efd1d2e7da83a08e7b3edc11447239ed21cf46ff46c389a6136c61d468b89ae134461d442588c210945cc4223919e371c60d829f0445118621d840f0edd116606d80cf0861106e0198061126e030c5a542e9883622ca12cc25908b21fe20eec2e903ba1a2c0e78461097a2882345ca55097a287a0eeca4703ba075c72d425984b6096441942e985d212f457b8fc7144918ce22a872e8a8f0d4479a41ef83de089a276c21b04d913ae32e87f0899f197479a432b86561cda22cc25904be2012226c0b519ad09c605780a704e10fd64c6847685df005417743a7807213ac03842eb9c763b6a174c46116e90b9e1278cef0e6d0b961d383a5015a2422167c44d1d910b363198512836f038464041a58c660c8c289412f87d20baa083c4590d1501660d2838b00b2164c083405984fa04bc05880af014e007c16b8059071618cc6138ce51eed06960d2812f05ca004c00f82d7184e1b2408741a5825e041c0d2859307ea06da0d2c1a5020e04bc70a82cc834b04bc0d281b78f021e7c1738782834b06940978013003e0b5c641810e834b0b5c09780b1014e02bc02c8e371c9d041e09781070f2904be2a382cf0efa0b5c097854312a6353a097c2cf0efa09f430b8547025e0b5c3618047034a041c3be874b0a8e0b3c13e81b710b21b0c02382e905ae185c5ff826d19f61c8c78684cf0b2e38b441f878d129e13b443a478d919a197c47d41a5834a3c8401585810e51151e16b877d0f1a0b3c36180470352151c4a9478d8f1a0b3c08382d71c1e0ba23c6c2cf0efa0b5c0068e0d0b390b3e3c682cf0b260e2a3c6c74b059e18dc3be810705ae0ba43c6810501f6165c0d5478d820e1d2c17482cf05ae309c2cb8503059e0b5c3be827d149a071430b87e71fd11d962cb8e2c859f0b3c1c546c38efa0b5c6a742cf8d861df416b862d04fa0b3c0d48d4e8d871df43a5810705ae08d4174c2e9110908d613e862d073603fc3b28d4e82ff05fc11a86c28f1313fc63e4595929a245c39b45478c2618242a3863912161654015477393e20d0a0d3c5cf0a92069c2b845238a463ac2394c6390e511d3e32e89d48c8b18446cc45d7809600aa168c2d1125d0cc62eb833c820f041c1c541b781fe0cc2083c1070aae0b5c3a786ef003e004c0108d4f036e042c32284e08ddf37dc64186ee8e9f041c009801f021e0b5c64181071bee1bbe0588534873709f43a782cf034a353a083c2d7020e1df43b9862d1a9e069413e839a820f0b5c3b9877d020e155c0d5cd4f034a06ac13e8611184e140c37789290b3e18b43088d450b02272a322c27d0c5a00341cdce0d0b2e0b3a083c62d05ae19143be82d70ee6184413e81070736123407f85571a8a167a3bec2d70a0e0b8a2d0c65d0b411cee405819b0e7516863be85a111611df60cc819d11711dce3a587730efa165c16b862d05c6155c706874f84fa03ec3a7476592aa1d947ff40fb84fa353c08080fb19f625523bec62d05ae191627f86448ee71d2c2ab859f1386006a3b6c75b11ee197c46542e39e8a1fa441782e3100d1d6e33087e28e9f2364167c2cf129a3fd2167c9fd059d1d2e16b85068e77202c0ce88ae8dcf161c75b41db83b61b9c7df8a4a83b7076c0e881df14c11ab6356873a85a3133c168473b8fba066c3fa4357804a0a1c1ab47298512272a18ec0f518da047a0c1c2250452060c18e46eb89f2040c33446b98cba222235ac5e702063bca359c5511c211abe6f181fc8d5b067462a41bb808e06ea346c9f91f9519ae040807d044918063008d9886b7172c1ad8d768cd33ff448946659f661b920fbc32103ee3f9c32a46598a3610c22fecc7b0b8700a4776424b8306092a1ffc5d10a460ffc6828ad71af217f404985c303de3e9a32bc6f519bd0a2e13c88e283f30a2c0fc420384063bc2328c50b183904ce42381328c9f3b146ee84b88447184411141f98aa607e231fc37f0f4118d6290893e8bff0b6c81745f3804e40322f3c48d1f9d17063a5838a8223010408845b1864617ca2d6cf5f05a916a613b8279117516860cd89048b3735546db459582363e6a2c8c0c11861080e02082028b1f12241bb89630ac70e0c1bb903a8a9f) (q (ReplayFast.packedGroup 6 0x115c09e813f0a163c7c597408b81ae2d140678acb00d6021c5d380b9082a00dc68f871d0e361c0c37d867b18923f2c0448aff093a04f47524045878a2e8c0228acb017e0bb45d08087174e105406c8b9700d60da45d58c730e3619ec045436980a6021c5d3843d082a0c3406b8b4501b22e5c03a80c90cf2022a176c3df017f01145658087174e0f145d1806b015a02ac0538a6305da2d146ec836900c602fc5d082a187ba3f5205fc195014e02b40558b451bb22e5c0438ba7005e01ac1a380bf0cfa1a0c38186fb0de634ac685836d18e618841508da71b5502fe05380ad015637645cb802f01721d740448205041204f45c981750786374a031cb9716c2018c66480be86d3029c05680ab078a2e8c02282ed168a37645658087174e10342088415174a2e841a7846b0ce20da4031446b808a2b2c0438ba7082a2e8405380ad01560f145d182ed168a37645cb806b0e3a11cc231846a88e710340228acb010e2e9c2088ba512ba01ac50080cd175616d4326860e85db2b2c5318087174e10f403580b905da1a9c38e8093174211cc2338bf9081a1044288cb2f0997330c5d24473810e14e45d344578172022473582bc812710f420a8e5e808b0f145d18087174e033c06984431742011422b806307ba12d43d1809314bd115e1e28443174219b422b8472898712ec26489f715fd11ce035846b87ba210a22bc3c501a2110c5d08b4501a62e5c0438ba7174610f4029806b0bda2eac1ee830d06320cbc06483410f51110e0688b4501a62e5c0678a63010e2e9c5d1843d00a601ac05c80ad015600cc6b980610ae619b433b86710dea1bcc22185ed1756194c2f58b9f0b4e056c72e8ecf172616e45d24443810e2e9c37f8d2b097603445a280d3172e10f4029806b017211a45d28903165e01dc0ab80c91e4e2e7c1e3c65317550f160568a01098e0f444498db287130f4426584c30a210da62b783dd07110c9e102820d04122d845c9804b1d450bb603586711b2508b63368d9280c7298c0ed806316c1085e0048efe81e304fc59740db80d6021c5d380b908ce103460e806b010e2e9c50080cd175616142da8369089d03564878ba08153013c57f406b810e2e9c0358ba9077e298c06c8b9707662e8c1dc8ba1121e2eac119843f0756035c5a28537019e2b2c03a85ed0172358457f804f02b211ac64f8411057901ae05483ab078a2eac0438ba7087e02a41d580b9015a0f1c38584c717422e941d083bb00f6103c013801914c601ac06c80cf1c922d145cb8acb15fe022c119804f02b21a3a054c3ab010e2e9c1768ba3075a260c5d0408b817e31645b040878172280407080d501be036c5cb8acb168a298c03a802f009a03c45d580871b9e01846918b6107560c9c221894f01162e8c70d85d70ade085c33d8b93015208b45d284410d0d022e0788bab01b6298c06a8acb010e00bc05c845700c1021e0788bab01b6035456580e1172e02e4337867b010e298c2218ba9005e115c70d80491f1e103405f808b16c20814104856f1d422e4a22bc44317520eac1e24443877a0edc5d08309921e2e8a043c66f0cf603c45d580db14c60354565802f01be2d140708b9701720c2413180871a061454102844284c704f409f826288872d8454b8b9286132e942218ba3079e2e9422183091745110e33680f11756036c531804d01aa2b2c03a80df168a03845cb844101920c32184cba50cde19ec0788bab01aa2b2c0708b970fca243c5d0830910850f1626386b0864f056c186c653173d05a66768b9e82cb27f457f40f181b6298c06a8acb005e02e40b281691c3601840b48ba3088a03845cb823301b6298c02680d5159601d406f8b45017219b4078868502ae2cba0b4c169175205945d080e1172e08cc06d8a63009a0354565802f01be2d1405684c7079a36d41d08c2f187215cc1a2850b174a110c209877707e22cbc389871501e21cfc3418d230bbe0c2612d8d7482d302e407080db01aa2b2c06f8b4502ca2e84531802f077a3bfc19386730d5219bc33d8671009a2e5c05680ab140203c4597813f02ae303428a8089010e05a42ed8ba517261034102832f088a25746e98b9f17460c241aa813b879e1dc2078c66f0cf619b40b28ba101c22e5c11980db14c6013406a8acb005e01d406f8b4501720f140648685173e056457f80f108ae104c5d2851b181204ec09e8515061a2e4a22bc08b0112082409e8ddb17250f1607080d51596037c5a2816517420c9c05680a7140211142218ba3174a0d54450851b08e626346d08c4709a215fc4678c7a864f19bc33d8b9716c202fc6818413057b04f409f8ba504c70af4597416581c22e5c11980db14c6013406a8acb005e01d406f8b45017228041938ba3088a0f145d483b71dfe19b4337867501921a1433d8663173e055c0ac8b2f15fe115c5b08d03041a05940ed826288af03c4053811d1a5a18e416383d78d8636f21e2c327174611140708b970466036c531804d01aa2b2c03a80b907ae0f14343867b08ae175e017856f1af63fec102808b081a12d43d1445780ea298c01781db08ad0f1606f8b4502ae05645978d9115fd0c9e6d183c501c22e5c11980db14c60354565802f00ea037c5a28a011ac22bfc1938443174a106423a432782b212ec1a680b9014e115c36281db01ca1a2c2eb41f38716189c2e583270bc2) (ReplayFast.packedGroup 6 0x56c0ac8b9f192a2bfa01ac0cf159600fc303860d014e280401a8b6101da0152052c08b168a000c0438ba7015a029457f80bf1752032468c8ba2819312f44fb40bf80d60a82052c003007e03cc08f408b81162e8405380ad015637645cb8d871596035c531803f0c0e18340358087174e28046c9866d0d8202942068411174a0d3c7ad85a701da01240158c7b031e2d840f68b92814700fc05580a7040a08341048b6117260614025895903f5022e05380ad015637645cb8d871596035c531803f0c0e18340358087174e02e45008415159e08141068b6101da011c63d8d15068a155c73240758a16028a027c03f0c16181c30680ab14020814104808a800700fc0438ba70976000c5d0804f14c624dc33686730cee1bfc34886f50d521bcc6958ba3098e13645d48aff019a2a745cf8b2f02c203dc03a8b4513f6142c28d80a397322e9203ac5371d86118409e8cc71749013e0018ba1097600fc0358087174e02e406c80cf01ae028c5cb8acb168a2e8c03a8415098e13645d48aff0a6e013c0ac8cd5175600ec05f867d0cfe1a4c39986a9153a13d47c68b2f093a04f46b28ec6817f00fc3038087174e28044ba8d5f027a04fc1028209165e2e4c3a381128147000c5d080cf159600dc0438ba7082a12ec69587010e1e19ec05f4003810e2e9c001843f087a0c245d5408b9c4e2e4a001c4bb007e021c5d3800301162ea426384c917462bfc1ef8a63162a1a54064408b8006022c26f803f0c0e18340358087174e036406b8b97168a14dc05184dd069a0f2c3b485730ca61c7c5d540a3807e181c30682c701e613643ba408b800600fc53180a301162bfa051c087174e028c5a285370172056406686970d261bcc3538cff1d4d033625d80c9007d028e25d803f00d602b40558d871596364c336869101462bfc064ca9d1b822cba051c03f01170b1c079811c800712ec01f860b0c0e18340358087174e02b405580a714022e7c0018acb01162d1406b8dd914c62e5c11880a302be05845978aff09b22e8c6c9866d0dfe3f0c60a8345174a1e7c378840d00c5028e531804d00ea01ac05c86850459022e5cf81630116298c06c8341014602f61ef8ba88147022c53180d9172e0cbc118815b00062b2c0438ba70a6e01d43c380bc8117056c0018acb00ea12ec01f806b010e2e9c05c804d005e014c5d48537008a3bfc33686730d221a14354823706362fe47618119165e04f457f830f1add000e0358087174e02e406780d301a2298c5cb8b45065e056c0298ba90ef6011400180e480a7131c2618ba2808b14dc5c8403f80d6021c5d380b9008a2ea401f8a6300a62b2c06980d1172e2d1429b808b1742028c06a80c9019a3bfc5cf8673065e056c6d640d5940210fc21e843b17562e8c5d284d109ae108c30d40cd80a62b2c0228ba9007e298c0688b45010e2e9c29b80d3172e03243e585ed078d032605184bb01162e840298acb01a22d1401f8a63010e2e9c0538a0100622d840648bab019a2e8c4fb8aff09b6134c3c140cd81160352064c0050012000c05184bb008a2ea40298acb01a22d140438ba70a6e034c5cb806b04660334362871d15fe1c0c26c83931745028e0458ba1008a2ea401f8a6300a62b2c0688b45010e2e9c29b80d3172e013403580b9014e28040518ba3087a036c5d582330bda033478987cb0e322bfc001803101921a140918b61173e055c07482c9165e332c63d851918dd036e0438ba701462e8c21e8053159601145d4803f14c603445a280d3172e01ac06d8eff0f1e000c18680e5809a056c064816e81b7021c5d38053159601145d480d1168a14dc0698b97017219cc35486531d9a2e7a051c08b174202b468c408b808a2ea401f8a6300a62b2c0688b45010e2e9c29b80d3172e01ac221841b0ce619dc35486f3019a11845d58ba501b6028c55c832f0619014e0728ba10116029c05680ab00a62d146ec8b97007e298c0228ba900d6021c5d38d93159e19b433b8205041a082437a86f316c22e4c6428d8b1756169c2dc8ecf1749039604580a7015a02ac0298b451bb22e5c01f8a63014b01ac1938ace8117029c05680ab00a62d146ec8b97007e298c0358087174e10342088415174a2e8468685a701162eac21f82330bda364c336870d0bb9022e2068087174e10445d284151742343420f85b31402192a029c03f14c600bc0228ba900d6021c5d385371dfe19bc33986770cf61aa43798bf9165e014c5d0808b081a1044265408b80d6021c5d380b90112119c21d82bc80a700fc5318045175200bc0358eff0cee1bcc337867b010e2e9c29b897508c20af201fc045175201ac0438ba70172033c06b8acb168a14dc01f8ba1082a014c09e813f165e098c78f8ba50a1610ec32b8b9880a7033c5658087174e00fc5d08415008a2ea406b8b450a6e01ac05c89750cfe1a0c35486f308ce028c68d403f807e2e8c0568a01069a0f2c3be403f819e2b2c03a80d7168a03645cb80451752021c5d380b9014e28040458ba1007e0db42068411174a0d3c4ae8d0d1c461e7c2858b2f027e055c029812d01ca039c7e98aff09b6047a029c43d00a614dc350869d0d321bcc05286a31bce095c0b6436d810e2e9c21e80d7168a01145d4806b1a3e1c7438d87030e1e19ec05f800907260da625d82ed897a059205fc0cf1596035c5a280b90112))) (q (ReplayFast.packedGroup 6 0x13e024803514023374027900501da32342a189a1119e18a44d58500809f00d4024834d070e3374295837b009e00d40248cdd0aca03bc076834d1402233c2c48ef90749013e01a804919ba0d3449e810e807f03ac0a08177001a2ab201ac075174e03345d4808b009e20f401a8ba300e60d342578075174e01ac53180cd1752022c01f8aff009e00045008537168a11543b483a1188e12ec03f8b2f153a1a543398d93159605340b9407f809201fc0a080eb1e72044a039c06b14c601d45d380cd1752022c01a8ba3007e2bfc027849d17422b4c49b866d0d2201cc29b80f7168a12ec07c4073926e19dc37986730e6a13d423084bb01cd01ae045800100e1013e00083b9077e2e840398a62807f03340458035174635845698c4c806b022c0668ba900ea2e9c24e8001071e0ecc05c84bb0912047407480f30a6e2d14654806b1946136c5318acb0f1605cc067802f014a04f40818ba1007e2e94485804f0069047605c8489019a0e3c31884dc82332c540648695168a03e654e89fb165d03ce0668ba900ea2e9c1d9808b107902e60668ba900ea2e9c1d9808b05da0c52045c0cd175201d45d3849d075602e40458ba115a603dc5d182ed019e2b2c066808b15a602e40798ba301ef115429a40f381162e841d580cd175201d45d3849d071e34ac1f587050e6a13d429b8b45029a30b2045c0b9075603345d48075174e0de41b883e10792298c5d1808b15963a5c5a2853705da2182045c2ed1b2619b434880a5174a27f43cf808b15fd02e61d580cd175201d45d3849d0002280425d8d2f01722e8c079810301fa380460f837114c62c5434a873509ea14dc5a28e9702822b2c59780a5153a2e9457f808319a60d743c840f380ea033405c8ba31a5e12ec1d58ba9174e1274000809d1596033c5d083e114c62c5439a84f50a6e05cc5a240cf9a5600dc20a868c817334bc1d58ba7093a00041ea83c914c62e845698e01006624dc60e809d0cde2e9456c86f90171033603a8ba7093a000425a8ba1019a033c20680f301eb326c53140f381aa00cc49b866f0df23f2c06dc3d11745033606d840d0199039e61c8ba481b701d45d384b51742035424e800100e2298c01989370cde1be47e5836b17460d243858ba481ab00041d683bb1746353453140cf80ea2e9c06684ff01f212d45d08001082a2b2c74b8041013a2d1409e8147165e033c6158a62819f055c06589370ce61aa429c816a817f24dc2078349017d033603a80c586022e9a05fce530cdd01d603a8001089611ea05ece97159502a60368a6280eb000403a80a91746112470985e71f4a122478440b986920daa054c07501523e945698489185d02a603a8ba906f20f6c53183b71fa902961db808681172a74597408797f6364a03ac40d093a0f9425a8a63174200cc03a80871746386c7e586fd0cee364c0308acb018a08645cb4087879a112476d407597420f945318001168a030c04380750652386a043c0c300ea00cc030866d0cde1a4437c8fcb06d62e8c1a2801108920e8425d84cd0ebe2bfa03ac03307560f340308ba30cde1be47e5406b808205346ad800d18a5018e6498e970ece10ba02acc410c79013e0248d3505a500fe25d8a0108660d345d289e1174500d60418ba30092280463d8fd300c6103468640079c0e17f2001cc2b000300fc0358087174e000c0458b4500aa00045d0804f14c6106c019866d0cde1a6433d8075165e001c4ba8bbb006a2b2a003c003131a0294565808b008200fc07680011742013c221806b010e298c20d866d0dea001c5d380a70a162e645d283551232042203ac001174201ac043808b009e298c20d866d0dea001c01f8ba701ee04dc6638074814b00045d0806b010e022c0278a63083619b437a8007168a00fc5d3813f04c62cbc5d280f7026e028e2858b98809f001c0458b45007e033c565804f027e2cbc3db803b0519013e0008ba1010e2e9c0678acb082a03645cb806b12ea1a0c3798c731756194c0438ba7019e2b2c0008ba112ea19fc35480d9172e00fc001808b168a015405c8168800f00045d0803f0006022c5a2805500d6021c5d380b9027a001c597804f01b2033c5cb8acb1da200dc20a8975190219fc34186a90de631cc5d58653173e0d0419782310f5605b44c087770a6e10f45d483d31745013e0038b2f027a00045d0803f0006022c5a2805500d6021c5d38a63083600cc6a0866d17762b2c34c803581a62e5c197898d173e142c64a812d01ce2bfa003c13d00022e8401f800301162d1402a860b0c0e18340358087174e02e40558a01000e298c026841b1a8219c456580d30886023c0488b971c4e22845c98ba508761a22003c13d00022e8401f800301162d1402a860b0c0e01ac0438ba70172280406c80cf172e2b2c01b841512ea013c33f86810d061aa433186f318e62eac3298b9f065e08c40b6826508ba03d405487788003029453180bd014a298c0678acb01b22e5c01f800301162d1402a806b010e2e9c05c8537006a04f409f8263165e2e9402787b70876164417f830f0002001c30e8b92806b029453180cf159600fc001808b168a01540438ba71a361aac37980a3006a0d341a78ba3174a104468f40a3810e2e9c0458b45007e000c02a8d1b0d4a19ec29b80a514c6033c56580d9172e02e46b38089014610441a78ba480ab) (q (ReplayFast.packedGroup 6 0xd40308c9b00d2190c25c805280d3190c55f405389be326c3d0886300a601962d086d080c30ea46aa872e80a721541d5850b081a014c445853f1bde2b943a183ed0e421314030843711e21d5c2bb862112d901861c781dd0e49014e42a90410a5637bc572874507da1d8c28f84c5028610c422d83cf0bde077432e825b1229013e2958531139a277405b89e7080901161c5852b0a62273405b89dd13ce3a0439b8627067618dc2ea89e305ee011447d865d11e5011616b87df0ba216a47dc85c9033a0a4c36c87490eb201146fe8dab11f9011663288c6807f387467e85d105f239b44e98241194d00d6740852b036a02642e882f907fe18042fd83f703ee27c41258224805f24ec0f5401184a23622004c01f004a32aa002c34d07923492001c449027500060018005088e000423d8005000628041744005800200240348a63000a2e845d28349000600fc1d583cf174611040088acb1b26104c043866d09761bd41f8801b88963a3a008cba5007e000c1e78ba3088200145d08001001201a45318033009a01ec1d5807d002205340a38b45165e030c77f81570cda1a14225822b016d00460208035185200265d28003007e0eac0008aff07c60f3c1f38ba91746298c25e8009010e30545658705013a1a542068a9d0e4a2cbc2858c6e801300145d08033007e0eac09e8c0d159605340a38b45165e326477f400580060f6401f400380022e9c0298ba9000a14dc5a28003194605e463e838a80072bfc5d380531752001429b8b4500062e8401f83ab00222e8c25e83e114c6046458a850b0d2a2a74597851b174a1c94043840d017900160018ba1174e00fc01a8a0100122bfc002843d009d002602480e9194627f408787930c7209f41eb8d4e800b000c5d080531752001425d84bd00362e8a002c00500062e840248ba7007e0eac01a8001140200445d1800902ba2cbc075814113f6358c0a48cc71d8e142c61f864b174a32b43928411159500460018ba1079200fa004c05317522e9c01f83ab188a00243368011206a298a008ccb9000b000c5d0803f07c20012004c6ff0d220e4c0088116800b2e9c5a28003174201240298ba9007e0eac53180050012011456540098196000403e809b013a10342118ba500f610ec233871d0e3619c43878eff00ca3aa40048b6107e632bc10a8e19172e094c0728b9e800b298c5d38b4500062e840298ba9007e0eac09e802f1596051c59781571a361a9c349800515fe032454e8ba30976006e00d805d869a3522017c0cb005e364c33786730cf61aa40448dcb17f210342884005827a298c0298ba9174e00fc1d58147165e055c68d86a70d4a1aa4338869b1dfe0014096850b189a2e8c1b48b14809f0f245d14045806a3f8c07887d28007000c5a28cb90002000c5a28ba7009e298a001c36100a62ea45d3803f006a0004500853700062bfc0348a6307d624dc62684d90cda19cc28586f502461aa42128c2700ba2e9409a8b2f06aa113c28b8bf918822b2c020890a80070114531803b000501160ac8ba700a62ea429b80cb007e0eac0008033126e01143398677065a1aa43798f8d027a01dc3b7846f0fd210fc12f8bab19e22e5a02ec45512062e94051853480a72e9c000806101ea01ac5a2805d00a601b40b240778002103420a809d159501d62cb8d4880db05645d089370cee1bcc33986a9019600fc1d5800100da2b2c04e8539081a2ae432f846e80db24dc33b86f301960eac04980da80bb01ac5d089370cee1bcc33986a90cda1a64348805d168a032c01f83ab006a04f46a08acb028e054c597807702ae05ac02989fd15fe2a74717807510ba11a4605406b87ba00fa030cba7007e01841ee8ba080c3018465c8a6280c30004027c173027a053403f403f806a000401f8ba1009e01c45318061168a140c25d806b174e24dc33686ff0d2234ac5d184cd15fe2a74597814102e50186000807100c201b4045800d03261f42045c06d006a0432036c001009e01c4531803f174204f40358ba700da01fe6a08aca80db035409e80010082051c0a98b2f00ee055c421806d00eb032c0008a0114c601340198937177619b4339832d0d5205ac22e86850456095c1358b9680d700046124061809e00fc5d0800101aa386c1948ba6809f2ea401a84f11bbe2ea401a8854807f013c01a803f10aa2ea2027c03f006a140a01fc06107be00fc23a80c4807f01ac01a8a63007e2e9c21380491cf2270201fc061007e014c5a2403f809e2e8c25d8b150d2a031c1da843d00d6012401a803f02161c1c0a686771b262b2a030c4bb00d6013c5d1803500022ea403a8a63076e022c206807f0d2a02945d3843d0152031c5a2803f0e0e19dc6c98acb029a33440068176807f1034035804f1746012401a8001182a0e4c5d283450012367c210897114da018456585490cde00fc33d8b2f01122a7409e8c2915fd02a621e83b71a3e1c743818671042e0e4a052c42908322b2c0528ba48117013c5d183b7006a00044f2834f174a029460a8acb0e0a3a5c6c081470d522d1409e8b2f02ae346c23b8ba680eb0124000806c80d7013c01a8a0101de03a4177806b00ea11b416c407f8ce60edc58a8d93174e10a4565407580d600d41778509140218ac039c565119d01ae01a80e915fe013c5d1804900d6140c5d4406b800212f418a83b70151) (ReplayFast.packedGroup 6 0x17c275807980f2075479540799f22000202fc38b026a021c2cf83e907c60f741d580231c1e048c5bb82e702a6137c07980cd09d60e2c2ea87371a6a0b9c080811700be047403c81d914622a6c1548575103d01e63668a6b17662ebc5848b95018611140ac80790ce2106a08ec2111baa0c8413641178002052c5458b1117ce08f40618159068e15d43e08bf0819b0e2c09a80870b3e0fa41f1802305ce054c313865d0fe203346fd8939022e2ee40ec865317dd045e3298aa4819b1fc41c5802305ce021c09a859f07c60fa40798fa1019a3cd4080cb55149207645a540cd8716008c17380871c1e04d42cf83e307d203cc2268617019a13b46cd853481e729fc5cd8117179d03361c58135010e167c1f483dd0046383c5bb82e7187e0a8c30582810506040407a838b089a371413885350e6e08041238d88810f0e2c01182e702a604d40ab859901e63a047c780870ade323406685ae81f739f454540cd9c5a1d6c180805f01f603340e98a8a810f055c01180f30716166409a8e811f1e38b409082e718fe36d42d7826d06e60a740e08891044223b43f8808704ba228a079c157026a0e2c01182e70b3203cc71681530eb60a7c0ed826d1c2a31fc13f835881e70e2c2cc815700460b9c09a80f304da04742818db302763bd471684b51f1e076c08f87e482770e2c3138617035206c42b3860f0d92303a08ec15701e609b4011838b0b320b9c0a98135023a38b40ed875a823b0e2c31386170ace081a079c1ad0545008e09a838b05e6008c0a78d4e80470e2c179827d00b204d43138617073603cc2cb8fd51c5a051c08e85030a660e244488f8f05d62c7c0be81a311fe06ac011813b0f71051e1c580f304fa0bcc30b84fb020a1bbc0a34153871626140a98165073620ba079c2f31c1e03ca0b2c153026a137c1c58f61001a170423c84ff1052215c43a8bfd1036218429e862304f6120c250415d8656363c61f41578e560e2a0a9c98507161664006882e829f0e2c179859304fa189c30b81a90ace165416841478fce29340e28fe88287113427685aa82773cd412d80c0826f216c0df8816826b0e2c61382f71f0d03063e687f902ce1ffa05dc0bb018e030450340bb949202ec55e412d956e2af42078aba82430e2c6888c26823f224402c8c271a2205d4148411d8c2e09f47bd4119912e38ac44a411783b2082a08ac21d15b9044e05680b10bc6407a085c8290cba20aa07dc3c1000103e60cd82991482128c36d40f78cba215a07ac1db041501ce0248f37021201cc79140f385e608d2004c015001103c616d843481d337340f940e78b9607ba072c54b0d65037e06f847681c30df42c740db8c1a105a06ac04b14bd01c62778f4d00e1008e30b862d04fa0bcc1398f9901f6040467d80231a29033e17a8c82819b1e9452840c99e9a17a2062c907178e041a05ecdfd071a261a026c04d1f5502e60cd888c81530d940cd8e870bfd02964bd89768147165c1c5409d85fa412a04dc05301362184436882910ee22dc0a7409b8cba0a64434887111120a2c36e85f881330bd419182cb0599024e0d28357122d02463ab8da71cc5022e0108013141a06ca044c2850625021e02c88bc80ff184c7d140358d5a00d203dc5e71fe101ae22f811480d30164272880f05ba2092032c43f00f10076190801c80a7201c32e880c808b336c022404f971a2a3a01fcf15074d00d64008809032e1faa008c52b1d02004468989cf0a6200d40b880b70802167201ac0111cc214ac4e78035007e14c46898fdb0a56273c2fd81b7008b09bc4ee8d5080233a0429586470ba217240228c190c0a1824306849109320c5c03481b500ca004466d8ded066e014c2d88e4b17a23dc417d804f01c2278a029c605066e090c670804f041d004603280450c8e30640348fdb00ca01ac2e88e810b9201143238c1900d206d4302831709161244306860902e217c4282885f0022392c55f803b17a1004602986550bd20042032c0450c8e30640348499091617c431b8065080201ec76981c680f701942988401008a122c2e885c90c8e306403485f100d63a040da8605062e125c248860d0c12392c4a58bd1007601dc19b8f0b009e360a03bc1db0b2e1eb2032c52b008a122c2e885c90c8e306403485f10c6e01ac74081b50c0a0c5c24c84910c1a182417386331c9604845e8851918d214c401d8f7113c60cdc16b86430f42218c03280770cba275c788894080ef222c4b68559128501b651c8b2303ae2c92035c0450a320e2c022860518d217442988fdd0b9219543238c1900d2122c2f889e30bd218dc16b87df0b520a5436c875909c501a6302838b1bf6003417b8c2712720f8c0278c6900a714c44ee404f8f8a14742184045808a05c40488c690716013c0298af2809f3a042e88647183201146348171012214ac4e680ab00d201ac027806d024a146c2188cf706860cfc16b83190fbe16a414a86d30dda0c143f0406d98d2024405583231e9a146c680843080d706d4023838b0c4e127a034c0611d6e0b0c2834061839a18bc0f5404f808a31a4048804f00a7038432c404f808a31a40b880910a563a041a1804f0a361162027c0ab139a038c238852f0b4a190c25c8788808b191c60c852b139a14c42e485d11d02277405b89e7008a013c39b86270c6e14bc2ea8251209e278c19f82f7063a)))) (q (q (ReplayFast.packedGroup 6 0x74c018808f0142396477f40a1968e2acc2098b48811f2ec45738bb680a301446d44071807a309c17b810c80af014c0cd855e8087010c315803d184e0bdc63e8057007a309c17b8f370ed1015e80e810c808731f418a8865103206fc173804305ca18f4065404398fa206443281bf05ce0c540218e2d0185010e61382d705ee014c01e8c7d103237fc36c874910ca0d842ae8863184e0bdc308810d0c820dfc039403d80ae033401e8043011e191461382f7066a184431585930a5632d40388d1301aa049418c82d7006a328460c810a811f309c6fd8be1008632f43228c2705ee31f46fd8611067e023c050801701e63e1408740f38c56406c2cb859314da045c80e40d58a56267c768842d1f090286308852b011e1ad44f9899f0142306414740a189561244755408f892a03b42554071963231da021c5930b2e0d4c1c28c2705ee028403881b51c5a010a038c5970b26044c0388475184e0bdc6278353070a0b5c71680d5011e3f54549839f063e03ca06ac3330a660e02050cc2700e20ccc2c9859706a60e147ea84751c5a2a4c050858d039e0622038c5970b260d4c038811c808711d47ea804301a9047623a8593070a3f5454981178b0a1cda089cc271bf62f82082ca5d14b217b452740f38216157c0998d8481e3152c2c28c1d0b79035652c8b85077a2e3a01ec03d104e2222048c55910f1015e02b803d0b2e219202bcc2705ee0b5c63e8057197a02442958d12812317442e6805310321ff4431861910cd015e18a803d184e0bdc63e88650b26014c40c88490152218a01fc277017100f663e8573012200f42cf8e810b9e1ce401f81a700ad00f601e80cd18fa035201ec0910ae6309c17b8c7d0c56167c363803d1dde1af201ec09101e631f42b98c270b3e1b1c17b84951d0200f419a80710ae6043c00b8057839603c201ec573007a309c315859f1d02124424a860d0c1231f436382f70c22313c1119025131e15c47688057190d04061278406807b15cc2cf8e810c1231f41b785c7007a01bc078403d8ae6167c01e8571197e03c201ec03d01e103ce2b9859f18fa1b1c74081a70396173c01f80f188ea03c40df81a081e33f542b98799191a0622048c0cd012216640788805019a1664613809118fa0b5c1d580f10fee002c40040f1984e0b5c63e80f301e204047a3893504ea2074085835b03ce3eea080c0f10db21d246f8881c81e7208c78e86d90e9237c444140d590d2206407887fc8123033461382d718fa18442cc810101aa03cc4418d9901220c64411819b0c4609dc0df82b311a627a437040919046234c04885d50e6d03ce63e8c27020203542cc83ab019a0b5c079800b022619140824113837e09dc3118c2705ee0b5c18c833505661b8c3a88f691102172c627811313ba274c7598dc6820b1e5442c884d0a5e35a47a5886f182612142f2850d110103ce63e80f2820316641d58869019a309c16b8c7d01e61d3c005c1bf04ee188c29e819b1d7a1d0c3a686df0e421afc15982b50af215ec0f18161047e1764130800a81e7197440d40d58c560352074ceb31ef103567c283c92039033661382f700a5032e4968188818f06fc16d800081871b3c53283bd076e2eb2059c2db1e1d021e79b83a080cb22447ea405f870a0a72011c38b026a190c01181350716017c3d785971faa021c0618065018e032c28180b304b2131c13688ff01aa076a059c38b00be1ebc2cb81350196140c066852f0b2603a432284e101660e147b5839d12ad033606580c700460e2c02f87af0186019400080870b2e3f540ba80cd1486074c0eb8b37169a2c7c4a28cf3031503361c5805f0f5e133c0a940cb818e019409a80230716017c04387af02a613ec0828175099e030c0008a4303a6075c59b81431699031e275815280cb008c1c5805f0f5e054c32e8064818705741c540878eca0e2a032c7f110460b7c419405f8716008c0a9813505ce021c707859f02460f741f4805f09d6030c06380cb01e601945788a1c80cb0194065c0cb03aa076451240cb9442078457e406581962ddc3668065022e04045828b03144210f40ef865315ea24dc58080cd0ce2056c72e8afa8203091c065816307162ddc366862703b207445168a1f087a194c066849b14523e0c0808a22822f2c2c0ec8a3480cb032c0b1838b16ee1b342cf83ab1c1e045c5818a2103be2bd449b80cd0cda19c457d86f500ca33142df8903160d045e065816303b2074411e8a2b145a287c1a38575019a0e543e08a230e0226c4387819f198a240c51740c7818604d40a98023010e0e2c2cf805f09d6383c09183e907ba031c586410184da056c2d3820502fd031e1c582e70002383c0918a2716ee2c3c063817a81e70e2c3138d351bf62382066cdd503ea1c5a063c0c7087a06fc6b940c38716008c17380c3000204d40a980870b3e13fc2758137010e0e2c09a802305ce030c000815309d6383c26f80cd055a0ac40df887f022e2192066c02302f6054a061c13502a6008c043838b0b3e13fc02f84eb09be030c0bd838b1c1e0aac15282a7019a03cc08e846311060404444411d85be0e2c08b8831109a20042e085230c8a042c437850f0fa9045e35c8101890614f425040cd8716383c06680f38cba21a2066c483028a066465886b88187197442e405f871604d4043859f07d20f8c01182e702a6) (q (ReplayFast.packedGroup 6 0x116308858d00a1010e0078037097631f430880450a423d64039804305ce163403081c70b2e3f54256801707ea01bc5494073808a14846138037097626347ac8011184e1dfc0078f03032a05cc17b82d71ca20cfc04583190f3a277422a8053021609e465986d30dda0c0c0f38cb7036a16642b7841c8087011401b84bb0a4226340b98c7d024601cc6fd8c9b008501ce0228521184e00dc25d8010808b00dc25d8c27008a122c0088037097601142458f59184e0bdc63e80730472071a039c037097601142458c27131a12342478c35006e12ec0398c7d0246082c64d87a080e701d4692406d85ce10040e34045984e0bdc2a78037097631f4091800f041612e47628f37021208e402286350a3e3d94228897300da01cc716864f1bae0dbc3d040738976165c03a81cb025e1e82036c51f0c220ccc32585b30e6d011661382f71d8a042400f8239097200dc25d8c7d0246003c10586110c4e263460f8e7500e6233c2cb8599079231b40e58f65008a1e8202ac81506c6205a028c1cd016a316a007cc2705ee003c0294043841600dc19f87a108aa2772008c3331ecd003e0218c2705ee18440868eef197a14ac740800f00a2344c0088055131e10ac216802501de03b41f58c410c82155446740118086309c17b810d1dde14ac01b8d130be20cd40368011138201242108025026101b625d8f668023309c17b80430022043202ac043184e0bdc08686110a5630640aa80eb138200446434051821a00e465c8780801f010c61382f7021a3a0430880510a563bbc01b84bb10aa3e247168eb1006a296c5c3800f00aa0ec44c780a11715015607680ef0c22296c5c3800f07620eec5c58003171d01460868dc71cfe3aca021cc2705ee01b411c80430c7e011c7d84043984e01b43b0804305ee014480a803480a3309c7ea85e70a4e38b401b84bb18fa048c17b823900f60154758805080f7082c01b84bb184e31f419c86b71896071c1d087a080ab37dc245805480a3309c7ea82f7047200dc25d8c7d024638b42f3820b065a02446fd813900aa123c5778c0f02220144016807b014330e468e843080f71e5c37487a10c062f8c1248ebb16822cb4564899715d634a202ac5271c5a00dc25d86111f4a01ec07680551d0a1e5a02ac61100a9024661382f70472149c14d812901b63b14146406d806e3a0465e8043041601b40508fd509ce024443a40a180da309c3088c19006e3a0465e80431c5a082c17b82d7202a06d47ea80350c4a296c05986d90da6042c3a480a111062004185888081431cb414b85610bea0ec425f406d9d0232f4613820b05ee0b5c63e901512020a6436c8749103a37bc41040438a4e082c01b8c2705ee0b5c63e85990b2e1b942408eb1008632f403680a10c4a09dc05986d90da61d243aa80a910fe37bc44340a984ee2bb42a0888080db065c0cd8901124a248c3918920801f003c5c34033807232e44e28154801f309c01b84bb18fa048c57c813d04160cb452d80331bea2d0419a8339029a05045c08abf16f22b245968249001e2dc2021cc270b320bdc2938eb11b4a165c2f3804300d9028640e8f11103d01b661382f7036a00dc6138c7d05ee08e40e584bb0246082c03680719a921e82036c4bb08f900fe10f8150807b06f44c9833e806f082c0668037007a164c2af403d984e0bdc01e861118fa00dc31485970b2600fc0368071021a066c16b8e2d203a1d8473985850d76079412a80a908ea0412038c06d18fa309c31485930b2e0bdc30880711086066c05480a106ca2142054c4890a4e4074762857f1c8d0286716876100e6294a038cc2705ae0284421406d833618a42c98597184e0bdc16b8c7d0c2201b442188230f3609dc70b80a91116214403880a190ba0fbc07c40718a96406c24483750a4e3b1411c88cf12b20a3a036c5971faa066c2c98597184e0b5c63e861100da1224255876104ea02e41b083bd07763e9451b406d984e0b5c0cd8e8906ce03da01fcc7d184e0b5c01b8593019a01b41b08819007e218a036cc27007a00dc2c987610b2e38b417b8f37019a0c5416b8c7d00da014440c886304ee02e41d883bd07762e2c68e8b8e80db00dc06685930336218a028ca5b14a60ebc1dc8a551a3a2962021c10d0076199201bc0430b32309c01b804305ee0b5c63e83ab0017014c40c886510c6002c4344037808600f46138c7d0c5616640388d2f203a1d841e48f430c9200dc74b8050806f31f461380430c5601c401e901d07923d0c0a4864905ee08e40e583d50b321d8424e83ab0c7600dc19c8ca3157e08a427b80350e621cd403686910ce62a7450f8d931551014661382f705ae3dbc0208c5d03fa0cfc72881e70632014c36b810a806f010c0388d2f0c56309c63e803d203a0f2456982f71e6e0e5c201823903960f3c1ea85990ec212741d582d7006200dc0288b3f1676105409640518142014402987d70fb21f3c00587d4806f309c17b803d00860eac2cc807118fa34bc315901d07aa0f241e7823903962b4c79b8397080600c43b08489093a0b5c01b80a100a2046444c889b113a002c44f40a1958628245628ac7006602fa028cf81027e28e45958a3b017e2ca201bcaaf166602ec59f8b1d167628fc59e8ab1087600dc19983490e222ce41b58d3f024e014437b4031893a18ec018808f80a6066c426403191aa) (ReplayFast.packedGroup 6 0x1352012c63900fe16640e48e11003332d40444015802a173c39c80150c16338c144827d0211005600c801505120a1c142827d000e009c2d284f91c0200940844027803200541448287050a09f4003848909f600947224019802a0a24143828504fa001c00c85270ba2273c013802b02120d5417c4019802a00641448287050a09f430580070a4e17444e78027005604244dd8fe107f626fa00ac289050e0124016807d0056158c1b88015019e169200ac049050e0a24016807d00560d3400a865a805b18e425a848900920a1c144802f00560d3426e82bb06e200b464185a4805f09f414480490032313c084402d850e0a1400385cf0ade3bc200cc019005a023404a8172805b0a1400c80130c72122430a8047020605d435b891100b5009e2e88097008e3bc2012c4891d8a19242948c57040500661438019202a009401385cf02ea1bac1a9865a804f009439c8174804b09f40678025050e0a2400c81090dd61692012c019202a0a24142860b000e173c7e085630ae2161c01283390d6e00f2012c60b0b9e006414485630ae240547e08587000e339c0c140198032173c7e08ce70cd5006600c80cf000e169400fc0b1015e3adc05185ea80333b6477440078032001c14485cb00461ce408440198b9601240238041003234bc293830708720fe439e4019800e0a1408180230092011c2e5860b0f86010400f81390452039c01d802d0032081401284fb0086320c15d82b9056e352c3c68c1d01e21da41d5854709f6010c0ba84bb00620132012c0070092011c2e5860b0f86010400f822900760064009802509f23dcc2de802707321672013cf0b07d5009600380490c16007c01d80191faa334c23a85cb0c2a16f432584b308fe2a4a00fc5cb1d95005631c848909f63ea464140079c620dd400384f909f63cf2003c01f0c72008c7188553002a00942a283750b96016424482050c2a001c0e490371fa6012401d804102063e9407382270b6e16ec0138c831a9600bc65a8038809b2c7459c8ab1147a2cf45998b3f02be08ec026403980b212247d28737004d00be02c84891f4a009c0ba85450a7612ec07283ab00a1009e042817505fa070c0008b4f166e290c5a98ab503a6104c4734025891218546fc8fd30206009a00fc0cf1c6215141ba859c802b38c42a2855306ea172c31c811b002a0c8c0174015823638c401c80e5075612242a880fd008a2b4c7d28cd30c7231dc22a8015003e008c2a985450a760dd402c84bb040a185401281750b5a091462e8d37016e036402a8f9b129a35fc028c05d00a200c6018820a80a32ac451e8b3b14ae2cfa01cc61509661b52017cd9505aa06040e440278b9637e479b8c7b13ea0422012c11b0512009424480591d66009c02884f91d7233e40ba8649039208a471880390a7600bc02ec7b91d222d0c029402f947e082a013c11b0512009c24486150c7200bc27d8de518ed00be00a801f004e046c24486150c72015417e8ca50e521604017405187ba18e408d805c808b046c31c804500a201761e48c7680ab046c14480250c7202743de405187ba0116013804514da35c46bd8615023618e463b80ff0a4e153424a82891881011600a849502360a2401386390c260114652872900fe0632022c613002a046c31c861f143611b4723403d9e520892019c5990715003e61382f7002200cc2c980e90b2e38b401b84bb18fa048c0078475070a2154105803d00ee0ccc7ea8301032207fc2798189055e015201ecc27002200cc2c98597006e12ec716800f08ea0e1463e8045083900ce008800f041600dc25d8c2718fa00cc2cc885508ea00f47ea83011036014443b403d98fa309c01b820b001e004401985990976215401e865d108611d4180888900a312ec0df8391176e0114600403d98fa00cc2cc881f001e004401b8c7d0cba210c4b4896700d640f2019cc2705ee014c63e80370416003c0088051006631f461382f7006e082c0078011028a00f2028cc7d184e0bdc01b820b001e004435c803d80a621dc43a803389763bec3a686dd0bfe09a2008c01115a600dc25d8c2700660cd47b3403380860044721848d006e12ec00780330b2e11d471680748067010c0088103184e0bdc627891300a22b4c0378c7d006e12ec29482d7020200cc7b281f9006a026c2af403380de010c0088e430206309c17b8c4f122631f40808e4b03e201bc02180111c86040c61382f7189e244c63e81011c961ce42468037097614a4091820b006600f4109807080a300440218e430b3200dc25d800f1c5a12340288fd48023010c7378c7d002201742cb82e680bb31f4008800f1a2e01b2008cc7d184e00dc007805d0b2e010c2c98073187a190474e8ee31ae214a430890250c1a3b1479c834d197e01bc10584bb024600443d040738086017400785930b2e3a747718c270c8231f417b86111ae2345c147902480bb309c65f864106c201bc0218c7d006e12ec294812304160bdc16b861100ba1e8439c8339066615ac6278f9702062bbc1b886691bc626e403980350daa099c7c1407380a6042c54a855e80df01bc021856d0e7101be613803709760bdc2e1806f15a601cc4c6877e80e7003c01b84bb00e611d403acfd51a4a2a4a039c037097601d41f58ad3006e12ec617406f984e0bdc70385c3009606e40c386410ea501462c983a5123d))) (q (q (ReplayFast.packedGroup 6 0x1ebc003800f0c86011c00180a7015602b425984b500ca1ac461c83a1010e00a439c8741003a1dcc037843102aa174c6d8809e803b02b405580a706621d0419e401180aa0b140184009806a2df2003c00f0c8632a4749834280070e2c00880030716166427d859300462cc471680071f0a3cdc23a87690095001e1c584fb000616642c985f309120e0c1bb856520760084720801d1bbd000e011838b09f600dc1af802b0716320c244863909f600cc00184dd057e0b04003864900d2149c01e804900760024017853b06ea00dc2948175008209b42cf869f0812019c01f8a3f0ed900fe02c80c100a2014a001c489000e00ac32480690a4e0e2c27d8c83007a0dd42948f3700761944001859f09f600dc0ba800707aa0e5c1368f6f01c6010c229403d8c72182c142801d0ca200fa019c38b09f600dc003863900b200cc13a8285132a018401e805280670124015838b190613ec2948639091200bc79b85550066135415f8736809300ac2948238807700ac294801280570e2c01584fb006e0d7a015c38b1e8613ec01b802b126200ec2fb8059071613ec0038639091214ec02e82950db21d2429f8f4306c2320c0388049003a0204041890f0b8901c639d856080770e2c27d8037007624c2024c0fd0092001c7d780dd06e20d4a01dc38b1e8601c41b0803a80e33d0c1b084fb006e001c02c87f11d16121a028c19d1c060142036c06d16f501be1a1801f01a60452036c3b51fa901ae2328fd4805b149401640698a4200b201ec03d1ea900ae024802a808702040214037897600da031c0d100c500ee01d8a4080c3008c0348661114a22d403088c480d3008c02980a5115a01860ce8cb30db21b4c3ac86ed04f202f202fc48b00590176142802e80b713f400740558b02162c0174051833a0a62027c925120a3614486404b95260fac7ea40459dde0e82021c0b71b863dd200bc8591cae216a001c017000500fe00b824c8067005c2be4031802e1c22017c0170c1d009600b8c18803f005c3254009802e0024178401d802e18e47d4860e8033005c6cc4015802a269200bc6110715005604280168017003c313803100161664654802f01be00543138019003e0b9c6fd83370039007e7f58eb70a0e02bc2f5400b801600542cf400b801e190c00a800f09fa009417384ff00460eac00c820b00a609a401e80c7001621fc443887710b63c6c427401d84160c0401e8079179d00562008627001e005437381c7004233d400e86550b260cd42cb858d1c9a3f5468b80471121007600a86e713bd00560078099001e189c00e80150e6e3d2c8298dfb066e03243218dfb0bd2035c00780190046165c2c985851faa22441c284fb003d0076313801d00663f7405881070b2e003c0b98ee30a0500ce2998fdc803b0cd42c985971faa003c7c78e4d1ba2189c3088019004602b40b8801d003e13ec02f820a803f26342748502803b008c01940198046006431784010a963db42f0865506420074056838b0c22003c2cb801f1dee00ce263874a803f2f1c4ae8060803b18bc2f08655066a0c84507854b080203144f14019803a00642ce401d801e189c018800f0c8600746fd8627066e0b8200ec00f0c2200642d380231d6e1cdc6fd82e7064a374419a8cf50b3e2ddc1f483dd075600742288c4b041604f401e81db000206d4102803f15b2007c03c822f03ae2a245478a87009e0d2c095401f94ee1dac56a401d801e1cdc6fd83250032167c27f8023016e05c408640198c26012c313801d1d6e31ac39b84510642006400f401d99d6012c00780450066012c6758627066e17942f18d87092605c400e85c70c26192c2f1800f0a8a171c309804309f60152021c627001e140c0128521094e007c126401d8b8e15140218627001e11d4675861312920074114863719b206bc75680510c86015427d8db3008e1e9a02ac52d0a5e140a028c4b1004635b2026c0230219007e011801e809700cc2d14047807a082a022c6430815010e78a89830ae1010630a8c3b037500f6011805300770b6c02c81a080733a042cf40318c862692017c643001d00b6438865d10d9009e19182f50b2e189c1ab85950a2500961918eb705ea024a00fc59b080500662e383fd18d5005e3138e04802b008c034802305c6189c16b80590046082c02982db0f0a24e2009c0131f59004627d801100462742003c0170c2a001c00a8025004e006431c84891876012c01181b8803338040238e310032008c7c5401989f2122467c811b0046042200bc0170032196a00bc017004a00642ce4017804e13e42448cf9023631d46978015000e18e430a8d97003e1bac6dd8bf71dba3b147828649002d007e0138007003d005e00b8202804f009400c85a4804b00cc01285cf206e00b408d8563004d00b600a8e31006611b401684b1129100b601980250b9e009e00c8e76804b00542604019804a173c00c84fb002a1224718807f0ad240dc0704025802a122430a8639003213ec0128ec5004e00ac6658c83002238fc2528ef31bc6387479183c909ba32d41888e310a760d8402c802d00a620a466086d91be60d7a016c36100b2198432e835f126629043f8402b808a0422013c4fb04e5009625b8018802f005c357401989f60054003863909123d0c7c28fa515a619241398c831c6208e42ad8f37040600947c585810032) (ReplayFast.packedGroup 4 0x9c00a82e70416042c13c80170022004c43f80c71039004e1c58007001e137c3934011800e008c427884d011e3672004c015067a011c09283190012001a006c02500320cf41a182450632001c66d80471b060494004c5830215001e0118052800b008c33380038716003c27f8003000a12c47cb801e80070e2c00784ff000e0e2c002800f0c86002427f800d00063cdc11c801309660e9402385950b3e01944a48011134603d2008c2cf071500261c5800f09fe0014004803908e900261c5800f09fe38b40238643000a00240018db300c900261c585291a260e2c002800f09fe3e5a002c0030b26165c31487af001e190c00380051f1e149c75886e9036a34241a0801b00be004407a40058042002c2cb8003008e003c3218007000a019461c802100c610c2002c021003a05cc0018005001e12c42cb85930f5e011c321800706c200bc7588025036a0024018806d14a100c6368806b0fe225440274009836a011c004402f801e165c2c987af008e190c68b8d7d005e2df402b820a805f165c1804021801e008425484b1003a165c0038643008e18a419e83431a26004456e821b00024054015c20b00530c0407d4021803a165c3d78007001e190c02380030c5201942c6857f06860cf412280211e6e3492010cc4f020e02da00ec5970b26)) (q (ReplayFast.packedGroup 3 0x21e2002c38b0002002c65e8e810c8a0cec32e80070216222c40281e911050006006800908ea011c1c58343001a00040048c21001e000c28187a3098e0192000c38b00120034001801108ea004c0238005070a3d3c2b58593039200ac000400580120d0c0238013001a11d419e824500ca001476f820b000211d401440138012282a008c33d06860914645800900060034008838506862ef466d8023008e0194022838b00060e140238065098e003a008c38b001a0024011800f1f3a0e2c2c9800d068600245de8cdb0046000c0238eef07460192004c009002201bc0aa40118716011c2cc859700b600340038003005a) (ReplayFast.packedGroup 1 0x443d8661000500060008350800720cc000c38b001e190c001804d07160004005833b0c8a3a0465e8005105221d43ff800703d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23699 : (runProg 6 (evenMask 217) (s23699,get4 s23699 0) p23699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h74 h76 h79 h84 h94 h111 h112 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u47 := (R u111 Z2401 111)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s23699 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4778 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1074,Z6410,Z1074,Z1074⟩,⟨Z1914,Z7823,Z1914,Z1914⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4890 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1270 121),Z6835,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2083,Z3378⟩,⟨⟨(R u74 Z483 74),Z5193,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1461,Z7218,Z1461,Z1461⟩,(R Z2289 u112 112),Z3644⟩,⟨⟨(R u65 Z840 65),Z5587,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,Z7535,Z1757,Z1757⟩,(R u116 Z2643 116),(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4809 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1123 u94 94),Z6751,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z1956,(R u57 Z3032 57)⟩,⟨⟨Z298,(R (R Z5039 u112 112) u120 120),Z298,Z298⟩,⟨(R u74 Z1328 74),Z6870,(R u74 Z1328 74),(R u74 Z1328 74)⟩,(R (R (R Z2159 u10 10) u46 46) u58 58),Z3449⟩,⟨⟨(R Z543 u76 76),Z5298,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u127 Z1583 127),Z7298,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u126 Z2380 126),Z3696⟩,⟨⟨Z887,Z5648,Z887,Z887⟩,⟨Z1813,Z7589,Z1813,Z1813⟩,(R u116 (R Z2716 u84 84) 116),Z4076⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4845 u12 12) u76 76),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u71 Z1158 71),Z6782,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u7 Z1990 7),(R u116 Z3106 116)⟩,⟨⟨(R u7 Z338 7),(R (R Z5099 u84 84) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1375,Z6947,Z1375,Z1375⟩,(R u111 Z2216 111),Z3517⟩,⟨⟨(R u74 Z679 74),(R Z5383 u112 112),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R Z1657 u128 128),Z7407,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u57 Z2518 57),Z3763⟩,⟨⟨Z938,(R (R Z5735 u112 112) u120 120),Z938,Z938⟩,⟨(R Z1839 u52 52),Z7648,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R Z2769 u125 125),(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4869 u12 12) u76 76) u112 112),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1201,Z6807,Z1201,Z1201⟩,Z2042,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u71 Z370 71),(R Z5142 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1403,Z7011,Z1403,Z1403⟩,Z2243,Z3574⟩,⟨⟨(R u7 Z722 7),(R Z5447 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z7491,Z1712,Z1712⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3824⟩,⟨⟨Z987,(R (R Z5820 u112 112) u120 120),Z987,Z987⟩,⟨(R u116 Z1860 116),Z7742,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u127 Z2862 127),(R (R (R Z4754 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4793 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1079,Z6717,Z1079,Z1079⟩,Z1922,(R u121 Z2961 121)⟩,⟨⟨Z269,(R (R (R Z4895 u12 12) u76 76) u120 120),Z269,Z269⟩,⟨(R u121 Z1277 121),Z6842,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2112 121),Z3385⟩,⟨⟨(R (R u74 Z487 74) u76 76),Z5216,(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨Z1484,Z7222,Z1484,Z1484⟩,(R (R Z2294 u76 76) u112 112),Z3653⟩,⟨⟨(R u65 Z849 65),(R Z5605 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,Z7547,Z1761,Z1761⟩,(R u116 Z2647 116),(R (R Z4000 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4819 u12 12) u76 76) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1128 u94 94),Z6755,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z1963,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z319 71),(R Z5062 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1349,Z6903,Z1349,Z1349⟩,Z2164,Z3472⟩,⟨⟨Z609,Z5308,Z609,Z609⟩,⟨(R u127 Z1594 127),Z7314,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u126 Z2393 126),Z3712⟩,⟨⟨Z899,(R Z5660 u120 120),Z899,Z899⟩,⟨Z1817,Z7593,Z1817,Z1817⟩,Z2735,Z4423⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4850 u12 12) u76 76),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u71 Z1167 71),Z6788,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u71 Z2010 71),(R u126 Z3207 126)⟩,⟨⟨(R u7 Z342 7),(R (R Z5112 u84 84) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1386,Z6955,Z1386,Z1386⟩,(R u111 Z2222 111),Z3531⟩,⟨⟨(R u74 Z685 74),(R Z5397 u112 112),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R u1 Z1666 1),Z7417,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2542 121),Z3780⟩,⟨⟨(R Z966 u84 84),(R Z5754 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1847 116),Z7678,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u126 Z2806 126),(R Z4699 u120 120)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4873 u12 12) u76 76) u120 120),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1222,Z6812,Z1222,Z1222⟩,Z2053,Z3339⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5151 u84 84),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1412,Z7027,Z1412,Z1412⟩,Z2248,Z3582⟩,⟨⟨(R Z779 u12 12),(R Z5470 u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1729,Z7496,Z1729,Z1729⟩,Z2596,Z3833⟩,⟨⟨Z1032,(R Z5835 u120 120),Z1032,Z1032⟩,⟨(R u116 Z1864 116),Z7753,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u127 Z2869 127),(R (R (R (R Z4761 u12 12) u76 76) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4800 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1103,Z6723,Z1103,Z1103⟩,Z1928,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z288,(R Z4917 u84 84),Z288,Z288⟩,⟨Z1288,Z6852,Z1288,Z1288⟩,(R u121 Z2121 121),Z3422⟩,⟨⟨(R u74 Z491 74),(R Z5251 u112 112),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7252,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2320 u46 46) u61 61),Z3665⟩,⟨⟨(R u65 Z856 65),(R Z5632 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,Z7563,Z1773,Z1773⟩,Z2665,(R (R (R Z4022 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4832 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1137 7),Z6759,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z1972,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u71 Z326 71),(R (R Z5070 u84 84) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1361,Z6932,Z1361,Z1361⟩,Z2173,Z3495⟩,⟨⟨Z632,(R Z5345 u112 112),Z632,Z632⟩,⟨Z1623,Z7324,Z1623,Z1623⟩,(R u127 (R u111 Z2441 111) 127),Z3725⟩,⟨⟨Z910,Z5678,Z910,Z910⟩,⟨Z1822,Z7608,Z1822,Z1822⟩,(R (R Z2744 u54 54) u61 61),Z4484⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4856 u12 12) u76 76) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1174 71),Z6796,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u111 (R u71 Z2018 71) 111),(R u127 (R u111 Z3256 111) 127)⟩,⟨⟨(R u71 Z362 71),(R Z5125 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1391,Z6977,Z1391,Z1391⟩,(R u111 Z2226 111),Z3550⟩,⟨⟨Z693,(R Z5405 u120 120),Z693,Z693⟩,⟨(R u65 Z1694 65),Z7446,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2550 121),Z3789⟩,⟨⟨Z972,(R Z5786 u120 120),Z972,Z972⟩,⟨(R u116 Z1852 116),Z7693,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u126 Z2818 126),(R (R Z4739 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4880 u12 12) u76 76) u120 120),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6818,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2057,Z3353⟩,⟨⟨(R u65 Z424 65),(R Z5170 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1421,Z7189,Z1421,Z1421⟩,Z2256,Z3595⟩,⟨⟨Z798,(R (R Z5491 u112 112) u120 120),Z798,Z798⟩,⟨Z1740,Z7508,Z1740,Z1740⟩,Z2611,Z3854⟩,⟨⟨Z1054,(R (R Z5844 u112 112) u120 120),Z1054,Z1054⟩,⟨Z1893,Z7765,Z1893,Z1893⟩,(R u57 Z2939 57),(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4804 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,Z6727,Z1114,Z1114⟩,Z1951,Z3018⟩,⟨⟨Z293,Z4955,Z293,Z293⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),Z6859,(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,(R u121 Z2128 121),Z3441⟩,⟨⟨(R Z518 u12 12),Z5290,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1553,Z7273,Z1553,Z1553⟩,(R u111 Z2334 111),Z3689⟩,⟨⟨Z877,(R Z5636 u112 112),Z877,Z877⟩,⟨Z1799,Z7581,Z1799,Z1799⟩,(R u116 Z2706 116),(R (R (R Z4038 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4839 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1145 7),Z6765,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z1976,(R u121 Z3060 121)⟩,⟨⟨Z334,(R (R Z5085 u84 84) u120 120),Z334,Z334⟩,⟨Z1369,Z6939,Z1369,Z1369⟩,Z2183,Z3503⟩,⟨⟨(R Z649 u79 79),(R Z5360 u120 120),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1649,Z7402,Z1649,Z1649⟩,(R u64 Z2474 64),Z3737⟩,⟨⟨(R Z914 u84 84),(R Z5691 u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1829,Z7626,Z1829,Z1829⟩,Z2761,(R Z4564 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4862 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1193,Z6801,Z1193,Z1193⟩,(R u111 (R u71 Z2023 71) 111),(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u71 Z366 71),(R Z5132 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1395,Z6993,Z1395,Z1395⟩,(R u111 Z2233 111),Z3568⟩,⟨⟨(R u7 Z710 7),(R Z5436 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),Z7463,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3806⟩,⟨⟨Z978,(R Z5798 u112 112),Z978,Z978⟩,⟨(R u116 Z1856 116),Z7713,(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2831,(R (R (R Z4748 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4885 u12 12) u76 76) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1242 57),Z6831,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2079 u120 120),Z3372⟩,⟨⟨(R u65 Z431 65),(R (R Z5176 u84 84) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1441 u76 76) u84 84),Z7211,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,Z2270,Z3633⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u112 112),(R Z5525 u112 112),(R (R (R Z809 u76 76) u79 79) u112 112),(R (R (R Z809 u76 76) u79 79) u112 112)⟩,⟨Z1749,Z7518,Z1749,Z1749⟩,(R Z2635 u52 52),Z3866⟩,⟨⟨Z1067,(R (R Z5850 u112 112) u120 120),Z1067,Z1067⟩,⟨Z1900,Z7799,Z1900,Z1900⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4771 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4780 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1075,Z6714,Z1075,Z1075⟩,⟨Z1919,Z7833,Z1919,Z1919⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4891 u12 12) u76 76) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1271 121),Z6838,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u57 Z2086 57),Z3380⟩,⟨⟨(R u74 Z484 74),(R Z5201 u112 112),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7219,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2290 u76 76) u112 112),Z3645⟩,⟨⟨(R u65 Z843 65),(R Z5591 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,Z7539,Z1758,Z1758⟩,(R u116 Z2644 116),(R (R Z3988 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4810 u12 12) u76 76) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1124 u94 94),Z6752,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z1957,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z315 7),(R Z5058 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1336 u94 94),Z6874,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R (R (R Z2161 u10 10) u46 46) u58 58),Z3469⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z5299,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u127 Z1586 127),Z7307,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u126 Z2382 126),Z3707⟩,⟨⟨Z888,(R Z5650 u120 120),Z888,Z888⟩,⟨Z1814,Z7590,Z1814,Z1814⟩,(R (R u116 (R Z2717 u84 84) 116) u120 120),Z4208⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4846 u12 12) u76 76) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1161 71),Z6783,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u7 Z1993 7),(R u116 Z3117 116)⟩,⟨⟨(R u7 Z339 7),(R Z5100 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1376,Z6951,Z1376,Z1376⟩,Z2217,Z3519⟩,⟨⟨Z680,(R Z5387 u120 120),Z680,Z680⟩,⟨(R (R Z1658 u94 94) u128 128),Z7412,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u121 Z2535 121),Z3775⟩,⟨⟨Z940,(R Z5736 u112 112),Z940,Z940⟩,⟨(R Z1844 u52 52),Z7660,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R Z2770 u125 125),(R (R Z4662 u112 112) u120 120)⟩⟩,⟨⟨⟨Z164,(R (R Z4870 u12 12) u76 76),Z164,Z164⟩,⟨Z1203,Z6808,Z1203,Z1203⟩,Z2044,Z3326⟩,⟨⟨Z386,(R Z5144 u84 84),Z386,Z386⟩,⟨Z1405,Z7012,Z1405,Z1405⟩,Z2244,Z3577⟩,⟨⟨Z758,(R Z5451 u120 120),Z758,Z758⟩,⟨Z1723,Z7493,Z1723,Z1723⟩,(R u116 Z2587 116),Z3827⟩,⟨⟨(R Z992 u52 52),(R Z5821 u112 112),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u116 Z1861 116),Z7743,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u127 Z2865 127),(R (R (R Z4755 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4795 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1082,Z6718,Z1082,Z1082⟩,Z1923,(R u121 Z2962 121)⟩,⟨⟨Z270,(R (R (R Z4898 u12 12) u76 76) u120 120),Z270,Z270⟩,⟨(R u121 Z1279 121),Z6843,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2115 121),Z3386⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z5220,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1485,Z7226,Z1485,Z1485⟩,Z2295,Z3658⟩,⟨⟨(R u65 Z851 65),(R Z5614 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1762,Z7548,Z1762,Z1762⟩,(R u116 Z2648 116),(R (R Z4004 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4823 u12 12) u76 76) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,Z6756,Z1129,Z1129⟩,Z1966,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z321 71),(R Z5063 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1351,Z6909,Z1351,Z1351⟩,(R u74 Z2166 74),Z3475⟩,⟨⟨Z620,(R Z5320 u112 112),Z620,Z620⟩,⟨(R Z1600 u79 79),Z7315,(R Z1600 u79 79),(R Z1600 u79 79)⟩,(R u126 Z2394 126),Z3713⟩,⟨⟨Z907,(R Z5665 u112 112),Z907,Z907⟩,⟨Z1818,Z7596,Z1818,Z1818⟩,(R (R Z2740 u54 54) u61 61),Z4425⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4852 u12 12) u76 76) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1169 71),Z6793,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u111 (R u71 Z2012 71) 111),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z343 7),(R (R Z5120 u84 84) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1388,Z6961,Z1388,Z1388⟩,Z2223,Z3534⟩,⟨⟨Z687,(R Z5398 u112 112),Z687,Z687⟩,⟨(R u1 Z1672 1),Z7418,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2544 121),Z3782⟩,⟨⟨(R Z967 u84 84),(R Z5758 u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1848,Z7689,Z1848,Z1848⟩,(R u126 Z2807 126),(R (R (R Z4733 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4874 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1229 u84 84),Z6813,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2054,Z3341⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z5154 u84 84) u120 120),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R Z1415 u12 12),Z7173,(R Z1415 u12 12),(R Z1415 u12 12)⟩,Z2250,Z3585⟩,⟨⟨(R Z780 u12 12),(R Z5474 u112 112),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1734,Z7497,Z1734,Z1734⟩,(R u116 Z2598 116),Z3837⟩,⟨⟨Z1044,(R (R Z5840 u112 112) u120 120),Z1044,Z1044⟩,⟨Z1866,Z7754,Z1866,Z1866⟩,(R Z2874 u120 120),(R (R (R Z4762 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4801 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1106,Z6724,Z1106,Z1106⟩,Z1931,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z289,(R (R Z4918 u84 84) u120 120),Z289,Z289⟩,⟨(R (R Z1310 u30 30) u58 58),Z6856,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R u121 Z2123 121),Z3425⟩,⟨⟨(R (R u74 Z492 74) u76 76),Z5264,(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7265,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u111 Z2323 111),Z3668⟩,⟨⟨Z859,(R Z5633 u112 112),Z859,Z859⟩,⟨Z1787,Z7568,Z1787,Z1787⟩,(R u116 Z2694 116),(R (R (R Z4024 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4835 u12 12) u76 76) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1139 7),Z6760,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z1973,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u71 Z329 71),(R Z5071 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1363,Z6933,Z1363,Z1363⟩,(R u74 Z2175 74),Z3496⟩,⟨⟨Z635,(R Z5349 u120 120),Z635,Z635⟩,⟨Z1637,Z7398,Z1637,Z1637⟩,(R u127 (R u111 Z2444 111) 127),Z3727⟩,⟨⟨(R Z911 u84 84),(R Z5688 u112 112),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1823,Z7613,Z1823,Z1823⟩,Z2748,Z4492⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4857 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1175 71),Z6798,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u71 Z2019 71),(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨(R u71 Z363 71),(R Z5127 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1392,Z6978,Z1392,Z1392⟩,(R u111 Z2228 111),Z3563⟩,⟨⟨(R u74 Z696 74),(R Z5409 u120 120),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R u65 Z1695 65),Z7447,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2551 121),Z3792⟩,⟨⟨Z973,(R Z5789 u112 112),Z973,Z973⟩,⟨Z1853,Z7705,Z1853,Z1853⟩,(R Z2821 u120 120),(R (R (R Z4744 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4881 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6824,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2069,Z3355⟩,⟨⟨(R u65 Z427 65),(R (R Z5172 u84 84) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1424,Z7193,Z1424,Z1424⟩,Z2259,Z3613⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R Z5492 u112 112),(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1743,Z7512,Z1743,Z1743⟩,Z2613,Z3858⟩,⟨⟨Z1056,(R Z5845 u112 112),Z1056,Z1056⟩,⟨Z1894,Z7772,Z1894,Z1894⟩,(R u57 Z2940 57),(R (R (R Z4766 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4806 u12 12) u76 76) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1115,Z6748,Z1115,Z1115⟩,Z1952,(R u57 Z3020 57)⟩,⟨⟨Z294,Z5006,Z294,Z294⟩,⟨Z1316,Z6864,Z1316,Z1316⟩,Z2131,Z3443⟩,⟨⟨Z535,(R Z5292 u112 112),Z535,Z535⟩,⟨Z1558,Z7283,Z1558,Z1558⟩,(R u111 Z2336 111),Z3690⟩,⟨⟨Z879,(R Z5640 u120 120),Z879,Z879⟩,⟨Z1803,Z7583,Z1803,Z1803⟩,(R (R u116 Z2713 116) u120 120),(R (R (R Z4040 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4840 u12 12) u76 76),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u7 Z1146 7),Z6771,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u7 Z1981 7),Z3071⟩,⟨⟨(R u7 Z335 7),(R Z5088 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1370,Z6940,Z1370,Z1370⟩,Z2189,Z3509⟩,⟨⟨(R Z651 u79 79),(R Z5366 u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1654 u94 94) u128 128),Z7403,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2507,Z3738⟩,⟨⟨Z915,(R Z5699 u120 120),Z915,Z915⟩,⟨Z1831,Z7639,Z1831,Z1831⟩,Z2764,Z4584⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4863 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1195,Z6802,Z1195,Z1195⟩,Z2030,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u71 Z367 71),(R (R Z5135 u84 84) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1396,Z6995,Z1396,Z1396⟩,(R u111 Z2234 111),Z3569⟩,⟨⟨(R u7 Z713 7),(R Z5440 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),Z7469,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3808⟩,⟨⟨Z981,(R (R Z5799 u112 112) u120 120),Z981,Z981⟩,⟨Z1857,Z7714,Z1857,Z1857⟩,Z2848,(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R (R Z4886 u12 12) u76 76) u112 112) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1248 57),Z6832,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2080 u112 112) u120 120),Z3373⟩,⟨⟨(R u74 Z472 74),(R (R Z5180 u84 84) u120 120),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R (R Z1444 u76 76) u84 84),Z7215,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,Z2271,Z3635⟩,⟨⟨(R u1 Z814 1),(R (R Z5569 u112 112) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1750,Z7524,Z1750,Z1750⟩,(R Z2637 u52 52),Z3868⟩,⟨⟨Z1070,(R Z5860 u120 120),Z1070,Z1070⟩,⟨Z1902,Z7803,Z1902,Z1902⟩,(R u121 Z2949 121),(R (R Z4772 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4781 u12 12) u76 76) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,Z6715,Z1076,Z1076⟩,⟨Z1920,Z7845,Z1920,Z1920⟩,(R u121 Z2956 121)⟩,⟨⟨Z267,(R (R Z4892 u12 12) u76 76),Z267,Z267⟩,⟨(R u121 Z1274 121),Z6840,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u57 Z2089 57),Z3382⟩,⟨⟨(R u74 Z485 74),(R Z5205 u120 120),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7220,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2291 u76 76) u112 112),Z3647⟩,⟨⟨(R u65 Z845 65),(R Z5595 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1759,Z7541,Z1759,Z1759⟩,(R u116 Z2645 116),(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4811 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1126 u94 94),Z6753,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z1961,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z317 7),(R Z5060 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1344,Z6877,Z1344,Z1344⟩,(R (R (R Z2162 u10 10) u46 46) u58 58),Z3470⟩,⟨⟨Z599,(R Z5300 u120 120),Z599,Z599⟩,⟨(R u127 Z1588 127),Z7309,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u126 Z2384 126),Z3708⟩,⟨⟨Z895,(R Z5656 u112 112),Z895,Z895⟩,⟨Z1815,Z7591,Z1815,Z1815⟩,(R (R u116 (R Z2718 u84 84) 116) u120 120),Z4376⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4847 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1163 71),Z6785,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u7 Z1996 7),(R Z3120 u128 128)⟩,⟨⟨(R u7 Z340 7),(R Z5102 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1378,Z6953,Z1378,Z1378⟩,Z2219,Z3524⟩,⟨⟨Z682,Z5388,Z682,Z682⟩,⟨Z1659,Z7413,Z1659,Z1659⟩,(R u121 Z2538 121),Z3776⟩,⟨⟨Z958,(R Z5744 u120 120),Z958,Z958⟩,⟨Z1845,Z7662,Z1845,Z1845⟩,(R Z2771 u125 125),(R (R Z4664 u112 112) u120 120)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4871 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1206,Z6810,Z1206,Z1206⟩,Z2047,Z3328⟩,⟨⟨Z387,(R (R Z5145 u84 84) u120 120),Z387,Z387⟩,⟨Z1407,Z7017,Z1407,Z1407⟩,Z2245,Z3579⟩,⟨⟨Z761,(R Z5457 u112 112),Z761,Z761⟩,⟨Z1724,Z7494,Z1724,Z1724⟩,(R u116 Z2589 116),Z3829⟩,⟨⟨(R Z996 u52 52),Z5830,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1862,Z7744,Z1862,Z1862⟩,(R u127 Z2866 127),(R (R (R Z4756 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4796 u12 12) u76 76) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1088,Z6719,Z1088,Z1088⟩,Z1924,(R u121 Z2963 121)⟩,⟨⟨Z285,(R (R Z4899 u12 12) u76 76),Z285,Z285⟩,⟨(R u121 Z1280 121),Z6844,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2117 121),Z3388⟩,⟨⟨(R (R u74 Z489 74) u76 76),(R Z5232 u120 120),(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨Z1487,Z7249,Z1487,Z1487⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),Z3661⟩,⟨⟨(R u65 Z853 65),(R Z5622 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1764,Z7553,Z1764,Z1764⟩,(R u116 Z2649 116),(R (R Z4008 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4826 u12 12) u76 76),Z35,Z35⟩,⟨(R u7 Z1132 7),Z6757,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z1969,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z322 71),(R (R Z5066 u84 84) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1355,Z6920,Z1355,Z1355⟩,Z2167,Z3489⟩,⟨⟨Z621,Z5321,Z621,Z621⟩,⟨Z1606,Z7316,Z1606,Z1606⟩,(R Z2396 u112 112),Z3716⟩,⟨⟨Z908,(R Z5673 u112 112),Z908,Z908⟩,⟨Z1819,Z7605,Z1819,Z1819⟩,(R (R Z2741 u54 54) u61 61),Z4472⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4853 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1171 71),Z6794,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u71 Z2013 71),(R u127 (R u111 Z3254 111) 127)⟩,⟨⟨(R u7 Z344 7),(R Z5121 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1389,Z6974,Z1389,Z1389⟩,Z2224,Z3546⟩,⟨⟨(R u74 Z689 74),(R (R Z5400 u112 112) u120 120),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u65 Z1689 65),Z7434,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2547 121),Z3783⟩,⟨⟨(R Z968 u84 84),(R (R Z5771 u112 112) u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1849,Z7690,Z1849,Z1849⟩,(R u126 Z2815 126),(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4876 u12 12) u76 76) u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6814,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2055,Z3351⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z5162 u84 84) u120 120),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1416,Z7175,Z1416,Z1416⟩,Z2253,Z3589⟩,⟨⟨Z782,(R Z5478 u120 120),Z782,Z782⟩,⟨Z1735,Z7500,Z1735,Z1735⟩,(R u116 Z2599 116),Z3840⟩,⟨⟨Z1046,(R Z5841 u112 112),Z1046,Z1046⟩,⟨Z1871,Z7759,Z1871,Z1871⟩,Z2888,(R (R (R Z4763 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4802 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,Z6725,Z1108,Z1108⟩,Z1937,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z290,Z4940,Z290,Z290⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),Z6857,(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,(R u121 Z2125 121),Z3427⟩,⟨⟨(R Z514 u12 12),(R Z5278 u112 112),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7267,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u111 Z2325 111),Z3670⟩,⟨⟨Z864,(R Z5634 u112 112),Z864,Z864⟩,⟨Z1788,Z7573,Z1788,Z1788⟩,(R u116 Z2695 116),(R (R Z4028 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4836 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1141 7),Z6763,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z1974,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z332 71),(R Z5075 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1365,Z6936,Z1365,Z1365⟩,(R u74 Z2177 74),Z3498⟩,⟨⟨(R Z646 u79 79),Z5350,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1638,Z7400,Z1638,Z1638⟩,(R (R u111 (R Z2449 u79 79) 111) u112 112),Z3729⟩,⟨⟨(R Z912 u84 84),(R Z5689 u112 112),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1825,Z7614,Z1825,Z1825⟩,Z2757,Z4500⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4859 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1182,Z6799,Z1182,Z1182⟩,(R u111 (R u71 Z2021 71) 111),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z364 71),(R Z5128 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1393,Z6982,Z1393,Z1393⟩,Z2230,Z3564⟩,⟨⟨(R Z702 u94 94),(R Z5415 u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1698 65),Z7448,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2556,Z3801⟩,⟨⟨Z975,(R Z5796 u112 112),Z975,Z975⟩,⟨(R u116 Z1854 116),Z7707,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2825,(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4883 u12 12) u76 76) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,Z6825,Z1235,Z1235⟩,(R (R Z2077 u112 112) u120 120),Z3357⟩,⟨⟨(R u65 Z428 65),(R (R Z5174 u84 84) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1427,Z7202,Z1427,Z1427⟩,(R Z2264 u12 12),Z3620⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u112 112),(R Z5506 u120 120),(R (R (R Z807 u76 76) u79 79) u112 112),(R (R (R Z807 u76 76) u79 79) u112 112)⟩,⟨Z1744,Z7515,Z1744,Z1744⟩,Z2632,Z3859⟩,⟨⟨Z1058,(R (R Z5847 u112 112) u120 120),Z1058,Z1058⟩,⟨Z1898,Z7787,Z1898,Z1898⟩,(R u57 Z2945 57),(R (R Z4768 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4807 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1118,Z6749,Z1118,Z1118⟩,Z1953,(R u57 Z3021 57)⟩,⟨⟨Z295,Z5007,Z295,Z295⟩,⟨(R u74 Z1317 74),Z6865,(R u74 Z1317 74),(R u74 Z1317 74)⟩,Z2136,Z3446⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z5295 u112 112) u120 120),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1580,Z7293,Z1580,Z1580⟩,Z2339,Z3691⟩,⟨⟨Z882,(R Z5644 u120 120),Z882,Z882⟩,⟨Z1805,Z7584,Z1805,Z1805⟩,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4842 u12 12) u76 76) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1148 7),Z6779,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u7 Z1984 7),(R (R Z3095 u52 52) u58 58)⟩,⟨⟨(R u7 Z336 7),(R Z5089 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1372,Z6941,Z1372,Z1372⟩,Z2198,Z3512⟩,⟨⟨Z652,(R Z5370 u120 120),Z652,Z652⟩,⟨(R (R Z1655 u94 94) u128 128),Z7405,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u57 Z2509 57),Z3739⟩,⟨⟨(R Z916 u84 84),(R Z5702 u120 120),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1833,Z7645,Z1833,Z1833⟩,(R Z2766 u125 125),(R Z4596 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4865 u12 12) u76 76) u120 120),Z141,Z141⟩,⟨Z1197,Z6805,Z1197,Z1197⟩,Z2038,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u71 Z368 71),(R Z5138 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1398,Z6996,Z1398,Z1398⟩,Z2239,Z3570⟩,⟨⟨(R u7 Z716 7),Z5441,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z7489,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2584 u52 52) u58 58),Z3818⟩,⟨⟨Z982,(R Z5800 u112 112),Z982,Z982⟩,⟨(R u116 Z1858 116),Z7723,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R Z2849 u63 63),(R (R (R Z4751 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4887 u12 12) u76 76) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1265 121),Z6833,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2081 u112 112) u120 120),Z3375⟩,⟨⟨(R u74 Z473 74),(R Z5183 u84 84),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R (R Z1446 u76 76) u84 84),Z7216,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,Z2276,Z3641⟩,⟨⟨(R u1 Z817 1),(R Z5570 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1752,Z7526,Z1752,Z1752⟩,(R u116 Z2640 116),Z3875⟩,⟨⟨Z1072,(R Z5866 u120 120),Z1072,Z1072⟩,⟨Z1903,Z7804,Z1903,Z1903⟩,(R u121 Z2951 121),(R (R Z4775 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4792 u12 12) u76 76) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1077,Z6716,Z1077,Z1077⟩,Z1921,(R u121 Z2957 121)⟩,⟨⟨Z268,(R (R Z4894 u12 12) u76 76),Z268,Z268⟩,⟨(R u121 Z1276 121),Z6841,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u57 Z2095 57),Z3384⟩,⟨⟨(R u74 Z486 74),Z5206,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7221,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R Z2293 u76 76) u112 112),Z3651⟩,⟨⟨(R u65 Z847 65),(R Z5601 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1760,Z7542,Z1760,Z1760⟩,(R u116 Z2646 116),(R (R Z3997 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4817 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1127 u94 94),Z6754,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z1962,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u71 Z318 71),(R Z5061 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1347,Z6880,Z1347,Z1347⟩,Z2163,Z3471⟩,⟨⟨Z603,(R Z5304 u120 120),Z603,Z603⟩,⟨(R u127 Z1592 127),Z7312,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u126 Z2391 126),Z3710⟩,⟨⟨Z897,Z5658,Z897,Z897⟩,⟨Z1816,Z7592,Z1816,Z1816⟩,Z2719,Z4408⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4849 u12 12) u76 76),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u71 Z1165 71),Z6786,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u71 Z2007 71),(R u126 Z3204 126)⟩,⟨⟨(R u7 Z341 7),(R Z5110 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1379,Z6954,Z1379,Z1379⟩,(R u111 Z2220 111),Z3530⟩,⟨⟨(R u74 Z683 74),Z5395,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u1 Z1663 1),Z7415,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2541 121),Z3778⟩,⟨⟨(R Z964 u84 84),(R Z5750 u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1846,Z7668,Z1846,Z1846⟩,(R u126 Z2803 126),(R Z4668 u112 112)⟩⟩,⟨⟨⟨Z180,(R (R Z4872 u12 12) u76 76),Z180,Z180⟩,⟨Z1210,Z6811,Z1210,Z1210⟩,Z2052,Z3335⟩,⟨⟨(R u1 Z398 1),(R Z5146 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1409,Z7023,Z1409,Z1409⟩,Z2247,Z3581⟩,⟨⟨Z774,(R Z5461 u120 120),Z774,Z774⟩,⟨Z1726,Z7495,Z1726,Z1726⟩,(R u116 Z2590 116),Z3830⟩,⟨⟨Z1023,Z5833,Z1023,Z1023⟩,⟨(R u116 Z1863 116),Z7749,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u127 Z2868 127),(R (R (R Z4759 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4797 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6720,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z1925,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z287,(R (R (R Z4901 u12 12) u76 76) u120 120),Z287,Z287⟩,⟨Z1282,Z6847,Z1282,Z1282⟩,(R u121 Z2119 121),Z3390⟩,⟨⟨(R (R u74 Z490 74) u76 76),Z5245,(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨Z1490,Z7250,Z1490,Z1490⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3663⟩,⟨⟨(R u65 Z854 65),(R Z5629 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z7557,Z1765,Z1765⟩,Z2655,(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4831 u12 12) u76 76) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1135 7),Z6758,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z1971,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u71 Z325 71),(R Z5069 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1358,Z6926,Z1358,Z1358⟩,(R u74 Z2171 74),Z3493⟩,⟨⟨Z631,(R Z5324 u120 120),Z631,Z631⟩,⟨Z1614,Z7322,Z1614,Z1614⟩,(R u127 (R u111 Z2439 111) 127),Z3722⟩,⟨⟨Z909,(R Z5677 u120 120),Z909,Z909⟩,⟨Z1820,Z7607,Z1820,Z1820⟩,(R (R Z2743 u54 54) u61 61),Z4476⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4854 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1172 71),Z6795,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u71 Z2016 71),(R u127 Z3255 127)⟩,⟨⟨(R u71 Z361 71),(R (R Z5124 u84 84) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1390,Z6976,Z1390,Z1390⟩,Z2225,Z3547⟩,⟨⟨(R u74 Z691 74),(R Z5401 u112 112),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R u65 Z1692 65),Z7445,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2548 121),Z3784⟩,⟨⟨Z971,(R Z5772 u112 112),Z971,Z971⟩,⟨(R u116 Z1850 116),Z7692,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u126 Z2816 126),(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4877 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6817,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2056,Z3352⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z5169 u84 84) u120 120),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R Z1420 u12 12),Z7179,(R Z1420 u12 12),(R Z1420 u12 12)⟩,Z2254,Z3594⟩,⟨⟨(R Z783 u12 12),(R Z5490 u112 112),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1737,Z7507,Z1737,Z1737⟩,(R u116 Z2602 116),Z3841⟩,⟨⟨Z1053,(R Z5843 u112 112),Z1053,Z1053⟩,⟨Z1879,Z7762,Z1879,Z1879⟩,(R (R Z2901 u52 52) u54 54),(R (R (R Z4764 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4803 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1109,Z6726,Z1109,Z1109⟩,(R (R Z1945 u46 46) u54 54),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z292,Z4941,Z292,Z292⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),Z6858,(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,(R u121 Z2126 121),Z3430⟩,⟨⟨(R Z515 u12 12),Z5283,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7268,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u111 Z2332 111),Z3675⟩,⟨⟨Z875,(R (R Z5635 u112 112) u120 120),Z875,Z875⟩,⟨Z1796,Z7578,Z1796,Z1796⟩,(R u116 Z2700 116),(R (R Z4036 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4838 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1143 7),Z6764,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z1975,(R u121 Z3059 121)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z5081 u84 84) u112 112),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1368,Z6938,Z1368,Z1368⟩,(R u74 Z2180 74),Z3501⟩,⟨⟨(R Z647 u79 79),(R Z5356 u112 112),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1640,Z7401,Z1640,Z1640⟩,Z2472,Z3733⟩,⟨⟨(R Z913 u84 84),(R (R Z5690 u112 112) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1827,Z7623,Z1827,Z1827⟩,Z2758,Z4556⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4861 u12 12) u76 76) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1191,Z6800,Z1191,Z1191⟩,(R u71 Z2022 71),(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u71 Z365 71),(R (R Z5131 u84 84) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1394,Z6988,Z1394,Z1394⟩,(R u111 Z2232 111),Z3566⟩,⟨⟨(R u7 Z707 7),(R Z5428 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),Z7461,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2560,Z3805⟩,⟨⟨Z976,(R Z5797 u112 112),Z976,Z976⟩,⟨Z1855,Z7708,Z1855,Z1855⟩,Z2826,(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4884 u12 12) u76 76) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),Z6829,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2078 u112 112),Z3359⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5175 u84 84) u112 112) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1433,Z7204,Z1433,Z1433⟩,(R Z2266 u12 12),Z3632⟩,⟨⟨(R (R Z808 u79 79) u112 112),(R Z5514 u112 112),(R (R Z808 u79 79) u112 112),(R (R Z808 u79 79) u112 112)⟩,⟨Z1746,Z7517,Z1746,Z1746⟩,(R Z2634 u52 52),Z3861⟩,⟨⟨Z1060,(R Z5848 u112 112),Z1060,Z1060⟩,⟨Z1899,Z7798,Z1899,Z1899⟩,(R u57 Z2946 57),(R (R Z4769 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4808 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1121,Z6750,Z1121,Z1121⟩,Z1955,(R u57 Z3022 57)⟩,⟨⟨Z296,(R Z5009 u120 120),Z296,Z296⟩,⟨(R u74 Z1322 74),Z6869,(R u74 Z1322 74),(R u74 Z1322 74)⟩,(R (R Z2157 u46 46) u58 58),Z3447⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z5296 u112 112),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1581,Z7294,Z1581,Z1581⟩,(R Z2346 u125 125),Z3694⟩,⟨⟨Z885,(R Z5647 u120 120),Z885,Z885⟩,⟨Z1808,Z7588,Z1808,Z1808⟩,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4843 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1149 7),Z6780,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u7 Z1987 7),(R u116 Z3105 116)⟩,⟨⟨(R u7 Z337 7),(R (R Z5095 u84 84) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1373,Z6946,Z1373,Z1373⟩,(R Z2210 u47 47),Z3515⟩,⟨⟨Z654,(R Z5375 u112 112),Z654,Z654⟩,⟨(R (R Z1656 u94 94) u128 128),Z7406,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u57 Z2512 57),Z3756⟩,⟨⟨Z926,(R Z5733 u112 112),Z926,Z926⟩,⟨Z1836,Z7647,Z1836,Z1836⟩,(R Z2767 u125 125),Z4616⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4866 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1200,Z6806,Z1200,Z1200⟩,Z2041,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u71 Z369 71),(R (R Z5141 u84 84) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1399,Z6997,Z1399,Z1399⟩,Z2242,Z3572⟩,⟨⟨(R u7 Z719 7),Z5443,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,Z7490,Z1706,Z1706⟩,(R (R Z2585 u54 54) u58 58),Z3823⟩,⟨⟨Z984,(R Z5814 u120 120),Z984,Z984⟩,⟨Z1859,Z7741,Z1859,Z1859⟩,(R Z2850 u63 63),(R (R (R Z4752 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4889 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1268 121),Z6834,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2082 u112 112) u120 120),Z3376⟩,⟨⟨(R u74 Z476 74),(R (R Z5187 u84 84) u120 120),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1447,Z7217,Z1447,Z1447⟩,Z2282,Z3642⟩,⟨⟨(R u1 Z823 1),(R Z5578 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,Z7527,Z1755,Z1755⟩,(R u116 Z2642 116),Z3881⟩,⟨⟨Z1073,(R Z5869 u120 120),Z1073,Z1073⟩,⟨Z1905,Z7808,Z1905,Z1905⟩,(R u121 Z2952 121),(R (R (R Z4777 u12 12) u76 76) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23699 ok23699)
