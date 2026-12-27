import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s18097 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150620988537844842550) (lf 155653) (lf 155653)) (node (lf 16174686353) (lf 111060607123476) (lf 16174686353) (lf 16174686353)) (lf 1843422) (lf 1138732)) (node (node (lf 81000834017446539126980612) (lf 136353133035596) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 14161584323) (lf 7010528450110397169700) (lf 14161584323) (lf 14161584323)) (lf 1080995317913796814) (lf 112155286667292)) (node (node (lf 10134659209) (lf 82472499068936) (lf 10134659209) (lf 10134659209)) (node (lf 42336231399437) (lf 122060286967896) (lf 42336231399437) (lf 42336231399437)) (lf 3211543) (lf 1008906378532012072)) (node (node (lf 55528894341157) (lf 9395503116) (lf 55528894341157) (lf 55528894341157)) (lf 122609976631447) (lf 3457381) (lf 1008926169741606956))) (node (node (node (lf 1335443) (lf 14227767354) (lf 1335443) (lf 1335443)) (node (lf 34638441930791) (lf 108861718052886) (lf 34638441930791) (lf 34638441930791)) (lf 1876069) (lf 128652189450298)) (node (node (lf 1433739) (lf 128657088397396) (lf 1433739) (lf 1433739)) (node (lf 125908377247941) (lf 118758262374436) (lf 125908377247941) (lf 125908377247941)) (lf 2023635) (lf 131948912001052)) (node (node (lf 1269787) (lf 6789149491433807593480) (lf 1269787) (lf 1269787)) (lf 16040714443) (lf 3522861) (lf 589864)) (node (node (lf 1035927981531652230) (lf 7305739392490930634764) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 53332287332425) (lf 3375481) (lf 136347495383092))) (node (node (node (lf 11074117765) (lf 963886874261880904) (lf 11074117765) (lf 11074117765)) (node (lf 9076653869361651826838) (lf 6272640667264605274138) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16040911015) (lf 1008923973335646294)) (node (node (lf 11879456909) (lf 125358956118106) (lf 11879456909) (lf 11879456909)) (node (lf 98530627489893313900199942) (lf 8191327237512327004198) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16577781975) (lf 14362001436)) (node (node (lf 2080595991) (lf 122054918258696) (lf 2080595991) (lf 2080595991)) (lf 14430134467) (lf 3506491) (lf 1117015860944044072)) (node (node (lf 95668988559498) (lf 6272586620770541846548) (lf 95668988559498) (lf 95668988559498)) (lf 1558297154224275482) (lf 116557561364508) (lf 1117012562409111604))) (node (node (node (lf 9740205138888510980100) (lf 15301640264) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1414162721943142426) (lf 828752495148040224) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 131407411962027) (lf 1117021359777448042)) (node (node (lf 46732801187861) (lf 131957099724906) (lf 46732801187861) (lf 46732801187861)) (node (lf 99739700883462732043010058) (lf 7969885253729721565240) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3318163) (lf 112155286667304)) (node (node (lf 2617548835) (lf 6272586616372495335436) (lf 2617548835) (lf 2617548835)) (lf 972894631594852500) (lf 3424597) (lf 136347495383084)) (node (node (lf 11879702699) (lf 6272631656766815633428) (lf 11879702699) (lf 11879702699)) (lf 123710025195679) (lf 123154631229480) (lf 112162400469046)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136351656640566) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959857203) (lf 7010456384819777716246) (lf 3959857203) (lf 3959857203)) (lf 6913040483) (lf 125353654517812)) (node (node (lf 112159850864778) (lf 9150548947436481200212) (lf 112159850864778) (lf 112159850864778)) (node (lf 15235342531) (lf 7010555471708161441828) (lf 15235342531) (lf 15235342531)) (lf 1076488969238724782) (lf 125351036813340)) (node (node (lf 14563860617) (lf 738665108095631368) (lf 14563860617) (lf 14563860617)) (lf 112713566560397) (lf 3490077) (lf 4832313384)) (node (node (lf 125355399856260) (lf 6789140486433576091660) (lf 125355399856260) (lf 125355399856260)) (lf 8191327264458147414166) (lf 3408231) (lf 15033172012))) (node (node (node (lf 1089541) (lf 14630469690) (lf 1089541) (lf 1089541)) (node (lf 93696104730989123407855654) (lf 747682203089240090) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1603336999258325028) (lf 1138746)) (node (node (lf 1433759) (lf 119861129461846) (lf 1433759) (lf 1433759)) (node (lf 954875284410613892) (lf 96768163708966) (lf 954875284410613892) (lf 954875284410613892)) (lf 1728691) (lf 126450682888220)) (node (node (lf 981871590588432522) (lf 6789194527430081380360) (lf 981871590588432522) (lf 981871590588432522)) (lf 1071978770998051014) (lf 3391797) (lf 13690830888)) (node (node (lf 22542605918217) (lf 7453376395475658784780) (lf 22542605918217) (lf 22542605918217)) (lf 123709622509781) (lf 3539321) (lf 117653516124212))) (node (node (node (lf 13221798021) (lf 1117009263874179144) (lf 13221798021) (lf 13221798021)) (node (lf 66524279136309) (lf 7010528444612839030810) (lf 66524279136309) (lf 66524279136309)) (lf 16711999717) (lf 14362435670)) (node (node (lf 1812127763) (lf 136354072559706) (lf 1812127763) (lf 1812127763)) (node (lf 1035941177349128326) (lf 8191327239711350259754) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2039929) (lf 15033171996)) (node (node (lf 6375596055) (lf 6124985642184786214924) (lf 6375596055) (lf 6375596055)) (lf 8043744303020015894674) (lf 3547567) (lf 1117019159478976552)) (node (node (lf 26941055131685) (lf 7305604288900155785236) (lf 26941055131685) (lf 26941055131685)) (lf 122610245066907) (lf 136348770959388) (lf 1117018059967332404))) (node (node (node (lf 106507) (lf 16107044936) (lf 106507) (lf 106507)) (node (lf 12819292335) (lf 11811553312) (lf 12819292335) (lf 12819292335)) (lf 130857655943338) (lf 16643981323)) (node (node (lf 116558232961156) (lf 5682227753418909384712) (lf 116558232961156) (lf 116558232961156)) (node (lf 129206509478091) (lf 8781560007372927746104) (lf 129206509478091) (lf 129206509478091)) (lf 3260681) (lf 123151745122344)) (node (node (lf 12013838499) (lf 7231817308207136849932) (lf 12013838499) (lf 12013838499)) (lf 52232775721031) (lf 3359063) (lf 123151745351724)) (node (node (lf 11745452199) (lf 8191093040436098662420) (lf 11745452199) (lf 11745452199)) (lf 1008928926708973774) (lf 136348770959400) (lf 116560447045686)))) (node (node (node (node (lf 1335429) (lf 136347495497786) (lf 1335429) (lf 1335429)) (node (lf 12282388627) (lf 6272631657866327261206) (lf 12282388627) (lf 12282388627)) (lf 15772459235) (lf 425995)) (node (node (lf 647215) (lf 8412724220483030745172) (lf 647215) (lf 647215)) (node (lf 1613893) (lf 7305739405685070168100) (lf 1613893) (lf 1613893)) (lf 974947) (lf 136347495333916)) (node (node (lf 14564139157) (lf 6125057697579801018376) (lf 14564139157) (lf 14564139157)) (lf 112713499443340) (lf 3277089) (lf 136347495383080)) (node (node (lf 30239724199971) (lf 7969732107153134878732) (lf 30239724199971) (lf 30239724199971)) (lf 9076798001593970114710) (lf 3391851) (lf 16107044908))) (node (node (node (lf 4630585349) (lf 1117018059967332410) (lf 4630585349) (lf 4630585349)) (node (lf 135802102669479) (lf 882790193923620890) (lf 135802102669479) (lf 135802102669479)) (lf 15369543845) (lf 128652189450312)) (node (node (lf 1187857) (lf 9150611998930776129622) (lf 1187857) (lf 1187857)) (node (lf 1026937276964839556) (lf 8191183122324250886182) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 8121147479) (lf 13690830876)) (node (node (lf 18143888236565) (lf 101164197019656) (lf 18143888236565) (lf 18143888236565)) (lf 5704933443) (lf 3522869) (lf 1080980466318344232)) (node (node (lf 31339370061861) (lf 8781559983183671934988) (lf 31339370061861) (lf 31339370061861)) (lf 16711885015) (lf 3383707) (lf 954875276826345524))) (node (node (node (lf 188423) (lf 1053959967663112264) (lf 188423) (lf 188423)) (node (lf 1405189058262908968) (lf 7969822186842263846938) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 16644882660) (lf 1026943869671735392)) (node (node (lf 12013707411) (lf 126458870415456) (lf 12013707411) (lf 12013707411)) (node (lf 40136939708425) (lf 111062486171696) (lf 40136939708425) (lf 40136939708425)) (lf 136905708208312) (lf 15435874332)) (node (node (lf 12819095703) (lf 7305577262904345001996) (lf 12819095703) (lf 12819095703)) (lf 1531270608053633044) (lf 3457353) (lf 16107044904)) (node (node (lf 1351106279510458404) (lf 747678904554356756) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 122060489244826) (lf 9328558120) (lf 15704342580))) (node (node (node (lf 1155211) (lf 9150548943038434689100) (lf 1155211) (lf 1155211)) (node (lf 1564849) (lf 13556596768) (lf 1564849) (lf 1564849)) (lf 62129856929895) (lf 100059182333980)) (node (node (lf 10256777031044682629126) (lf 8190984947447971807240) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 129207314800843) (lf 8191327247407931654200) (lf 129207314800843) (lf 129207314800843)) (lf 3244301) (lf 4832264232)) (node (node (lf 15235080355) (lf 8781343810401557757964) (lf 15235080355) (lf 15235080355)) (lf 103367511432038939215151174) (lf 3391835) (lf 13690830892)) (node (node (lf 16040452263) (lf 7231889370199221420052) (lf 16040452263) (lf 16040452263)) (lf 1008928926440472734) (lf 100064886702124) (lf 117659958689846)))) (node (node (node (node (lf 1597575) (lf 963886874261880890) (lf 1597575) (lf 1597575)) (node (lf 11363446580124630417428) (lf 96767089967126) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15504007363) (lf 981884783653765174)) (node (node (lf 1302673) (lf 9150611997831264501844) (lf 1302673) (lf 1302673)) (node (lf 55531042086981) (lf 8781478931584518651940) (lf 55531042086981) (lf 55531042086981)) (lf 811059) (lf 1116992771199516700)) (node (node (lf 118759605059732) (lf 7305649318299359805448) (lf 118759605059732) (lf 118759605059732)) (lf 7449731147) (lf 3375405) (lf 117653516124200)) (node (node (lf 127005875298467) (lf 7453250294686092181516) (lf 127005875298467) (lf 127005875298467)) (lf 66526426882133) (lf 3359091) (lf 1035927976698888244))) (node (node (node (lf 10000343173) (lf 16107044922) (lf 10000343173) (lf 10000343173)) (node (lf 7010591510958326464662) (lf 6272631660065350516762) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 13208400242012121219110) (lf 981901276328181844)) (node (node (lf 2214731785) (lf 9150639020528540401750) (lf 2214731785) (lf 2214731785)) (node (lf 56630151028807) (lf 8191246172719034187814) (lf 56630151028807) (lf 56630151028807)) (lf 7986667575) (lf 14227767324)) (node (node (lf 1279038238836817932) (lf 108860778528776) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 14698586323) (lf 3309881) (lf 14362001448)) (node (node (lf 10920724715757726105608) (lf 82473304375316) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1117015867454570708) (lf 9328492572) (lf 1008922871206674484))) (node (node (node (lf 1237127) (lf 14630469704) (lf 1237127) (lf 1237127)) (node (lf 2039993) (lf 8781650062872800903194) (lf 2039993) (lf 2039993)) (lf 1630363545429098570) (lf 15033524320)) (node (node (lf 12013756563) (lf 131956697071716) (lf 12013756563) (lf 12013756563)) (node (lf 12101460469257547055112) (lf 8191210153817619808312) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 3162371) (lf 16643981340)) (node (node (lf 10625756950164884652048) (lf 82472767504396) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 117112149942421) (lf 3457357) (lf 426028)) (node (node (lf 3288719403) (lf 882786895388737556) (lf 3288719403) (lf 3288719403)) (lf 53332690034775) (lf 116557292929064) (lf 1116992771199549494))) (node (node (node (lf 1155085) (lf 126457528238156) (lf 1155085) (lf 1155085)) (node (lf 4765294659) (lf 7010510435711887654948) (lf 4765294659) (lf 4765294659)) (lf 132507192090831) (lf 136347495235612)) (node (node (lf 14429708439) (lf 6789068426640514777096) (lf 14429708439) (lf 14429708439)) (node (lf 8634058124478226456714) (lf 118760409858116) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3293455) (lf 123151745187880)) (node (node (lf 1351717) (lf 828739301008474124) (lf 1351717) (lf 1351717)) (lf 122610110881991) (lf 3318163) (lf 1117009263874179116)) (node (node (lf 62125695672361) (lf 7305739396888977145876) (lf 62125695672361) (lf 62125695672361)) (lf 6510338081) (lf 119856096297004) (lf 9150593966940080570422))))) (node (node (node (node (node (lf 155659) (lf 126456051843126) (lf 155659) (lf 155659)) (node (lf 131953275027600) (lf 118757188632596) (lf 131953275027600) (lf 131953275027600)) (lf 15101313240) (lf 100064886702132)) (node (node (lf 112709673787525) (lf 8265105231896812109908) (lf 112709673787525) (lf 112709673787525)) (node (lf 15235326147) (lf 93469494558756) (lf 15235326147) (lf 15235326147)) (lf 1080995317913796782) (lf 116553870049308)) (node (node (lf 12416376981) (lf 693629111553441800) (lf 12416376981) (lf 12416376981)) (lf 182524098199620) (lf 3227927) (lf 1026920777309929512)) (node (node (lf 11074289796) (lf 972854491231813644) (lf 11074289796) (lf 11074289796)) (lf 135804653068439) (lf 3506533) (lf 1117012562409111596))) (node (node (node (lf 1597587) (lf 1117010363385823290) (lf 1597587) (lf 1597587)) (node (lf 34638441930775) (lf 118757322850326) (lf 34638441930775) (lf 34638441930775)) (lf 195719848542276) (lf 136348502523962)) (node (node (lf 1695883) (lf 131955623329876) (lf 1695883) (lf 1695883)) (node (lf 125907840311429) (lf 8191327236412815376420) (lf 125907840311429) (lf 125907840311429)) (lf 2023603) (lf 136347495383068)) (node (node (lf 50031738724379) (lf 7305658325498614562824) (lf 50031738724379) (lf 50031738724379)) (lf 14966972615) (lf 3244337) (lf 954875276826345512)) (node (node (lf 8486322024707295297670) (lf 101164465455116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 66526963769429) (lf 3408249) (lf 475188))) (node (node (node (lf 13221601413) (lf 1008922871206674504) (lf 13221601413) (lf 13221601413)) (node (lf 9076653868811560468630) (lf 8191102050933888303130) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15503777959) (lf 1117010364392734806)) (node (node (lf 11879456905) (lf 126458467762266) (lf 11879456905) (lf 11879456905)) (node (lf 98531217821735768159698950) (lf 7969786166841337839658) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16577781943) (lf 14630469660)) (node (node (lf 4228112411) (lf 8191327221019652587528) (lf 4228112411) (lf 4228112411)) (lf 14430134419) (lf 3522875) (lf 15033172008)) (node (node (lf 1053937981793255562) (lf 6789095454835348815892) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 1558297154224209946) (lf 117657073008668) (lf 14630469684))) (node (node (node (lf 9740205152082650513412) (lf 15435874376) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1564735) (lf 11006148640) (lf 1564735) (lf 1564735)) (lf 131407411765419) (lf 15704612970)) (node (node (lf 10182981046450943836164) (lf 136355146301546) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 99740291233317385788735498) (lf 8191246182614638837816) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3178761) (lf 116553870049320)) (node (node (lf 3422871587) (lf 6493947545257412608012) (lf 3422871587) (lf 3422871587)) (lf 117112082825364) (lf 3473749) (lf 475180)) (node (node (lf 11879702695) (lf 6789140490831622602772) (lf 11879702695) (lf 11879702695)) (lf 123710025162959) (lf 125353654517800) (lf 8265096208204882935862)))) (node (node (node (node (lf 1106053) (lf 116553870278714) (lf 1106053) (lf 1106053)) (node (lf 3557187603) (lf 8191048005539336503318) (lf 3557187603) (lf 3557187603)) (lf 7181475939) (lf 136348502523956)) (node (node (lf 112159649513604) (lf 117661971955796) (lf 112159649513604) (lf 112159649513604)) (node (lf 14161633475) (lf 7305703376888051138596) (lf 14161633475) (lf 14161633475)) (lf 1974385) (lf 136347495268380)) (node (node (lf 14564139159) (lf 747672307484590088) (lf 14564139159) (lf 14564139159)) (lf 13758972100) (lf 3178785) (lf 117653516009512)) (node (node (lf 125355399856260) (lf 7010501415318493364236) (lf 125355399856260) (lf 125355399856260)) (lf 9076798002144061571222) (lf 3424615) (lf 1117018059967332396))) (node (node (node (lf 872488965) (lf 1117015860944044090) (lf 872488965) (lf 872488965)) (node (lf 93696104730989123407855638) (lf 765696601867157530) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 195719848296484) (lf 112159514787912)) (node (node (lf 1695903) (lf 9150593984532266614870) (lf 1695903) (lf 1695903)) (node (lf 1026932878448541828) (lf 7969786164642314584102) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 135255098540210) (lf 136347495497756)) (node (node (lf 119857371897994) (lf 7305703361494888349704) (lf 119857371897994) (lf 119857371897994)) (lf 1728595) (lf 3424565) (lf 963886874261880872)) (node (node (lf 31339370061863) (lf 108861046964236) (lf 31339370061863) (lf 31339370061863)) (lf 136903762043093) (lf 3187075) (lf 123151745351732))) (node (node (node (lf 7231862348606289805445) (lf 14227767368) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 66524279136297) (lf 7010591495007622332442) (lf 66524279136297) (lf 66524279136297)) (lf 16712081639) (lf 1008926172627337306)) (node (node (lf 3422740499) (lf 8855464099248444571744) (lf 3422740499) (lf 3422740499)) (node (lf 1035945575395639430) (lf 7969822198936891752496) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1693419988264353848) (lf 1117018059967332380)) (node (node (lf 10671579287) (lf 6272559594774731063308) (lf 10671579287) (lf 10671579287)) (lf 1744981) (lf 3162439) (lf 15435874344)) (node (node (lf 26941055131661) (lf 84672327663636) (lf 26941055131661) (lf 26941055131661)) (lf 122610245001371) (lf 229387) (lf 15301640244))) (node (node (node (lf 221195) (lf 16643981384) (lf 221195) (lf 221195)) (node (lf 12819292319) (lf 12348489760) (lf 12819292319) (lf 12819292319)) (lf 129207784521898) (lf 16644137080)) (node (node (lf 1237015) (lf 630578716770140168) (lf 1237015) (lf 1237015)) (node (lf 120410282221763) (lf 118759604551736) (lf 120410282221763) (lf 120410282221763)) (lf 3293449) (lf 136347495268392)) (node (node (lf 15235063971) (lf 7305604284502109274124) (lf 15235063971) (lf 15235063971)) (lf 52232775720983) (lf 3408215) (lf 136347495497772)) (node (node (lf 12819226795) (lf 91269397528596) (lf 12819226795) (lf 12819226795)) (lf 8265145767599913156766) (lf 1105960) (lf 8265105215404137693238)))) (node (node (node (node (lf 1597573) (lf 589882) (lf 1597573) (lf 1597573)) (node (lf 100067571941522) (lf 90170020102166) (lf 100067571941522) (lf 100067571941522)) (lf 15369789635) (lf 1138740)) (node (node (lf 81605370723245044590002182) (lf 8486511196778003169364) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 46734412161093) (lf 101166076067876) (lf 46734412161093) (lf 46734412161093)) (lf 974931) (lf 426012)) (node (node (lf 14564139145) (lf 6493992579054663139336) (lf 14564139145) (lf 14564139145)) (lf 13758922892) (lf 3162407) (lf 475176)) (node (node (lf 56628540203047) (lf 91268860657676) (lf 56628540203047) (lf 56628540203047)) (lf 1777753) (lf 3457387) (lf 16643981356))) (node (node (node (lf 1409392645) (lf 15301640250) (lf 1409392645) (lf 1409392645)) (node (lf 105015642841239) (lf 891797393312579610) (lf 105015642841239) (lf 105015642841239)) (lf 125909249589412) (lf 1105992)) (node (node (lf 1140957193) (lf 125358687682646) (lf 1140957193) (lf 1140957193)) (node (lf 47833655337027) (lf 8191210143922015158310) (lf 47833655337027) (lf 47833655337027)) (lf 8121147447) (lf 963886874261880860)) (node (node (lf 18143888236557) (lf 8191183105831576469512) (lf 18143888236557) (lf 18143888236557)) (lf 5704933395) (lf 3359031) (lf 1117009263874179112)) (node (node (lf 26940786647049) (lf 122055186694156) (lf 26940786647049) (lf 26940786647049)) (lf 15101272277) (lf 9060024331) (lf 1117004865827602484))) (node (node (node (lf 319495) (lf 1117010363385823304) (lf 319495) (lf 319495)) (node (lf 1515703) (lf 8191183115727181119514) (lf 1515703) (lf 1515703)) (lf 16644964582) (lf 1117015861950873696)) (node (node (lf 14161191059) (lf 128657893703776) (lf 14161191059) (lf 14161191059)) (node (lf 48933166964745) (lf 118759067680816) (lf 48933166964745) (lf 48933166964745)) (lf 991345) (lf 1117021358502264860)) (node (node (lf 14966579351) (lf 81373255860236) (lf 14966579351) (lf 14966579351)) (lf 1531272257522401300) (lf 3490121) (lf 16643981352)) (node (node (lf 1351106279510458380) (lf 765693303332274196) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 122060489179290) (lf 100064618266664) (lf 16107044916))) (node (node (node (lf 1269899) (lf 119860458373196) (lf 1269899) (lf 1269899)) (node (lf 12819308721) (lf 6272640672762163413028) (lf 12819308721) (lf 12819308721)) (lf 61030076833871) (lf 117653515862044)) (node (node (lf 10256777044239291965446) (lf 5682263782215928414216) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 129207314768067) (lf 107764890763326) (lf 129207314768067) (lf 129207314768067)) (lf 3162383) (lf 112155286732840)) (node (node (lf 12013887651) (lf 738667307118886924) (lf 12013887651) (lf 12013887651)) (lf 103367511432038939215151126) (lf 3440987) (lf 963886874261880876)) (node (node (lf 16040583343) (lf 7231916391796985692180) (lf 16040583343) (lf 16040583343)) (lf 1004422578034032798) (lf 9328721964) (lf 119858981978166)))) (node (node (node (node (lf 1204363) (lf 1008922871206674490) (lf 1204363) (lf 1204363)) (node (lf 1387137825643986964) (lf 8191147084731138834454) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15504007331) (lf 1008906381418037302)) (node (node (lf 1433745) (lf 125358553464916) (lf 1433745) (lf 1433745)) (node (lf 117111747289283) (lf 108862657576996) (lf 117111747289283) (lf 117111747289283)) (lf 679987) (lf 12214255644)) (node (node (lf 972878684649324680) (lf 90169080578056) (lf 972878684649324680) (lf 972878684649324680)) (lf 6375989319) (lf 3391789) (lf 123151745351720)) (node (node (lf 819750800901554310) (lf 7969759128750899150860) (lf 819750800901554310) (lf 819750800901554310)) (lf 53332287348809) (lf 3391859) (lf 1116992771199516724))) (node (node (node (lf 11074084997) (lf 16643981370) (lf 11074084997) (lf 11074084997)) (node (lf 9076653869361651925158) (lf 6493992588950267789338) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 13208400238163494748198) (lf 1008922874092453972)) (node (node (lf 3288473609) (lf 131955757547606) (lf 3288473609) (lf 3288473609)) (node (lf 56630687899719) (lf 111061815083046) (lf 56630687899719) (lf 56630687899719)) (lf 16712130791) (lf 981902372551442460)) (node (node (lf 2214846491) (lf 7969885227341442498568) (lf 2214846491) (lf 2214846491)) (lf 14295916739) (lf 3359035) (lf 1117012562409111592)) (node (node (lf 1400875) (lf 693635708623208468) (lf 1400875) (lf 1400875)) (lf 1794139) (lf 9328558108) (lf 14227767348))) (node (node (node (lf 1368199) (lf 1117015860944044104) (lf 1368199) (lf 1368199)) (node (lf 34638576050203) (lf 747687700647411744) (lf 34638576050203) (lf 34638576050203)) (lf 1630363545429098538) (lf 1080989264223535204)) (node (node (lf 14161240211) (lf 136354743648356) (lf 14161240211) (lf 14161240211)) (node (lf 1477229061188665352) (lf 7305793459875714990136) (lf 1477229061188665352) (lf 1477229061188665352)) (lf 3195139) (lf 100059182366760)) (node (node (lf 1297089471455674396) (lf 8191029985643268849676) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 119311307415701) (lf 3490125) (lf 1026920777309929516)) (node (node (lf 3288719399) (lf 891794094777696276) (lf 3288719399) (lf 3288719399)) (lf 53332690001999) (lf 117656804573224) (lf 1035927976699035702))) (node (node (node (lf 42334217805837) (lf 9150639015030982262860) (lf 42334217805837) (lf 42334217805837)) (node (lf 5033746499) (lf 7305658340891777351716) (lf 5033746499) (lf 5033746499)) (lf 132507192090799) (lf 327708)) (node (node (lf 14429905047) (lf 81372987424776) (lf 14429905047) (lf 14429905047)) (node (lf 8634058123378647646346) (lf 122058944790596) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3178773) (lf 136347495333928)) (node (node (lf 29140078370853) (lf 855760899175350284) (lf 29140078370853) (lf 29140078370853)) (lf 135804653084887) (lf 3514795) (lf 14227767340)) (node (node (lf 11216124826914795126800) (lf 101165002326036) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 6510288929) (lf 123154631229484) (lf 123157516910646))))) (node (node (node (node (node (lf 286731) (lf 128655075131446) (lf 286731) (lf 286731)) (node (lf 1466419) (lf 8191327227616722354196) (lf 1466419) (lf 1466419)) (lf 1843416) (lf 119856096297012)) (node (node (lf 79174300680324) (lf 8412679184486756958292) (lf 79174300680324) (lf 79174300680324)) (node (lf 13624729795) (lf 7969759141945038684196) (lf 13624729795) (lf 13624729795)) (lf 1080995317913600174) (lf 117653515894812)) (node (node (lf 14563860629) (lf 6789095448238279049224) (lf 14563860629) (lf 14563860629)) (lf 1495237412451287052) (lf 3277079) (lf 1116992771199516712)) (node (node (lf 15302172834) (lf 6125057699778824273932) (lf 15302172834) (lf 15302172834)) (lf 135804116066455) (lf 3539301) (lf 14630469676))) (node (node (node (lf 1597603) (lf 14362001466) (lf 1597603) (lf 1597603)) (node (lf 31339772698647) (lf 122055857782806) (lf 31339772698647) (lf 31339772698647)) (lf 195719848542244) (lf 136348770959418)) (node (node (lf 1302663) (lf 136353669906516) (lf 1302663) (lf 1302663)) (node (lf 125908377182341) (lf 6789194543922755797030) (lf 125908377182341) (lf 125908377182341)) (lf 1859795) (lf 475164)) (node (node (lf 85232590831888008332066826) (lf 91268592222216) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 16040714439) (lf 3309873) (lf 1026932871938015272)) (node (node (lf 26940786663461) (lf 7969822179145682452492) (lf 26940786663461) (lf 26940786663461)) (lf 66526426865737) (lf 3449251) (lf 112155286896692))) (node (node (node (lf 11074183301) (lf 1026937269984591944) (lf 11074183301) (lf 11074183301)) (node (lf 1515577) (lf 6494019610548032061466) (lf 1515577) (lf 1515577)) (lf 9076870067985174806694) (lf 14362402902)) (node (node (lf 96766755176584) (lf 9150639022727563657306) (lf 96766755176584) (lf 96766755176584)) (node (lf 127008023044291) (lf 7969822195638356869162) (lf 127008023044291) (lf 127008023044291)) (lf 16577650871) (lf 1080987063388209180)) (node (node (lf 6375596059) (lf 5682263784414951669772) (lf 6375596059) (lf 6375596059)) (lf 14698569923) (lf 3162431) (lf 1117018059967332392)) (node (node (lf 128654538793098) (lf 7010456383720266088468) (lf 128654538793098) (lf 128654538793098)) (lf 1558295504352788506) (lf 123154631229468) (lf 1117015860944044084))) (node (node (node (lf 9731907717) (lf 1117021358502264904) (lf 9731907717) (lf 9731907717)) (node (lf 34638576148511) (lf 792724797103849504) (lf 34638576148511) (lf 34638576148511)) (lf 130857656139978) (lf 16107044875)) (node (node (lf 14295408787) (lf 136355548954736) (lf 14295408787) (lf 14295408787)) (node (lf 113813212455107) (lf 111063023042616) (lf 113813212455107) (lf 113813212455107)) (lf 3211529) (lf 117653515894824)) (node (node (lf 11208532131) (lf 6789095450437302304780) (lf 11208532131) (lf 11208532131)) (lf 118761551593620) (lf 3490133) (lf 116553870278700)) (node (node (lf 12819243183) (lf 7231862348601457147924) (lf 12819243183) (lf 12819243183)) (lf 123710025162911) (lf 126452897726504) (lf 8486457137089800208438)))) (node (node (node (node (lf 1138821) (lf 117653516124218) (lf 1138821) (lf 1138821)) (node (lf 3959873587) (lf 855766396733489174) (lf 3959873587) (lf 3959873587)) (lf 7181492323) (lf 136348770959412)) (node (node (lf 253969) (lf 9150566961834990714964) (lf 253969) (lf 253969)) (node (lf 15235375299) (lf 96768029491236) (lf 15235375299) (lf 15235375299)) (lf 16175194289) (lf 360476)) (node (node (lf 12416360585) (lf 792708304429383688) (lf 12416360585) (lf 12416360585)) (lf 112713499443340) (lf 3211553) (lf 123151745237032)) (node (node (lf 15302172804) (lf 7305649320498383061004) (lf 15302172804) (lf 15302172804)) (lf 9076770979996205891734) (lf 3457383) (lf 15301640236))) (node (node (node (lf 1409359877) (lf 15033172026) (lf 1409359877) (lf 1409359877)) (node (lf 93696104703966975552176150) (lf 828746997589868570) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 15369789637) (lf 119856096297032)) (node (node (lf 1695919) (lf 123159664394326) (lf 1695919) (lf 1695919)) (node (lf 1026937276495052932) (lf 101166210285606) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2023543) (lf 589852)) (node (node (lf 119857170497674) (lf 96766150443016) (lf 119857170497674) (lf 119857170497674)) (lf 5839167571) (lf 3473717) (lf 1008922871206674472)) (node (node (lf 26940786663433) (lf 8191246158425383026700) (lf 26940786663433) (lf 26940786663433)) (lf 14564384981) (lf 3219847) (lf 136347495497780))) (node (node (node (lf 1105927) (lf 1008923970718318664) (lf 1105927) (lf 1105927)) (node (lf 66524279119913) (lf 7453313352777456877594) (lf 66524279119913) (lf 66524279119913)) (lf 16712081637) (lf 1053962168901124186)) (node (node (lf 10134659219) (lf 125359358771296) (lf 10134659219) (lf 10134659219)) (node (lf 1035945575865442438) (lf 107763951239216) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16712130777) (lf 15301640220)) (node (node (lf 12819095707) (lf 6789068428839538032652) (lf 12819095707) (lf 12819095707)) (lf 1531272257522516036) (lf 3260743) (lf 1117021358502264872)) (node (node (lf 24741897609229) (lf 7969687075554907602964) (lf 24741897609229) (lf 24741897609229)) (lf 120410684874907) (lf 1138716) (lf 15435874356))) (node (node (node (lf 352267) (lf 9150539935839179931724) (lf 352267) (lf 352267)) (node (lf 105015575691422) (lf 13153894432) (lf 105015575691422) (lf 105015575691422)) (lf 1071985919098699946) (lf 2953117724)) (node (node (lf 47832447049751) (lf 7231754255613330292744) (lf 47832447049751) (lf 47832447049751)) (node (lf 129206375243971) (lf 122058139484216) (lf 129206375243971) (lf 129206375243971)) (lf 3178765) (lf 360488)) (node (node (lf 11476983971) (lf 84671790792716) (lf 11476983971) (lf 11476983971)) (lf 48934106488855) (lf 3490135) (lf 589868)) (node (node (lf 16040452267) (lf 8191102047635353419796) (lf 16040452267) (lf 16040452267)) (lf 1008928926708973726) (lf 327691) (lf 8855401025763917086774)))) (node (node (node (node (lf 1204359) (lf 954875276826345530) (lf 1204359) (lf 1204359)) (node (lf 1387139475112869924) (lf 91269531746326) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 15369789603) (lf 918834388870463542)) (node (node (lf 1187979) (lf 9150593983432754987092) (lf 1187979) (lf 1187979)) (node (lf 55530505183301) (lf 7969822192339821985828) (lf 55530505183301) (lf 55530505183301)) (lf 974899) (lf 1008906378532012060)) (node (node (lf 101165137297544) (lf 6789140484234552836104) (lf 101165137297544) (lf 101165137297544)) (lf 5302214727) (lf 3227943) (lf 112155286896680)) (node (node (lf 88858040197222780681601030) (lf 7969741114352389636108) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 53332287348821) (lf 3285391) (lf 1008906378532012084))) (node (node (node (lf 4630683653) (lf 15435874362) (lf 4630683653) (lf 4630683653)) (node (lf 105015642742935) (lf 10335027226) (lf 105015642742935) (lf 105015642742935)) (lf 61029808136231) (lf 1117004867103031372)) (node (node (lf 2214731789) (lf 9150621006130030886998) (lf 2214731789) (lf 2214731789)) (node (lf 56629748359235) (lf 107763280150566) (lf 56629748359235) (lf 56629748359235)) (lf 7986798679) (lf 981901273039798300)) (node (node (lf 15944730714125) (lf 104462731952136) (lf 15944730714125) (lf 15944730714125)) (lf 6107619411) (lf 3424567) (lf 14227767336)) (node (node (lf 31338833158153) (lf 8191327223218675843084) (lf 31338833158153) (lf 31338833158153)) (lf 16711885013) (lf 9060024348) (lf 13690830900))) (node (node (node (lf 581639) (lf 14362001480) (lf 581639) (lf 581639)) (node (lf 16711622839) (lf 8781478926086960513050) (lf 16711622839) (lf 16711622839)) (lf 16644964580) (lf 15033491552)) (node (node (lf 10403111059) (lf 131956428636256) (lf 10403111059) (lf 10403111059)) (node (lf 48933166948361) (lf 8191327243009885143088) (lf 48933166948361) (lf 48933166948361)) (lf 991329) (lf 15704342556)) (node (node (lf 14966841503) (lf 7969660049559096819724) (lf 14966841503) (lf 14966841503)) (lf 119311307530437) (lf 3162443) (lf 100059182432300)) (node (node (lf 1351104630041640972) (lf 828743699054985236) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 120410617757850) (lf 100064886702120) (lf 16643981364))) (node (node (node (lf 1400971) (lf 123158993305676) (lf 1400971) (lf 1400971)) (node (lf 1515697) (lf 6494001601647080685604) (lf 1515697) (lf 1515697)) (lf 61030076833839) (lf 123151745089564)) (node (node (lf 12282159251) (lf 666607513789169672) (lf 12282159251) (lf 12282159251)) (node (lf 8043708269824413548682) (lf 108864402407486) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3211535) (lf 117653515960360)) (node (node (lf 15235113123) (lf 747674506507845644) (lf 15235113123) (lf 15235113123)) (lf 103367511405016791359471638) (lf 3473755) (lf 1008922871206674476)) (node (node (lf 1450033) (lf 96766955749396) (lf 1450033) (lf 1450033)) (lf 1843297) (lf 116557561364524) (lf 8486511180285328752694)))) (node (node (node (node (lf 1335435) (lf 1080980466318344250) (lf 1335435) (lf 1335435)) (node (lf 1387139475112755220) (lf 101165136543766) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 15772442819) (lf 12214951990)) (node (node (lf 1695889) (lf 126458065109076) (lf 1695889) (lf 1695889)) (node (lf 125907840311491) (lf 7969885242734605287460) (lf 125907840311491) (lf 125907840311491)) (lf 1666396739890462770) (lf 4832313372)) (node (node (lf 118759605059720) (lf 7969732104954111623176) (lf 118759605059720) (lf 118759605059720)) (lf 13893198023) (lf 3440941) (lf 125351037042728)) (node (node (lf 1035923583015338118) (lf 7969786150348663422988) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 66526963769431) (lf 3506547) (lf 12214255668))) (node (node (node (lf 13221568645) (lf 1117004865827602504) (lf 13221568645) (lf 13221568645)) (node (lf 9076653869361651925142) (lf 6789140494130157486106) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15504007335) (lf 1117009264881107028)) (node (node (lf 3288604689) (lf 136353804124246) (lf 3288604689) (lf 3288604689)) (node (lf 56630687883331) (lf 118758396592166) (lf 56630687883331) (lf 56630687883331)) (lf 16712130775) (lf 1008923970718318620)) (node (node (lf 2214846487) (lf 111059801817096) (lf 2214846487) (lf 2214846487)) (lf 14295916691) (lf 3391803) (lf 14630469672)) (node (node (lf 58827831877675) (lf 6051225691885624573972) (lf 58827831877675) (lf 58827831877675)) (lf 52232909840411) (lf 100064886702108) (lf 1117010363385823284))) (node (node (node (lf 1630343) (lf 15033172040) (lf 1630343) (lf 1630343)) (node (lf 1414164371814629418) (lf 765702099425329184) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1630363545428901930) (lf 1117018061242564708)) (node (node (lf 1220629) (lf 131956831289446) (lf 1220629) (lf 1220629)) (node (lf 1663051) (lf 107764488110136) (lf 1663051) (lf 1663051)) (lf 3227907) (lf 3892674600)) (node (node (lf 1297089471455674384) (lf 6051225687487578062860) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 118761551708356) (lf 3375445) (lf 1116992771199516716)) (node (node (lf 4228243499) (lf 9932374036) (lf 4228243499) (lf 4228243499)) (lf 123710025195735) (lf 119856096297000) (lf 1116992771199664182))) (node (node (node (lf 80999653353768227677749252) (lf 128656551526476) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 13356277955) (lf 91270471270436) (lf 13356277955) (lf 13356277955)) (lf 131407411994831) (lf 3490021404)) (node (node (lf 118209782210711) (lf 8191020976244990836744) (lf 118209782210711) (lf 118209782210711)) (node (lf 8634058124478159274122) (lf 118760544075846) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3195157) (lf 426024)) (node (node (lf 55528357437477) (lf 882782497342226444) (lf 55528357437477) (lf 55528357437477)) (lf 122610110881943) (lf 3375461) (lf 1117010363385823276)) (node (node (lf 11216124826914795094032) (lf 107762072190996) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 15101313240) (lf 136348502523948) (lf 8855464076158700388406))))) (node (node (node (node (node (lf 548883) (lf 131953610063926) (lf 548883) (lf 548883)) (node (lf 3691421747) (lf 693636808134836246) (lf 3691421747) (lf 3691421747)) (lf 1859683) (lf 123154631229492)) (node (node (lf 918813498284261508) (lf 8634040113371674230868) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 14161600707) (lf 6789194542823244169252) (lf 14161600707) (lf 14161600707)) (lf 1080995317645164718) (lf 123151745122332)) (node (node (lf 12416376969) (lf 84671522357256) (lf 12416376969) (lf 12416376969)) (lf 182524098150412) (lf 3162395) (lf 12214255656)) (node (node (lf 125355399856260) (lf 6272631652368769122316) (lf 125355399856260) (lf 125355399856260)) (lf 9076798002144061571270) (lf 3359079) (lf 1117015860944044076))) (node (node (node (lf 7158066364012550996100) (lf 1117012562409111610) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34638307581975) (lf 738675003700281370) (lf 34638307581975) (lf 34638307581975)) (lf 1603336999258325028) (lf 475147)) (node (node (lf 1695879) (lf 9150566962934502342742) (lf 1695879) (lf 1695879)) (node (lf 1026937276964839618) (lf 7305703377987562766374) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1859763) (lf 123151745351708)) (node (node (lf 86871821664394) (lf 7969741112153366380552) (lf 86871821664394) (lf 86871821664394)) (lf 16040845519) (lf 3375413) (lf 1117004865827602472)) (node (node (lf 31338833174565) (lf 8191183108030599725068) (lf 31338833174565) (lf 31338833174565)) (lf 66526963769417) (lf 3473785) (lf 116553870278708))) (node (node (node (lf 13221666949) (lf 1053958868151468104) (lf 13221666949) (lf 13221666949)) (node (lf 31339772813353) (lf 6789167515727921758234) (lf 31339772813353) (lf 31339772813353)) (lf 16175128805) (lf 14362001419)) (node (node (lf 1543675923) (lf 131956025983066) (lf 1543675923) (lf 1543675923)) (node (lf 963883583311200390) (lf 8781478934883053535274) (lf 963883583311200390) (lf 963883583311200390)) (lf 1117028512710705334) (lf 1117015860944044060)) (node (node (lf 4228112407) (lf 6051198665889813790732) (lf 4228112407) (lf 4228112407)) (lf 14698569875) (lf 3244351) (lf 15301640232)) (node (node (lf 128654337392778) (lf 7231817312605183361044) (lf 128654337392778) (lf 128654337392778)) (lf 122610245066955) (lf 128652189450268) (lf 15033172020))) (node (node (node (lf 79174032212100) (lf 15704342600) (lf 79174032212100) (lf 79174032212100)) (node (lf 1432179319744348190) (lf 11140382752) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 130857656139946) (lf 16644104312)) (node (node (lf 14295408773) (lf 5460866824533992112136) (lf 14295408773) (lf 14295408773)) (node (lf 120410416455883) (lf 7969903268128231079992) (lf 120410416455883) (lf 120410416455883)) (lf 3227913) (lf 119852807585832)) (node (node (lf 11476967587) (lf 7010456379322219577356) (lf 11476967587) (lf 11476967587)) (lf 1761367) (lf 3539285) (lf 117653516124204)) (node (node (lf 16040468655) (lf 90169885884436) (lf 16040468655) (lf 16040468655)) (lf 122610245099679) (lf 136348502523944) (lf 9150539923744552026166)))) (node (node (node (node (lf 1204357) (lf 123151745351738) (lf 1204357) (lf 1204357)) (node (lf 12282388643) (lf 10066591766) (lf 12282388643) (lf 12282388643)) (lf 15504023779) (lf 1105972)) (node (node (lf 385055) (lf 119860995244116) (lf 385055) (lf 385055)) (node (lf 8338874188302428700867) (lf 7969786163542802956324) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175186096) (lf 125351036878876)) (node (node (lf 14563844233) (lf 9127067656) (lf 14563844233) (lf 14563844233)) (lf 13758972044) (lf 3244321) (lf 126450682773544)) (node (node (lf 56628540153895) (lf 90169349013516) (lf 56628540153895) (lf 56628540153895)) (lf 9076798002144061472918) (lf 3359083) (lf 1117021358502264876))) (node (node (node (lf 2483101701) (lf 1080989262411497530) (lf 2483101701) (lf 2483101701)) (node (lf 101717107859607) (lf 855768595756744730) (lf 101717107859607) (lf 101717107859607)) (lf 15369789605) (lf 125353654517832)) (node (node (lf 7600842271574581133446) (lf 8855464093750886432854) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8412670172895966150788) (lf 7969822193439333613606) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8121147495) (lf 1117004865827602460)) (node (node (lf 981871590588432522) (lf 7969786148149640167432) (lf 981871590588432522) (lf 981871590588432522)) (lf 6107603027) (lf 3506485) (lf 1026937269984591912)) (node (node (lf 31338833174537) (lf 8191264172823892541452) (lf 31338833174537) (lf 31338833174537)) (lf 15101272279) (lf 3416479) (lf 589876))) (node (node (node (lf 73735) (lf 1026938369496236104) (lf 73735) (lf 73735)) (node (lf 1405189058262908980) (lf 101165404979226) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 16108011748) (lf 14630871130)) (node (node (lf 10403094675) (lf 9150621011627589025888) (lf 10403094675) (lf 10403094675)) (node (lf 48933166964805) (lf 108863462883376) (lf 48933166964805) (lf 48933166964805)) (lf 16711884985) (lf 1117019159478976540)) (node (node (lf 14966579355) (lf 7010429357724455305228) (lf 14966579355) (lf 14966579355)) (lf 1531272257522515988) (lf 3424585) (lf 15704342568)) (node (node (lf 26941055082509) (lf 738671705165398036) (lf 26941055082509) (lf 26941055082509)) (lf 122060489244874) (lf 9060122664) (lf 1117021358502264884))) (node (node (node (lf 614411) (lf 116561923440716) (lf 614411) (lf 614411)) (node (lf 1564857) (lf 13288128544) (lf 1564857) (lf 1564857)) (lf 1957999) (lf 3489988636)) (node (node (lf 10256632915856606773254) (lf 76974940848136) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 129207314784459) (lf 130854232637496) (lf 129207314784459) (lf 129207314784459)) (lf 3195149) (lf 100059182432296)) (node (node (lf 12013854883) (lf 7969687071156861091852) (lf 12013854883) (lf 12013854883)) (lf 52232641372183) (lf 3359067) (lf 1117004865827602476)) (node (node (lf 12819226791) (lf 6789167512429386874900) (lf 12819226791) (lf 12819226791)) (lf 1008928926708908190) (lf 1138728) (lf 9150548930943806783542)))) (node (node (node (node (lf 1335431) (lf 1117004865827602490) (lf 1335431) (lf 1335431)) (node (lf 1387139475112869908) (lf 8191120063133374562326) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 15772475619) (lf 954863185889493046)) (node (node (lf 1187975) (lf 123159530176596) (lf 1187975) (lf 1187975)) (node (lf 55531042054213) (lf 8191183121224739258404) (lf 55531042054213) (lf 55531042054213)) (lf 811091) (lf 1035927976698888220)) (node (node (lf 118757323341960) (lf 7010501413119470108680) (lf 118757323341960) (lf 118757323341960)) (lf 6375989323) (lf 3457321) (lf 116553870278696)) (node (node (lf 88859811084653856798556166) (lf 8191102043237306908684) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 48934106603593) (lf 3482023) (lf 1026920777309929524))) (node (node (node (lf 9463472261) (lf 1117021358502264890) (lf 9463472261) (lf 9463472261)) (node (lf 135802505322647) (lf 972862187813208090) (lf 135802505322647) (lf 135802505322647)) (lf 13208400242012121219142) (lf 13691347020)) (node (node (lf 3288473613) (lf 126458199326806) (lf 3288473613) (lf 3288473613)) (node (lf 47834058006599) (lf 108862791794726) (lf 47834058006599) (lf 47834058006599)) (lf 7986798647) (lf 1117009263874179100)) (node (node (lf 18143888187405) (lf 107761266884616) (lf 18143888187405) (lf 18143888187405)) (lf 14430150867) (lf 3227961) (lf 1117010363385823272)) (node (node (lf 31339370061833) (lf 8781650055176219508748) (lf 31339370061833) (lf 31339370061833)) (lf 16711950553) (lf 9328459804) (lf 963886874261880884))) (node (node (node (lf 1122439) (lf 1117012562409111624) (lf 1122439) (lf 1122439)) (node (lf 16711622839) (lf 8191246166121964421146) (lf 16711622839) (lf 16711622839)) (lf 1925227) (lf 15033171979)) (node (node (lf 14161207443) (lf 136354475212896) (lf 14161207443) (lf 14161207443)) (node (lf 1477229061188665412) (lf 7969849224932702535736) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 925793) (lf 16107044892)) (node (node (lf 1297054836638056464) (lf 5682272791614206427148) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 119311307530389) (lf 3195211) (lf 136347495333932)) (node (node (lf 1433647) (lf 855765297221861396) (lf 1433647) (lf 1433647)) (lf 1826911) (lf 9060286504) (lf 1026920777309962294))) (node (node (node (lf 1663115) (lf 125358016593996) (lf 1663115) (lf 1663115)) (node (lf 12752191664) (lf 6789149506826970382372) (lf 12752191664) (lf 12752191664)) (lf 132507192090855) (lf 125351036780572)) (node (node (lf 12282224791) (lf 6272559592575707807752) (lf 12282224791) (lf 12282224791)) (node (lf 8634004080183119200394) (lf 108864805060676) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3244303) (lf 119852807651368)) (node (node (lf 8338730055520019054755) (lf 765688905285763084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 122610110882003) (lf 3490139) (lf 1080980466318344236)) (node (node (lf 26941055115281) (lf 7231952420594004721684) (lf 26941055115281) (lf 26941055115281)) (lf 53332690018337) (lf 119852807585799) (lf 8855446061760190873654)))) (node (node (node (node (lf 1597579) (lf 1117009263874179130) (lf 1597579) (lf 1597579)) (node (lf 1499191) (lf 107762206408726) (lf 1499191) (lf 1499191)) (lf 15772442787) (lf 9328721978)) (node (node (lf 1302667) (lf 9150639019429028773972) (lf 1302667) (lf 1302667)) (node (lf 125908377182403) (lf 111061680865316) (lf 125908377182403) (lf 125908377182403)) (lf 2023651) (lf 112155286781980)) (node (node (lf 118759605043336) (lf 6494001586253917896712) (lf 118759605043336) (lf 118759605043336)) (lf 14966972619) (lf 3457325) (lf 136347495497768)) (node (node (lf 1035927981061849222) (lf 8191147079233580695564) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 66526426882121) (lf 3252619) (lf 131948912001076))) (node (node (node (lf 10000375941) (lf 13690830920) (lf 10000375941) (lf 10000375941)) (node (lf 9076626847213796245654) (lf 8191093043734633545754) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16040911047) (lf 14227767307)) (node (node (lf 9731940489) (lf 123159932829786) (lf 9731940489) (lf 9731940489)) (node (lf 56630687948871) (lf 122056931524646) (lf 56630687948871) (lf 56630687948871)) (lf 16712130743) (lf 1117010363385823260)) (node (node (lf 4228128799) (lf 118756383326216) (lf 4228128799) (lf 4228128799)) (lf 14698602707) (lf 3440955) (lf 1035951066443415592)) (node (node (lf 129204361715875) (lf 6125012668180596998164) (lf 129204361715875) (lf 129204361715875)) (lf 1558297154224275530) (lf 9328721948) (lf 14362001460))) (node (node (node (lf 9740061023700435124228) (lf 1117018059967332424) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1414164371814629402) (lf 792723697592205344) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1630361895557480490) (lf 15301640203)) (node (node (lf 29139004465171) (lf 136354877866086) (lf 29139004465171) (lf 29139004465171)) (node (lf 58829979623499) (lf 108863999754296) (lf 58829979623499) (lf 58829979623499)) (lf 3260675) (lf 4832198696)) (node (node (lf 1297089471455658000) (lf 6125012663782550487052) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 118761551708308) (lf 3391829) (lf 12214255660)) (node (node (lf 4228243495) (lf 972858889278324756) (lf 4228243495) (lf 4228243495)) (lf 123710025195727) (lf 123154362794024) (lf 12214403126))) (node (node (node (lf 81000833945388945089052676) (lf 131955086458956) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 13624713411) (lf 7969741127546529169444) (lf 13624713411) (lf 13624713411)) (lf 131407411994799) (lf 4832198684)) (node (node (lf 7896026205551422750854) (lf 7305586267904576503816) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1679437) (lf 122059079008326) (lf 1679437) (lf 1679437)) (lf 3162391) (lf 963870381587218472)) (node (node (lf 55528894308389) (lf 891789696731185164) (lf 55528894308389) (lf 55528894308389)) (lf 135804250415255) (lf 3391845) (lf 14362001452)) (node (node (lf 16174686383) (lf 108861583835156) (lf 16174686383) (lf 16174686383)) (lf 15101313240) (lf 136348770959404) (lf 125356540198966))))))
set_option maxRecDepth 524288 in
private def p18097 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xdc6248849706e12fb60b9817509552fae0b2819c97d3014c0b084d897cf03240494be5816e02f44754be383c22c925f0c4d310d12f7e02c805d071d2f7626d84e4812701440494bdb8092009a5ecc4c309552d66056809d16b206721bcc379063b0c8c1664285863a0a12281c13d0a0603ca5ebc1e304052f56060808683cb07941364bd3881210925e8c32d072a0d3a5e7c5790af92f3619f83d09797033c0934bc986720d725e3c1ed16490ac612c84d0850b0a1416442a7854e004c1584bc58a6208525e1c33906bd2f062af857f0846125c1a64bbf86720d8a5dec2a106c52eee07d8bb9898a0e425dbc4c504792ed619b836097670cdc1af4bb1854210ca5d7c4c501f608f25d6c41108c92eae17783ce9753131407d83ad071515862b98561069d2e9e20a8413004d2e961d983fc8273038409c4ba384120982002c4f7000a065a18cc06f063213ca5d0c00f03052e7e0218086973b0be417e827f06252e6e02281889363105c23249a9936210d44d44037806e021a5ccc14b01aa049a1e4c3c902512e5e0618b8f807a2c2a5c0c33f07ba0f3a5aec0ff06fa047a06dc1270256036c1e74289883e2e5a143c289050e12aa58cc5930551144e0b08b7f0a260652586c05902a202ba2d8c1e7171d16760aa859c8b5f11e405745ad819a03fa2d5c049055116962c982ac8b3f08dc11984aa8b3b07cc58c4599882211aa2cbcb5d02b10976104825c801303c428280088b2b0c9413e82c882d7060c0b5846a8adb10c4156449d8ada12722c9c283050212aa120c5330a4d08e611c84a30481162e0348b0c87130e241c540ef827a03ba2bdc13d1701017e027805e80c7013c0314061809e01820cac053032902060348080824b01ac092407d80d201f2160c05505810b0e02a82c2832f014c0cb40f180a203c2079c05101e50b8603782e080ff01a403f42e380de0b8a2aac5a50b15153e2d2854e8a6b169429a451b8b5e146a26ec59f09b914de2cf853689e716ac27944d98b5613622a4c5ab0aa9150e2a485428a63152429845218a9214822b6c57b0ad915962bd85648ab715ec2ad45538af6154a284c57b0a11163e2cb85928b1b165c2c645598b2e15622a8c5970aa116062cb858089bf16c426f45878b62163a2bcc5b10b0d14e62bc85388a23165428844db8b5a136a24ec59d0939137e2cc849c8013137c00444dd89ba002226dc4db0011136626c8008966301d45984b2580ea2c9217ac07705e9022e038808a8337016c0cd42f780ee0bda17dc07705f5068e02d81a2833f016c0cf419d80b606720d0c05b0341070603a81c0838701d40e141c580ea0712582c0751609071e03a81c68593017416440ff80b203fa043c071010d02160388084811301c4044412980e604a2093c073024d04b6039812c8597017416542cd80ba0b32163c05d058d2c761428b1c972f10740134b958a5a147e2cb851e96ab02ec5aa4b9387de0fc42a3c33f07a9145628a859f0a8d141e2d5850681df031c0774b9180762c3a5c7c48d04052c1e03a8b0680cf015c01d8066971b134c4634b59802e00440334b0d96b202022abcb0d02b913862d6855685f301dc17c4093812613840784b8b846a09b25c4c3af08092e1e0608b8685fb01dc17e4b8780b6078c0574b8596ba05725c1c3f502b92e0602780f089e713cc049459b8b5e166c24e4b7f809e06a4017805e8a47139c2914b7d968a2d925accb5901252dee0208b7982ce060a27ac4f50125055e5ae815696ef01145bac16503052dce26a885c96e30cd41ec83c08a7b16bc29e4b6f809e02e409e815701de2c3627c850e8073015c01c8b0c96b701c40608b5a8a2f165c28b4b6d96c6238a2b8c5af0ae1157e2d7855e96d7082410b4b698412097a5b3c4d311c12d96104821496c713544694b61864e0fba5abc0bf16ad2d7e2cf851496bb143c273c59f09cd2d5602981ad16a914ee2d8853a89df16b42774b5b808202125acc4f30b5613b25abc071006e021227bc4f701252c6e18f83f283f707ec049452580a203ba281c4e1012513e62cf850289c3140c2cf84f683f713e40fd84e10a4913fe2d584fe8a272c6c2894b55805a017a5a9c5ab0a25152e2d5854a825701cc0954b1b8b56138a27ec5ad09f9164603b8b1a831b16bc2c84185830a00440c64b518132026c1364b4f80b607bc0b2819c969b004c5a5c025030504be039812e967b2cf429d4b4982de05c42554b4781f608fa5a2c5a30a5316bc2944b43896a0aec1b84b41897e09542684b3f963e009a299c5b10a652cf62d885268ac316942b04b3b876e101259cc3c1166f097c2bbc5770af615022b7c5b10add2cd61b8855d0ad316c42b4452b8b4a14aa599c20103fe02ba598c1eb03812cbe150830a965b0bbc1854b2b872e2ca6196834c964f003c01182a8964b059c0e043ed850a0fb2591c099013a0fba2a2c5ab0a892c8602e82c909820b1a282c5950a092c7e0b4816b09550e26260838900ba0c741644b1d80ba0c741634b1b863e0bf258cc327015d2c5e0698348962b127c252838a9627113c588c4bb09a12c3e02b8b0d8186019a585c05700cd2c260f3848687db01dc18e82f4871f0e3c250838887d30fb405583e8960f07b40e24b0582da070222ec2df08b915fe2d7857e960712a4250814b029a08f2094c0db02510b5e1cd82bb05ad) (q (ReplayFast.packedGroup 6 0x192617784648a07089c0ef85028c8b0d9c1f8463b82822f9a30ec0e9022917962f288f511ce04cc47945e58bca23ac09a89028bcb04dc09888e88baf060421543b180b2015c08a419396fe138c0c984f286db016402b811c81d729ec0d98aa680c7016c02b892514fa06cc554403181d600c40314251834a06a4497422b84562f4a031c251014e029402e805907e2018c1f74251814e029425e83f081d700c45808059144a0174075836d15fd03ae02c803100ba0e3c3224063867e0e32018c3b1014e029402d83f1157e00c405280a707e2133c02e805715da250457f81af0bad00c626784c9014e029402e805b00ae006400583b507620fc430e8aed12822afc57f81af0bca0ab457d803105a2094407580628c3b016c02c861c8c7314fc5b54637835a06a454345d78bb60aec2eb46298016005c0c4449d896a12745a145e58892179230ecabf15da08945124325864a0b2230cc1ef1715181e04e809b0911181613f82f48c070a9402284328aeb163c2ba46018b0e149a2fdc5310b52132a2fcc05900ae045a2fac05b033a007405745f1866e178626284aa88470a5c20584228bbb124c24a85c487230cfc1e782850721175614a84228b830a5c5e045b9882216645e384648b370bbc188456b8ab6160a1c3c4c5070d13ae238840d08b112ee021808a88db102c1b9c42504572f142c241dd876a134200dc6290c3a077400d86010b9a08ac2ee80a1013e0dcc09183b709a211b4136860300ea01cc5238a41044229221b9c22b06e511b603b8075093e11aa1b9c64f00ee01cc275401b803619aa0eec01b0cd608ac5f881dc844705f421541dd8c920d9c30e822b00c2028c050809f003a01cc2ea83eb03ba12ec0d1822306e6193c09185cc83bb08ac26883b5045617741b380a3013e17541f5861d00c201cc0ee85c10c7618e41ec812306e7294c505822514850776030822b0c3a17542dc85dd09a20e4c1b380a3013e0fac0ee82238cb20f6432741dd8972083403080a1013e01c42f081dd0be22ac4111826d15650776196809500ee01d403983731416285c2b581bd0396166c0ee8a1b080e16c423645f18142027c112822704da2b622f0c9a712b608944cb45dd814200740cd45b986ce028c04f83eb041a01cc2fd85b90bea17e4091832f07b2294c1e08a0b04462cda2eac0a3013e01dc0398b9307a513ae1ea84a104cb0edc268401b8c3a08ac300801b0b9a13ac03880730c3618dc03d85d504ca259200dc6010b9a08ac03080770036003403a80730bba0f54252846b01d2181a2eec61b0c9e18dc09180a100e20074039807b033625944ab822512bd1756091864e8ba315941a645c793aa270c099894c845708ac30045bd8baa14ba2ddc4250b6f16042964539840e085a115c22b0c5114d61d48bb284bf273c099894684570184115425b8a522d92115c07100ea01cc13a825b045614e40388073039a07244b1422b84de09d42db81230ba208ac12f425b84de09d42db800d003a060c29a81230b8e1744115c25b045516de006801d030602840cd807100ea16f42db85bb02f614d42f0825b1316072c54445d1801a00740c1827504de02840cd85d1021a13ac30c85dd0be2181230dc07700e20c3a30bc17d0c2b102c212460784be180e0de866284bf01d412f8603026604d44e9460384be01c403a894b026225da2e3c07100ea261c0998a5c83bb07742e345f180ea05ec29a85e104b629e448b81ad151117865408a11044e29ca275c07700e613aa2e8c01b001a03a22e2c34f0a8f085c29fc5310acd14e64b081cf148914d6038807500e6257451c81cb147513ae19c83d480c3018400d809f01fe13ac1d8866a89d7027c00d80ff00c219ac12c89c4863305f45e9425f80e201d40398961145604dc4e041dd824619320c5c25f0315018600d809f00c203fc1d78bf30c520184082810b03ba048c29a82658ba20c6430141dd8036027c03080ff075e151c0ee406180c2027c00d80ff0a8e193a115c0710456097e4a789d7026a25ea115c07100e6062a030c40500c1062e4b38a2e81d714e42754061813e006c07f818b176618a403085bd0c2e048c12f4061813e006c07f8bb301d601c4039822b020e2fcc091825f09aa18ec30383a501c22514479861b137600ac059806104ca2e1212fc07100e617c44e6422b8456098c12f853f0b82185456b453f8246174429ac07100e628b44b281371385097e03985c50c76181c09180e10492270a115c4b3041a13542e2812304be14fc29a822b0496178230ac24b0b6d17c651b813712dd062e04f80a104da062a2eac565069d062e00d809f01fe151c0c5864e83bb1354325418b8036027c081862901fe00340ee85bd024603a4301833706ba062c18cc24d0ba9062e2f88071001a01d400e807312ca291c03d81cd031618520eec6290b9a048c0818101012a01dc038807500e609dc2e88a2d149a25945238905149604fc05a81dd009e13540ae850b063216c452a418b947a0a840c545d18492092c2e84bf389aa17122a3c07700e6151a56bc3a315ad186e259820d0492085c120822a8c2f185c1d1861a95af01d40398a51158a096c56b49c5897a13424b6c137026225b24b3c9c5026e259a4a7c1310266253a4c1c13513052fc625e83b109a12fbe0f4816d03391cbe0f18bea8e471cbc39182950e2d) (ReplayFast.packedGroup 6 0x1402b890f00560c2417f800500ae03244774193879604ba064c13d000a0004063800300b6015c0268137016a032427780b3124a076c4964157827a02f4049408f830610ca015c00500ae00ac034836911dd00ae001800500c6015c047892d03b600ac05e813d0002031c02680b300ae013449b8279006a136c0b08193123502ce28080b309e90176063809309e60d9c27d805c81db143c28584f909e602ce15b80f0811f09d41b5406380b6015c492405d89ba038a002c00305a20004016818706d6016c07680b30172023c0028ab500ba017c13a801700c50176168805b156a031c05380a509c613fc2a4807d0af6017455f836705660adc17f830907d62aec1dd82e0800b02e4168804d000a055c0cb84e704ea2b320cbcb7f032d139e0268005005a031c27184ff0af60174159830904ea2b44546806f17d1001609e80b9018e2d540d681db09c6139c27f8b530af60aec15b800482af04f405c82d1018e013400b8275159a2d540d681db09c6139c2d984f709fe0adc2bd408f8326031c04780b9014e029402d8993131e2dfc27184ff00fa15ec32289b2811f133c05c802d018e04dc047815700be138c27284ff09fa15ec071836709bb0d2c1dc415784ea018a047c0b9005a031c026808f02ae2d540cbc2751519055e09b813d0172055a047c069011d02ce168802d018e016c0268a6d14ce065c4c080690166005c531808f82c2023c5bf82b317b9065e0cb801714c5065e02d8a67005a01340b0805d061209d45388a6900de09ec5ee8b54811f05840d4806901662dfc27184ff16a62fa407882b5011e065a076c3b305a203b402d84dd04ea2b34554856d03522a3226ec5d90b9e03842da40ed875e0ecc1fa82d1005a031c02d804d0176137402f84e309d2094c28885d30b66176c07682b3056e057426c84f30322299a26ec1f500b606b4031856d15690fde1a484aa87b704dc098896e830f000406e85f882b300cc03480c7027a01fc05a84f109da13e426e84f30322149203ec14906de03c202ec0970016021a00bc00b002e061a017c1cf00f9000e001805d14dd000e02e805907ee0f6c001813d1441000e4a28001017200b402e805b00b22adc5108acf018e2d540d681db09c6000c27f83f50af600bc57e85b302b10f6e1fb89450002017402d805915be2adc51080c704e6253c5b74159827a031c05c802d009a138c27284e909fe13cc27e85110af6038c0ac836706960fd41ed803107710fde000809700ba002c09b808513550dae326800086d3025c0058084858706a454541938016005c0c1407f826e01fa064c03300ff02d403f4081894a0d8a017c36b07360e7c01886528057015c48740018002015c498836900020444482400780b2015c48040038b2e017a000c0030002001c47340018002240a001c2d100020da402e88f513f900061b4801900160004154835b055600bc064805708620eb447d805b00b226e44f589e706de0fda000c00306d2044401780c900b200041b789b880030324017831b0006016c02c8905137227ac0a4802b12a60c24500827513ea01bc026800080570bfc015827513e900ae059802b00b627ac026800b002e06b4040894c805f01744ff8003000f04441b4400386d2000c1ad89fa8007015c064805b00b20134331831b12622874556814906de15b45498a6b005e06a405c805f09c6152c27f80f30af6000c003819305850fde0d485da86d303244a388e9122e25141eb8bdf00ae0da41fe83f70c81251602e8057127123a61eb8bdf00ba01644ad894511d22884567836b12ad256e1eb8bdf00b601641698abd1446256c5694001817606b40ed84f30126138c000805e92b70dbc4abc1ad0bb5251e13a894687ef0fdc487494780ba251c56f82d315d5245e02b893e8c5306042efc21d0b1716dc21545138352144a064c0c9080a18a2040c1db02c2073c2c58081057213c45af81968193177c0648057122d193e49e830111dd0dc61b884368193177c064829100ba23d2064c6290bbe017402d8059009a255c05c811107662b743278adf143a293c556806b019215b4549802f02c22dfc27184ff09b20acc2bd4957822229aa47ac11111e918a63148654929f089c57a494580ba016c55b45df80ba27fc4828629128a0b444fe800b002e177c4a6c9e7030f10c40c345df80b627ac0d485de928b241416882d30c52016c02c89b913d627f450189dd017204f41d9856d13ce2e145bf490580ae23ea314c05707ea18a447d83f5006224144a2494b8a5a145c0dc49458c5225144a3c057126125163148057022224fa497c4a5093e0e3248bc111126123ae22a8453081e10ca314c8eb0c52044426a891705a60b44314803100b6005c57c892f08622e6a497c5e7154206a455e4917806223a4482c3a70ccd23a602e8afc91cf01744ff462980ba27fc16889fd11ce23a431489e691d3016c4f581a911d1239e02d89eb006210c44f381a911cd23ae4fd805900ae0474475803107720d6c481c05d11eb2b7c479c2d115b923ae02d805900320054005801706ce0eb433182d115da2ab450e8a6b15ba0dec1bb80b9027a0ab42b6842d152612ac5bf84e309fe03cc10f82128adb0064005856c91d300c4473c4d50bcd198e02e8ade8c9f02945e5464d80b2015c06e81148c97192c519813512fd192e09b813112d5))) (q (q (ReplayFast.packedGroup 6 0x10445d6846b02ce270a446c92d159a0b44567463792060f5220cc4190c6e2232500c71f0e660e843a049f5898626cc25545878b0e116a48ac17b06d1221e0e389c3175906564438915032a29da4f5c17b16c9279e11f80d70955275e5658a9503922b123e7c7a1037a1f3a4eac8e3037a20ea4e9c37706f62c7a0cbc1970229270e235847b03811d963b483a30ec91e0600c878093830ecc20249b3841e26ca4ddc607091d26e63b5878707421de2170c2e1038924863c4878507b21dfa443c921110d26ce1088026932707c40ce449389260d32490c1b3034a24821a1c4c50686084425549299252216e467885a931713145a3498390422d943dd497f81f608e24bdc4a9047525de5dd83b8925321ac45283a111ad233e1d283a310b920361d2880c910f2a940ca892881a703f45dc40d181a2034c25548518e82063c4674773895e22da172c30f173a0b942c847678ee60e941cc87668ee71dcc1cf8764908f211c1d2839910a1211e423839f110d25be1c984048b17162c10a496b896222ea4b3c27d0595258e4ab840092b7168c265495983021e4a4abc09d07e515d61db82b088b30a541114419865e0cd444443c388b215d41e14031898212ac20c8030929f091c3a941f583ea07424a6c53f06a10f061e085268b6706042d945538aa6160a2d9c5b30eb1251e0c78438928b15d422c4349804a0d222bbc1810aed1e9614b87a492830a6400c893d879210aa48bc29315f11716103832f0b8910f643f88c7087a0c0c4344907813a0fc217cc31f05f124161a084aa878315bc1e045db840e05ec2ed4903863e0bda47ac293165523a622388d086070cbc16f83a105260d3418188e78ab2158a44ac011004a0aa2441c40f17b101e60dd807903a91f9625984af0fc9216e44b83a7109508a610384b30451212618f83f084f3216c13c83951091216e44188ab10b5220e4418895073e210a455c399074a213242dc85b072e22aa424c88907362122453c4b3095e200a420c40d08e2116a3ebc41502ed144e0ef85128a8b02b404e82028a17151428543db8656126c1ed83628f3305ec10a4715848a0852347cb1f03051a2601f80848cfb2bec57f82d11281106e261841b095519be01f80c1010919b625284a103321112331c0ab025d194e26084aa8c9b16ec10e46458672012402283628c8322443ba83190e59174604782fa88470a5c21185d10b0518de19688a68c33236c2fcc4d51199176e12382148bb30e8414b834c8ba713ec3ea45cf852e216a2dec44d0f9516d614a884a8a8f151c1a945b382fe1bb212ac4bf04aa08ea2d6c32d0b79165e10384b709bd15ee25787988aef081c10a456d898608fa2a5c5bd0a71152619f83868a2313dc36c45078082022a280c2070492085227fc32d069d023e0128013011d13f603d830489f713543e344f789aa1b2227ac321015d023e146827f011d13ce154843289e316dc10d44ef8b06161429885650436126c1a844ed912e13a626a88a489cf05fc5e944e585322ca2271cb6b042e081c3eb44dd8aee098226dc8a309a6229226cc8a30907135c44b44818902235426988d68903135c26a88e4887b135c470427b84f61f1a1f5c021025d0f6e06e8216879315942c1414b8aea0f1206ac14b01aa04ba1cec5a30a52157c10b849b069d0e561ce83a710810dbe1a184aa86d70c842474097812e04721b4cba3167a2d921a5c0e117a10c5614b8b2a85ff2d9c47142e183da123a161c4d30fa50ade3e982b389a61f5213dc4d70fa509e61d083a3072a214a0f1c4b30f39065e0a98b5c832b06bc31b4193829e064a0c8c25903b905460a88618830f02ec5f2415981862f5a002c43d0009055e12c8bf0824b053c1e440ef83d22c12076c06b00da2e8a075c32703da02ba071c18103a903260f181a0817f00840078188817b05940cf40b3895208fa053c03b16e9025e2d6811e81230114074408787b6260c51b407f896a12c446f407d85320a5c38a406382c2077c0ca4037817e00da02ec33907a101360a78bca8063106c013402f81d606b4161402b883a0bb42324017802e00ac33e817f0d1100ae0bd817d0d1d005e3368677030219ba003c481015a120a002c49f094a2d240f1819c8007010c042400186d6016402b800500060004480805900b600b40038a15002e284c50780b916fe1394277802b04ea2862015c05900560da44ac402b826e00ba003c059000e0b4450f4019865e0d32002c18700020dac0018005005601f402b8019001600c415682ab07660eb417f8063127a243c02680bd010d01360638057010e04f413d831500de029c0528057009a076c0ab80b306de13844a0809705c100c6063805b00ae013400c800b006201a4019893d124a243c18a827b027a04dc05a807f05fe0aa41a583b3076a038c02e84fb09fe13640c880ee80ff00cc03480c7027a02d4048807e812f0eec1f5403180ae243c4778031010f09d44964031827a015c49e831500de016c49280c7009a02f40ed815701da0d9c1b78b83012e002c01883b90542021a03ec02b000a000400180a7012e015c00c800b01920aa417a834b00fa021c477407d80660eec063890f027a04dc07184fb09fe141c03e812512820f2c48340c986d609d4064409189e213bc27c80b301e202441598158819300ac184800500ae032403488ee8193) (ReplayFast.packedGroup 6 0x27261d689c880c7069c0314b3984a612f23b9c4c90ee5266e19b899a93cf08444f34229849208a220dc20f08352cde0228b3e95ef0f2c2c840b3894202ca49fcaf7127e0b4c167893695ef2bf457b82d512712cd60f781a096570f2459445538aa60b5a582c4b9057610240c7843a86e30aec1b84b01857625f257fc40f17612bee0708352867b12a4107812706792be621285b715a52bb61d48ad987ba100a56bca3301212b4e104821a95a3041455dc23d047e07bc5594a4b81f62d3456b89b3149527460c0857f0a5227442124a9f95a22a7c0d28aba86ef0ddc202472589a61d4a2cdc4c90901162e104858a838710442438aa90b36059c02081c28e3b110432a4371896a15a42bc837080fb01f438e87248e470a643d3471d8e4601f4149871c80fb01f43914841837a2102143c287059519360bf864c94cb135443a4a5f849a1f1a52dc24d0e85243601281c1038e07b4015490b82fe2b6410e49099212242c48681a914c9242e0d981a51215242652f8909035a296a1b9c373099516be23d85ae86e712542488ad311821f0c39e817f049a0dca56cc5b7084d2b5e022803b02352b4e25788c3088e2e32567c17f08d913d6189830f04fe0bf202dc07700b607c427a4acd81c21582561c4a1095208f2141cbad0506119255fc209030209840de80e3026a086a55ec33700a118e61d68bb28a33038431c835289cb0e64272448785de11aa0e1c08501362cb40e14471894e127c11d426788e2103428c42218442099a003c007090e0c842354ab396920672554c41108652a9e22089928187015c06180ae954b164c5ed49f381360274243428b863e0a2a4f8cbcb06bd24fe57c82d1127d2796276875b8ba6038428845c78eb6171a0e4c9e513e207244f94a678f26287626a87888b0f26cc5db42af866a161a0b8c02502e228741574a47807e03a2513c04701d115861978561077d26f606c812692c3048c59c495585de255a329c3370ca518861968399069d01ce0de807700e201d4039807b1332258416f81230c41021e0438954928b0a845334189801a00740c4458785be25141df4519948e06f42c38518860f01ec183425f84be26f24e7c973144e04d44e7497593d62e545234949826a25d2325c64b1291252e4a5821881030a840408bb09537008c1a28a6987aa14941e74a3185ce0f7c1e7420b80ea01dc2cc40df8416037c10b4a2d97de001423349df85d211920b1c4d50f2905860b08163042915ae183856b0855274624c821488bb038433a414b87860b7c22e849702950f0e16f83c284c308240de8260928f12dc4a349cd82fe091c103846c85170a2c1e382fc91ff246c1698a9a80ab00fc045405185420d72027c04f00a2015447f40b9817229a24e4c337071b131407d838c937f040c5d949b1866e2ea24cdc5350752011c1ae497d96520cb459a4969882e266a3adc9690eb604d4516497b88ee26c24b4c1370eb5257e09b813112bd2596250897a92a3254409a813112f925464b48137146125264b289508f2f1e5c4a4495592aa273409989de92f3271c09989d892cb276c09989c88f2f26fc09989d08eb725e409889648eab1d543cb817b0eb51d560bf817d0ea92a2e01d868e929f253c404448583e61212118c1a1033a08c45a44a8989a61b5a504cbed0381155e1cf84b1049a132c5a2879887ff0c7c302428385060aaa08bcbed166103fe09f8a0881af14d41d9811f07fe045c1af825302a6035c07f4525829e049a117c235045e09da0f4c13d0aae14920cdc16d03d2066a543c0050e5e10ca542c27f1205199e17783d48cab07c40d0463381c214e2146c4a507a20f5414689028a9b0c7c17a450586d611e423244cd88f2119a25ec26b04ed0ec61298276838b2d240cf4175838a07040ba846485631044233409796d6005629f8bd08017195426a8097056200540058667076a03a2158c3b1048a0006000863281e3153428280f0812f025c32a84d50562199a04bc65509aa025a052c12316e1025e33384bd099a12fc052805704b2025a25ec4bd0cce135432a4a81894e127c11f44df8412137a53ccbcf0875140e040843284cb12fc12b826480a7014c28140638442018a31dc06b0c7529ce0708b6a94e3011c154444587660d7a077c46701de1112533c07100ee0c42531c07300ee0f521c5c38d14160e2a52ec0f5047d295645e886b072e229219ec1cf07a904be19c833d025d294e0f384a91425293620a8a1c851f0d041474905898a24123b9c07f0ee5292e0c181651315292623d81e1091d291e0de81d0948b01140c14601837a27ac300845a94570aec45e4a1b85420c4a4cec29f06760d8a4cdc47708cd13060b38a1a86df13041b743eb87d607020e7c077145507360e78ac3133a073454741cf948a07240e7899a948b26440e58a84948326cc2f049778f461f343e8875908bf10340de845e8bc30cfc2f04387811e0bda0f3c977070d07860f081e708cd28ee0f081c0809301245a582a89473059c0e34a37837a0da2519c021174128ae13f8026944b09fc1b582f494470bec209827f08652876008802509e5286e05681c08607229446b88e310d6220418188c8943303044dd49578132255a50bc2090939285611d810b0485284e07d898b176e28460f7819c909321241ea4a0f83e61222505c323059127564ea8792925b)) (q (ReplayFast.packedGroup 6 0x271e2ce848e86df192c2f282d112a2254c4ec8133138d00c61b78031004d276e1428325175924e64fe82d113fd0c6e18d893893b3276416889da945311dc0774a21882a10ca50fc25f03521e5a38eca2915d5133626682f48337066c38e82b0926706545d4491d943e2884480491b811a06ac446463194e2246a316caa9039e1662315c9690562114230fcbe3091d17ce54b893303522ac22dfc925034e246a003c00708cd094658e843f175907b60f681c0836706cc128891d035a2a3a0d9caab036629fa291c1db00bd07f65b9886a80e718c4315861f0be616fc039862c81770b541698ada80bf02ec0d681fd0a46017a423c8471172227c1cb8864811b02344924ae589a61e4253ac1b7036a06bc53a4acd836a06bc53e4ab790d2135c42e4a71835e02360468ab694430b4451048f395be23cc4984a2992620b4c56f49f189ae1fea39dc72705be1cea2bcc5790ab924f614b893d0629267626b88d2928b183c2fe85f090330204150899d06260104042809d05fa2cba3dbc1af0875137e26f85a081cb25140408bb101ca039c30744df881a137a1b0c4a506c11ea624b83508f4f1e9c1d2839f0f6d1e9e3d483990f4d202e405839f103122163bd85db0e692116442884493730a845df4637867218dc02e492f842a1254265465581921954247464d881e24ba0b8c16502e10cf6108833c844309343264171802205c20efc1df04411da609789f08ecb26e43b28769074e1dd2147c2c5051d0f9e1f382f701562f2c572495f8956164c1ac8a709293132426d8399117522ae45588550732212a455c39f074a222a0f2c15503c9188616f8acc874703843104395872a0e8c45547978f2e257c4a48a288af712cc2bd454781c2151a5e2c3e717852f0626484ec977708241a04bb989aa1fea4ccc20913312ede26a87428bcf29cc07085e70a5d22161cf83a511092ece26484da975f09a411c4ba989a61d425d3c3e108012e862088342973b2fbc4c9846696fb11e43024b7584a609ac07b8238968f09343e64395872a225a08dc03d02352cde1d68abc925f104c4974b3395862aca572c05d063e0f9a55ac17508d12a9608a8b8f06c50f9e19c80cf94d2033c1ea40d3867e0f9c06948778d9a1e3403d8876920f0264483484f867212aa422c84f073221122a4c3dd0a9129761088a5c953303d40134341865a03845a3834e80630d04018495b9532256a54dc3a916a5256e3ef895b13822dca4adcb7312de212c35684b312b614a431987ae95331f7c1258720832f065c2004a9197c221aa541c47d08fe02ba53bc1bd09b9268e5f681c6926f0804247422b840e08aa26ec2df066a048c26e83c48c9f193c49b430193462b941808adc94df17f411f40eb81820222000c00101d528360008a0c868b00041a24a4b80022a0a520c00116e9107e000841e93eb000459b49b380022a6a321c00114950cf6000833c8063000401845af800216ba31ec0011549161e00085868c4700044fa460f80022e9a0e7c001039d182e0008a408bfb00044d9459d800216722f5c001166502be00080ae804f000401345e78aca18821e9c0890182123a06dc0db07a503be20b80ee86db02a404c820316710d260108348868f0a943018362807f022c25d803f06c50a6e04584bb00822aa2144c0010511057e1778bab07a60d1c093415b85360d72046c2d11569016610382188017057c046815a80030004005405785a229ba000c001048a2a442f585e70bd600041228a910bfa0db41c98a770c7a015c02c811501ba0ebc321832d069e159c29886230c1605ec56945eb800217ac126860e95230edc1b64a7787660db24eec3bb05e90e461ee8390922706ac4894927952229dc21a8a98836706cc493457d8afa161429d85210a622afa4e7c2950ad5258619a89608f2b119423581ed141115ae03d856a841b0834104879483bb10240ee4241848208b24aec3af0805097e4ae825e9303260409a813313b926064a98131130125764e781370262257208cc0fb02312a3603d895293332bec0708b4680df01b4034806f13312a0e54d8360945f008c0c9487f89a621fa506c4ab068b0d1c1a28026940f105c255498f864e0fca16cc091144e10ca0eec5810aa2163421382d9035210ea0a0c257097e077209dc2bb0c9503fe07f8141027a051c51740ff81fe04ec0a18a0c81ff03fc50340eb80ea03aa0e5ca83131e072c5464b1596fa132a497c92f16291da61d283a30ed12e6e2d986fd172b05f40bf875897170f7c1e94125824a01341af4003861e000c1854b87891a0ac25c2c17f0b15175620485d480a301442528bb0893b0e6c19a83d909392e0e19b83ad06b92dfe0a7812a84fb0cdc1d6835d139226c413e8a0a96eb0cdc31c83ad13922a6c13e835c829b0364095814d175d107e4d98027083e17c2557ca95159606945574947881a251a5b8c32105e92dbe35c83a50d592d9e011801301d12d7e5ae821c925f282c49743c182460cbc1e08b6a83df2b0c0f780b296bb1e8c35280e110412d565938a2696a70cdc1ae4b4b894e2aea567c209159d207619f8b4a8f3f10cc554828c8d43207435080e10f3d2d2e1e7833f179a2e641c44b4986a614fc5694b478a7e086a5a2c3dd08012cfe1be8b991799036606c812c95370394073802685d70bac54d4b3d80e22e1a05cc0bb0171) (ReplayFast.packedGroup 6 0x104414f820b054a17f42f8877305ae28942358bef0582133414d81bb01de0a4413b826308fe168c2d384650a7a15441ad839d04ba08a4352824d0b8d11fe264847e88cb168c2d3853d0aa20e7412e8229049a2aba16bcaa903c20a7c10580f1054a17f419c88830822132422982d704e209d42468465145a0bc411c890d0bd50b5e20884c91552078414f820b01e20a942fe83391106213c25685f101de0a441298b39109209dc090826305ae11fe26584d508fb296c2e942d78b46169c29e8551073a2da44128813106a0b5c416439d8f5e1f343df82d70f8d0d1608f83b901f60452128c0ef0b3507861608aa9164e2254077841101e213245aa829b04a2111c261839d068a078410182711476026415884410472259411d80fb13790d162088aa9068a0ee42f08b39067a00f410584bd04ee03145988a8305610d165548277023e2cc401e862c84a32aa45aa80ef05822c9c44a84110992114c5da8a79138600f4512811f022a2cfc1dc40ef93820b0426480f101de09441c98aa904162d541ce8345007a047a198c4c908a50946129847c81df2704078841106620914264847d05362aa41058b5508a622541ce84c3068a2d1401e825101de11fc22081c108d610041e58597975214ce12689ff0d2511f614d84111552082c5268b27138629e45da836b007a09dc134826b15550cc6198847d15520b0414d841101e213245aa8453112a2c9c2618b4504a203bc23f81c108d610040c985c7151111f62648aa9073b10442298895125611f423f8605038211aa198caa90822111c5268b27173a0cc41608a79176a00f40ca867b045a1cd2198c447082229345ce8aa9164e0b0453c8bb5007a239a160c25301e108a6385870d0e120b5c38741638f021dd2078c1630e0e058c5e780f083a7074c0ea416381e2092c12486fc81e3058c07887e9066203c40b182290b52111c526819f05810cce38b839f0e550b061e982c0866308a407885a9088e058c526819f155212ec160c73510de1ae43bd86f9113908a60b187bb01e308a41d280f10fbd08a611480f10d3608b607085dd073a132a114c79d01e303c427d80f10d26058c07884b30b52111c526819f045a2aa425d81470996168c2af82290df908b607884b3028e132c2d1855f045a1bcc37888f505261bd437b8b81011e2072116c5a901e2058c5268147088e067c25984cb0b46157c1e982298f6a1d643d787cd11ea01ec0c787bf075e26520a3c3a50f5d03c607884b3119e132c2d185290c6613da078c16301e2051c554829116de0e941c987f5065e22ac56c885881e316a40b180f1028f12cc26585a30a5218cc33d85590d1903c65b783a5088e18cc29685270b1a219c2998399074a081c259872110c6063c20689470b2e10ec114822d08e60cc419982c1028e03c22d4c4d3100e058c5d984d30fa6134c36b84b30c6614c42d484cb074a2f823fac0e1129a18ca37cc18f02f601ec4c24559896617ec2ed430784ea14520b1c9c1060e058c12682491001058e37c824b02c50c1e4e084d50f1227045b989c109aa21d43fa8bdb17ae27045ec84d509922ee40bd85db0a5a145c2ac8511088e0c1c0dc818f11a10c1e16a83068feb270450e8bd9088e2f5c4e08bdb09aa1fd426585a30a52176c5dc47f5895e12cc3fa4bdb938213ea5ecc9c10b352f5e4e08bb68df3135437c4afb95f6092c5e7c24d0f392bee37e82490e0d239e0ca86fc89fb239c27e49bd937a2122558cbed022e28ec13b45158b8e2e6408a40638316097c3cb80630a2a077a1a2cb27112a0aa41a28ab08def006457d86f693e70bbc32489f300050fb621f83ed17592ed644a82828c0f2e5c4dd8b8e87a7022430383d2970f123451644cd825a04ac01080a9038213320e9c1b103a529e651d8b868dc7227444d86e30e6926e6269883892570ac45d681c1015a1812491ca2907da25ea371c3190ef51b86149897c8dbf183c5064685902e0b7c4134683851a29a409380ab05ed11a60d981cd0dc21b8c48b86de864b0a1419284688d030eb45da41a5805e248c0d2892a8cff1a0c340868511ea19fa45ac4d50d0d206614e88ea8d7701045ea414b8246052a35ac4b7031e29e418c46b385ba166222ac6bb0d660cd435a425184a21152400c4d50e011aee197832d0d751ba637487ef096a2002374c4b7097222d2373c9b910311b963be807b10e11b7637486e70dca029436e4bcd85de16e2133c0ab024d07e60fc8266945728ac435497987ee10ca1e8c2a30865033e06782f7120602ac5e583d092a321841b786cc884b0aec21244cd899a270a2c9c95112f2254a1fbc59307ed2f1e50c808494db16bc233490d82a62e6402e428985122434013490f978e2bca02bc90f00ae29b20bbc41102ee18b20d1c0ad03452f1e0108a6885930a141648025178d2aae06280ae884b102421b8bcf0849107620e890d921a2aaa5e3c41d13852bd623181c6903b0ebc1ee881c95e711ac0f6846485930b241928285015a2ad24e1c9c308c90a0e0e789c305052b6e0118ab0959b07040034ab185e629a2555c2ed08d529965328880909321241e84a8f91ae23241ec88bc94ff0ea42024a1f976e1d4a0d7c1af0b8d16fe56685be835f17940d787969237246c47943e387ca0f8c2f549ff943e17924fec28506192766579893505a22bd2018c4170061)))) (q (q (q (ReplayFast.packedGroup 6 0x21e42618220850309440b185b30502287426a8bb7051a161429882ab96ca20b2146c45916e50a060b189c1028d035e1c9835f06760d94155803d01ad094600281630dfa2e543da875909920a3412885850a42075415b81bb0f4606f43e8896908a1094622c87ae828f051c128886f0d6208b41d2883e84a316cc12882c10a5a1604215828105321cd2160cb6516bd0a06170822284a31dec346829901c2177a0a3c6fd0f761d643da8b950532088c2c1855b0aca13943df87bb0f6a13543e382990eb20a3418282dd17021f0c0a3894082c7001407182510992186443b878d0f961d1c0bd816304a626220b1c4bb00aa02245df816284a31b343e5889b058208b2110c97b1452248c5768b1c81c708845db800504a208842fc8a1d09aa13243e388750ff6176c24089cd0a5a234c28f89690376038c03d86c88443088400289c10e6a1bb43a387290e0e1bf414c8281055316dc2eb42219382001416b8b9504420aa418385a305c210ac4ad85830b0a15942988983074a124c26543078fc21ed4437883f074a1562170c2990b690aa62bf89d1055210aa110c68d0ebe1dc43ac877b01c20a6411084970fe90b5e3e587ff0f1a226c2ac82c1874a2182154c2a90f4a1ec2154c4590e4508ae26484d51772174c46885b304550a36349807b0f690a0637687470aee1bf212ec3a509b50946264800508a1090e4e48443131508de4058399101905161058aa917420512114c3b306b903be1d680ee84230cdc1d68a4a83f710442358b7d056106962628391167e1522017c02f034a24620f0c19904850766420874e839b12945a5418b89a625220a2c2a5053e2512078cbc517862f2413f83e681df0cdc4d889c914160a7c1ae400581de166c00280ef01e20514223827d028505162648005125203be4b7800481ab034416c403984be062c2f285130f2d001600284470992120400282c1007101be26481d88073111c078806f00720732025c4c9056e09345d4403981f603bc1d780390239001602589c109921204078806f0096270412980d508660014138847081ab094c10080eb171e0a4413e80d506b6051428a84f681ab0514575404b80961324240804b0582078403780eb01e2132452681ff08660674253849f1502284c1438b99077213dc0438101127e2dca025c04b0661018e2198a8708e1012e16081e100de03ac03180f1149a07fc219819d094a129c24f841301aa2dd452e823f0596049c34181fb020a042402541fb88060f5c0fd8087020224fc41f884b10b2219c31087ae83f71ab435889170d7107860f084c909020b040f08b5500de03c42648201171e0d120f0c33105822c9c44a8b5500de03ac03180f1040207fc5c7819d04e208e44b28b99080210141bc8a8506fa29a40f085330e9619ec390813b0e7107863b9851509961b4422a86a50d26137c36a41d989a60adc26d822d0dad073e223859a82c7100420283a912ad01be0378447099212044e08162839b132426982b715ca2a445d488bb107208242ab416380de111c26481630901071e3dd824d0e69058e037840f086612ec5aa8b2700de111c07882c116720ec4077812702c600f45c781cf12c5058e0788115046a165c499407386ee1002037c06f17b201ca0a8c9c1090105163b9847f0b4e15441ce811989aa296a037c07300c603c4160806f023209dc0a88607028905462198503094a129c568414586b60d5408a842d0b3d0466039806301e20b04037849f08660d6c3038277046e045207ac3f1064e123a037c0f100e6018c16080f504fa1dcc59c89c108fe168c2b882e107a6122c5e28769039a0fa403788b50dba02de126875880df01bc4eb8acb134a2b145738a5115e202dc0ec8317028a0ef42fb81fa81eb0dac1c3407380e6166c26480f100c60b0452681c700e603d41dc877307a611fc0e685a30abe15c433f8119039a10cc25284a7093e2aec5cc879f0dba09dc0a881b30202021a08cc063099203c452681c700e603d41dc84bb039a2ce4593812705221dcc23f85a30abe046426a816282331324424832b069a13b207ac0730b3603c403182c1149a03ec50984a7042210cc16c86070229035607d83af0c9901ce07881190866129c24f84a505822aec07a81e1023210cc24f84a501e2129c1608abb01aa018c2648453082a071c20980fb045e0b2c1e9807300960414234407382121012025c04b004e01cc1b785cc83c3046407880630866129c24f84a5051a2e641298aba8233046419841cf964e225415481cf050229a208ccb550232018c07889bb171e07841298b2704ee04541198237085a0fda0f0cb8f16aa03c41298b27167209dc08a812704d208cc11b8b19001a2c341b58b8a823303c45aa82c101df0ebc08c406381e203bc55481e1053e082c15285fd082217c4031814389aa2dcc1cf88ac80c7018c223825080c7078455482a501de11945cb8bd5095a0d6c183846509922aa40f08453095a09c41ad80ef01e2104414f820b054a17f42f8877308fe169c2a885a30a7a0b5c2468bd5145a133415881bb052213ec1268229174609740a180630cf50c1e26483070a2112b607780f109922aa40f0845308220a7c10582a50bfa17c43b9847f0b4e15442d1853d05ae11942468253056206ec1488aeb09f609341148ba30e7a048c33d446581e2132455481e108a6) (ReplayFast.packedGroup 6 0x36406d85bf0e8d036e1a4819c802f03a406c824503b2113425f819102ae2d0459c80f502be09a43a383e7039a12b4093801701b60dac5078937015d005e1f883f716ae043c3038313002d057e122827681d3076425f824501d209c411e40e981b209140ec844d097e06440ab8b41167203d413b826908d21d1c1f381cd095a049c14484eb02be08fc508801101d2022c20a83998d9a0e643e5441590ee254a144c245097e03643a383e7039a12b41f88b57021e01941fb823f041e0a2400bc01704be1b321fbca1106930d2455943f1848a0a0408a8ab316ce2c5a1f3c23502120a0211ec48d07cd07665a084bf048a055c1b6844f047a09c40ec8433094a101c20a81cd14222e64084884905021cf438987430dfa1d2c39c84430e410766122823d04e209a42538b41089e0db425f819102ae0e4c21684ad05b2049c1f8884906560a4412284d908be0d3416e856301b6163c4838b8f022a08d414086ed03b21d421f8c44f085a055c25f819107ee11c421e423d894e113c1b68157097e13a4275823d04760fc4543822e89d712a44de43f19682113c216829106da12fc0c88157072608f411d84ab045e0cac2a283f101b60b7422fc27b09b20d342b1858f09d6238446e879108be20e2275c99d09ae07e4275873e89d3129c227836d097e064413b80630a8a10f423884f5167a08ea21ec42504f613640fc843d11a907e64ce84d70f1220b4468817b03f1129e22784bf0322055c5548411081609a456684ad041e22544f9897888e30a7415185fc881712fc13b854516120f9e516847112ca2ac21ccc0e111350df606c82df919a135c46c40bf82ca02fa08cc2df135d03661cc80d9023219aa06cc119073203643ea411b89de10aa06cc0d9073204645c4837d094e130c19d89591382046c18bc84709d1046e30a85850236145418b83e7103d0c5e2058af9062e140a28ac6bf07de1ada274c8370da622e45dd889e894f10842284465841225821bec95910761d4c3c986d91382136c0708ad30a5a160411182971521046e2a185310a421aac3b58865157e204206cc3990ba614541cc8119048a03643c386c70e822564415811b09da0384569852d0b02173c111411b8842046c3c386c710560c5c5b6842109ca114206cc9590a22036427480e110762b4c57c852f092e15942ec886a81b31e4c4ac8421030a119408d883b0a22108443580d9067204bc4e78880825f0bbc000866712f6129c24f8b991575036628888c9151e0fa40918a3f08a204bc06c837c825f2c0c097451587321202289c0e10e65140e3bc80e10d151396261833a873309941cc44df8e720fbc3a7449382fe24f2212c4930ea1077618a81dd0ac5106e19b841b14810e665cd8b41097e06440ab839309be0e6427286a7109a1eac4078bbb10850e662258b41097e06440ab8393084a212c3d7839910a910962128297127a1b0441289990f7d109621088210d7222743dd86e30ef6222c10484090afa108c25a8425093a2284437846f111e24dc177800289bf137c42e84e5915a24f444b44df84f6136426b8399117512b625f8021033a279a24ac4bf166608e2153c123147d03f613580fd04710a061408a7512262442140c1b1034e06d448f4017854e005c2c982810f2d124e26b874288e309c42338a2d08e111fe1f4847e890f24e447d447f951e2812234c0af0b5e0dac55a42e787be0b9c06d44658f26238c36c87d5062e20ea22cc09d05d2000a22ac57f17a5110e104849c88470a542a985d488070f7c200431783020c5a1f7c32d072e108a1f3c93d10450ef6057836b000500065d58649090e199c483814f00010ece51588de87230ce44244119823227045c48390873b1e9c1268332873324f44098bbb0d590e461c887bb0f7e1bf43d78b9512790e4612685b30e421cd449e8738870f0ba455a40b7816e1bb21bec4c3140d0dde58d800286670ccc1cc83a50e310cee4bd8b1d1451090e26185fd142a08f40cc8a9884232d5c18940bf93261cbc2474091817e024208dc0fb075a27242288243058a083c2fe82111366046a054c0a901561222176c0f7022900ae01580268457298c51880ae83e70bb401341d98e96076438941eb87de2d844ef41e382aa09b40f581f308cd035e0c280d6828f2bec0a381e306ee13545dc89cd0e85051e0a381e30b35051e1bb81e316c60cec11584d5082e11dc4b4882d176e19240dd814683c727040f1437797b6078e0f1837709f5078e0f1837d0d1a1dec0b1876c86fb27442d1837d070e12cc4b784ca870f1fa40b187de86fb27442d1869b09662dbc26541e383c625bc3dd84cb0b4617043d743779772287425989d10b46216c2654351974e186c49b848f00060b9c2f5433b88420c1a18bc57d0c290c1e0c2807c860b0924126867085c30a641a842d7882e188a03ec0d700fa046608c84fa80fb035c00289c105ae09343a3800501ae270416b824d171201f433d87130b6622ac4cc873485af00143e58b890dfa1efc3ac87b50f761ebc27283c908b106965c0828503490a362f7824d0c250a060d3807c84a3102435a422186722b6a0adc33b02b5058e1d2822c828f05fc1b484d509ee048c45f40e389aa20b206bc00501c6058c0a382510b660a043b889d10b46135443f8875044216142988215043a125406e80d70995088630a8bd310fa)) (q (ReplayFast.packedGroup 6 0x80c09e80b102ba07a428780cb09f214dc079824f0f26136c00b86d8818705640618109175d029e223836d07e6072c08a8b990f3e2d341638a9106de1b6203fc447048a2d545cb811f07260a443a982b70f26136c41d86d902f62662032c1a700c6111c0b68083048a001c0e589c106da130c03288eb169a28cc56b812700fe029c0c8840480ff04541178753035e1b62032c3b1048a2c9c5aa889500ca045403f82330c7901965c7809d00c901fe1d88245023e01fc08a4065880203141f98065067a1b7a041c245000e069c0318447138205b404180d111d62d6c18940d1881e0a7415180d1161e0402068c4c301a2289a080c11f04e2090a041c36d081e0ec413484050802052c17382eb058e02bc08083130616020c1e386228203103c2618245054611c450686230cda0664242856d179a01fe1f3875280c7001c5c481b7048a001c0d381e70356074c0ff89c102562dd42f5816d00fe2b5c5aa8b670806018c2198aa90596098c2468a810ba204040828329127e0f5c42986ab0f5a2044232885680ff06dc00381a703ce06ac0e981ff138204ac5ba816d00fd04ae5438171033901fe200831d07ae10141c982450356270404485eb063e0c9c1ef81b1025601fa0d8c06702122e3c5ac8a81086501fe0ff8245036209c403f41b1975a09142188beb036206bc35586af14e2193a03fcbad03fe2934031819d052206c40d786bf0d6e1b3c355807f160106c637586790e921d340d8873b13521e5a0d5c1ab0761079e0e981a7036e001c0b68099013a08044dd82cd13820a6c0628405021e01940ec8a33024e0ecc32586d883b3104452684f30866008c14141d3836e001c122840103a22d5c0ec800303a61a2418f82ed0bd507661228007034e06dc0e88b57080227040b682011376255c1d88bcd01d20a043a941d188020c3c18f81d103a617ac5d384f501fb123407e41d3897a0ec413483bc83a308044aa89ba8397141c25d88ea836f05b422941b18cf201ec39341ab938e10020d3c0071712001c06c816d0f921e2c3a2817b01b220c4104885f116227043658899072e0d020b6c265000d05361a88403091a283c13b414b92ae0dda097c3a9157903d63e086910eae1ecc3d087d10f9e052a00bc17b0681001e00b800709aa03d207ec1ff145a0e1c5ba85ea81ef1c8412687ae81eb1c6c12687aa800f005c003886a81e3297c3a14017802e03c4003847c81e3135400b40ef968e1d2a069c747049a1f2a05fc2ef14d1005e00385d3044207642238007044207640fc8017017e0594122833f098a03ec0e68abb0686081416c80d3134603bc0bd86d913aa2294070821b13c214b4545851f11ee06dc0e840ef800e1e4a069c4c5067e03ec55d820f039a0b243ca8b9d01a60bcc178897f0bd6182c134846900ca0d1205fc00703f202fc13c879302f61b6445e88a5177620ea05fc221000e07640fc8017048a03bc2238793017e03c41c986d9117a220446f89d511c612d415d807b081a074c28e854f0aaa1edc16d40bf867203943738645017e2f2c1c840ef800e07e40ec8221002e0ce4122841101ea04bc1a384c305361e4c0bd80bf0722049c5cc802114662e7411c8a791662072a05fc09901ee09ac13b8b7516162a94543835b0239005e00385d3048a07e4110800703b203bc0d38017060610442238255017e293455483ff138502fe12a82c9149a294a00bc1f9000e08840ec80ef034e091407d844701fa005c0a68b4d086202fc4c580b30bfa079c02089fc829b091407d84c5088e05b200bc0fd01f6131422381cd029a2e8420e89db05b2005c0f340fd888e03ec59180fd15ae019c08a40fd835610440f584bd170e03f20d5c4c501f605b60e68433054611c414e86070b0e03a44c5401789522b0c0598a1302da2d3c510859906121e4c00b86d8834f111c0d5800707d20ee413c8a8f034e06c412a8aa28357001c1f483b904f22a3c0d58447036309e41dc83e9151e069c11d8aa3062e2b5c51c847f159206f45ae41a787d22a3c0d881b5034e2b544a18ac1172e2a1a0d5c4e5082208f40af892d16ea2b0417481ab0bd62b5211ecaa30362069c56a8b87158103be11081d9047a111c077423d848a07e4110800703b208f412f851111922db444088bd1076275410484dc84bf08840ec844703b2104412281f90442001c54783e9047a0954554829f0f26232436c883b099a05ec153425588222d34496815f05ea2dd4056809d047f2c94536423d854203942238211169a0b2c11e80e505420844373831316ee19bc48d423d885e111c2dc815f05d22dd42f5891a84771de43be868b17761d8211acb0708c22bd44434221800e12020ecc00703b107e6003875283b3036430c4165883609f20afc165173903d619c8411109e08841a385fc802f05ec12f4007800e112c224837c800f005c003844d0309001e00b8185086210bc5a68245168212fc0ab80f5169e09a4592800703222d3c5a6827102be10920c8c03b021229ba0afc2cb048a246c43481f90f5d03d60ab818508620db412284bf032209dc205872f16b6095418984eb087903a650882350022008430e40db834e023200bc245097e07642268b4101b2055c0c8801704e208040ff849501ee04145cc810901b613ac11d8287033a004404285a512a1036e5a08245092a042425f819102ae) (ReplayFast.packedGroup 6 0x1ab201cc0390a322212031c00b036d011e18088f3107d00de40888650ed61eb438f840d0c01008e20984328017008c208800b006e2d6c06084330546021201bc02300161044524820b04ea111c01b80fd034100de0058401029a082c2088a49006e02bc0a9815507ca0c4c1508023172e113411c8447098e035408a40378402008e20283af0016123c0118037061e0bbc2088433089a1004202844706f214141eb820b12ae0fcc5c7859d029e011c3908277167204440cd89ff0d59011e237839304ee2ce412281110336018c01e4037801610440118bb1089a10cc184800308022924202846b006e255c24781ed004202fc250832b0a4a05cc1dd80b1088e2fbc5ab829108de0de422b83f505b2011c42a8073048a042c13780ff0e4200bc484815d0a1a138405080430d51028615f82bd05c62a7a039c0a30e41011e1bc83d70726011c0f1826f000e27ec5278a6b026200f2023c393142a09dc122803d0086011c0ac86e9057625f40178732808f1dcc26585a30b4214a42b48b43104a1efc539888a8087237c41a87cd116e179c44e403d8da2033c3b984cb0d820dc42d0403780e60dec5044023801610042028431165a0c4c020808512ae274c0c1400b801600dc011803b0082082c05c80c50b5e2e9c0ce40378142008c22384110a0a0b34005844d000a00445ce88df086600f40678043008e004c10580c5006e05b4200403793fe071c325400b8156270401b84470142034c0808773000a2de456b84050b3210041c9811f07ae018c36086d10d62002c35c410181a602ac0118b0b1382113404c8411149200dc00782d908021014089852503b210c413b806304da1adc3578293020106762088505039502ae200819d0046111c208815f091e082c14d80c50b3a16bc1f080ab125906764e081d8819f19e40ce802e8173123c011c0230416111c2468a2d04e21004055831f07c217aa011c48d1759003e0078023146613ca050c411014210cc05c861f056102e60508479088e02e40d280cf082224b421940b9968a02e20e5c92d169a0bd205cc411014210cc223815f017224b2050ca7f08622d140fd8a4d0141071e46f873705761c7a0dbc431088e0c4c0208bc683631d5437786db03021c0a0d7cb9b0e8e06ae3c6817b0f9506a61878a190005069e00384d7100d04a61e68128823f28bc08f419d8d7e0aec355419593d227b40d488fc8323112c26c41898eea136427681890e5a1ee40c887e3000e112c40d889313d616dc32041918312224439687b902fa176c296858108962f4c4494189889a13b20b8c7c50e82091c3fc416d829e047c2d78bac82b3222441185190f790536174830e82971044177833f121d04fe214813d8aca1ea209dc1bb0d660f12095c69901c21f9a093c7270f6605ec3b7411f87961532084c3bb07d104060038adc81ef140c3ab40f38992206400240ef840e063c12085da81d305ec4ba40db91fe2a8206cc4a909420782069c44d01a6001443540d390261ebc0bc844d088e034c06c40c3800e030a06cc44d10d5034e07b8863095e2c541c9840503f903463d78b65102502ae05c808f05f6153417a8253013a104403b80ab14da02b4226800712ca2c940e08a09000a2aa452684c5171e2e943a98a8f0be5032e17a80ad013a032a05cc0b9013a033e04782f4817302e42178077169a0bec17a80ad019702ac11f40c38fba1c7c12387ac8173288c554844d0c0a02745c781fb0822001405c8447014205cc526827f07fe0a14061835912be0d6c2638389137e1d4c3ea886b01962022061c605013a2e7c14280c3066e02da061c4450185032e123871c8187030c4ff85108187018c33c40b98172288c554860503f602b405583ea81732d34519866305e902de05b87490e3e19e409d8736816f27fc34c868b0d221afc35586cf02f60aec0c78a7a814f07c4220823081470a040ca40a1846a24aa04ac4090875021e4558a5480eb1d1c26f873480e30b2c570401f8102001200bca890db1001e0038017003e1124146866a803f001c00b820b00e2003403a801d003e11340c1861b000a18d4312860d0cc217a42e485ff00f606f40bd8986803f001c04a800d1616021a00bc0070146028404f8095003e003406c86090bc60624126865d097e15d40ab81410ca20ab43178b0b058e005c22584d70cb5005e2fa8016810f025405180a1013e17d4006801d0bde080c0c1828080ff21c41cb883c80cb127c0e64063930228d44c0896d1395012e2c98087059e192a01cc5e5017200e200bc0db0c61002e15d86e0800f001c5c48065002e01fc0028007009609144e08ad7088e2d341658507146602dc07b81c700c60b7449680a717221cbc176812707ea09c42188057011a0dbc4ec800b027e142c0ef40a7937606aa031c0a7049a1efc3da80630d25029e39c867b00c61ca203fc245000e0194025844703a201fc041c401178e004c151830b029a164203fc017000e012c032844701de03dc12281d116ae27041ce84010ee6116403f85eb0cde0bb203fc3d7048a12f41d8814b01d22f340e1828105221ce458087348097012c00b4065802e0364069406391ea0a4c27e4017800e2e2400381a702da018c12284471382020c032807f0a8a0db41fa821f080a10041c983f30186029c56b8b67020a2aa416380cf10d607bc02b891d0ea6))) (q (q (ReplayFast.packedGroup 6 0x30200ac015043901b6100827680d70c6446f896908ee06ec0fa848e80d303b4034806b00da036c00386110bda135432b80090cbe05fc1b4862681b7036c00480df00d1036e06d806881db01a4269866481bf135432b40db828e197a069ca59148610d452b40bf932e26dc21a89ac80d319a4313800100d601a430885cb01da150428483b5027218fa05ec4f709aa1d0c0a380bd11a6185c2c28531000e1f1c4f5882c817b13543a1817d028e001c41680bd11a20c642c2853116ca1f1a05ec4d5099220b43a1817d0902051c003842112d206ec3e381850b160da403e829102462cb445f40bb800e132c49784910b7502e60a385f8814302843e3407780ee07ca057c46716e211aa047c99711e206b44cf4075811e1b2202cc18f1571010e1548576800309640004039896e03ba012c17f05320864296852f0b0204fa000c001138a1efc00086fd004a113400080b916821ebc3ce87cb057609443ac40258002009426b8b3b0f8d00963e9800181722c445a080bd0002010c05e80011682201a000c44d00021d1c226800101722d0405f87fe8003134425080db167602e401c849f162227145a08075000205fc01283190b0616142b2853100b21f7c3f8831501a500963af80250ed9000638382070e42102439c87430846127439480010e7901d626884a101b6113401c89c51682037c057835d00e902be5a08b1109a200e405c84a101b6037c4e28025100a1fc41f780d2804b05fc103818f048e02bc556894b004a02ea06fc72110ce05fc30a85850a6201643ef40db962227145a080f501fa113406f896710c206140d780da81fb03d405e8b4101fa1ff4218886901be1d4459d89c51622259c05c8b410fda0aec3fb839b01b61c740da893a81fb02f405c8b111682010e021875081eb2d044e280f501be2c444b38421030a06c406d87de81eb02e420482910072081c2d984f1084d037e5cb80c5171d02f659d80bd091602e405f8424817b02f458889c516821fc406f84310fbe259c07a80fd072e27043f440fd817227145a087f10fbe0aec3838a9d02f61d7a07ac0b9138a2d043f887df05762c4405e89670ff60e6c57e40df89162c4a069c35d0fd102f605e8b41167627c205ec4d70179032e1cb84fe817b2d0458884d1093e02e424580bd01932cec3a1402585960b3401281a2818b2d4413b40bd831e091c2278aad017a10ca05ccb41138a2c4405c8b3b116e200c468874b10c60e6c1238aea80b3091c02c40c3916e200c44e88630e960cb41cb82470a95030617b8a6881732c443e6403980722c443e680c100722c44054c6d101c2227201cc0b9015200e40608735048e1eea060c4d1094203741af403989a20374250835f017202a45888b410e6a063c01c40b981720384054867b017f2c445a08042817302a44e287bf16761f1c37e80b1016f0cb422687af0f962c142bc85d881632cec13d4043831e010a057c18f048e05fc55680bd152902ae14b81dc8153134406e84a116821e741af87e901c21a6a053c8ab1382050a050cb6b1059023e1ec86c2803b135c3f6400d803a00340c1408781c2020e0bf821d121604f4297402d80a20012009c02d002501fe5f0800916e501ce42887f880c7058c0c4405f882224b404780ca80b727ec2678a02809f05fc22a4047848e063c5564043848e00e6556803581922cd413b40338dca1afa009c033006a23b2005cbb1000900260098b4513821134005803900121b64021886d0f6601fc09388711776205a021c037114a1f5441d829314aa146201cc44d10d6002e2238039001200140bc84c9002628cc5a6800b170229a41958773010e00a426585a30abe14a44c180d1069a0d3c1498b5d162a1ed2005c0090016240c200403980260ce4114800908620012014c00715f5004e2008013009e00a4247827315de001c0f24029889a010c22388df0026002c0048b8907a6013c023824507ae2dfc07a8039081a00a44118827055e205a023c44d0086111c46f8b89009e004c00580090ea60f4c17c83d704ee07fc2028b7f02ea03d41c98039081a270420c8047000e030c12387ef142e1f62023cae9008e2b1a027cb890016263c22380a88087111c5c4800b0086123c054898e808f1a140de876f0d161e0c09183c2807321ec46288370da61e3c03d812312e1004e009844d001a0074004866b03060012009c44d00720f8c0058039008e1f5400480131075011e2238043801200145a68a0b00160be40048005086228cc5c886bb04ea011c00389c115ae065a01cc46f091d00de3ea8007129d00a63a988c90db21e4c4ea81231229004e104888111c622f446486d914ee1e4a004c44d00161004031844703520a2c01c8a19063e021400982fd174e08ac0eb8689010210145a282a30866101c57b82dd00522d5c1bc839307ae122c04181ff06a2094c122826f0216029c23780ff0012237c01b888d13b2023448e805f044e23ec01ec12b0f3500263b984cb0b46169c294855f031a16344bb803d0086037c21b843902c2002442a83a31095002602782bb123a0ad432380088073018c18982a1080a100400582e5168a111c187831f085a181c5d3829104fe2bdc14582dd06f20e4c1eb861b0bd6123c4dd846f00b6167413b83b1048a044405b88a7098e132c25585a3040a14a40c68977042e2d7401c803d807a) (ReplayFast.packedGroup 6 0x146c2bf8421035e035c3e88bd308561f34148831300f225a2065c14700d2168c2bf8421035e1852062c0c515c9031e1e7804e818b051c00380690b462744161405d80ba013a05dc01300fd02e6149807e814f14bc2b280cb00fd00b6034802c8127060410e406f8faa082441d406385422e0c03f8b2f163a045202bc01917b100b60018005003200a42648057005a020457f839301ba229c26585a30a52134c15b805f8a72201a02bc019009700a403f80498992097403740198052000c03f800900ae004e26484d50ba6018c27b400f8006111c0078aa900ae05e403f8009017600a409e84cb0b4614a426a87c70a02018c34a400f80fe000c0048057017600a422384c9027a132c2d1855f0522004c001800f00ae002403f80bb029603c2009c04f003213b2007c00300ae00140248003000a082c02f800f0992000c2238057098e00241dc8005169a276c2838ad702f201fc49f803b16162a2c5bc80990b3204a402580e2801f000c002841100ae003c19f8013163e084c255401380060014009841114922c92046c93f00fd004e001859900fe002402b80bb0052111c09e84cb0b4614a40028411169a276c283800f15ae05e4009893f011a041c1c7819300960b04349408d800600142238b4d13b601fc009808d127d004e00182b1091a0d9c223800500ae2d344ed850715ae066c03f837f06f6004c089808d8076000c158848d00eb03145854013891602344468487123a19f40c381db0026031c04985230635015e00184c9088e029c208800b169a10c402b80750c0629145bc8169015e213c5e483ad098d01d6218820b177e017a02bc003014e111c208800b169a276c2188179114e1324004802900fe070c1088b83098e02e41b2836307260cac26585a30a5215c402b8b7b06220b7403a84d50f8e140434a4075809e0f14090836e80af00241f4804f0b320b7433e848700ae01d409883c4817328cc5a6820b13ea0d5c49f40a7800602e405386e70d12286a053c003000a10c407e839316a6029a07ec003001200140bc8447114e00a408540b98006111c10089ba8007054c001814700fe02e405d8b45108902e60a3814f01fa12cc12485fb04920e64271400381722e24183814702a621141cc804f028e10041eb895700060b742b0889a82a7270405c414f828e1f2a0a6c29500fd05261058ba108220cdc1a3841e82872ce4208825300da292423440d1852e01fe03f8b3b00fe03442258ab681a3218c03f80d1089a050c43440d18f5e1c84430817f10c21c8403884e70b0a14c4068414380fe000426b83b710b904fe05e80fe80ff01fc430886b028e01fc435876d00d2168c003886113a21eba03fc07f10d502ee1d280ba827b12cc25787e50af61a5c0b187da827713542d187c704b620b209cc2ab0f8d04ae06e812a81e3135427d818901e220b4106822d0d0e1a9c35e85570ce9038e1ca84fb01c604e458a84b109aa1af209cc0070609030619c8b4d14660304133863682571354050407580ea1b02049c1490125049e3cd818f0df5047e07283b881872ee440440a98152030a033c067171e10ca011c29f0045045649f811111e5042e27d8b1501c504061e88004817b040405e80690b46157c2948007021600140bc8b65046e045410a821d0936047c26986a100122f0208fc22d069a0a4c34e4115902a08b434f410b820202f40858115066605ec3b34115817a04040858447022a134c398817b0eed0456207810b02f210cc1518291088e03cc05e80690b46157c003822d081e0d34594832b0b86188a085c101017a001c03485a30a522d94223821d09a61a82080c0bd088e103c005800700d2168c294817916ca26e205ec4fb00120b0a05dc3a7031101a62648069090201a4269800713822e244b5818b099501a605d8069075e101405dc06909aa132432c8789017a186405d83931252094c321802c8177132426a80070f1202f430c84cb095e23a2034c4d5000e01a445684b10286132a034c00700d2029c26584b10efe1efc0c080ba80d3002445984b109960e7c430405380d2014a049c069012503fe228800908a5009614c817f00e2009424c849b08520f2417040ef8a7615bc091813b174502de0bd8a3681571fe43f7839b0fb901c605b807101562cec15b40b780e209ec055c0ef00e203fc05584510002055c06f83b70f8e1f343df80b70f7502ae22580aa81ff1134055c0ab01dd03f60a387fe81eb002427d40ef800e1e74038c02900e2091c00380ef02ae037c22687ff0fd21f7c24987f081df03bc12381a681df00041238007076e1fea06fc3b5000102ae12582470fa901c600382471011013e42c80df0e7a013c464807106e6168c29480ef11821f0c0bf80aa81df01c402788c901be1f0c07780050d8608b4072888e81df1f0c02788c901be01c41b985a30a5205e4055cb65105101c602788c90e7a001c12587f2809f013c22580ef118d013e06f88c301ea230402787f3000e099412b88bf17e222a421182bb10e602ac1da815b00e102ae15d84b50e7a037c055888e809f1cf407a88c111861f0c0278589160a055c45440f581de113446340ef89ae2cec45f40df81de23241d283a7073e223c45f88a90a6a2a6c3e1802901ba0a4406f86290f0903be1c9800081db118c18640df918200245c640db8a261bea060cb4d1466)) (q (ReplayFast.packedGroup 6 0x1d6c4f18021131229840998a3d009a2a5c1fc807c80432d5c344866f148e24dc0518021154d00ee01d800f017600240d78009000600f408d403b805202ec00481af00e200f400187bb017a024c29685810076185c00f403b8012000c05e803d00e2024c29685810a3e01aa014c0bb00fe031c50f81af000600ec01486fd007a03445a4407f8726101450f40578a760cbc09180ef00ad01de01e80a716d5013e208804e80eb005404b807702f600ea024c34f0a7e0282021c049000e01c4021802c80932d94024821c809f0454027406f81e227da01bc12d006e1712030c6c9031203cc19785390b8a1fd4296851701a21d9409680f50262000c0bd8101088e01ca029c1270615012e06d80788057299c532802b0a2205342b5401b8282006c0018b830c720a4406e89c10ba600ac215806f09e100c62e9806908d900ae2e9818114cd009e025802a8037050400d8145013e006c29a84470caa0504013843114ce030c50f80e3031e174c0bd8a7c804f1a0400dc01b08622e0a00dc031004e0eb419b8023088e0e2c2518b83013e006c4d980531642165414280ad0caa05d43eb4053828200c401383ad01ca00245c18a1f0976111c07380e3013e0d9c030810d04ea09bc32a8909036600bc092813900fe02d4480892500a624d2030c11d172e01d2013c0e501ce009c223803182820542013c14101c6027c0118061019a009c07f803102de040c50f807101ee2a4a018c141013e0184066860f08a62e64219895f070601741c280ff0046009c071810301f200c40cd8177037e09b403682770b62287c038813c8063003c00f80af002600c40608123016d00b610e821b00e2081c01641458a6a12020a0c3ab000104964d5813911dd027e5c183ad02822e244d889c90646049459b82a5053e05144818165013e2e4a0a2c141098a0cdc347814482772b74498813b15bd05060a08b83075a0a4420285d314ce000c00381810b1602ba02bc261003d012602480e100ad052e19089dc8097012c03d87e0829301a410b411b81a2046a078c8f9027627e206dc00f01c200c201ec9c11676036c07880e1007a136a078cb3b007a0ada06dcb3b002e00f64e08b3b008600f4202404381b6032a01ec071001206140d78a93075e0e4c59d89c101e200240018253007a010c06880788087010c21587bb16561efa0a3c00b06bd04fe03e83d90149031e0048a1e809f049c579804f018e0084292413d81ee249a03fc2b900fd04ee168807e82730b4c03f413185aa01fa097c2bb00fd04b61d0807e82570eec17d4129877604b2027c3d5009d049e177804e82430f740274115867e013a085c071159d02de03880b681e7001c079403980e200e2074c07101d1041e0388b84820301c40dc40fd80e21e62034c209040e01a207bc07101fa03dc55640fd82f6011c02540038006236a037c00300dd03de001812681eb000c5004037800600da035c00300d500f6001803c81b7000c06d40ab800602aa039c00300e500ce001803281e7000c0b840f1800603da067c003019d038e00188de81b3000c1d940d780062752065c0030cf103060018752817b000c3bc40bb80062392057c0031075029600188bc80fb000c46b40798006229203bc0030ec101a600187d880af000c40f404b80061d72024c0030d4500ee00187108063000c36c402d80061c12015c0030d3100a60018732803f000c471401980062022009c0030f25003e00187d480170ce4027400380f2038c269800301ea1f4a002c0090ba5000e0058003030a00b42d185290009002e06b800380060cc400480cb001605ec00f80290026003a005cae5001601f40bc802b003200a403485a30a520b02015c009001601f40bc802900ae004e09d80688017007c208802915ca002400c80690b46107429485710026002c1508149125a070c1ed892105ba0efc027401395ca01fc00480290025001601480790f960e640d7821c80070014001800500d2168c294802900f206bc3e58b651065001600f8417009602f40e7802b000a00c432989050bc216ac05783ed16f200ec0524031809602f400f81cf0416111c25480310bfa0b141d7838c806301fc014899b009100ae00f841700560a8c0808041062500ae00f804b017a073c1058ba1088e00ac01880f305ae009c1d7807707020ff203bc0b304de0362018cba10416105c2188031041e17f403b828e8063082c21882110062059c158843f014b0ebc046402b88820664015404b80fe015c22380290091007e05d80a5021601a42d18529009603c401480c10256007a060c0bb01e203f406040a58096042c03485a30a5203c401480a5000a05e408340a58096013c08580690b4615c429480bb01e200a437380e5166e03740bc80a1043a0292085c04b0032166a05dc04b005202ea083c4d50271012e08380f10992012c097813f00ad012e07880090095041e078800502f20024264810700d2168c269887f15ca0bfc28d86d700f607540de8838820f03c4004802900fe015c02440fd86722ef415080290422018a078c07901c71b3406b889b00f201fc07187ca81af270406b40e38052058a06bc4c900f21862065c4d500f21d0c3a38009175103165df804e814b1a4c3d180a50f7d01e60a380690b4614a4003842100f21d8c0d78b650eb101e60a380cb000e01a42d189d1018a) (ReplayFast.packedGroup 6 0xc12c80030022055c39c801100161cd40048011001e00041a5867a8003001c008800f0ace14c400086330cf50006001855d0ad2158c2c6832d0012001c25c821f0022002c0ab8005001e00041c980a9025e0dd411284d70ea2113404a87468013000c00880c8800f000c008800b167600041c98009001a005c0c48701065a001c024400d80120044383800d0022001c00780130cf629cc38940138022002c39a400d8022002c2978565001a1cd4001800f00020e4c009400d8006004459d800c8013000c008800b02ae003c00083930ce61cac37f80e1000e1c2c5b5852f0aca0022008c0031676055c0088019002a006c00e87ea8037000c00a80191676006c3fd40158006007c00a807100162cec0ab8005001e00041c98047116e006c0c485ad0a71007e00c8005006900760018157089a007200dc4d700060054008844d1676002c00d852f0aca2f4426c401b8006006400a8011089a01c402f800e801300241a74019800612fc00a801100e2001400083930016016c082806501a90026001800f00020e4c24d8547052227ec0018157000a002c0008b67021e002200ac003002a2cec364801109ae000c2268018802b000c008844d00162cec00780e109b1004600a80710356004200ac18500e2003c0bf8a928023061454940058006003c005844b089200443a88071000a2cec0c486c51196034404340058006055c001801100361124225801f0ea201c40078005115e034404140058ea201c40078097000a005200fc00300160fd40c84011800600442258b3b0849004600184490016007c1cc800b003e00f40078b5d0022120a00fc01f00e2000c22480010726002c549809100b5007e00184490896003c0bf8b3b05bd006e001844b0033003c00588a301c21b5a00bc03d001e002c22e818880272ca41a580d10ced00460688106801f000c00785bd0021003e009800301a2003c00083930f7e2ca42b185810eb2034411186fc8027002c3dd40118162000a007c1570005003622684248017037c0014009859604ea002c75102fe20ba001c0051382120400480050036111c00584c30676007c0018a1f0ba6042c057400b94ce0024006800f003e25ec16e812700160cd401485d2801f002422381af0006287c0388030801b00340158002801b111c004400b800a006c052400988a2001400d80110012002c0078b4d0596287c038800d06b60444087813a801b11440088009000a003c006800b002629140b380451466183c00d8b4d0596005c0338b910136026404e8907091e2f2c244805d004a05aa00bc4310119004e0078451000a006c5a682cb054208440468451000a0a84007800d00160844519801b169a0d5c4fa84c7000e018a007c45100220024002801b001e047c028400f80221144002801b00460b2c005800901c60154052812f14ce287c2e9817b00422632005c00508a20044004801b001e020401182cb0026051c50f800b04ea044c129865501b200ba005c005001600fc071801700e2001400d80d91341005e0388005003600cc0978ade8027003c22880050026005c1b08432802f004c002801b08a200440048109027e003c01182cb0102038c25d8a1f00e2005c12980e3000a006c32a8019136a265c0c780aa8033001400d8033004e04bc02c4013800a006c22880110012042409f800f00460b2c04080e3002612ec1aa8a1f00e2005c0898253098e071413a8195019e023c09b8908802f001400d8ae3134e04bc0194013800a11440088009001e008c0408aa902560f4c00b400f8032001400d84510022002421880c5021204fc5a682cb085e28cc0bc8129125a0b740128bbd04220cac1df85730a56003c009846708f6286c0208085005a001c129813a805b026413680690e2a01b2009c451002210bc0af800500362d341658431001a05e40718b7b02ce03b451d8b31017e034c0a1801300d200b407e8135019500a6002801b027e0efc2b9852b00d203f450f402582962774260862a803300142288011001210c40628b4d0dce04ac2838017803e001400d8109027e008408c8a6480230544002c01105660012008c0af002201c439280048023001424580790902005c0258077014a25741eb83c10241001601d80050176004406e825302222b5c0148a6709da006450f805514ca00840bd8973132200941fd8003149a111c0cf8073130900a601d85d2802300ec4f280110086006605d8005048a00ec2e98037029214bc2b285270a7601a428884ed14ce287c0bd804d069e0d4c1a08497052203440018053088e007c01480e308e602bc23a80e904c200640fb863b0071013601d8928806f02ec01d85d309da030c01b80608087094c00240118076279401d8a6709da29940108953097603ac04580890a0e004404d81c101720722010ca670a2201ec5324005804200140c24029803e14b42c780d708b5001601080bb15ae002400281790086149c53384ed143e1d6c2888071005224b4026882d00ae049c14d8a8d14c9013605d8009000a00840bc8043143e2b5c276875b00e200a4223841102be038c023851114ce149c5a68075014a02bc00c84c500ae03ec11c80b3022e2a2c02783250b5601ba014ca3901ae27ba002c0bb000a0614010c03b0ba600ec014802102f6299a010c0bb007600a403884ed0a22)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18097 : (runProg 6 (evenMask 217) (s18097,get4 s18097 0) p18097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h40 h63 h64 h76 h80 h84 h94 h96 h100 h104 h116 h127
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u30 := (R u94 Z1500 94)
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
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s18097 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5501,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z1228 96),(R (R Z7158 u40 40) u104 104),(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R Z4252 u63 63) u86 86) u127 127)⟩,⟨⟨Z270,(R (R Z5752 u63 63) u127 127),Z270,Z270⟩,⟨(R u65 Z1694 65),Z7503,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2872 u127 127),(R (R Z4926 u78 78) u86 86)⟩,⟨⟨(R u76 Z574 76),(R (R Z6759 u40 40) u104 104),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1931,(R (R Z7843 u40 40) u104 104),Z1931,Z1931⟩,Z3424,(R Z5095 u84 84)⟩,⟨⟨Z882,(R (R (R Z6941 u40 40) u80 80) u104 104),Z882,Z882⟩,Z2228,Z3780,(R Z5285 u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1346,(R (R Z7273 u40 40) u104 104),Z1346,Z1346⟩,Z2560,(R Z4408 u93 93)⟩,⟨⟨(R u71 Z325 71),(R (R Z5785 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1755,(R (R Z7557 u40 40) u104 104),Z1755,Z1755⟩,(R u121 Z2956 121),(R (R Z4976 u78 78) u93 93)⟩,⟨⟨Z599,Z6808,Z599,Z599⟩,(R u71 Z2019 71),Z3534,(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127)⟩,⟨⟨(R Z968 u84 84),Z6994,(R Z968 u84 84),(R Z968 u84 84)⟩,Z2253,Z3858,(R (R Z5338 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5663 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1392,Z7320,Z1392,Z1392⟩,(R u116 Z2646 116),Z4594⟩,⟨⟨(R u71 Z363 71),(R (R Z5827 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1787,Z7627,Z1787,Z1787⟩,(R u121 Z3058 121),(R (R (R Z5028 u63 63) u78 78) u127 127)⟩,⟨⟨(R u7 Z716 7),(R (R Z6875 u40 40) u104 104),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u121 Z2123 121),Z3595,(R Z5176 u84 84)⟩,⟨⟨(R (R Z1070 u86 86) u93 93),Z7056,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,(R (R Z2318 u46 46) u61 61),(R Z4084 u78 78),(R Z5395 u90 90)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z5697 u63 63) u100 100) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7401 u80 80),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2758,Z4716⟩,⟨⟨Z459,(R (R Z5870 u63 63) u127 127),Z459,Z459⟩,⟨Z1893,Z7750,Z1893,Z1893⟩,Z3326,(R (R Z5062 u84 84) u86 86)⟩,⟨⟨(R u1 Z814 1),Z6920,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z2186 u122 122),Z3710,(R (R Z5233 u86 86) u93 93)⟩,⟨⟨(R u71 Z1158 71),Z7083,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2431,(R Z4164 u84 84),(R (R Z5463 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5508 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 Z1242 57),Z7179,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 Z2509 57),(R Z4292 u90 90)⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z5759,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u65 Z1701 65),Z7513,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2877 u127 127),(R (R Z4931 u78 78) u86 86)⟩,⟨⟨(R u76 Z581 76),(R Z6779 u80 80),(R u76 Z581 76),(R u76 Z581 76)⟩,Z1957,Z3456,(R (R (R Z5103 u84 84) u93 93) u100 100)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6949,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2237,Z3786,(R (R (R Z5297 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5565 u63 63) u93 93) u127 127),Z35,Z35⟩,⟨Z1363,(R Z7294 u80 80),Z1363,Z1363⟩,(R (R Z2585 u54 54) u58 58),(R (R (R Z4420 u63 63) u93 93) u127 127)⟩,⟨⟨(R u71 Z330 71),(R (R Z5795 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1760 u100 100),(R (R Z7583 u40 40) u104 104),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2963 121),(R (R Z4997 u78 78) u100 100)⟩,⟨⟨(R Z647 u78 78),Z6829,(R Z647 u78 78),(R Z647 u78 78)⟩,(R Z2024 u104 104),Z3564,(R (R (R Z5147 u63 63) u84 84) u127 127)⟩,⟨⟨Z973,Z7016,Z973,Z973⟩,Z2269,Z3864,(R (R Z5354 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5670 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1398,Z7334,Z1398,Z1398⟩,(R u116 Z2694 116),(R (R Z4620 u63 63) u127 127)⟩,⟨⟨(R u1 Z398 1),(R (R Z5837 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1814 u100 100),Z7682,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3071,(R (R (R Z5041 u63 63) u78 78) u127 127)⟩,⟨⟨(R u7 Z723 7),Z6888,(R u7 Z723 7),(R u7 Z723 7)⟩,Z2131,Z3620,(R Z5185 u84 84)⟩,⟨⟨Z1077,Z7061,Z1077,Z1077⟩,Z2334,(R Z4116 u78 78),(R Z5406 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5706 u63 63) u100 100) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u96 Z1584 96),(R (R (R Z7439 u40 40) u80 80) u104 104),(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4731 u63 63) u127 127)⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z6715,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1900,Z7758,Z1900,Z1900⟩,Z3355,(R (R Z5066 u84 84) u86 86)⟩,⟨⟨(R u65 Z845 65),Z6924,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2194,Z3716,(R (R Z5251 u86 86) u100 100)⟩,⟨⟨(R u71 Z1167 71),Z7092,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2448 u127 127),(R Z4184 u84 84),(R (R Z5472 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5530 u93 93) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1277 121),Z7203,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2538 121),(R (R (R Z4311 u63 63) u90 90) u127 127)⟩,⟨⟨(R u7 Z316 7),Z5768,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1712,Z7524,Z1712,Z1712⟩,(R u57 Z2939 57),(R (R Z4950 u78 78) u90 90)⟩,⟨⟨(R u76 Z588 76),Z6793,(R u76 Z588 76),(R u76 Z588 76)⟩,(R (R Z1975 u110 110) u118 118),Z3472,(R (R Z5113 u84 84) u93 93)⟩,⟨⟨Z928,Z6955,Z928,Z928⟩,Z2241,Z3803,(R (R (R Z5311 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5575 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1376,(R Z7299 u80 80),Z1376,Z1376⟩,(R u116 Z2602 116),(R Z4500 u100 100)⟩,⟨⟨Z334,Z5805,Z334,Z334⟩,⟨(R Z1764 u100 100),Z7594,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u57 Z3021 57),(R (R (R Z5011 u63 63) u78 78) u127 127)⟩,⟨⟨Z653,(R (R Z6843 u40 40) u104 104),Z653,Z653⟩,(R u57 Z2091 57),Z3570,(R Z5154 u84 84)⟩,⟨⟨Z981,Z7026,Z981,Z981⟩,(R u76 Z2278 76),Z3881,(R Z5363 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5676 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1419 u12 12) u32 32),Z7358,(R (R Z1419 u12 12) u32 32),(R (R Z1419 u12 12) u32 32)⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116),Z4652⟩,⟨⟨(R u65 Z421 65),(R (R Z5846 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1822,(R (R Z7718 u40 40) u104 104),Z1822,Z1822⟩,(R (R Z3120 u122 122) u128 128),(R (R (R Z5050 u63 63) u78 78) u127 127)⟩,⟨⟨(R u71 Z748 71),Z6894,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z2161 u46 46) u58 58),Z3656,(R (R (R Z5191 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z7069 u80 80),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R Z2344 u110 110) u125 125),(R (R Z4128 u84 84) u90 90),(R (R (R Z5414 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5723,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R (R Z7474 u40 40) u80 80) u104 104),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,Z2826,(R (R Z4906 u78 78) u84 84)⟩,⟨⟨(R Z515 u12 12),Z6728,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1911,Z7763,Z1911,Z1911⟩,Z3375,(R (R (R Z5076 u84 84) u90 90) u100 100)⟩,⟨⟨(R u65 Z853 65),Z6931,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2210,Z3735,(R (R (R Z5267 u63 63) u86 86) u127 127)⟩,⟨⟨(R u71 Z1174 71),Z7110,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2452 u127 127),(R Z4196 u86 86),(R (R Z5480 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5542 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1312 u58 58),(R (R Z7243 u40 40) u104 104),(R Z1312 u58 58),(R Z1312 u58 58)⟩,(R u121 Z2547 121),Z4340⟩,⟨⟨(R u71 Z320 71),Z5777,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1729,Z7530,Z1729,Z1729⟩,(R u57 Z2946 57),(R Z4964 u78 78)⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z6799,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,(R u7 Z1993 7),Z3527,(R (R Z5129 u84 84) u100 100)⟩,⟨⟨Z958,Z6976,Z958,Z958⟩,Z2245,Z3833,(R Z5322 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1388,Z7308,Z1388,Z1388⟩,(R Z2635 u52 52),Z4560⟩,⟨⟨(R u7 Z339 7),Z5812,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1771,Z7615,Z1771,Z1771⟩,(R u57 Z3034 57),(R (R (R Z5020 u63 63) u78 78) u127 127)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z6864 u40 40) u104 104),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u121 Z2115 121),Z3586,(R (R (R Z5164 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z994 u52 52),(R (R Z7048 u40 40) u104 104),(R Z994 u52 52),(R Z994 u52 52)⟩,(R Z2289 u100 100),(R (R Z4056 u78 78) u86 86),(R Z5375 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5686 u63 63) u100 100) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z7396,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4672 u63 63) u127 127)⟩,⟨⟨(R u65 Z430 65),(R (R Z5861 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1842 u52 52),Z7738,(R Z1842 u52 52),(R Z1842 u52 52)⟩,Z3317,(R (R (R Z5056 u63 63) u78 78) u127 127)⟩,⟨⟨(R Z780 u12 12),(R (R Z6912 u40 40) u104 104),(R Z780 u12 12),(R Z780 u12 12)⟩,Z2171,Z3675,(R (R (R (R Z5207 u63 63) u86 86) u90 90) u127 127)⟩,⟨⟨(R u7 Z1132 7),(R Z7074 u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2402,(R Z4150 u84 84),(R Z5429 u93 93)⟩⟩,⟨⟨⟨Z247,(R (R Z5746 u63 63) u127 127),Z247,Z247⟩,⟨(R u1 Z1663 1),Z7492,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2854,(R (R Z4919 u78 78) u84 84)⟩,⟨⟨(R u76 Z526 76),Z6738,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1921,(R (R Z7808 u40 40) u104 104),Z1921,Z1921⟩,Z3388,(R (R Z5081 u84 84) u90 90)⟩,⟨⟨Z864,(R Z6936 u80 80),Z864,Z864⟩,Z2220,Z3756,(R Z5275 u86 86)⟩,⟨⟨Z1195,Z7130,Z1195,Z1195⟩,(R u64 Z2464 64),(R Z4224 u86 86),Z5492⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5502 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z7163 u40 40) u104 104),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z4256 u90 90)⟩,⟨⟨Z286,Z5754,Z286,Z286⟩,⟨(R u65 Z1695 65),(R (R Z7507 u40 40) u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2873 u127 127),(R (R Z4927 u78 78) u86 86)⟩,⟨⟨(R u76 Z575 76),(R Z6764 u80 80),(R u76 Z575 76),(R u76 Z575 76)⟩,(R (R (R Z1945 u40 40) u46 46) u54 54),Z3425,(R Z5096 u84 84)⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z6942 u80 80),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,Z2234,Z3782,(R Z5290 u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5557 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1347,(R (R Z7283 u40 40) u104 104),Z1347,Z1347⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4414 u93 93)⟩,⟨⟨(R u71 Z326 71),(R (R Z5787 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1757,Z7561,Z1757,Z1757⟩,(R u121 Z2957 121),(R (R Z4977 u78 78) u93 93)⟩,⟨⟨Z609,Z6811,Z609,Z609⟩,(R u71 Z2021 71),Z3547,(R Z5138 u84 84)⟩,⟨⟨Z969,(R (R Z6996 u40 40) u104 104),Z969,Z969⟩,Z2254,Z3859,(R (R (R (R Z5339 u63 63) u90 90) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5665 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1393,Z7329,Z1393,Z1393⟩,(R u116 Z2649 116),Z4614⟩,⟨⟨(R u71 Z366 71),(R (R Z5831 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1791,Z7639,Z1791,Z1791⟩,(R u121 Z3059 121),(R (R (R Z5035 u63 63) u78 78) u127 127)⟩,⟨⟨(R u7 Z719 7),Z6878,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u121 Z2125 121),Z3596,(R (R (R Z5177 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z1072 u86 86),Z7058,(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R (R Z2319 u46 46) u61 61),(R Z4088 u78 78),(R (R (R Z5396 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z5701 u63 63) u100 100) u127 127),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1553,(R (R (R Z7406 u40 40) u80 80) u104 104),Z1553,Z1553⟩,Z2761,(R (R Z4720 u63 63) u127 127)⟩,⟨⟨(R Z462 u12 12),(R (R Z5871 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1897,Z7751,Z1897,Z1897⟩,Z3351,(R (R Z5063 u84 84) u86 86)⟩,⟨⟨(R u1 Z825 1),Z6921,(R u1 Z825 1),(R u1 Z825 1)⟩,(R (R Z2187 u110 110) u122 122),Z3712,(R (R (R (R Z5234 u63 63) u86 86) u93 93) u127 127)⟩,⟨⟨(R u71 Z1161 71),Z7085,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2432,(R Z4168 u84 84),Z5466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5522 u93 93) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u57 Z1245 57),Z7185,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u57 Z2512 57),(R Z4306 u90 90)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z5760 u63 63) u127 127),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u65 Z1703 65),Z7515,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2878,(R (R Z4935 u78 78) u86 86)⟩,⟨⟨(R u76 Z582 76),(R Z6780 u80 80),(R u76 Z582 76),(R u76 Z582 76)⟩,(R (R (R Z1971 u104 104) u110 110) u118 118),Z3469,(R (R Z5106 u84 84) u93 93)⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z6950,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,Z2238,Z3787,(R Z5301 u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5570 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1364,(R Z7295 u80 80),Z1364,Z1364⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4472 u100 100)⟩,⟨⟨(R u71 Z331 71),Z5800,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1761 u100 100),Z7584,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5000 u78 78) u100 100)⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z6832,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,Z2083,Z3566,(R Z5148 u84 84)⟩,⟨⟨Z975,(R (R Z7017 u40 40) u104 104),Z975,Z975⟩,Z2271,Z3866,(R (R Z5356 u90 90) u100 100)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5671 u63 63) u100 100) u127 127),Z87,Z87⟩,⟨Z1403,Z7353,Z1403,Z1403⟩,(R u116 Z2697 116),Z4624⟩,⟨⟨(R u1 Z401 1),Z5840,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1815 u100 100),Z7693,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R Z3095 u52 52) u58 58),(R Z5045 u78 78)⟩,⟨⟨(R u71 Z742 71),Z6889,(R u71 Z742 71),(R u71 Z742 71)⟩,Z2136,Z3642,(R (R (R Z5186 u63 63) u84 84) u127 127)⟩,⟨⟨Z1079,(R (R Z7063 u40 40) u104 104),Z1079,Z1079⟩,Z2336,(R (R (R Z4119 u63 63) u78 78) u127 127),(R (R (R Z5407 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5707 u63 63) u100 100) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u96 Z1585 96),(R (R (R Z7448 u40 40) u80 80) u104 104),(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨Z493,(R Z6716 u80 80),Z493,Z493⟩,⟨Z1902,(R (R Z7759 u40 40) u104 104),Z1902,Z1902⟩,Z3357,(R (R Z5071 u84 84) u86 86)⟩,⟨⟨(R u65 Z847 65),Z6925,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2196,Z3718,(R (R Z5256 u86 86) u100 100)⟩,⟨⟨(R u71 Z1169 71),(R (R Z7102 u40 40) u104 104),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2449,(R (R (R Z4186 u63 63) u84 84) u127 127),Z5474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5531 u63 63) u93 93) u100 100) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z7210 u40 40) u104 104),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u121 Z2541 121),(R (R (R Z4312 u63 63) u90 90) u127 127)⟩,⟨⟨(R u7 Z317 7),Z5769,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1723,(R (R Z7526 u40 40) u104 104),Z1723,Z1723⟩,(R u57 Z2940 57),(R (R (R (R Z4951 u63 63) u78 78) u90 90) u127 127)⟩,⟨⟨(R u76 Z592 76),Z6795,(R u76 Z592 76),(R u76 Z592 76)⟩,(R (R (R Z1976 u104 104) u110 110) u118 118),Z3498,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127)⟩,⟨⟨Z935,(R (R Z6966 u40 40) u104 104),Z935,Z935⟩,Z2242,Z3806,(R (R (R Z5312 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1379,(R Z7300 u80 80),Z1379,Z1379⟩,(R (R Z2611 u118 118) u122 122),(R (R (R Z4510 u63 63) u100 100) u127 127)⟩,⟨⟨(R u7 Z335 7),(R (R Z5806 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1767,Z7602,Z1767,Z1767⟩,(R u57 Z3022 57),(R Z5012 u78 78)⟩,⟨⟨Z654,Z6845,Z654,Z654⟩,(R u57 Z2093 57),Z3572,(R Z5155 u84 84)⟩,⟨⟨Z982,(R (R Z7028 u40 40) u104 104),Z982,Z982⟩,(R u76 Z2281 76),(R Z3903 u84 84),(R Z5371 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5678 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z7359,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,(R u116 (R (R Z2717 u84 84) u100 100) 116),Z4666⟩,⟨⟨(R u65 Z422 65),(R (R Z5849 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1827,(R (R Z7723 u40 40) u104 104),Z1827,Z1827⟩,(R u64 (R u62 Z3275 62) 64),(R Z5052 u78 78)⟩,⟨⟨(R u71 Z749 71),(R (R Z6896 u40 40) u104 104),(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z2162 u46 46) u58 58),Z3658,(R (R (R Z5192 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z7070 u80 80),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R (R Z2345 u110 110) u125 125),(R Z4130 u84 84),(R (R (R Z5416 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5731 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u96 Z1637 96),Z7489,(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2837,(R (R Z4912 u78 78) u84 84)⟩,⟨⟨(R Z518 u12 12),Z6732,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1914,(R (R Z7771 u40 40) u104 104),Z1914,Z1914⟩,Z3382,(R (R Z5077 u84 84) u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z6932 u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2212,Z3737,(R Z5268 u86 86)⟩,⟨⟨(R u71 Z1175 71),Z7120,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2453 u127 127),(R (R Z4208 u86 86) u100 100),(R (R Z5487 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5544 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z7245,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u121 Z2548 121),Z4344⟩,⟨⟨(R u71 Z321 71),(R (R Z5778 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1743,(R (R Z7547 u40 40) u104 104),Z1743,Z1743⟩,(R u57 Z2947 57),(R (R (R Z4965 u63 63) u78 78) u127 127)⟩,⟨⟨(R u76 Z596 76),(R (R Z6801 u40 40) u104 104),(R u76 Z596 76),(R u76 Z596 76)⟩,(R u7 Z1995 7),Z3528,(R (R Z5131 u84 84) u100 100)⟩,⟨⟨(R Z964 u84 84),Z6978,(R Z964 u84 84),(R Z964 u84 84)⟩,Z2247,Z3835,(R Z5325 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1389,Z7309,Z1389,Z1389⟩,(R Z2637 u52 52),Z4564⟩,⟨⟨(R u7 Z340 7),(R (R Z5815 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1773,(R (R Z7618 u40 40) u104 104),Z1773,Z1773⟩,(R u121 Z3046 121),(R Z5021 u78 78)⟩,⟨⟨(R u7 Z707 7),Z6865,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u121 Z2117 121),Z3589,(R Z5170 u84 84)⟩,⟨⟨Z1023,(R Z7053 u80 80),Z1023,Z1023⟩,Z2295,(R (R Z4060 u78 78) u90 90),(R (R (R Z5381 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5691 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1461,(R Z7398 u80 80),Z1461,Z1461⟩,(R (R Z2741 u54 54) u61 61),Z4684⟩,⟨⟨(R u65 Z431 65),(R (R Z5862 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1843 u40 40) u52 52),Z7741,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,Z3319,(R (R Z5058 u84 84) u86 86)⟩,⟨⟨(R (R Z781 u12 12) u32 32),Z6914,(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,Z2177,Z3677,(R Z5216 u86 86)⟩,⟨⟨(R u7 Z1135 7),(R Z7075 u80 80),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2406,(R Z4154 u84 84),(R Z5449 u100 100)⟩⟩,⟨⟨⟨Z267,Z5748,Z267,Z267⟩,⟨(R u1 Z1672 1),Z7494,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2855,(R (R (R (R Z4920 u63 63) u78 78) u84 84) u127 127)⟩,⟨⟨(R u76 Z529 76),(R (R Z6743 u40 40) u104 104),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1922,(R (R Z7809 u40 40) u104 104),Z1922,Z1922⟩,Z3412,(R (R Z5086 u84 84) u90 90)⟩,⟨⟨Z875,(R Z6937 u80 80),Z875,Z875⟩,Z2221,Z3763,(R (R (R Z5276 u63 63) u86 86) u127 127)⟩,⟨⟨(R Z1206 u32 32),(R (R Z7132 u40 40) u104 104),(R Z1206 u32 32),(R Z1206 u32 32)⟩,(R u64 Z2473 64),(R Z4228 u86 86),(R (R Z5493 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5505 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1235,Z7167,Z1235,Z1235⟩,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R Z4284 u90 90)⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z5755,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u65 Z1698 65),Z7508,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2875 u127 127),(R (R Z4928 u78 78) u86 86)⟩,⟨⟨(R u76 Z576 76),Z6769,(R u76 Z576 76),(R u76 Z576 76)⟩,(R (R Z1949 u46 46) u54 54),Z3427,(R Z5100 u84 84)⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z6946,(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,Z2235,Z3783,(R (R (R Z5291 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1349,(R (R Z7284 u40 40) u104 104),Z1349,Z1349⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4416 u93 93)⟩,⟨⟨(R u71 Z327 71),(R (R Z5788 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1758,Z7578,Z1758,Z1758⟩,(R u121 Z2961 121),(R (R (R (R Z4978 u63 63) u78 78) u93 93) u127 127)⟩,⟨⟨Z621,(R (R Z6813 u40 40) u104 104),Z621,Z621⟩,(R u71 Z2022 71),Z3550,(R Z5142 u84 84)⟩,⟨⟨Z971,Z6997,Z971,Z971⟩,Z2256,Z3861,(R (R Z5352 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5666 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1394,Z7332,Z1394,Z1394⟩,Z2665,(R (R Z4618 u63 63) u127 127)⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z5833,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1805,Z7648,Z1805,Z1805⟩,(R u121 Z3060 121),(R Z5039 u78 78)⟩,⟨⟨(R u7 Z720 7),Z6885,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u121 Z2126 121),Z3606,(R Z5181 u84 84)⟩,⟨⟨(R (R Z1073 u86 86) u93 93),Z7059,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,(R (R Z2320 u46 46) u61 61),(R Z4096 u78 78),(R Z5401 u90 90)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5703 u100 100),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1565,(R Z7412 u80 80),Z1565,Z1565⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4727 u63 63) u127 127)⟩,⟨⟨(R u76 Z470 76),(R (R Z5872 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1898,(R (R Z7754 u40 40) u104 104),Z1898,Z1898⟩,Z3352,(R (R Z5064 u84 84) u86 86)⟩,⟨⟨(R u65 Z840 65),Z6922,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z2188 u110 110) u122 122),Z3713,(R (R Z5248 u86 86) u100 100)⟩,⟨⟨(R u71 Z1163 71),Z7087,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2434,(R Z4170 u84 84),Z5468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5523 u93 93) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1248 57),(R Z7193 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u57 Z2518 57),(R Z4308 u90 90)⟩,⟨⟨(R u7 Z304 7),Z5766,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u65 Z1704 65),(R (R Z7517 u40 40) u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 Z2911 116),(R (R (R (R Z4936 u63 63) u78 78) u86 86) u127 127)⟩,⟨⟨(R u76 Z586 76),(R Z6782 u80 80),(R u76 Z586 76),(R u76 Z586 76)⟩,(R (R Z1973 u104 104) u118 118),Z3470,(R (R Z5108 u84 84) u93 93)⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),Z6952,(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,Z2239,Z3789,(R (R (R Z5302 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1365,(R Z7297 u80 80),Z1365,Z1365⟩,(R u116 Z2589 116),(R Z4484 u100 100)⟩,⟨⟨(R u71 Z332 71),(R (R Z5801 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1762 u100 100),(R (R Z7592 u40 40) u104 104),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z3018,(R (R (R (R Z5001 u63 63) u78 78) u100 100) u127 127)⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z6834 u40 40) u104 104),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,(R u57 Z2086 57),Z3568,(R Z5150 u84 84)⟩,⟨⟨Z976,Z7019,Z976,Z976⟩,(R u76 Z2272 76),Z3868,(R (R Z5361 u90 90) u100 100)⟩⟩,⟨⟨⟨Z88,(R Z5673 u100 100),Z88,Z88⟩,⟨Z1409,Z7356,Z1409,Z1409⟩,(R u116 Z2703 116),Z4636⟩,⟨⟨(R u65 Z415 65),(R (R Z5842 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1816 u100 100),(R (R Z7707 u40 40) u104 104),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u116 Z3105 116),(R (R (R Z5046 u63 63) u78 78) u127 127)⟩,⟨⟨(R u71 Z745 71),Z6891,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z2157 u46 46) u58 58),Z3647,(R Z5188 u84 84)⟩,⟨⟨Z1082,Z7064,Z1082,Z1082⟩,Z2339,(R (R (R Z4120 u63 63) u78 78) u127 127),(R (R (R Z5411 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5715,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z7463 u40 40) u80 80) u104 104),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R Z2771 u125 125),(R (R (R Z4904 u78 78) u84 84) u86 86)⟩,⟨⟨Z512,Z6723,Z512,Z512⟩,⟨Z1903,(R (R Z7760 u40 40) u104 104),Z1903,Z1903⟩,Z3372,(R (R (R (R Z5072 u63 63) u84 84) u86 86) u127 127)⟩,⟨⟨(R u65 Z849 65),(R (R Z6927 u40 40) u104 104),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2198,Z3722,(R (R (R (R Z5257 u63 63) u86 86) u100 100) u127 127)⟩,⟨⟨(R u71 Z1171 71),Z7104,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2450 u127 127),(R (R (R Z4187 u63 63) u84 84) u127 127),Z5478⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5532 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z7222 u40 40) u104 104),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R u121 Z2542 121),Z4328⟩,⟨⟨(R u71 Z318 71),Z5772,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1724,Z7527,Z1724,Z1724⟩,(R u57 Z2941 57),(R Z4959 u78 78)⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z6796,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,(R u7 Z1990 7),Z3501,(R (R Z5127 u84 84) u100 100)⟩,⟨⟨Z938,Z6967,Z938,Z938⟩,Z2243,Z3823,(R Z5320 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1384,(R (R (R Z7302 u40 40) u80 80) u104 104),Z1384,Z1384⟩,Z2632,Z4548⟩,⟨⟨(R u7 Z336 7),Z5809,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1768,(R (R Z7607 u40 40) u104 104),Z1768,Z1768⟩,(R u57 Z3032 57),(R Z5013 u78 78)⟩,⟨⟨Z657,(R (R Z6851 u40 40) u104 104),Z657,Z657⟩,(R u57 Z2095 57),Z3575,(R (R (R Z5156 u63 63) u84 84) u127 127)⟩,⟨⟨Z984,Z7031,Z984,Z984⟩,(R u76 Z2284 76),(R (R Z4050 u78 78) u84 84),(R (R (R Z5372 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5679 u63 63) u100 100) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u96 Z1427 96),Z7361,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R u65 Z424 65),(R (R Z5851 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1833,Z7727,Z1833,Z1833⟩,(R u64 (R u62 Z3276 62) 64),(R (R (R Z5053 u63 63) u78 78) u127 127)⟩,⟨⟨(R u71 Z751 71),Z6897,(R u71 Z751 71),(R u71 Z751 71)⟩,Z2164,Z3661,(R (R Z5193 u86 86) u90 90)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z7072 u80 80),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R (R Z2346 u110 110) u125 125),(R Z4132 u84 84),(R (R (R Z5417 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5737 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z7490,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,Z2838,(R (R Z4914 u78 78) u84 84)⟩,⟨⟨(R u76 Z522 76),(R Z6733 u80 80),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1919,(R (R Z7777 u40 40) u104 104),Z1919,Z1919⟩,Z3384,(R (R Z5079 u84 84) u90 90)⟩,⟨⟨(R u65 Z856 65),(R Z6933 u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2213,Z3738,(R Z5270 u86 86)⟩,⟨⟨Z1182,(R (R Z7123 u40 40) u104 104),Z1182,Z1182⟩,Z2454,(R Z4216 u86 86),Z5489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5548 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z7252 u40 40) u104 104),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R u121 Z2550 121),(R (R Z4368 u63 63) u127 127)⟩,⟨⟨(R u71 Z322 71),(R (R Z5782 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1744,Z7548,Z1744,Z1744⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z4967 u78 78) u93 93) u100 100)⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z6802,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,(R u71 Z2016 71),Z3530,(R (R Z5132 u84 84) u100 100)⟩,⟨⟨(R Z966 u84 84),Z6988,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2248,Z3840,(R (R (R Z5326 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5661 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1390,Z7310,Z1390,Z1390⟩,(R u116 Z2643 116),Z4582⟩,⟨⟨(R u7 Z342 7),(R (R Z5816 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1779,(R (R Z7623 u40 40) u104 104),Z1779,Z1779⟩,(R u121 Z3047 121),(R Z5022 u78 78)⟩,⟨⟨(R u7 Z710 7),(R (R Z6869 u40 40) u104 104),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u121 Z2119 121),Z3591,(R (R (R Z5171 u63 63) u84 84) u127 127)⟩,⟨⟨Z1032,Z7054,Z1032,Z1032⟩,Z2310,(R Z4064 u78 78),(R Z5388 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5692 u63 63) u100 100) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7399 u80 80),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2743 u54 54) u61 61),Z4688⟩,⟨⟨Z440,(R (R Z5867 u63 63) u127 127),Z440,Z440⟩,⟨Z1871,(R (R Z7743 u40 40) u104 104),Z1871,Z1871⟩,Z3321,(R (R (R Z5059 u84 84) u86 86) u93 93)⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z6918,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,(R (R Z2183 u110 110) u122 122),Z3707,(R Z5220 u86 86)⟩,⟨⟨(R u7 Z1143 7),(R (R (R Z7077 u40 40) u80 80) u104 104),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2428,(R Z4160 u84 84),(R Z5452 u100 100)⟩⟩,⟨⟨⟨Z268,(R (R Z5749 u63 63) u127 127),Z268,Z268⟩,⟨(R u65 Z1689 65),(R (R Z7496 u40 40) u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2863,(R (R (R Z4921 u78 78) u86 86) u90 90)⟩,⟨⟨Z538,Z6745,Z538,Z538⟩,⟨Z1923,(R (R Z7823 u40 40) u104 104),Z1923,Z1923⟩,Z3413,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127)⟩,⟨⟨Z877,(R Z6938 u80 80),Z877,Z877⟩,Z2222,Z3775,(R Z5283 u86 86)⟩,⟨⟨(R Z1207 u32 32),(R (R Z7147 u40 40) u104 104),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z4246 u86 86),Z5496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5507 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1239 57),(R Z7173 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2507,(R Z4288 u90 90)⟩,⟨⟨(R Z295 u78 78),Z5757,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u65 Z1700 65),Z7512,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2876 u127 127),(R (R Z4930 u78 78) u86 86)⟩,⟨⟨(R u76 Z580 76),(R (R Z6774 u40 40) u104 104),(R u76 Z580 76),(R u76 Z580 76)⟩,(R (R (R Z1950 u40 40) u46 46) u54 54),Z3441,(R (R (R Z5101 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z6947,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,Z2236,Z3784,(R Z5296 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5564 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1358,(R Z7293 u80 80),Z1358,Z1358⟩,(R (R Z2584 u52 52) u58 58),(R (R (R Z4419 u63 63) u93 93) u127 127)⟩,⟨⟨(R u71 Z329 71),Z5794,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1759 u100 100),Z7581,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u121 Z2962 121),(R (R Z4995 u78 78) u100 100)⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z6814,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,(R u71 Z2023 71),Z3563,(R Z5146 u84 84)⟩,⟨⟨Z972,Z6998,Z972,Z972⟩,Z2259,Z3862,(R (R Z5353 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5668 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1396,Z7333,Z1396,Z1396⟩,(R u116 Z2693 116),(R (R Z4619 u63 63) u127 127)⟩,⟨⟨(R u1 Z389 1),(R (R Z5836 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1813 u100 100),Z7651,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z3069 u127 127),(R Z5040 u78 78)⟩,⟨⟨(R u7 Z722 7),Z6887,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u121 Z2128 121),Z3609,(R (R (R Z5182 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z1074 u86 86) u93 93),Z7060,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,Z2332,(R Z4108 u78 78),(R (R (R Z5402 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z5704 u63 63) u100 100) u127 127),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R (R Z7418 u40 40) u80 80) u104 104),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R u76 Z481 76),Z6713,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1899,Z7755,Z1899,Z1899⟩,Z3353,(R (R Z5065 u84 84) u86 86)⟩,⟨⟨(R u65 Z843 65),Z6923,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2189,Z3715,(R (R Z5249 u86 86) u100 100)⟩,⟨⟨(R u71 Z1165 71),(R (R Z7090 u40 40) u104 104),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2440,(R Z4182 u84 84),Z5471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5525 u93 93) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z7197 u40 40) u80 80) u104 104),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2535 121),(R (R (R Z4310 u63 63) u90 90) u127 127)⟩,⟨⟨(R u7 Z314 7),(R (R Z5767 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1706,Z7518,Z1706,Z1706⟩,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R Z4946 u78 78) u90 90)⟩,⟨⟨(R u76 Z587 76),(R (R (R Z6788 u40 40) u80 80) u104 104),(R u76 Z587 76),(R u76 Z587 76)⟩,(R (R (R Z1974 u104 104) u110 110) u118 118),Z3471,(R (R Z5110 u84 84) u93 93)⟩,⟨⟨Z926,(R (R Z6954 u40 40) u104 104),Z926,Z926⟩,Z2240,Z3801,(R Z5308 u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5574 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1375,(R Z7298 u80 80),Z1375,Z1375⟩,(R u116 Z2590 116),(R Z4492 u100 100)⟩,⟨⟨(R u71 Z333 71),Z5804,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1763,Z7593,Z1763,Z1763⟩,(R u57 Z3020 57),(R Z5010 u78 78)⟩,⟨⟨(R Z651 u93 93),Z6835,(R Z651 u93 93),(R Z651 u93 93)⟩,(R u57 Z2089 57),Z3569,(R Z5151 u84 84)⟩,⟨⟨Z978,Z7024,Z978,Z978⟩,(R u76 Z2275 76),Z3875,(R (R (R (R Z5362 u63 63) u90 90) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5674 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1417 u12 12) u32 32),(R (R Z7357 u40 40) u104 104),(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R (R Z4648 u63 63) u127 127)⟩,⟨⟨(R u65 Z418 65),Z5845,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1820,(R (R Z7713 u40 40) u104 104),Z1820,Z1820⟩,(R u116 Z3117 116),(R Z5049 u78 78)⟩,⟨⟨(R u71 Z746 71),Z6892,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z2159 u46 46) u58 58),Z3654,(R (R (R Z5189 u63 63) u84 84) u127 127)⟩,⟨⟨Z1088,(R Z7068 u80 80),Z1088,Z1088⟩,(R (R Z2342 u110 110) u125 125),(R (R Z4126 u84 84) u90 90),(R Z5413 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5716 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R (R Z7469 u40 40) u80 80) u104 104),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,Z2825,(R (R (R Z4905 u78 78) u84 84) u90 90)⟩,⟨⟨(R Z514 u12 12),(R (R Z6726 u40 40) u104 104),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1905,(R (R Z7762 u40 40) u104 104),Z1905,Z1905⟩,Z3373,(R (R Z5073 u84 84) u90 90)⟩,⟨⟨(R u65 Z851 65),Z6928,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2207,Z3733,(R Z5266 u86 86)⟩,⟨⟨(R u71 Z1172 71),Z7108,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2451 u127 127),(R (R (R Z4188 u63 63) u84 84) u127 127),Z5479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5540 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z7235,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R u121 Z2544 121),Z4332⟩,⟨⟨(R u71 Z319 71),(R (R Z5773 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1726,Z7528,Z1726,Z1726⟩,(R u57 Z2945 57),(R Z4961 u78 78)⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z6797,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,(R u7 Z1992 7),Z3512,(R (R Z5128 u84 84) u100 100)⟩,⟨⟨Z940,Z6968,Z940,Z940⟩,Z2244,Z3830,(R Z5321 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5582 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1386,(R Z7303 u80 80),Z1386,Z1386⟩,(R Z2634 u52 52),(R (R Z4552 u63 63) u127 127)⟩,⟨⟨(R u7 Z337 7),(R (R Z5810 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1770,(R (R Z7613 u40 40) u104 104),Z1770,Z1770⟩,(R u57 Z3033 57),(R Z5019 u78 78)⟩,⟨⟨Z663,(R (R Z6858 u40 40) u104 104),Z663,Z663⟩,(R u121 Z2112 121),Z3583,(R Z5163 u84 84)⟩,⟨⟨Z987,Z7035,Z987,Z987⟩,(R u76 Z2287 76),(R (R Z4052 u78 78) u84 84),(R Z5373 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5685 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u76 Z1430 76),Z7380,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2719,(R (R Z4671 u63 63) u127 127)⟩,⟨⟨(R u65 Z428 65),(R (R Z5852 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1839 u40 40) u52 52),Z7737,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,(R u64 (R u62 Z3278 62) 64),(R (R (R Z5055 u63 63) u78 78) u127 127)⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z6901,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,Z2166,Z3663,(R (R Z5206 u86 86) u90 90)⟩,⟨⟨Z1129,(R Z7073 u80 80),Z1129,Z1129⟩,Z2401,(R (R Z4142 u84 84) u100 100),(R Z5425 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5742 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z7491,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,Z2852,(R (R Z4915 u78 78) u84 84)⟩,⟨⟨(R u76 Z525 76),Z6736,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1920,(R (R Z7798 u40 40) u104 104),Z1920,Z1920⟩,Z3385,(R (R Z5080 u84 84) u90 90)⟩,⟨⟨Z859,(R Z6934 u80 80),Z859,Z859⟩,Z2216,Z3739,(R Z5274 u86 86)⟩,⟨⟨Z1194,Z7129,Z1194,Z1194⟩,Z2461,(R Z4221 u86 86),Z5491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5549 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1341,(R (R Z7267 u40 40) u104 104),Z1341,Z1341⟩,(R u121 Z2551 121),(R (R Z4376 u93 93) u100 100)⟩,⟨⟨(R u71 Z324 71),Z5784,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1746,(R (R Z7552 u40 40) u104 104),Z1746,Z1746⟩,(R u121 Z2955 121),(R (R Z4968 u78 78) u93 93)⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z6807,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,(R u71 Z2018 71),Z3531,(R (R Z5136 u84 84) u100 100)⟩,⟨⟨(R Z967 u84 84),Z6989,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2250,Z3854,(R (R Z5337 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5662 u63 63) u100 100) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1391,Z7317,Z1391,Z1391⟩,(R u116 Z2645 116),(R (R Z4587 u63 63) u127 127)⟩,⟨⟨(R u71 Z361 71),(R (R Z5822 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1782,(R (R Z7624 u40 40) u104 104),Z1782,Z1782⟩,(R u121 Z3048 121),(R Z5027 u78 78)⟩,⟨⟨(R u7 Z713 7),(R (R Z6874 u40 40) u104 104),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u121 Z2121 121),Z3593,(R Z5173 u84 84)⟩,⟨⟨Z1062,Z7055,Z1062,Z1062⟩,(R (R Z2316 u46 46) u61 61),(R (R Z4076 u78 78) u100 100),(R (R (R Z5389 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5696 u100 100),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7400 u80 80),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨Z446,(R (R Z5868 u63 63) u127 127),Z446,Z446⟩,⟨Z1879,(R (R Z7749 u40 40) u104 104),Z1879,Z1879⟩,Z3323,(R (R (R Z5061 u84 84) u86 86) u100 100)⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z6919,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,(R (R Z2185 u110 110) u122 122),Z3708,(R (R (R Z5221 u63 63) u86 86) u127 127)⟩,⟨⟨(R u7 Z1146 7),(R Z7078 u80 80),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2429,(R Z4162 u84 84),(R (R (R Z5453 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨Z269,(R (R Z5751 u63 63) u127 127),Z269,Z269⟩,⟨(R u65 Z1692 65),Z7497,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2864,(R (R (R Z4925 u78 78) u86 86) u100 100)⟩,⟨⟨Z545,Z6757,Z545,Z545⟩,⟨Z1924,(R (R Z7824 u40 40) u104 104),Z1924,Z1924⟩,Z3422,(R Z5093 u84 84)⟩,⟨⟨Z879,(R Z6939 u80 80),Z879,Z879⟩,Z2225,Z3776,(R (R (R Z5284 u63 63) u86 86) u127 127)⟩,⟨⟨(R u96 Z1217 96),(R (R Z7153 u40 40) u104 104),(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z4248 u86 86),(R (R Z5498 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18097 ok18097)
