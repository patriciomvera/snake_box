import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s28533 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819740897712504856) (lf 90117) (lf 90117)) (node (lf 57728185999399) (lf 1117019163639726134) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535388921869) (lf 138001863196740) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 6493992586751244533782) (lf 2007251) (lf 2007251))) (node (node (lf 81000834017446539126980612) (lf 1053959967663112216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1369121227708629008) (lf 128657491050586) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1531272257522516036) (lf 999873890375434248) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195157) (lf 96764002959392) (lf 3195157) (lf 3195157))) (node (node (lf 84023517438318590189256710) (lf 1053936877918584872) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 136351858475188) (lf 139654084739174) (lf 136351858475188) (lf 136351858475188)) (node (lf 9224371956382669815962) (lf 6272559594774731063308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162439) (lf 882796793409601574) (lf 3162439) (lf 3162439))) (node (node (lf 990895282651873420) (lf 119858310889516) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 117111478853765) (lf 137999044624410) (lf 117111478853765) (lf 117111478853765)) (node (lf 15973802150) (lf 936825695286984716) (lf 15973802150) (lf 15973802150)) (lf 3252619))) (node (node (node (lf 1597603) (lf 117653515862040) (lf 1597603) (lf 1597603)) (node (lf 10994736873683535806474) (lf 1117004870256787514) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912724033677) (lf 1130534362313244752) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712106200) (lf 82470351978518) (lf 16712106200) (lf 16712106200))) (node (node (lf 1140957193) (lf 1026906483658653724) (lf 1140957193) (lf 1140957193)) (node (lf 12550824099) (lf 2031856) (lf 12550824099) (lf 12550824099)) (node (lf 9003002017000365523092) (lf 7453232278088559411208) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3375389) (lf 122052770775072) (lf 3375389) (lf 3375389))) (node (node (lf 48929945346057) (lf 14227767336) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227824150620029082) (lf 137997836664840) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139652943790294) (lf 7231799293808627335180) (lf 139652943790294) (lf 139652943790294)) (node (lf 3178833) (lf 855780693203468336) (lf 3178833) (lf 3178833))) (node (node (lf 2885984291) (lf 116560312827956) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 138004682096672) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411962059) (lf 693635713455046676) (lf 131407411962059) (lf 131407411962059)) (lf 125351036780555))) (node (node (node (lf 13221601413) (lf 139650056749080) (lf 13221601413) (lf 13221601413)) (node (lf 1351106279510458404) (lf 119860189937736) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989323) (lf 5534689829625983565832) (lf 6375989323) (lf 6375989323)) (node (lf 1126034063100707004) (lf 7453223280784909303834) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 12013707411) (lf 112160655638556) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 1117010369022967884) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106603545) (lf 7674674271766769500168) (lf 48934106603545) (lf 48934106603545)) (node (lf 3408169) (lf 7674638258362913259556) (lf 3408169) (lf 3408169))) (node (node (lf 50031738724379) (lf 1026932871938015272) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200551866551) (lf 137998105100300) (lf 140200551866551) (lf 140200551866551)) (node (lf 15369789635) (lf 765688905285763084) (lf 15369789635) (lf 15369789635)) (node (lf 3490139) (lf 882809985267433534) (lf 3490139) (lf 3490139))) (node (node (lf 55528894275589) (lf 1144030865664933940) (lf 55528894275589) (lf 55528894275589)) (node (lf 57730333745221) (lf 137999849930790) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906480301) (lf 738671709728833556) (lf 15906480301) (lf 15906480301)) (lf 13422362635))) (node (node (node (lf 79791760605864921497911300) (lf 2031640) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707709976289488486564) (lf 119860995244116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107603027) (lf 675614715594063880) (lf 6107603027) (lf 6107603027)) (node (lf 3227913) (lf 747687700647411744) (lf 3227913) (lf 3227913))) (node (node (lf 99516339626131) (lf 1080980469271134236) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107859607) (lf 136355549724758) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 999873890375745544) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473717) (lf 7453277330577507614758) (lf 3473717) (lf 3473717))) (node (node (lf 18143888236557) (lf 136355146186792) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734412161093) (lf 1130488178931875862) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307497435301) (lf 7453232280287582666764) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342697) (lf 118754235842630) (lf 3342697) (lf 3342697))) (node (node (lf 56628540153895) (lf 116560447045686) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 1130511270421233712) (lf 1663051) (lf 1663051)) (node (lf 1144046262788374758) (lf 7674755343157132083220) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 131955086163979)))) (node (node (node (node (lf 155659) (lf 954848888546885656) (lf 155659) (lf 155659)) (node (lf 57727649128485) (lf 139654084345910) (lf 57727649128485) (lf 57727649128485)) (node (lf 1495239061920104460) (lf 1130534361507938372) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2056371) (lf 6494001593950499291158) (lf 2056371) (lf 2056371))) (node (node (lf 112711552966797) (lf 136354072313880) (lf 112711552966797) (lf 112711552966797)) (node (lf 16107577516) (lf 126459138850916) (lf 16107577516) (lf 16107577516)) (node (lf 1531272257522401300) (lf 6493992579054663139336) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211543) (lf 972878680487821344) (lf 3211543) (lf 3211543))) (node (node (lf 12215050386) (lf 963869282075574312) (lf 12215050386) (lf 12215050386)) (node (lf 1531963) (lf 1130484879457419272) (lf 1531963) (lf 1531963)) (node (lf 14832804045) (lf 7231790286609372577804) (lf 14832804045) (lf 14832804045)) (node (lf 3293511) (lf 936839988938145830) (lf 3293511) (lf 3293511))) (node (node (lf 2214846487) (lf 16107536428) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311429) (lf 137999044902938) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273269289) (lf 675621310113693716) (lf 57731273269289) (lf 57731273269289)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 128649974317080) (lf 1409359877) (lf 1409359877)) (node (lf 15772000427) (lf 1144034164602519610) (lf 15772000427) (lf 15772000427)) (node (lf 130305886822541) (lf 5460866824533992112136) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056427) (lf 972859989864153110) (lf 2056427) (lf 2056427))) (node (node (lf 2214731785) (lf 7822194192156302082076) (lf 2214731785) (lf 2214731785)) (node (lf 1387139475112869924) (lf 8043699260418551283784) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 48934106488855) (lf 8781397851398063046664) (lf 48934106488855) (lf 48934106488855)) (node (lf 3522845) (lf 7231871364596804927524) (lf 3522845) (lf 3522845))) (node (node (lf 48930482233365) (lf 15435874344) (lf 48930482233365) (lf 48930482233365)) (node (lf 12685107381) (lf 137997836943368) (lf 12685107381) (lf 12685107381)) (node (lf 6376005665) (lf 6125012663782550487052) (lf 6376005665) (lf 6376005665)) (node (lf 3391829) (lf 882806689014251576) (lf 3391829) (lf 3391829))) (node (node (lf 12013838499) (lf 126455917625396) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 1103489671851704356) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224444023324234301610) (lf 792714901499150356) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 918828887084204043))) (node (node (node (lf 73735) (lf 12482723864) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 16107765832) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 6124985639985762959368) (lf 7449862223) (lf 7449862223)) (node (lf 140204511576254) (lf 747682207518474266) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 14161207443) (lf 125354795368476) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 139654084526156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973385241) (lf 855758700689211400) (lf 5973385241) (lf 5973385241)) (node (lf 3375405) (lf 7453340379872779288612) (lf 3375405) (lf 3375405))) (node (node (lf 85232590957989897410068490) (lf 1026937269984591912) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 1130485979774369812) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 909804095509102604) (lf 15504007331) (lf 15504007331)) (node (lf 3342687) (lf 972885277557702724) (lf 3342687) (lf 3342687))) (node (node (lf 125906229436579) (lf 1144034164199866420) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933703852041) (lf 137999850209318) (lf 48933703852041) (lf 48933703852041)) (node (lf 1648378493627318350) (lf 7674593213570546450452) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 14362001419))) (node (node (node (lf 13422895236) (lf 1053952271081603096) (lf 13422895236) (lf 13422895236)) (node (lf 8707709976289488437388) (lf 16107864148) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698586323) (lf 693629111553441800) (lf 14698586323) (lf 14698586323)) (node (lf 3178765) (lf 909817289648668704) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670533) (lf 1117018062383251484) (lf 117108525670533) (lf 117108525670533)) (node (lf 855785096552530086) (lf 1144040763819868250) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1558295504352788506) (lf 909801898499457032) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440955) (lf 7010591501604692099110) (lf 3440955) (lf 3440955))) (node (node (lf 1279039888305635340) (lf 17047683112) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 97926090784102505085681668) (lf 1130500273559961622) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 8191120057635816423436) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506539) (lf 936859780147445834) (lf 3506539) (lf 3506539))) (node (node (lf 10847144912192639614982) (lf 126456051843126) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291233317385788735498) (lf 1130525564072607792) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507057660081) (lf 936830093333495828) (lf 132507057660081) (lf 132507057660081)) (lf 1053959967663112203)))) (node (node (node (node (lf 548883) (lf 131951864545304) (lf 548883) (lf 548883)) (node (lf 31339370061833) (lf 119859250413626) (lf 31339370061833) (lf 31339370061833)) (node (lf 130306155323595) (lf 16845176902) (lf 130306155323595) (lf 130306155323595)) (node (lf 1126034062429536434) (lf 8781397859094644441110) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 112161730035853) (lf 131956831207448) (lf 112161730035853) (lf 112161730035853)) (node (lf 3959873587) (lf 17047519332) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 7453223270889304653832) (lf 117112149942421) (lf 117112149942421)) (node (lf 3375385) (lf 107756837699616) (lf 3375385) (lf 3375385))) (node (node (lf 117659959222418) (lf 136351656099880) (lf 117659959222418) (lf 117659959222418)) (node (lf 1414162721943142426) (lf 1130493675550572552) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1826911) (lf 7969660049559096819724) (lf 1826911) (lf 1826911)) (node (lf 3162443) (lf 7453277332776530870314) (lf 3162443) (lf 3162443))) (node (node (lf 4228112411) (lf 1117018063456993324) (lf 4228112411) (lf 4228112411)) (node (lf 8412634141899923931268) (lf 138000118136864) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 675621314945531924) (lf 1925227) (lf 1925227)) (lf 112155286503435))) (node (node (node (lf 4630618117) (lf 810742494416699416) (lf 4630618117) (lf 4630618117)) (node (lf 15772115115) (lf 1144040761672384570) (lf 15772115115) (lf 15772115115)) (node (lf 8707854109071898132620) (lf 6124949611188743929864) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056413) (lf 765696601867157530) (lf 2056413) (lf 2056413))) (node (node (lf 5436088337) (lf 1080962877084827676) (lf 5436088337) (lf 5436088337)) (node (lf 1387139475112755220) (lf 1117010368754532424) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 119311441748119) (lf 6789194527430081380360) (lf 119311441748119) (lf 119311441748119)) (node (lf 3277089) (lf 8191102056431446442020) (lf 3277089) (lf 3277089))) (node (node (lf 31338296188937) (lf 2080808) (lf 31338296188937) (lf 31338296188937)) (node (lf 12685058205) (lf 1130488178260787212) (lf 12685058205) (lf 12685058205)) (node (lf 729121) (lf 693631313126834188) (lf 729121) (lf 729121)) (node (lf 3539285) (lf 1071957873766481976) (lf 3539285) (lf 3539285))) (node (node (lf 15235080355) (lf 17047126068) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874311) (lf 1103500666968145956) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726117) (lf 936830091722489876) (lf 15906726117) (lf 15906726117)) (lf 12080021515))) (node (node (node (lf 1122313) (lf 13690830872) (lf 1122313) (lf 1122313)) (node (lf 103915460059277) (lf 117661435084876) (lf 103915460059277) (lf 103915460059277)) (node (lf 132505178579145) (lf 7674512142180183867400) (lf 132505178579145) (lf 132505178579145)) (node (lf 3195139) (lf 7969759136447480545306) (lf 3195139) (lf 3195139))) (node (node (lf 1220629) (lf 16644276252) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 1117018066141347924) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 7674728314962298044424) (lf 136903762043081) (lf 136903762043081)) (node (lf 3178801) (lf 909817291662245924) (lf 3178801) (lf 3178801))) (node (node (lf 120409073868947) (lf 1053962166686400552) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624713411) (lf 1130494775867523092) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 6125057699778824273932) (lf 1876069) (lf 1876069)) (node (lf 3424613) (lf 936856481612562500) (lf 3424613) (lf 3424613))) (node (node (lf 125906229436549) (lf 1117019163505508404) (lf 125906229436549) (lf 125906229436549)) (node (lf 99135754527527676485861384) (lf 1130511270018580522) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 140203907735787) (lf 7674638249566820237332) (lf 140203907735787) (lf 140203907735787)) (lf 1966091))) (node (node (node (lf 106507) (lf 131955086163992) (lf 106507) (lf 106507)) (node (lf 1958065) (lf 125358687682646) (lf 1958065) (lf 1958065)) (node (lf 14430134467) (lf 738665108095631368) (lf 14430134467) (lf 14430134467)) (node (lf 3326221) (lf 828753594659684384) (lf 3326221) (lf 3326221))) (node (node (lf 954848892909928580) (lf 1144042958682406940) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855784546461073558) (lf 1117019166726733924) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 121510733439179) (lf 972852293282758664) (lf 121510733439179) (lf 121510733439179)) (node (lf 3277119) (lf 7674674288259443916838) (lf 3277119) (lf 3277119))) (node (node (lf 121506572230805) (lf 8633886968994110799916) (lf 121506572230805) (lf 121506572230805)) (node (lf 117111478853827) (lf 1130525562327777302) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616103) (lf 792710507210866700) (lf 61029942616103) (lf 61029942616103)) (lf 3285391)) (node (node (lf 26940786663461) (lf 17047142454) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314768067) (lf 1130534360702631992) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507124760752) (lf 828744798566613014) (lf 132507124760752) (lf 132507124760752)) (lf 131956696973323)))) (node (node (node (node (lf 1335429) (lf 327704) (lf 1335429) (lf 1335429)) (node (lf 89464347826474012186542088) (lf 16644522042) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 121509793849485) (lf 1130525565817438282) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007221) (lf 7969822184643240591382) (lf 2007221) (lf 2007221))) (node (node (lf 253963) (lf 16644964376) (lf 253963) (lf 253963)) (node (lf 12148170899) (lf 17047535718) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 6494001586253917896712) (lf 121510330671253) (lf 121510330671253)) (node (lf 3522841) (lf 130849266253856) (lf 3522841) (lf 3522841))) (node (node (lf 18143619768329) (lf 136351924568104) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911276715) (lf 1103483072902791176) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967062742) (lf 675616912067182604) (lf 14967062742) (lf 14967062742)) (node (lf 3440973) (lf 909820590197129258) (lf 3440973) (lf 3440973))) (node (node (lf 6375858207) (lf 139654621134892) (lf 6375858207) (lf 6375858207)) (node (lf 56630687899719) (lf 16844898336) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630363545428901930) (lf 7231817312605183361044) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 131951864545291))) (node (node (node (lf 11074084997) (lf 12080021528) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 139654084378682) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 630578719320277000) (lf 5436465223) (lf 5436465223)) (node (lf 2007229) (lf 936833390257373210) (lf 2007229) (lf 2007229))) (node (node (lf 1812111379) (lf 7527109337371195686940) (lf 1812111379) (lf 1812111379)) (node (lf 103915996995749) (lf 1117021363870974024) (lf 103915996995749) (lf 103915996995749)) (node (lf 118761685926038) (lf 7453277314084833198088) (lf 118761685926038) (lf 118761685926038)) (node (lf 3227943) (lf 765702103586127908) (lf 3227943) (lf 3227943))) (node (node (lf 84628054252200188107210772) (lf 1053952271081603112) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1432179320012849182) (lf 1130494775330652172) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 7181475939) (lf 693631315408535564) (lf 7181475939) (lf 7181475939)) (node (lf 3490135) (lf 936849884542795832) (lf 3490135) (lf 3490135))) (node (node (lf 29140078370853) (lf 1117002670830846004) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259986953) (lf 1103483074916057126) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175177933) (lf 6493992585651732906004) (lf 16175177933) (lf 16175177933)) (lf 131953475354635))) (node (node (node (lf 40134926016521) (lf 15301640216) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304007577741) (lf 16107798604) (lf 130304007577741) (lf 130304007577741)) (node (lf 16107839692) (lf 6124994647185017716744) (lf 16107839692) (lf 16107839692)) (node (lf 3350935) (lf 828747000811290650) (lf 3350935) (lf 3350935))) (node (node (lf 46732801187861) (lf 1144024266984456220) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 1117018066275565654) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354006221012) (lf 8781532959386884407304) (lf 136354006221012) (lf 136354006221012)) (node (lf 3326257) (lf 6789167522324991524902) (lf 3326257) (lf 3326257))) (node (node (lf 981886983818403986) (lf 1053968763756265512) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 15235375299) (lf 137998641971220) (lf 15235375299) (lf 15235375299)) (node (lf 13134550210374361710628) (lf 738667311682322444) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3408231) (lf 111057654333510) (lf 3408231) (lf 3408231))) (node (node (lf 1026919682161262724) (lf 1116994974383554614) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 119311039013001) (lf 1130525563669954602) (lf 119311039013001) (lf 119311039013001)) (node (lf 17114734831) (lf 7453367392674450538516) (lf 17114734831) (lf 17114734831)) (lf 1053952271081603083))) (node (node (node (lf 1155085) (lf 131955623100440) (lf 1155085) (lf 1155085)) (node (lf 1564839) (lf 16644751446) (lf 1564839) (lf 1564839)) (node (lf 8043744303020015894674) (lf 882780298318970888) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3260687) (lf 91266444738592) (lf 3260687) (lf 3260687))) (node (node (lf 954862087519248516) (lf 954857684640038952) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 31339772715033) (lf 139654084722788) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029675210) (lf 5682263784414951669772) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178821) (lf 8781478932684030279718) (lf 3178821) (lf 3178821))) (node (node (lf 121506572181645) (lf 109962706092076) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377182403) (lf 1130496975293464602) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526567) (lf 76972793839628) (lf 131407143526567) (lf 131407143526567)) (lf 3359091)) (node (node (lf 31339370061863) (lf 1117009268034928694) (lf 31339370061863) (lf 31339370061863)) (node (lf 1053962173263995074) (lf 1130517868430622782) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 811059) (lf 972859988789952534) (lf 811059) (lf 811059)) (lf 16644964363))))) (node (node (node (node (node (lf 155653) (lf 10469212184) (lf 155653) (lf 155653)) (node (lf 57727112241161) (lf 1144040761403949110) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 1130517868833275972) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007219) (lf 6789140491931134230550) (lf 2007219) (lf 2007219))) (node (node (lf 81000834017453136398098442) (lf 136353803845656) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1369121227708629008) (lf 16107913306) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1531272257522515988) (lf 74773770272776) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227925) (lf 882806686598234144) (lf 3227925) (lf 3227925))) (node (node (lf 84023517546404981246148614) (lf 136350984929320) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136351858475188) (lf 139654621610086) (lf 136351858475188) (lf 136351858475188)) (node (lf 14832853205) (lf 6493920523659648335884) (lf 14832853205) (lf 14832853205)) (node (lf 3211591) (lf 999890383050162214) (lf 3211591) (lf 3211591))) (node (node (lf 8117414155484147122316) (lf 125355869110316) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907571875973) (lf 1130514567479771162) (lf 125907571875973) (lf 125907571875973)) (node (lf 130857387704486) (lf 999876090070286348) (lf 130857387704486) (lf 130857387704486)) (lf 3449251))) (node (node (node (lf 106663500726404) (lf 119852807553048) (lf 106663500726404) (lf 106663500726404)) (node (lf 10994736881380184383498) (lf 1117009268303364154) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 121510062301325) (lf 138003608305758) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712106168) (lf 7674755344256643710998) (lf 16712106168) (lf 16712106168))) (node (node (lf 2214731789) (lf 1035913683047612444) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 2081008) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834291348) (lf 7674593206973476683784) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3440925) (lf 130849266532384) (lf 3440925) (lf 3440925))) (node (node (lf 48932092846103) (lf 14362001448) (lf 48932092846103) (lf 48932092846103)) (node (lf 9224227824150619963546) (lf 1130514566271811592) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376071249) (lf 7453160222693544607756) (lf 6376071249) (lf 6376071249)) (node (lf 3211601) (lf 96764003139632) (lf 3211601) (lf 3211601))) (node (node (lf 2886000675) (lf 117659824472116) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 1130494776941264932) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129207851638955) (lf 738671705165398036) (lf 129207851638955) (lf 129207851638955)) (lf 16106455051))) (node (node (node (lf 11074183301) (lf 12214255640) (lf 11074183301) (lf 11074183301)) (node (lf 1351106279510458380) (lf 125357748158536) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731147) (lf 5682263782215928414216) (lf 7449731147) (lf 7449731147)) (node (lf 140203773386943) (lf 6272640667264605274138) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14161191059) (lf 116558702215196) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 1117018065604477004) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401673) (lf 7969822176946659196936) (lf 5973401673) (lf 5973401673)) (node (lf 3162411) (lf 792723701350400036) (lf 3162411) (lf 3162411))) (node (node (lf 50031738740763) (lf 131955086164008) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325179) (lf 1130514566540247052) (lf 17114325179) (lf 17114325179)) (node (lf 15369789603) (lf 828739301008474124) (lf 15369789603) (lf 15369789603)) (node (lf 3539291) (lf 882809987549134910) (lf 3539291) (lf 3539291))) (node (node (lf 88255274378863047984037892) (lf 8634040095779488186420) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166948361) (lf 1130514568285077542) (lf 48933166948361) (lf 48933166948361)) (node (lf 8855504637150434525356) (lf 6494001592850987663380) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 13690830859))) (node (node (node (lf 79791760605869319544422404) (lf 2080792) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8707655931444491223180) (lf 125358553464916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107619411) (lf 7674521149379438624776) (lf 6107619411) (lf 6107619411)) (node (lf 3260681) (lf 792723697592205344) (lf 3260681) (lf 3260681))) (node (node (lf 117108525670547) (lf 1144030864054321180) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642841239) (lf 139654084608086) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558297154224275530) (lf 74773770584072) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3506485) (lf 7674638259462424887334) (lf 3506485) (lf 3506485))) (node (node (lf 15944730714125) (lf 139653681070120) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505183301) (lf 137998775877654) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099008066820260036) (lf 747674510937079820) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3359083) (lf 122052770775110) (lf 3359083) (lf 3359083))) (node (node (lf 10846928731713944436742) (lf 117659958689846) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 58829979623499) (lf 138000521019440) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192107217) (lf 909808495569223700) (lf 132507192107217) (lf 132507192107217)) (lf 1053958868151468043)))) (node (node (node (node (lf 286731) (lf 963856087935844376) (lf 286731) (lf 286731)) (node (lf 31338833158153) (lf 109963645616186) (lf 31338833158153) (lf 31338833158153)) (node (lf 1495237412451287052) (lf 138002265882694) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859795) (lf 6789149499130388987926) (lf 1859795) (lf 1859795))) (node (node (lf 94568470126724) (lf 139652607197208) (lf 94568470126724) (lf 94568470126724)) (node (lf 1466419) (lf 128658162139236) (lf 1466419) (lf 1466419)) (node (lf 121510599237843) (lf 6789140484234552836104) (lf 121510599237843) (lf 121510599237843)) (node (lf 3227927) (lf 101162049536032) (lf 3227927) (lf 3227927))) (node (node (lf 14362534034) (lf 981883680853491752) (lf 14362534034) (lf 14362534034)) (node (lf 34638576050203) (lf 1130485978969063432) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832803997) (lf 666609715362562060) (lf 14832803997) (lf 14832803997)) (node (lf 3342663) (lf 972868785957175334) (lf 3342663) (lf 3342663))) (node (node (lf 4228128799) (lf 16644407340) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182341) (lf 1130534358689366042) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731139051561) (lf 6493929535256949604372) (lf 57731139051561) (lf 57731139051561)) (lf 3383707))) (node (node (node (lf 2483101701) (lf 16106455064) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431523) (lf 1117018064396517434) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898132676) (lf 5682227753418909384712) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056411) (lf 999881587628425238) (lf 2056411) (lf 2056411))) (node (node (lf 3288473609) (lf 1144008873821437980) (lf 3288473609) (lf 3288473609)) (node (lf 1387139475112869908) (lf 8633995070778330677320) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 52232641372183) (lf 6494019600652427411464) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178785) (lf 747687702794911780) (lf 3178785) (lf 3178785))) (node (node (lf 31337759285257) (lf 15704342568) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685107373) (lf 1130534357481406472) (lf 12685107373) (lf 12685107373)) (node (lf 778273) (lf 6272586616372495335436) (lf 778273) (lf 778273)) (node (lf 3424597) (lf 936849882932101176) (lf 3424597) (lf 3424597))) (node (node (lf 15235063971) (lf 128654940913716) (lf 15235063971) (lf 15235063971)) (node (lf 57729259987013) (lf 1130511269615927332) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224435015574619766954) (lf 828743699054985236) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 1026915279751708683))) (node (node (node (lf 188423) (lf 1035930175722176536) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 16644636744) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 6493920521460625080328) (lf 1712209) (lf 1712209)) (node (lf 1148555359906676926) (lf 765696603746287642) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12013756563) (lf 126454307012636) (lf 12013756563) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 1117010369559838804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973286937) (lf 855758702970912776) (lf 5973286937) (lf 5973286937)) (node (lf 3457325) (lf 8191237164420267802660) (lf 3457325) (lf 3457325))) (node (node (lf 102814874558611) (lf 136353669611560) (lf 102814874558611) (lf 102814874558611)) (node (lf 4765294659) (lf 1130488178797658132) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 936825693675978764) (lf 15772442819) (lf 15772442819)) (node (lf 3514795) (lf 107759119417412) (lf 3514795) (lf 3514795))) (node (node (lf 99517413499013) (lf 8634103146174271488052) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 1130534359494672422) (lf 57729796874249) (lf 57729796874249)) (node (lf 201218077835342) (lf 747678908983590932) (lf 201218077835342) (lf 201218077835342)) (lf 14630469643))) (node (node (node (lf 13422895236) (lf 131954817695768) (lf 13422895236) (lf 13422895236)) (node (lf 1450155) (lf 16644735060) (lf 1450155) (lf 1450155)) (node (lf 14295916739) (lf 693629114103578632) (lf 14295916739) (lf 14295916739)) (node (lf 3195149) (lf 936838887815544864) (lf 3195149) (lf 3195149))) (node (node (lf 117110136348821) (lf 1144039660147474460) (lf 117110136348821) (lf 117110136348821)) (node (lf 855785096552530070) (lf 136355549757530) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 122610379350227) (lf 7969930263337716285448) (lf 122610379350227) (lf 122610379350227)) (node (lf 3473723) (lf 7231952430489609371686) (lf 3473723) (lf 3473723))) (node (node (lf 1279038238836817932) (lf 98967589650476) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681079912863791333380) (lf 1130507970141470742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099008066820014244) (lf 765688909446594572) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3539307) (lf 972891875701358672) (lf 3539307) (lf 3539307))) (node (node (lf 127005875298467) (lf 128655075131446) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410282221763) (lf 1130534360165761072) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507124990160) (lf 8781587009179482718228) (lf 132507124990160) (lf 132507124990160)) (lf 1053962166686400523)))) (node (node (node (node (lf 548899) (lf 136349911056408) (lf 548899) (lf 548899)) (node (lf 57728186064937) (lf 126456320278586) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912724082829) (lf 138004682096710) (lf 114912724082829) (lf 114912724082829)) (node (lf 2040053) (lf 6494019608349008805910) (lf 2040053) (lf 2040053))) (node (node (lf 918828892453707908) (lf 136354877718552) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12282405043) (lf 128658296356966) (lf 12282405043) (lf 12282405043)) (node (lf 121510599237829) (lf 7674584199774221926408) (lf 121510599237829) (lf 121510599237829)) (node (lf 3408153) (lf 107759119400992) (lf 3408153) (lf 3408153))) (node (node (lf 18143619768341) (lf 12482723880) (lf 18143619768341) (lf 18143619768341)) (node (lf 105016045559963) (lf 1130494775062216712) (lf 105016045559963) (lf 105016045559963)) (node (lf 6376087639) (lf 8191020978444014092300) (lf 6376087639) (lf 6376087639)) (node (lf 3195211) (lf 792726999885283370) (lf 3195211) (lf 3195211))) (node (node (lf 6375596059) (lf 1144040760732860460) (lf 6375596059) (lf 6375596059)) (node (lf 8412670170696942895236) (lf 138000520839200) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076604459) (lf 6051225691885624573972) (lf 61030076604459) (lf 61030076604459)) (lf 119852807421963))) (node (node (node (lf 4630683653) (lf 819749693805658136) (lf 4630683653) (lf 4630683653)) (node (lf 129205167022243) (lf 1117021362931449914) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707854107422429315212) (lf 6272523563778688778248) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056381) (lf 828746997589868570) (lf 2056381) (lf 2056381))) (node (node (lf 5436219409) (lf 1144013271868014620) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447603) (lf 1117012567777820744) (lf 103916265447603) (lf 103916265447603)) (node (lf 122610110881943) (lf 7010555456314998652936) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227941) (lf 747687705076613156) (lf 3227941) (lf 3227941))) (node (node (lf 48930482233353) (lf 918844280247222312) (lf 48930482233353) (lf 48930482233353)) (node (lf 12684992669) (lf 137998104789004) (lf 12684992669) (lf 12684992669)) (node (lf 663585) (lf 7453178237092054122508) (lf 663585) (lf 663585)) (node (lf 3359063) (lf 7969903268128231079992) (lf 3359063) (lf 3359063))) (node (node (lf 12013887651) (lf 7822320306140008218676) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 1130534359360454692) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726093) (lf 972858889278324756) (lf 15906726093) (lf 15906726093)) (lf 918833285130780683))) (node (node (node (lf 40134925950981) (lf 14227767320) (lf 40134925950981) (lf 40134925950981)) (node (lf 130303739125901) (lf 119860458373196) (lf 130303739125901) (lf 130303739125901)) (node (lf 131955422757064) (lf 666607518621007880) (lf 131955422757064) (lf 131955422757064)) (node (lf 3252619) (lf 8781415875692177211418) (lf 3252619) (lf 3252619))) (node (node (lf 29139004497941) (lf 17046929436) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772698647) (lf 1117019165652992084) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762026697) (lf 7969876220142187741192) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211569) (lf 936838889426518052) (lf 3211569) (lf 3211569))) (node (node (lf 102265051635858) (lf 136354072313896) (lf 102265051635858) (lf 102265051635858)) (node (lf 14161584323) (lf 1130496974890811412) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 6272631652368769122316) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457381) (lf 972885278631592004) (lf 3457381) (lf 3457381))) (node (node (lf 810742502000967812) (lf 1117021362528796724) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 119311039013061) (lf 138000118366250) (lf 119311039013061) (lf 119311039013061)) (node (lf 16175194347) (lf 792714905257377812) (lf 16175194347) (lf 16175194347)) (lf 2031623))) (node (node (node (lf 221195) (lf 136353132675096) (lf 221195) (lf 221195)) (node (lf 1400999) (lf 126458199326806) (lf 1400999) (lf 1400999)) (node (lf 14430134419) (lf 747672307484590088) (lf 14430134419) (lf 14430134419)) (node (lf 3162383) (lf 91264163037216) (lf 3162383) (lf 3162383))) (node (node (lf 954862087519248530) (lf 136355549249564) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1515577) (lf 1117021365750022244) (lf 1515577) (lf 1515577)) (node (lf 122610245066955) (lf 999873891047030792) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309887) (lf 7969822193439333613606) (lf 3309887) (lf 3309887))) (node (node (lf 103914386186381) (lf 1116991675177533484) (lf 103914386186381) (lf 103914386186381)) (node (lf 125907571876035) (lf 1130534358420930582) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273252903) (lf 7969822179145682452492) (lf 57731273252903) (lf 57731273252903)) (lf 3309935)) (node (node (lf 31338833174565) (lf 7527172402059630149686) (lf 31338833174565) (lf 31338833174565)) (node (lf 119860459299010) (lf 1130511271360757822) (lf 119860459299010) (lf 119860459299010)) (node (lf 132506990543024) (lf 882787994900365334) (lf 132506990543024) (lf 132506990543024)) (lf 139653412601867)))) (node (node (node (node (lf 1597573) (lf 109955994943512) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 17047175226) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 138002266128458) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986798679) (lf 828744801788035094) (lf 7986798679) (lf 7986798679))) (node (node (lf 647179) (lf 17047683096) (lf 647179) (lf 647179)) (node (lf 12550856883) (lf 16108044394) (lf 12550856883) (lf 12550856883)) (node (lf 9003002018649834406084) (lf 6789149491433807593480) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195163) (lf 111057654333472) (lf 3195163) (lf 3195163))) (node (node (lf 31338296188951) (lf 139650459451432) (lf 31338296188951) (lf 31338296188951)) (node (lf 105015911276699) (lf 1130504670667014152) (lf 105015911276699) (lf 105015911276699)) (node (lf 139652943790294) (lf 6051207673089068548108) (lf 139652943790294) (lf 139652943790294)) (node (lf 3457357) (lf 936842187961401386) (lf 3457357) (lf 3457357))) (node (node (lf 2214830105) (lf 102266661453876) (lf 2214830105) (lf 2214830105)) (node (lf 98530627489893313900199942) (lf 138002265882656) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630361895557480490) (lf 693635711173345300) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 94560953106443))) (node (node (node (lf 13221568645) (lf 900818886352863256) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 112163608428616) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 7453115184498247565320) (lf 6376005711) (lf 6376005711)) (node (lf 1941725) (lf 972862187813208090) (lf 1941725) (lf 1941725))) (node (node (lf 1812127763) (lf 8043618171436002656284) (lf 1812127763) (lf 1812127763)) (node (lf 103915996995733) (lf 136355549610056) (lf 103915996995733) (lf 103915996995733)) (node (lf 122060220809366) (lf 8191147077034557440008) (lf 122060220809366) (lf 122060220809366)) (node (lf 3260711) (lf 6789194542823244169252) (lf 3260711) (lf 3260711))) (node (node (lf 84628054252200188107210760) (lf 131954817695784) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 174826577149982) (lf 1130496974353940492) (lf 174826577149982) (lf 174826577149982)) (node (lf 7181492323) (lf 8781343810401557757964) (lf 7181492323) (lf 7181492323)) (node (lf 3359067) (lf 972878681561825336) (lf 3359067) (lf 3359067))) (node (node (lf 55528357437477) (lf 8633995059783214399540) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852101) (lf 1130504672680280102) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177901) (lf 7453223277486374420500) (lf 16175177901) (lf 16175177901)) (lf 12214255627))) (node (node (node (lf 40134926082057) (lf 15435874328) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915460010125) (lf 16644669516) (lf 103915460010125) (lf 103915460010125)) (node (lf 16107839688) (lf 6493929528659879837704) (lf 16107839688) (lf 16107839688)) (node (lf 3514795) (lf 84669375234074) (lf 3514795) (lf 3514795))) (node (node (lf 83417800140907063963435012) (lf 1117004868243521564) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107957911) (lf 1117019165787209814) (lf 101717107957911) (lf 101717107957911)) (node (lf 136354006221000) (lf 909801896486158344) (lf 136354006221000) (lf 136354006221000)) (node (lf 3375413) (lf 6789194543922755797030) (lf 3375413) (lf 3375413))) (node (node (lf 119859250946194) (lf 131956831207464) (lf 119859250946194) (lf 119859250946194)) (node (lf 1017928978064244931) (lf 1130514567077117972) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1603336999258325028) (lf 6272640659568023879692) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424615) (lf 972891874627551302) (lf 3424615) (lf 3424615))) (node (node (lf 8412526040113556504708) (lf 1144016572147777590) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 972891882211803272) (lf 1130534359763107882) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 140203773485287) (lf 7674728321559367811092) (lf 140203773485287) (lf 140203773485287)) (lf 131954817695755))) (node (node (node (lf 42334217805837) (lf 136353669611544) (lf 42334217805837) (lf 42334217805837)) (node (lf 1958055) (lf 17047404630) (lf 1958055) (lf 1958055)) (node (lf 1744981) (lf 74771488571400) (lf 1744981) (lf 1744981)) (node (lf 3293455) (lf 1071947978161569824) (lf 3293455) (lf 3293455))) (node (node (lf 1237015) (lf 981879282806915112) (lf 1237015) (lf 1237015)) (node (lf 31339638497305) (lf 1080992568865276006) (lf 31339638497305) (lf 31339638497305)) (node (lf 9224371956933029675162) (lf 666609712812425228) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195205) (lf 855775193363628070) (lf 3195205) (lf 3195205))) (node (node (lf 846763051944411276) (lf 112161729380396) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 117111747322053) (lf 1130500273828397082) (lf 117111747322053) (lf 117111747322053)) (node (lf 15973802210) (lf 7969903243938975268876) (lf 15973802210) (lf 15973802210)) (lf 3391859)) (node (node (lf 26940786663433) (lf 1117010367546572854) (lf 26940786663433) (lf 26940786663433)) (node (lf 128657491845314) (lf 1130525565012131902) (lf 128657491845314) (lf 128657491845314)) (node (lf 679987) (lf 82470351667222) (lf 679987) (lf 679987)) (lf 17047617547))))) (node (node (node (node (node (lf 286725) (lf 900805692213133336) (lf 286725) (lf 286725)) (node (lf 31339370061861) (lf 1117021362663014454) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535388872717) (lf 1130525565414785092) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056419) (lf 7231862349700968775702) (lf 2056419) (lf 2056419))) (node (node (lf 95118293049477) (lf 139652338728984) (lf 95118293049477) (lf 95118293049477)) (node (lf 167129056083984) (lf 16644784218) (lf 167129056083984) (lf 167129056083984)) (node (lf 12544182333624451366932) (lf 6125057697579801018376) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3326229) (lf 101159767834656) (lf 3326229) (lf 3326229))) (node (node (lf 84023517546408279781031942) (lf 139649519812648) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16644513974) (lf 17047683312) (lf 16644513974) (lf 16644513974)) (node (lf 14832853197) (lf 6789068428839538032652) (lf 14832853197) (lf 14832853197)) (node (lf 3227975) (lf 91266445000742) (lf 3227975) (lf 3227975))) (node (node (lf 990895282651824268) (lf 126455380754476) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 125908377247941) (lf 1130517866014703642) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273498697) (lf 1071933684510949388) (lf 57731273498697) (lf 57731273498697)) (lf 3187075))) (node (node (node (lf 1089541) (lf 125351036780568) (lf 1089541) (lf 1089541)) (node (lf 10994736881380117200906) (lf 1117010367815008314) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306155323533) (lf 1130534363252768862) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905573990584) (lf 8191291199919214952470) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 3288473613) (lf 6641602571436743295004) (lf 3288473613) (lf 3288473613)) (node (lf 6863008549520194945170) (lf 2081016) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 8191102041038283653128) (lf 1761367) (lf 1761367)) (node (lf 3473693) (lf 6494001601647080685604) (lf 3473693) (lf 3473693))) (node (node (lf 18143619751945) (lf 14630469672) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224218816401005428890) (lf 1130517864806744072) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376071201) (lf 7674521151578461880332) (lf 6376071201) (lf 6376071201)) (node (lf 3342673) (lf 936845486496284720) (lf 3342673) (lf 3342673))) (node (node (lf 11208532131) (lf 119858847760436) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 1130496975964553252) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234498250) (lf 747678904554356756) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 810742494416699403))) (node (node (node (lf 13221666949) (lf 918834384642424856) (lf 13221666949) (lf 13221666949)) (node (lf 1351104630041640972) (lf 126457259802696) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 666607513789169672) (lf 6375989319) (lf 6375989319)) (node (lf 140204511707358) (lf 6789149501329412243482) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 10403111059) (lf 117658213859356) (lf 10403111059) (lf 10403111059)) (node (lf 103915996881045) (lf 1144042961903632460) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401625) (lf 828737105206640648) (lf 5973401625) (lf 5973401625)) (node (lf 3195179) (lf 7969822192339821985828) (lf 3195179) (lf 3195179))) (node (node (lf 85231410240267290920763402) (lf 136353132675112) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 17114325175) (lf 1130525561656688652) (lf 17114325175) (lf 17114325175)) (node (lf 15772475619) (lf 882782497342226444) (lf 15772475619) (lf 15772475619)) (node (lf 3162463) (lf 104460584534078) (lf 3162463) (lf 3162463))) (node (node (lf 99517413499043) (lf 1144031965176578100) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729259970569) (lf 1130517866820010022) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 6789149498030877360148) (lf 1957999) (lf 1957999)) (lf 14227767307))) (node (node (node (lf 79791760605869320014209030) (lf 954873077803057176) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8707709976289488486540) (lf 126458065109076) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107586579) (lf 7969669054559328321544) (lf 6107586579) (lf 6107586579)) (node (lf 3293449) (lf 828752495148040224) (lf 3293449) (lf 3293449))) (node (node (lf 117110136283283) (lf 1117012564825030684) (lf 117110136283283) (lf 117110136283283)) (node (lf 100617327796375) (lf 1117018066544001114) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224275482) (lf 1071931485487415304) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522869) (lf 8191147093527231856678) (lf 3522869) (lf 3522869))) (node (node (lf 18143888187405) (lf 16644964392) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 1130494776001740822) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820260004) (lf 6789167508031340363788) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3441003) (lf 1071978764487606342) (lf 3441003) (lf 3441003))) (node (node (lf 10847144904496058220550) (lf 119858981978166) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 58829979639883) (lf 1130514568956166192) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192107185) (lf 7969930269934786052116) (lf 132507192107185) (lf 132507192107185)) (lf 131955623100427)))) (node (node (node (node (lf 548875) (lf 1026906483658555416) (lf 548875) (lf 548875)) (node (lf 57728185999397) (lf 116560715481146) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912724082885) (lf 138002668585030) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859763) (lf 747680006213517334) (lf 1859763) (lf 1859763))) (node (node (lf 112160656171140) (lf 131956696973336) (lf 112160656171140) (lf 112160656171140)) (node (lf 3691421747) (lf 16107995236) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 7231862342004387381256) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277079) (lf 104460584468512) (lf 3277079) (lf 3277079))) (node (node (lf 117659959222418) (lf 136351521865768) (lf 117659959222418) (lf 117659959222418)) (node (lf 1414164371814629418) (lf 1130488177992351752) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832738461) (lf 7453151215494289850380) (lf 14832738461) (lf 14832738461)) (node (lf 3408201) (lf 999890383721447462) (lf 3408201) (lf 3408201))) (node (node (lf 6375612447) (lf 17047060524) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172896167502018) (lf 137999715434528) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1621353597059760200) (lf 6789077440436839301140) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 2684551179))) (node (node (node (lf 4630585349) (lf 16643325976) (lf 4630585349) (lf 4630585349)) (node (lf 129204227498147) (lf 8634112156672061128762) (lf 129204227498147) (lf 129204227498147)) (node (lf 8117504253868195217548) (lf 630578716770140168) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056379) (lf 738675003700281370) (lf 2056379) (lf 2056379))) (node (node (lf 5435957257) (lf 98966515908636) (lf 5435957257) (lf 5435957257)) (node (lf 11363446580124630417428) (lf 7896161336625625464904) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 103367511432038939215151126) (lf 765686708141637640) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211553) (lf 7453232293481722200100) (lf 3211553) (lf 3211553))) (node (node (lf 48929945329673) (lf 1966120) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107357) (lf 1103463281961631756) (lf 12685107357) (lf 12685107357)) (node (lf 729169) (lf 6789095450437302304780) (lf 729169) (lf 729169)) (node (lf 3473749) (lf 972878680487936056) (lf 3473749) (lf 3473749))) (node (node (lf 11476983971) (lf 16107601972) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 1130514568150859812) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444022773874507946) (lf 882786895388737556) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 1053936877918584843))) (node (node (node (lf 319495) (lf 136351924568088) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 17047289928) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448841) (lf 6789068426640514777096) (lf 5436448841) (lf 5436448841)) (node (lf 3162371) (lf 7453250302382673575962) (lf 3162371) (lf 3162371))) (node (node (lf 14161240211) (lf 128653330300956) (lf 14161240211) (lf 14161240211)) (node (lf 9002857884217955877012) (lf 1144031967324061780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441764553) (lf 882780298453483528) (lf 119311441764553) (lf 119311441764553)) (node (lf 3506477) (lf 90166933372964) (lf 3506477) (lf 3506477))) (node (node (lf 120407060603027) (lf 981902372551442472) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033730115) (lf 137998641659924) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 972854491231813644) (lf 15772442787) (lf 15772442787)) (node (lf 3375461) (lf 909834883848290372) (lf 3375461) (lf 3375461))) (node (node (lf 125906229502117) (lf 1117018063993864244) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745161) (lf 1130500274902138922) (lf 57730333745161) (lf 57730333745161)) (node (lf 201218077802574) (lf 6494019607249497178132) (lf 201218077802574) (lf 201218077802574)) (lf 15435874315))) (node (node (node (lf 13422895236) (lf 136352864206872) (lf 13422895236) (lf 13422895236)) (node (lf 1450151) (lf 17047388244) (lf 1450151) (lf 1450151)) (node (lf 14295916691) (lf 7674539163777948139528) (lf 14295916691) (lf 14295916691)) (node (lf 3244301) (lf 90166933094432) (lf 3244301) (lf 3244301))) (node (node (lf 117110136283269) (lf 8634112140179386712092) (lf 117110136283269) (lf 117110136283269)) (node (lf 828762948696850582) (lf 139654084640858) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122610379350219) (lf 8191291192222633558024) (lf 122610379350219) (lf 122610379350219)) (node (lf 3506491) (lf 828753595599355942) (lf 3506491) (lf 3506491))) (node (node (lf 1279039888305586188) (lf 7822230229749414133804) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 97926681115941660810297348) (lf 137998776188950) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 8781415867995595816972) (lf 1892455) (lf 1892455)) (node (lf 3162479) (lf 999913473465630800) (lf 3162479) (lf 3162479))) (node (node (lf 15503646887) (lf 16107618358) (lf 15503646887) (lf 15503646887)) (node (lf 129206375243971) (lf 134702523285560) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507124990128) (lf 999880488116797460) (lf 132507124990128) (lf 132507124990128)) (lf 131956025802763)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139648445939736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 128655343566906) (lf 57727649128457) (lf 57727649128457)) (node (lf 121509793849541) (lf 1130517869235929162) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007269) (lf 7453250300183650320406) (lf 2007269) (lf 2007269))) (node (node (lf 139275) (lf 139653412601880) (lf 139275) (lf 139275)) (node (lf 12550840499) (lf 16108011622) (lf 12550840499) (lf 12550840499)) (node (lf 121510599237781) (lf 8191093033839028895752) (lf 121510599237781) (lf 121510599237781)) (node (lf 3424537) (lf 114354578571296) (lf 3424537) (lf 3424537))) (node (node (lf 13745439023113) (lf 963872580610506792) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399648939) (lf 1130496974085505032) (lf 103916399648939) (lf 103916399648939)) (node (lf 12913148743045081579550) (lf 666609717644263436) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3342667) (lf 7969903260431649685546) (lf 3342667) (lf 3342667))) (node (node (lf 4228112407) (lf 1117021361991925804) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172895966150788) (lf 134702522892320) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630363545429098570) (lf 6125012668180596998164) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 128649974185995))) (node (node (node (lf 9463472261) (lf 11543085080) (lf 9463472261) (lf 9463472261)) (node (lf 1053944578930204834) (lf 1144042960695672890) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8707854109071898083468) (lf 6493884492663606050824) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007277) (lf 882790193923620890) (lf 2007277) (lf 2007277))) (node (node (lf 1204243) (lf 100066027552796) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 1117018065336041544) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976631447) (lf 7231916385199915925512) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162407) (lf 7453250307880231714852) (lf 3162407) (lf 3162407))) (node (node (lf 48932092911641) (lf 954873077803057192) (lf 48932092911641) (lf 48932092911641)) (node (lf 851282596235411612) (lf 1103472078054785036) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1859683) (lf 7674539165976971395084) (lf 1859683) (lf 1859683)) (node (lf 3408215) (lf 909828286778523704) (lf 3408215) (lf 3408215))) (node (node (lf 15235113123) (lf 8633977045384704884788) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745223) (lf 1130496976098770982) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726061) (lf 81370840039444) (lf 15906726061) (lf 15906726061)) (lf 1026919677798285323))) (node (node (node (lf 22541666230281) (lf 14362001432) (lf 22541666230281) (lf 22541666230281)) (node (lf 103915728511141) (lf 125358016593996) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027423944) (lf 675614713043927048) (lf 14027423944) (lf 14027423944)) (node (lf 3293443) (lf 7453277323980437848090) (lf 3293443) (lf 3293443))) (node (node (lf 46731190542357) (lf 7822320292945868685340) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307581975) (lf 136355549708372) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117012018962530504) (lf 8191237149027105013768) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3244337) (lf 972867686445547556) (lf 3244337) (lf 3244337))) (node (node (lf 119857237680274) (lf 131956696973352) (lf 119857237680274) (lf 119857237680274)) (node (lf 15235326147) (lf 1130500273425743892) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727339076) (lf 6493992581253686394892) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3506533) (lf 999906876395864132) (lf 3506533) (lf 3506533))) (node (node (lf 1026919682631049378) (lf 1144042960293019700) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114912455598217) (lf 1130514568553513002) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203907735783) (lf 7969822183543728963604) (lf 140203907735783) (lf 140203907735783)) (lf 2031627))) (node (node (node (lf 352267) (lf 963886874261880856) (lf 352267) (lf 352267)) (node (lf 1564843) (lf 128657222615126) (lf 1564843) (lf 1564843)) (node (lf 14698569923) (lf 792708304429383688) (lf 14698569923) (lf 14698569923)) (node (lf 3211535) (lf 909818389160312864) (lf 3211535) (lf 3211535))) (node (node (lf 954862087049461892) (lf 139654084132892) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772813353) (lf 1144042963514245220) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610245066907) (lf 1071931485487693832) (lf 122610245066907) (lf 122610245066907)) (node (lf 3350935) (lf 8191183122324250886182) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230797) (lf 1144014372453400620) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111747289283) (lf 137999044313114) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 828739304229896204) (lf 61029808136231) (lf 61029808136231)) (lf 3342703)) (node (node (lf 22542605918217) (lf 1117002670965063734) (lf 22542605918217) (lf 22542605918217)) (node (lf 128656552321218) (lf 138001460543550) (lf 128656552321218) (lf 128656552321218)) (node (lf 974931) (lf 82468069965846) (lf 974931) (lf 974931)) (lf 131957099675659)))) (node (node (node (node (lf 1335443) (lf 112155286634520) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 1117002671233499194) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510062301381) (lf 1130534361910591562) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986798647) (lf 7453367393773962166294) (lf 7986798647) (lf 7986798647))) (node (node (lf 647199) (lf 774704900767809564) (lf 647199) (lf 647199)) (node (lf 12282388643) (lf 16644915306) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834406036) (lf 7010510420318724866056) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244315) (lf 114356189265952) (lf 3244315) (lf 3244315))) (node (node (lf 48930482233367) (lf 13422362664) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911211163) (lf 1130507969201946632) (lf 105015911211163) (lf 105015911211163)) (node (lf 17047478490) (lf 6272568601973985820684) (lf 17047478490) (lf 17047478490)) (node (lf 3490125) (lf 999892582744703018) (lf 3490125) (lf 3490125))) (node (node (lf 10625473221738958618640) (lf 109963242962996) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 98531217785703672605851654) (lf 138002668584992) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407546245291) (lf 7674539170375017906196) (lf 131407546245291) (lf 131407546245291)) (lf 98959536488459))) (node (node (node (lf 10000375941) (lf 131953475354648) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 116561655005256) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 7674476113383164837896) (lf 7449747535) (lf 7449747535)) (node (lf 1941693) (lf 84669374922778) (lf 1941693) (lf 1941693))) (node (node (lf 10134659219) (lf 8633913981795782049820) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 139654084493384) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 792708308187611144) (lf 1777753) (lf 1777753)) (node (lf 3309863) (lf 7231916400593078714404) (lf 3309863) (lf 3309863))) (node (node (lf 84628054252200188107194376) (lf 136352864206888) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1432179320012849182) (lf 1130500272888872972) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 15504023779) (lf 738667307118886924) (lf 15504023779) (lf 15504023779)) (node (lf 3440987) (lf 999900279326097464) (lf 3440987) (lf 3440987))) (node (node (lf 55528894308389) (lf 1080976072835170356) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729796874309) (lf 1130507971215212582) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676941) (lf 7674584206371291693076) (lf 15906676941) (lf 15906676941)) (lf 12482723851))) (node (node (node (lf 79790579942186610048679940) (lf 15704342552) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130303739076749) (lf 17047322700) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 6789077433839769534472) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 936833391868379162) (lf 3178761) (lf 3178761))) (node (node (lf 83418980732527781374738436) (lf 1144026466007744540) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015777091751) (lf 1144040763551432790) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354006204616) (lf 936823494653034504) (lf 136354006204616) (lf 136354006204616)) (node (lf 3391797) (lf 7010555472807673069606) (lf 3391797) (lf 3391797))) (node (node (lf 1286173) (lf 136354877718568) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1130517865612050452) (lf 1613893) (lf 1613893)) (node (lf 1603338648727093284) (lf 6494001588452941152268) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3178857) (lf 999913472794427462) (lf 3178857) (lf 3178857))) (node (node (lf 1026919682631049348) (lf 109963377180726) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 114362699776136) (lf 1103483075587145776) (lf 114362699776136) (lf 114362699776136)) (node (lf 17114718443) (lf 936830091722801172) (lf 17114718443) (lf 17114718443)) (lf 1026932871938015243))) (node (node (node (lf 80999653353768227677749252) (lf 139652204494872) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1958079) (lf 125358956118106) (lf 1958079) (lf 1958079)) (node (lf 48933972369429) (lf 936823494652723208) (lf 48933972369429) (lf 48933972369429)) (node (lf 3326223) (lf 909820588183601184) (lf 3326223) (lf 3326223))) (node (node (lf 47832447000599) (lf 1026915279751708712) (lf 47832447000599) (lf 47832447000599)) (node (lf 136901614297269) (lf 1117021365884239974) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956933029609626) (lf 6051198665889813790732) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227973) (lf 7453340380972290916390) (lf 3227973) (lf 3227973))) (node (node (lf 990878240020267148) (lf 116559775957036) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840344261) (lf 1130507970409906202) (lf 125907840344261) (lf 125907840344261)) (node (lf 130857387704486) (lf 8191264172823892541452) (lf 130857387704486) (lf 130857387704486)) (lf 3424627)) (node (node (lf 57727649128487) (lf 1117012566569861174) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 138001460822078) (lf 1679437) (lf 1679437)) (node (lf 1666396739890462770) (lf 6125057705276382412822) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 85764591550488))))) (node (node (node (node (node (lf 548869) (lf 918820090991050776) (lf 548869) (lf 548869)) (node (lf 26940786647049) (lf 136355549462582) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495239061920104516) (lf 138001863475268) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2056403) (lf 738672809240461334) (lf 2056403) (lf 2056403))) (node (node (lf 112711552835717) (lf 131956025802776) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686381) (lf 17047437402) (lf 16174686381) (lf 16174686381)) (node (lf 1531270608053633044) (lf 6272631650169745866760) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162391) (lf 909828284765110304) (lf 3162391) (lf 3162391))) (node (node (lf 118209782145171) (lf 12080021544) (lf 118209782145171) (lf 118209782145171)) (node (lf 16644513972) (lf 1130480481410842632) (lf 16644513972) (lf 16644513972)) (node (lf 14832853149) (lf 7010429357724455305228) (lf 14832853149) (lf 14832853149)) (node (lf 3260743) (lf 1071947978161831974) (lf 3260743) (lf 3260743))) (node (node (lf 2214846491) (lf 128654404042796) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289221) (lf 1130525562596212762) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273498665) (lf 5682272796012252938260) (lf 57731273498665) (lf 57731273498665)) (lf 3219847))) (node (node (node (lf 872488965) (lf 126450682626072) (lf 872488965) (lf 872488965)) (node (lf 12550774955) (lf 1144031965579231290) (lf 12550774955) (lf 12550774955)) (node (lf 121509793800333) (lf 138004682096744) (lf 121509793800333) (lf 121509793800333)) (node (lf 2089211) (lf 936831192845123606) (lf 2089211) (lf 2089211))) (node (node (lf 5435957261) (lf 94568469331996) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 7896125307828606435400) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 747672311913824264) (lf 52232775721031) (lf 52232775721031)) (node (lf 3490077) (lf 6789149506826970382372) (lf 3490077) (lf 3490077))) (node (node (lf 31338296188949) (lf 15301640232) (lf 31338296188949) (lf 31338296188949)) (node (lf 9224227823600260169882) (lf 1130525561388253192) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778321) (lf 6051225687487578062860) (lf 778321) (lf 778321)) (node (lf 3375445) (lf 7969876246530466807864) (lf 3375445) (lf 3375445))) (node (node (lf 11476967587) (lf 125356405981236) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 1103483074781839396) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224444023324234498218) (lf 765693303332274196) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 11543085067))) (node (node (node (lf 13221798021) (lf 136351656099864) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510409228) (lf 128656283091016) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731143) (lf 6051198663690790535176) (lf 7449731143) (lf 7449731143)) (node (lf 140204511707326) (lf 7453232287984164061210) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 12013723795) (lf 119857237147676) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 136355549642828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385289) (lf 7231979435594699227144) (lf 5973385289) (lf 5973385289)) (node (lf 3244331) (lf 828752498369429540) (lf 3244331) (lf 3244331))) (node (node (lf 85232590831888008332066826) (lf 963886874261880872) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139650796044470) (lf 1130534357749841932) (lf 139650796044470) (lf 139650796044470)) (node (lf 15504007363) (lf 76970511826956) (lf 15504007363) (lf 15504007363)) (node (lf 3318163) (lf 936856480001867844) (lf 3318163) (lf 3318163))) (node (node (lf 125905692565667) (lf 1117012566435643444) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333810761) (lf 1130525563401519142) (lf 57730333810761) (lf 57730333810761)) (node (lf 61030076833871) (lf 7453232284685629177876) (lf 61030076833871) (lf 61030076833871)) (lf 14362001415))) (node (node (node (lf 1122436) (lf 963880277192015896) (lf 1122436) (lf 1122436)) (node (lf 8707709974640019669132) (lf 128657088397396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430150867) (lf 675614717875765256) (lf 14430150867) (lf 14430150867)) (node (lf 3326217) (lf 882795691481792544) (lf 3326217) (lf 3326217))) (node (node (lf 99516339626117) (lf 1144034162589253660) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642742935) (lf 8634112174264247173210) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224209946) (lf 7674755336560062316552) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3359035) (lf 792724800862027814) (lf 3359035) (lf 3359035))) (node (node (lf 1279039888305635348) (lf 17047617576) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 55531042086981) (lf 1130496975025029142) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099004218327990436) (lf 7453250294686092181516) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457387) (lf 130849266532422) (lf 3457387) (lf 3457387))) (node (node (lf 10847144912192706764806) (lf 125356540198966) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 99739700883462732043010058) (lf 1130517867491098672) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507191877809) (lf 8191291198819703324692) (lf 132507191877809) (lf 132507191877809)) (lf 1035945568885194763)))) (node (node (node (node (lf 286739) (lf 1035913683047514136) (lf 286739) (lf 286739)) (node (lf 57727112224777) (lf 117660227125306) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510062301387) (lf 138003608223814) (lf 121510062301387) (lf 121510062301387)) (node (lf 1728691) (lf 747680008495218710) (lf 1728691) (lf 1728691))) (node (node (lf 112161729912964) (lf 136354743484440) (lf 112161729912964) (lf 112161729912964)) (node (lf 3959857203) (lf 16644866148) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530389) (lf 738665110377365512) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293463) (lf 1071961172301299744) (lf 3293463) (lf 3293463))) (node (node (lf 14362787991) (lf 12214255656) (lf 14362787991) (lf 14362787991)) (node (lf 1414164371814629402) (lf 137997836353544) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 995415378645057692) (lf 7674512144379207122956) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3490121) (lf 8781650069469870669862) (lf 3490121) (lf 3490121))) (node (node (lf 2080595991) (lf 8634058105779951190060) (lf 2080595991) (lf 2080595991)) (node (lf 7822338331541218279556) (lf 137999849668640) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1621353596925313064) (lf 7674521155976508391444) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 196619))) (node (node (node (lf 1409392645) (lf 17045979160) (lf 1409392645) (lf 1409392645)) (node (lf 129205167038635) (lf 1117019163908161594) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707800064226900869260) (lf 6051162634893771505672) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056429) (lf 747682203089240090) (lf 2056429) (lf 2056429))) (node (node (lf 3288604689) (lf 7379508363183486566428) (lf 3288604689) (lf 3288604689)) (node (lf 1387137825643986964) (lf 1117009269242888264) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610110882003) (lf 7453250292487068925960) (lf 122610110882003) (lf 122610110882003)) (node (lf 3244321) (lf 7674593222366639472676) (lf 3244321) (lf 3244321))) (node (node (lf 48932092846101) (lf 2031656) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685058221) (lf 1130484879725854732) (lf 12685058221) (lf 12685058221)) (node (lf 5973352481) (lf 7231817308207136849932) (lf 5973352481) (lf 5973352481)) (node (lf 3490133) (lf 101162049650744) (lf 3490133) (lf 3490133))) (node (node (lf 12013854883) (lf 16644472884) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 1103496268921569316) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175177963) (lf 81368558338068) (lf 16175177963) (lf 16175177963)) (lf 131952938418187))) (node (node (node (lf 581639) (lf 13422362648) (lf 581639) (lf 581639)) (node (lf 130303739125925) (lf 116561923440716) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396576851988690042896) (lf 666607516339306504) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3187075) (lf 7674611231267590848538) (lf 3187075) (lf 3187075))) (node (node (lf 7748434236364146507923) (lf 16107405340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 1117012568583127124) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136903762043093) (lf 7453367386077380771848) (lf 136903762043093) (lf 136903762043093)) (node (lf 3522861) (lf 8191264186018032074788) (lf 3522861) (lf 3522861))) (node (node (lf 120409073885339) (lf 136353803845672) (lf 120409073885339) (lf 120409073885339)) (node (lf 5033746499) (lf 1103472078591655956) (lf 5033746499) (lf 5033746499)) (node (lf 8634112179769926238370) (lf 76972793528332) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391845) (lf 8191291225207982391364) (lf 3391845) (lf 3391845))) (node (node (lf 125905692565637) (lf 8634112153373526245428) (lf 125905692565637) (lf 125905692565637)) (node (lf 99135754527527676485877828) (lf 1130507971483648042) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132507192090855) (lf 7453250299084138692628) (lf 132507192090855) (lf 132507192090855)) (lf 15704342539))) (node (node (node (lf 1638537) (lf 963882476215304216) (lf 1638537) (lf 1638537)) (node (lf 1564849) (lf 119861129461846) (lf 1564849) (lf 1564849)) (node (lf 14698602707) (lf 693629116385280008) (lf 14698602707) (lf 14698602707)) (node (lf 3260685) (lf 792724797103849504) (lf 3260685) (lf 3260685))) (node (node (lf 810733704834072708) (lf 1117021360918183964) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 855785096552431766) (lf 1080990369707769956) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122610379350171) (lf 936823496263729160) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522875) (lf 7453313359374526644262) (lf 3522875) (lf 3522875))) (node (node (lf 86322065875085) (lf 8043591158634331406380) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681115943860034904068) (lf 1130514567211335702) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029942616135) (lf 7453277316283856453644) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244399) (lf 1071978764487688286) (lf 3244399) (lf 3244399))) (node (node (lf 126456052375714) (lf 16644489270) (lf 126456052375714) (lf 126456052375714)) (node (lf 129207314784459) (lf 138001058168888) (lf 129207314784459) (lf 129207314784459)) (node (lf 1085498367919390896) (lf 792716001010778134) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1053967664244621323)))) (node (node (node (node (lf 1204357) (lf 102258474024984) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 16107651130) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713566560397) (lf 1130522267282505802) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 792716004769005590) (lf 2007253) (lf 2007253))) (node (node (lf 253969) (lf 136355146186776) (lf 253969) (lf 253969)) (node (lf 12148170915) (lf 16644882534) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 738665112659066888) (lf 119311307415701) (lf 119311307415701)) (node (lf 3490073) (lf 6979895328) (lf 3490073) (lf 3490073))) (node (node (lf 31337759301653) (lf 1035930175722176552) (lf 31337759301653) (lf 31337759301653)) (node (lf 103916399648923) (lf 1130500272620437512) (lf 103916399648923) (lf 103916399648923)) (node (lf 140202699612375) (lf 8781316788803793485836) (lf 140202699612375) (lf 140202699612375)) (node (lf 3375437) (lf 8191264189316566958122) (lf 3375437) (lf 3375437))) (node (node (lf 6375596055) (lf 1144042959756148780) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167501956) (lf 138001460477984) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1630363545429098538) (lf 6789095454835348815892) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 10469212171))) (node (node (node (lf 10000343173) (lf 954857684640038936) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 136355549495354) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 7231754255613330292744) (lf 5436465227) (lf 5436465227)) (node (lf 2007261) (lf 84667093221402) (lf 2007261) (lf 2007261))) (node (node (lf 1543675923) (lf 102265050841116) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 1117019164847685704) (lf 101716973740181) (lf 101716973740181)) (node (lf 122060287959250) (lf 792708305905909768) (lf 122060287959250) (lf 122060287959250)) (node (lf 3211559) (lf 8191120070829955956772) (lf 3211559) (lf 3211559))) (node (node (lf 48932092846089) (lf 1026930672914726952) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564735) (lf 1130493675819008012) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 7969687071156861091852) (lf 6913040483) (lf 6913040483)) (node (lf 3424599) (lf 7969930289725995352120) (lf 3424599) (lf 3424599))) (node (node (lf 1351717) (lf 1080973873811882036) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 1130500274633703462) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177957) (lf 6272631656766815633428) (lf 16175177957) (lf 16175177957)) (lf 1053941275965161483))) (node (node (node (lf 40133852274697) (lf 14630469656) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390243469) (lf 128656551526476) (lf 97318390243469) (lf 97318390243469)) (node (lf 131955422757064) (lf 6051207670890045292552) (lf 131955422757064) (lf 131955422757064)) (node (lf 3318163) (lf 792718203792261146) (lf 3318163) (lf 3318163))) (node (node (lf 46732801155093) (lf 1117002669220233244) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091763) (lf 1117012568717344854) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311374647496) (lf 882780300735184904) (lf 119311374647496) (lf 119311374647496)) (node (lf 3309873) (lf 999889284209819684) (lf 3309873) (lf 3309873))) (node (node (lf 119859250954395) (lf 136354743484456) (lf 119859250954395) (lf 119859250954395)) (node (lf 14161633475) (lf 1130507970007253012) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727339044) (lf 7453223273088327909388) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3539301) (lf 1071964470836527172) (lf 3539301) (lf 3539301))) (node (node (lf 1026915284114751620) (lf 136355549446196) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502109321) (lf 1130517867088445482) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194343) (lf 828743702276407316) (lf 16175194343) (lf 16175194343)) (lf 2080779))) (node (node (node (lf 614411) (lf 1026937269984591896) (lf 614411) (lf 614411)) (node (lf 1958059) (lf 16107880534) (lf 1958059) (lf 1958059)) (node (lf 14698569875) (lf 828737101985218568) (lf 14698569875) (lf 14698569875)) (node (lf 3244303) (lf 999890383049900064) (lf 3244303) (lf 3244303))) (node (node (lf 7822230220957683957892) (lf 11543085096) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772813337) (lf 136355549839460) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610245001371) (lf 5534689831825006821388) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 828753597881057318) (lf 3547567) (lf 3547567))) (node (node (lf 103914386137229) (lf 102266124582956) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907840311491) (lf 1130494776270176282) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 909804095509413900) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3482023)) (node (node (lf 57727112241189) (lf 1117004869988352054) (lf 57727112241189) (lf 57727112241189)) (node (lf 128657491853515) (lf 1130514569895690302) (lf 128657491853515) (lf 128657491853515)) (node (lf 811091) (lf 936831191234117654) (lf 811091) (lf 811091)) (lf 136355146186763)))) (node (node (node (node (lf 1597587) (lf 116553870016536) (lf 1597587) (lf 1597587)) (node (lf 10994520700901422022666) (lf 1144024268997722170) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130306155323589) (lf 1130525566220091472) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986667575) (lf 7674728322658879438870) (lf 7986667575) (lf 7986667575))) (node (node (lf 9961593097067841011718) (lf 10469310492) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 12282388627) (lf 17047568490) (lf 12282388627) (lf 12282388627)) (node (lf 9002984002601856041108) (lf 747672309632122888) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293467) (lf 118754235842592) (lf 3293467) (lf 3293467))) (node (node (lf 31337759301641) (lf 13690830888) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150620029098) (lf 1130511267736879112) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17047478486) (lf 6493929530858903093260) (lf 17047478486) (lf 17047478486)) (node (lf 3539277) (lf 828759095439196208) (lf 3539277) (lf 3539277))) (node (node (lf 2617548835) (lf 112162266251316) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 138003608223776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307900137643) (lf 7969687075554907602964) (lf 130307900137643) (lf 130307900137643)) (lf 327691))) (node (node (node (lf 11074117765) (lf 136351521865752) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 117661166649416) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 630578721601978376) (lf 5302214727) (lf 5302214727)) (node (lf 1810621) (lf 6272631660065350516762) (lf 1810621) (lf 1810621))) (node (node (lf 10403094675) (lf 109961632350236) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447589) (lf 139654621364296) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401685) (lf 828737102924939272) (lf 5973401685) (lf 5973401685)) (node (lf 3326247) (lf 7453277329477995986980) (lf 3326247) (lf 3326247))) (node (node (lf 1269787) (lf 954875276826345512) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 1130507969470382092) (lf 12819325111) (lf 12819325111)) (node (lf 15772459235) (lf 747674506507845644) (lf 15772459235) (lf 15772459235)) (node (lf 3473755) (lf 1071957873766760504) (lf 3473755) (lf 3473755))) (node (node (lf 55528894341157) (lf 1080980470881746996) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 1130511269750145062) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676909) (lf 8191093040436098662420) (lf 15906676909) (lf 15906676909)) (lf 131953878056971))) (node (node (node (lf 79791760533807327459983364) (lf 1966104) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6936768500368374268044) (lf 117661971955796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 7231799291609604079624) (lf 5839167571) (lf 5839167571)) (node (lf 3211529) (lf 999883786651680794) (lf 3211529) (lf 3211529))) (node (node (lf 83418980840614172431630340) (lf 8412670146501176623132) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015777091735) (lf 1117021364810498134) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 972852292208869384) (lf 1794139) (lf 1794139)) (node (lf 3424565) (lf 792724798580326438) (lf 3424565) (lf 3424565))) (node (node (lf 18143888236565) (lf 139653412601896) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530236715075) (lf 1130534358286712852) (lf 55530236715075) (lf 55530236715075)) (node (lf 125909316706469) (lf 6789149493632830849036) (lf 125909316706469) (lf 125909316706469)) (node (lf 3228009) (lf 114356189265990) (lf 3228009) (lf 3228009))) (node (node (lf 30239321546787) (lf 112162400469046) (lf 30239321546787) (lf 30239321546787)) (node (lf 118760746287240) (lf 1130507971886301232) (lf 118760746287240) (lf 118760746287240)) (node (lf 17114718439) (lf 81370840350740) (lf 17114718439) (lf 17114718439)) (lf 1053954470104891403))) (node (node (node (lf 81000833945388945089052676) (lf 981902372551442456) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 126458467762266) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 972852292208558088) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178773) (lf 936842186350477344) (lf 3178773) (lf 3178773))) (node (node (lf 84022336846697872777953286) (lf 1035922479140667432) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416630964) (lf 136355549855846) (lf 12416630964) (lf 12416630964)) (node (lf 9224362949183415074970) (lf 6124985642184786214924) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3342661) (lf 855775195645329446) (lf 3342661) (lf 3342661))) (node (node (lf 990895282651873428) (lf 117659287601196) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 125908377215173) (lf 1130511268944838682) (lf 125908377215173) (lf 125908377215173)) (node (lf 15503999142) (lf 909804097522712588) (lf 15503999142) (lf 15503999142)) (lf 3506547)) (node (node (lf 31338833174537) (lf 1117018064128081974) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388921925) (lf 1130534361105285182) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 6272631657866327261206) (lf 2007267) (lf 2007267)) (lf 774704900767711256))))))
set_option maxRecDepth 524288 in
private def p28533 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18142c188170c5618a4033801b006a00e47f1905b13260fec5d6482f8c56189c22484470a3a303a21ecb8d102e194c7f9843d105e111c590482f902e194c7f98b8d087a02bc13a8b1500ea2e643c6c1fd165110f613a81fb015e0134313878d202e10f4221844717a64054327865d20d220bc5b7506996822db4013811900b91e3603a878d02322d9a80bc1fb015e189c5cc8b67105f04644174b998346405a5c6c653102e09e43138605171a2c3c0fd8583173215d44af50678c5618a41fb8b4107fa009c03f5061834615d40f450598f021ae282bc11501fd2eb682c8bac974b08fc11d8ba4971b019c3198631002e00d401c80371fbe3f8c5998181171a2d345ba8163047e07c444e504f8d5e19863c08660a02b013431486270ce61ad404f8447164207ec81585c712c52e3e02681fb209d194e7f98279202a41845b2865303122e3a80ac07504ea2ed2329c27916ca012c40b9065013e19dc329868b171e405408c811316263fc45a85015a0ae012c3168627202a03fa832c4471781418e025809f20420412830c0ab014a2c4c7fd8b38a0af02d405d9056a0bf18ac31384a5095614845e3505d85523f3418746e78f161b9a82dc5710aea304282cc23904ea2f5282bcfdf16ed2d06315862907ee2d042098c0c95f715bc57d5055815e02ac58750538312063c5ba46d38d8a1b4c141505184722cda827c02900b941365e1904b8aea302a335c7870cd541265e290291671411e5bb8575170140062fe90010e99411601f808aa0871e1c362501fa03e1ae2820c04d20553e965e18b23205602ac7d249938c4e264a81fc18702c240f604f807f207719cc3c28668a07300d404550378c6618c401a80370305406e221844718151966385809f0cb219f232bc6b50d7a193c32b865d0e12406a81ac653206719dc04f5031813e19cc33b864f0ca61974382901ba0360182817c7810e0940b635e87470e1140ae0d181e4a05318ac3148ffea04f111c5f1502580ba000c07f46d38f0e1b4a80ed01d013d408e3c0868aa0431a2c80fc7810ced407633c8f9d01fd1b5e32b86d6a037001c1ce501980e601d45bc50138f0a1a1a7f5c09f1fd619727f4c62d0c4e087448d4817a0263fa440b86330c5e09fc13a8260a02f01343168627013e19dc32983470d720b440f1501585a20d1a7f4cba11fd240545954fe984f22f2c3168627068e3fa440b825717d607ec1268bdb03460134057823705a23e940f150159fd200fc03350118f0a1ad27f4c81704de3f8a34dc7870d353f8e319862f04ea0992380c7850e012fc621c804f0326027c33b86530e0a144c1cd48179742205c7f1815d201a3fa45c54817902e2e845f8812702622d7c5958ff1806e019a7f1c27517b6205c7f1901105ce2f2c0d182d117423fc45f89015202601340fc81e3033a1ad43c286aaa02b2e84057901384de2faa808c8171fc61824807c27905d94036316862b02ad4016327865d00b9205e3168627102e0d1a5d9c0bd0211205e13a8bdb200a09bc5f58239176608ec5a382791796068c40b82d105be2dcc01f81d3003a3f7c5c5818f01762e84806806716554036026811903f603fc0f1900b8d1a1dc435d482981fe017434387850cb9205e7f182dd17960b7c5b9900504ea2f6c316862904de2fac11c823b17662d1c161803f16be019c595811503f6205c10e8828a013067406d86ad200f1e1c3405005920a09e41378bcb17d607ec0f88b2b1766400e01c8066a0031e2c3bc4fff88260fda7fec6570d79241631389049ff700d40334ff985be04227fbc6bd013e195c33d4ff58c5a18ac7f641dd8c56189c28e41d583aa00640ee4ff38c5a189c16f83469fe318b4315818703122e2c7f68b729fdf068c0f14fed818a056a140c281013e1b447f5c7850ce53fa60ae815f02c22d7c5a38fe7807a022a7f2c44518253f8e3168627068d3f8600d802103a53e1601d8f849fbf18b4315815a8c8f17543234fdd8c2e0dec284849a9f9b3f3437346258c2e133c3124fdb835e06c43084fd98c26134c3104fd78282059a36ec7890db93f5630c829305913f4e7cc80229fa300fc0eb4fcf8c26119c26780eb09393f363c586da9f971184241477d8efa17f27e4c6a30e571e0c395473b8e761e2c35046978c4e191a311c6130c45196e32d86969f8f13941878fc58e821d2c3764fc38e4e3f063c5873a9f7f184c3104fbd89ca3eee2fe873d0f061df2399c78b0e653ede7db86109f731a8c36fc7830dbd3ede00e801f0a9d3ed630f84c501fa12b27d9c5b30a0a0fbc2154fb188be12027d7c017003e0e3a7d6c1a9034e3e827d5c32104ea3e827d4c2bd018203ba675cfa919d60ec466f4fa9878e33bc1da8cdc9f4f03bc00e81d89f4b0a0c7d1c6b50f0a1b42192c62d06560c927d0c62d06490f1e1e383af19c53e7e3838f9d8ee21a327cdc329052a0b1a7ccc1a9035618427cbc62907f501a61ec80689f2b17ac7c9c2710be53e461eb80688e8b1e143a24f8f817a03c27c6c98d0656286a7c5c98b065628627c4c6130c493e1e59184e1164d3e0e1a88f829f0b0f540344f83881a0fca7c0c1d10392008a7bfc5c10c0e18047bec50d066619027bdc50d0c8116661f185988e9f1e243a74f7987c613a27bbc60b1eeb15fc13d857a9ee711ac23680229ee3144c23184e2879f130c2268399079d) (ReplayFast.packedGroup 6 0x1b1c5f1467b8c4e18b4518833d03c2246a040c0810cf609cc13c8bce8cf7087c040808317323f940c980730c5618a433d827504d60fec5fa8bbd17be0d442ba80ab03f642945f94083902e2ffa040cb99043e3f940c98073009218cc315862f0c520fdc1fd83fd0042006c1a48351010609cc1368bd317a22f34850802d075a02ac5eb809f00f219cc13287850cd21be4040836b174a15440eb4083973218ac31483fb004218b433d826b046a020c513c0ab015a23d659e902917cd020e11b821f0c5218ac5cc83fb06a2007c1fb8fe5032601cc02486270c5a181c04f86730cf21e143b8865d0de2301c47a844b2052020c19e82d10a26289c604c1090975020e0398049013e19cc3c286690c5218ac1fb83fd0282020c8338b390aea300247ac6310c4e18bc31684350bde022447a8141147123d631388f4980f01245e58c1317d630240fd802d075a018233dcb990c5618a41fd8349043e2f4c5ed90a10cf602845eb4bc5804e020233dc21f1fca01cc0c98049013e19ec3a3877317a62ed42ba85cc9733138410f8fe5032601cc6038bd5181a2fdc13c826f178a2e62606c4e1180e2f5410f8fe5032601cc024830b181a09b45f280ab0677027c33c87710de20cea606c21f09c2301c5ea830b0875301e10f8fe500e6064c02484e104d62f940558273178630748258c01813e19ec5f8c7470ee617325e2c0a9173510ee60e86050c4e18b421d4b9997862f94363c1fb173110ee2c1904d1461087e03980490c5618a45f8843b178a09dc1fd8c0f17b20d44602802d075a300460f9029168a0284138827b17d22f1c11d81a303f6087c03086610d8d30060398049015a10e4138827b04fa2fa45e38bfb03f606448454bc5887601cc0248c1904e209ec13e827717d22f1c5fd8bd90156068c0fd8191181e10fc3c485731845287e02483b3073910ee21d84e103262fc4039862b0c5230341fb840d178a114450f8c0718020f146084c0787720eb46034be18092111481a8be0967b02ac0508b3c97c3012438286b9073a0eb45df8be1034607ec0f24c0d84f609c45f28bc31836302c601c0ab088a15cc8474bc58c4e18b451c443b84f609c4270819300e601243158629213e0fdc1fd83fd06920d4421d8bc517ce303460181fb0156111401683ad2117422c04f443b832601cc02480ad0876428404f8c010ce60efc3c290a78e42113a852c3ad2061428e0fd8788a13f012460a8be5178602b421d908783f6027c33987850da20a1250fc6270c5a287a81fc39b207712940854bf197e209f484f8bfa97e305040a18073009240fc5f8844b04e209f413b8b3f179e421c5ef80a1004e08ec81d807c97e340fc03986310c5618bc31490a307ee0fec1a48351086a01e413e8b3f17e22fd2851d03f09c209f45fb509f861609dc5ec503f861640fc13b8bd2a07f0c2c22284e100e601243158629213e112c13b8bd517222f5c1fb80a9004e0ff481f509f89c218c4315862f0c52427c1fb83fb06920d4421a8079214209dc5eb50a180e62fc605683b317e1427e13b8bd4a11719dc3308060984330942558b7297f32d148148c1e968f2d1c8148c20967f2fec5fc8b3f09c2422a5ebcbd916762f5c270902917a919f633e809ea13b0c2c31386290c5a28d284dc49709ad426624b84dca12f0ff41fb5095822a0402849c049023204025d5cf8717562e2a848c59307d1239e315862709c2239a51ac5931469423e10a83b920630124818501ba036304c21f8c1ca11b19cc04f508ba0522fda844d01916f2068c3c45087888a2fd2812c57520491e267fb81e48ef71e243bd85fca10b18ac3138a86a1070c2c19c50818842115283fc119015207ec4144905804e00a459c890516a141f6024802d078a017a812c3ad073920a602490250e8e1af40f1800f000a20a2812c0490cca1a3c8124fe588923f9280fd01f03cd41ee5ef82d516d141e6259810a8dfb1e0437e470b8dea1c2a83bc6f30e8e1a7a81dd03b013d41d60d381d2a0e719d404f507186e63e02827d04f033941be02480a100fa017c836c6610cd941ae231851309c941a67ef80bf0309417680782ea8ce31c9437a8670a0b7095c8225053807601b2828d03700cd19563a386548ca7194c5db50178cf6027a5b5cb7d1fea2daa394c7890e51405614782aa9fe70a3c1874f878c4e18a454f4bef851e0aa25d6c6290c5a08d400e8fde920b18ac31680bf02de0562340c6810f0e197a361c6c312092eae5bc859317051b0e13c86c303f2084c5e446c384f21b0c5dd81fd17dd2e8e7c38b0c8d871b0c13e8652971b11145e04b4d840e2e8a5a5c0bf1fbd2cce5998b4b165e057c5984b4b82ca05845a54b33969a2dd40b18b32905f0b0c0e946c384fa10f4361882f16c73f7c59bc01700cd24065cd818916dd20be03380171ff22cda3c6c28f20b91b0e31486c3120207ec3c646c3887a205c13a8993105e1b0a59bd05316c2061c5b1482f887a3fd459b8187105e2c3a59bc82f1619264e5c8818703122de47fa8b668d87164c361882f83f62412361c62b0c522c2c591818f07f62c3400f8fde887b09fc21e464f8f0a1b0a21ec8170ca601345c680af087a20bc4c98077013e19cc3278669175a009401a803900763f8c13a8ba5120a07c459b8bab080602025d2cba520a22cea5d6c0670879264e21e865304f2)) (q (ReplayFast.packedGroup 6 0x1dc04f86770f021a2c5018a090b26308484a8b5e941301245a98b7117b1280e5d28b7292bf01245ea8b6f16b6306403a811509560cf23f3cbe5179a164c5f5465192ea18ac313851d0fe6040c4af8ff50cea18ac316815b016a02fc80d80490fce027c33b87810d1628243f9810312be3fd43f3862b0c5a056c05a860905e219d480d865114062eb4140c23705011f9e30384bb0c0a160c03b8c1d16de306482684ab0fcd0a060fd80490501280e5f2907b16d228a403b90628ca3257c7fa8675203601243288a0315ba2f9403a81a3209a428a4afc6050b0602045c58b770aea02045bd81fb0c4e257a3f9c27b12ea18ac313851d02061fcc5e88ff50cea18ac316815b017e09dc0248b49176e2ed44828b6516a22f1c03a8115171a027c5e48673042a40125a4c1030fe62f447fa86750c5618b40ad80bf169207ec59ecb6d167a2d625a4c10317c51fce13d87f31fea25d408186750c5618b40ad80bf04ee19445f28b4197862dbc5ad81fb167b0b5408a882892eb020431586270d73147459e4675815202ac5c94651869e10fc03b862b0c5a056c05f80b51fea012404f86730cea19dc3c287870f021974328868b0d7217bc4ba8a0996ca2d4482f909492eb18ac316815b017e02d47fa8049034600540148b55169207ec16a8fee8bdf18ac316815b017e3fd45e68b5316ce17bc5da47f381022e0c13d810301022dec31586270a3a02045bb8077167a2e1c6018b888bdf04545c7410381023e1c31586290c5a09c40818b7d0106056c00f85ef0b261aee1fd8bf68bdf17bc081c26d010218ac314862d0fe6040c346c3fb1702007c0ad41038fe609c47c380490c561824313862d17a23fd40ad82f1016a02fc13589750a4212944ed8a090b262f0c5b78b5b03460b5408a81030d1a1dc435d904b03d128267fa8bd516ce065459849db80922dcc5ed8bcb032a0b545eb868d0ee21aec7f78203184d25d6135862d1fea02047c38627167a2b745988bd317862dbc16a89db043a25d41438a08966318ac316815b017e02d47fa8f87009201dc2218593176a2d4c5b3811505aa03fc34687710cf2027c0548b9095bb020459e862b0c5a056c05f80b51fea01245ed8c2517ae01d47f2868d0ee219e45d0809e8fe718ac313851d04e218142c18081009218ac3138629167a2b741fd801f06920d447ef8b7f1716411c1d68447073a1fcc38287810cee027c0508b4120522cc256ec2710c0a160c7c386090c4e181c80d8be91fea0bc425d826b140601d45f98593209a306456e8b6e97e718ac316815b016a3fd40408b3d16e630845e582d520c62e860548ba097d309ac5f3c08117552f8603a906295bb12ac56e4a038c0a160c5cc8a0297af01245b98b5f173a2f2a5e8c08117012efe0ca8b7316de2e962c98b66973b0b5482b4b9997b615d45da4a038c4e2ed45b382d514052dc62559094968f15cc5c44b41815202b45ce4b3f8e02197259ec19503322dc47fa8b8695d32ef4041862b0c0a18a42c18bf50aea2b9a51cc62b17b609cc5e581fb124928c68138bea8ef707745ec4081810242123acc77b0eb128a65f484ab16d11bc631586270c5a1bc2513c34f2121258e80f809e91eb020c5de87218c56181431385750b062ba2389c16111cd1bc61858a288d8b1c0c33dc7870e25194e024809f0ce61e1432e8061000a1e222f7c26b179d0cf604f90210201087e3158f9681030774040419385aa418a040c21f0102064c60786f10ca617bc5fd833d030e2e7a19ecc25067a111c0398049034609bc2ba86c50f1117be329807303220c2c2f74653814202b45fc45ef984a18a43158c0f088e012404f86730f0a19a433d8be90bde307c8148653168919ee33d8c25181e111c024809f0cee1e0438286b904da3094607844700922f1c0d1857503d20e8416882d5094a043c5b846f1843e02046128193181e111c0398bd904e62f1c2ba872104ea2fec0c886f08e4302045ec80ab04d62fa2378c273178e19ec607826b20621b160fd8be88cf718ac60783ad076630147c18c1e832702040c980a9173d0cee2ba8a2c8327087c0408c251832064c5fd827517b2164c19d833d84f22f1a19dc0810c4e18a41378be903f6258a0c9c21f010230940c98273213a2f620c9c21f0102309422180730322012404f86750f0e1b145e3819317b2164c18581a30449064e0408bc7043e3094221807303220124135908717d1020610f8b9901020cf419d8193014202b413c8b3e8327020410f8b99067a0cec7f2819300e601243158629013e19cc33b87850f0219a439087050de209e45ef8bf50cf6194c59f46f184da0cf233dc0490c5618a41d9844f0a260ff41cd834907f10cee0c98073061609b4513833a8bdf189c316862f089617bc51c433b9fca012419d46538476425c5e2433d81022e6410f833d0ca602ac05080ad167e09bc47a4653843e2e64040833d010618ac31483fb06a20d247f2819300e6012404f86730cee1e143c0865d0e0a19ec1378b3d17c215d45db8653177e2eec01683ad0422018233dc21f010601245fa8bbd204a2fca19ec6050b063f940c980730092189c316830b067a027c05080ad16822d1c518857520910cf630285830326189c31686790ee21bc433d833d1462246c0f08bc10ade2f2233dc6790ee21bc430285830cf62f2a59ecbf51782) (ReplayFast.packedGroup 6 0x192a190c62d0641191631386448c93189c324449d8c2e127227dc62b09f516ae31485aa89fb18ac27e44ff8c5613fa27cc62b09f1158e30a85628ad718542b545678c2a159a2b4c6150ad1128e30b84a2893f185c24f449b8c2e126a250c617094116a631485a88b5b18a42d645a58c521692164c61905910b3e30c82ce858f186416343278c5a0c9a191c62d06450c7e316831e8a0318ac28047158c323e6a389c081164d1c160408b248de7020459046f181022c7a365c08116351b1e0408b168d7b020458a46bb81022c4235cc081161d1a360408b0a8d170204584468781022c1a33cc081161919de0408b288ceb096c3204673a09e017232ac0730172057c0a246518a96008a310c5b30c8117be37085c78eee1b2a0bec5bd0c8105ee0be863f02f5148626886208877147428f846f09fd0cee3a386f285a70b4c41441dd8dea1c52081c4510855027e00a86550d7901a6034808103ba01a4040833b020601a45b18ff501022c5c82a8b0b161e06545a58b09016e044c0408ff51616012c03b862b0c4e40340ae819d0d5e1ac43c087710d1619e4080809f094a11042908b2686772d8c59140ff816e044c07f4281803e0e520eecb631639040e0348b6301073e1c0408b2304e22cac2c9826b162901a60348273010609ec5d5408380d209cc08181dd17ee2f3c13d80830b26020c302862f0c5217b45fe857b15f62fd20eec06904e6189c31681dd17aa0c2c50d41dd80d20774140833a87cb06940eb433b84e60cec3bd42818616019c318862b0c5e18a43168037006a40dc01d8b33086622ec45e83e311710776139827b0501040e136806980d22e0c0818b7b16ea2df45bb868700ee02bc0c5804d013e19cc3c286d1050a07f45c44143807201aa034c14300d2077460c406981022c8c5cd862b0c4e18b45438a1b0282234c81b85290a4a30540348c16828707740a18ffb010218ac3138ba3150d050e319863103020f9431986310302050c5cf88e71fe22cca1f2c62706762d140b088d2828702045878143164d0cee315862709c22a1a140c0810c5218b45958b150b260c2c50a41438e262c1a081c26b0c0a18a4316810304e22eac0c88bf7177a2f3c04185930b062fd45748575028628b2081c10304e22eac3028583050218a4316833b17ee2ef45fa808311ea15d42c98a2d02824144476433b861610ec31586270a3a0c2c31386290c5a28d461284e10de10a0604086050c5218b45898b1d16462cac18585930b060cec590410397aa09c45ed8443176a01340408b1516f240645c88103013e028c7fd8b3a82072f6c2218bb5009a18ac31386770f021c14081852117a612941a78b990745040e5ed8bb517b213843908bd28103040c13c862b0c5218b42e386b502060204140827516f10a06140808116f62ddc0fd85c717020f9404e809702063e1c02486050d1a205c2c190471fd223fc8158fe30cae40a41d98b848b8f040c13a86511fea040c346881707ca3e1c4c9859312010f9608185c704f20f922e3c5ef02050f962e3862b0c5218b435a85c70502040c040804916ee2e045bd81fb07ca205c223857504ea42222e3c10304f2040c2e385ef84de19d22e3c10304ea17bc14081031f0e012402886270c5a1a3440b87e7088e110c83285c717a607ec48d821d1f491a3613e81028bdf040c13a85ef00ea01dc5ea45ef9f0e0a04081865104ea09f43f388170092027c33987850cba17bc2c986c717851a1e22081dd170d1946081827504fa2f9a140c26f0207020431586290c5a0a045be815b003e1aec1408f8702062ef41398bcf0b2609ec041410381020a045b5810303122e5a081c10305022f7c0408b6b16fa18ac316815b017e2d5c08a8675171e19743c286870ce601dc05a80490c4e027c0808441094a14845fd428182060204315862705021944139827b0d7218a431580810c5a1a34314862b0c5a1fcc35a8081009218ac3138b7b16c240645c580ab088e027c33b87810e0a087c1a4835116fe0eb41cd84a5095614845c347f3810201247fa8b7b20322e2c0558447013e19dc3c08705043e007c1a4835116fe0eb481f465192ea040c31580810c5a19445f18b81178202ac7fa815b03f602fc59e465182060a04314862b0c5a194435ac15b0ca7007c1fd465187ca02040248b8b16f62ddc8238447015607ec10f835116fe0eb43298657001607921f2c081009209dc10f801f06a23f7c5bf8b7b17022ddc5bc802d075a02ac0fd80610cba1e1435a8b4720550a067c387f3050209cc5f38ff5177e194460587f3050209cc5f3862b0c5a056c05f81030cea3fd47c387e70ca2012403b8a03120a027c22183e516be045442b49059f0e09cc50189050b262f4a482c6730f0a19740248b5f0052045402e8215184d0a063288bd11fea0a040ca8b6c8503040c3288bd10c5618b40ad80bf0cea3fd41408b4117c50a063f981030ca22f447c3895f04360a04518844307ca28e2140cbad046e01dc315862d02b602fc05a900d02ba19d47fa8049013e19cc33b87850f0219a432e868b13b60a044828b6516a201f408a8b3900ba09345a6428180ee0a024edc04916d22d545ce8bb692bf18ac316815b017e02d47fa8b3113b519463f981031f0e19441398be71fea19d45df862b0c4e14745f3862b0c5a056c05f80b51fea406c7c3804912be))) (q (q (ReplayFast.packedGroup 6 0x42c1784833906601ec4004fbd852205047de502189ca1cec0b4501f8baa191280dc4670c21406601b806ca00b0d947f7c5390aa93fa623784ba9fcb18f431d818102fe00f40474fdd87de10ca7e7c53d0ac53eae38e8754974b15942b1804717493ea629f82290b4d3e9e14c80e505993e961b9838300450a0600b82809f3701040494f9799363e1e7758e51875a3bb270fced91dde164c77c4ba38a72155c5d187569b2f16fc0e682669b0f1c9c39984ac9a9b03546024d35866e1a5a692c1bb0ab9348606884829a0b13447c44c27984e34941ff8d20984f10042018e1e984b0d9c611c5fd18431cbc2404c1f8e5e17f260ec5b70c81306e6d58d9702c2341260cc557182f1d4c3704c15851a0aaa609cda302c233f2608c5390aad303e2df81d8981b13247e54c0b899e3efa603cd8719ee05846c44c0588be13042414c0388c2132406b848317ff0aac5fec6e50e612fee3a9855497f306ec5df4bf7843a39425fac46f09fd1dd6013805f20da1dd25f9c16502be34d25f5c1631a9924fe020808e926b252449f8363126906ce0d981b50c212fa603a90168d8b023c199808c87d310fc1a783a30d8a0fa25f3c443069e15d41d14be580ee11043a54be3814a02bc61642118496023a0fcc1f9197a07fc77341f9842607e41088ca697bf11bc5c24bdb8a72156a5ecc04714512f5e20083ff1a112cee59d839a97a713841f34bd1808603d2476c03311d91a061e1847f00be1a0406e4bcf884a023c2dd8458979b032c0ad433d80960cf25e5c04700452f262a386108343068411c8220978f111c2b7839c822303140884bc585fa3e225e1c259011d2f06286808903092efe29b8556977b117c25f8482976f11bc27d40f9817e054a079c0f9002e03ca5dac46909352eb62d78640975716dc2f943978a86071c2b2438d871a006c1cb4ba586a20e3a5d1c6e505512e863068568973f140c234849c973b1ca43a785550bee12025cdc46909412e660e682cc972f119c24f4b938c1615942b1804706a60e3a5c8c46709392e3e3b186c8971b0e142b44b89845e0c925c3c507170b053c27d4b838a86008a5bfc07300ee2d7c230873d0e56120a5bec0e909412dee2a1854100452dd623484f896e70cac3204b7181d60b325b7c0d902d52db6367824496d708bc2d34b698a7e15925b3c22f063d2d96147831096c701dc03a8b618a72166a5afc46109d12d6e0268709205e3ff4819800b03c92d6603b84430e952d5e00b81d296ab141427f47598eb215da5a9c04101192d46161804303b12d36335870296970e7459f8060969300bc02580a3168a03fc5a3d0130cd12d160b2807c968300b40558215078a018219cd01706760ce259ec02d075a0e7459dcb3f00bd2ce601a808c966703140a94b318b8210ca595c56f0b912ca625884f8964f062c3394b2583aa0cc40ea81d7052e0b22513c5b1144d2c8e0a98157019a13e2369c23903421b4a590c3d900dd2c7e2f3845a8ca315343284b1d8a9e184258dc63d0bd52c5e2858640962b0cc41634b138cea0e3a131c25904c52c463b6873d09c52c3e01a814304ae023c2288288961b0a4c1634b0ba0da01fa584c5b30b552c1e321851e95f714fc2b14ae98b5e17442d445e98bd219020a2c30b0322051256ec0f101f203041634a39899a119c7ee4a3586960e6a518c5b90c8128b605e8110945319d41c94a278a7e16aa50fc6830cd9285680380dc94130f5422a430d851e0c32501c5090939276e01081d8932705dc320497582f2108c046496380420e424afcf9903ad246e3098640920b1e3406d49018956041247ac74b214d23b623f80dc91cf12cc08748bd8a12190245dc57306960e72131c425011d097e131863d04bd22e622885f28da71b4c110482f8842023a414c5b504c919d61aa83530c21097612e8674902f40b41ce4789809a1e223c5c04d12c5195e02786568f0f01dc5134515889214523c2c04f20c11e0e038906e8f03010c7d3477f8c5a3eaa07fc18901fd1df60c490928ef3062483f47778872287a3bac07117891dce0408ba28ee3010c41743c787920f1a030c04900c10176024805c80c70124031405f8092017a032c04900c90516039814483c701340f1422180ea08820a3c073028d05260398148873f013c1cf439d809e0e7203ec07100f90e6e027839a8747013c1d143a1809e0e820f4c04d03d1079602681e483cf01340f3410580960412080c04b02010f9e03b83e680ff01c403f422580ea08921f4c07707d1088e03a82228a43184c290476d8f061df23adc7830eb51cde3c187368d2b1e0c34a47518f061d423afc7810ebd1ace3c086b28d071e04341474b8f0a423200ac78500291c463c2876c8def1e1438846ef8dee1bba372c6f70dc91b3e37b86ce8d531bdc35446998dee1a623a0c74b0e811ce63a587388e5f1d2c397471d8e961c72387c74b0e1d1a9e3a586a68ecf1ddc3b3471b8eee1c6a3a9c7770ea519363c5864c8ec71e2c3b146f58dea1dd23b0c6f50ec11d2637a87488e4b1bd439246ff8dea1bfa3a3c7470ee51ac63b886b08df71e1c37d45fd8efe17f2326c7790bf9005632680148ce702a402486728fe70c2c0c883388fcf01347f74655830e19523bdc50b1f9d191e31386468e43010c7d445658c2a1592165c61905950b3630c82cc8b4f18a42d3464b8c4e) (ReplayFast.packedGroup 6 0x1f7e3b5863b0c6a18bc03b807100ea16fc2dd825d04a61fc475a8b630ed21c7420585531e311f76367876b07fa1eb43ecc08f0f73006c1fa47b78c7a18ec3dac14f09f6183c7d047ab8fd206f40dc87aa8f5b1e6c3b5807700e216ec2df87f116c61da438e84090a4e1ee23cdc76b0c7601dc03880750fea1eb42db87ef037e091436486cd1f821c74205835d06ce0d8c3f187d90f36126c23384690f6d1e86039807516c919ce367876b0c7601cc03b807100ea144433987f50f5a16dc3f781bf048a1b243668fc10e3a139c20587eb06ba0d9c1b187e30fb211a424d879b89a61fda339c6cf0a221dac3dc87d10b6e1f743cd81d500ee01d40388d670b6e1dac28887b907fa3ad43398bc31e3200d4657820f0fd119ce03a80771d6a1dac28887b907fa3c44038807500ee359c0398e4d00020264048808f02ba05bc01a8e7d1b9e32bc09282070ce51e6e367876b0a221ee413987dd0fa216dc3cd826b03aa01c403b8d571ac216dc6b781f10fd11e6e13985b70ed60ff4048808f006a00fc01e827504d6057403b807100ea1f7c3f087a10f361ed43f4c7a1037e1e6a3f0c7e1192207ec75f47e183e207d465c47df9d5a3bf46e38ee11cea32841038b268fbb1b3c3b585110f720ff4039807100ea0fd41fb801b06b213dc3ee808f1a551f76039807104e609dc0478d3b1a6234a43edc5750b061f323d1c07100ea171c12281b90f451ee631d807300ee01c42df85bb0fe22d8c3b4871d0e82102c273835d06ce0d8c3f687e50fb611a424d84d30ff11eb63fa85bb0f591ede03b87e91ee21faa3d9c1bf04891ea60a790ec8ed71dac2db85bd0fc11dae3b587dd0b721fc23b5c07100ea1ecc3d485b90b661fd43d78b63037e2db43b547a98f6601c403a87e10f5216bc0df87df0f6b09145c78b628f6716ec2e087e08f4b0a6c17446cf8d9e1ee23cec4cd09351b3e2d787b70b6e1ed45b187690e3a01dc03885b90f66102c2dd87a500ea1dac367879d0aa609123cec5bb0f4a16dc3da85af0f6e2d8c3b287510a72155c0dd879c8e9f0ca418f46c18b0e2fe210cc587037608645df874f0d81037e23f80dea20b007400b81d8a20700743168327063e3f6c196846f02a9440613b8326a1ff0b640f750fd834a07ba87dc60d0afd2d2e29f85b10ac92c9e0928029164d195e5a58656a1f3068c0f450f788de145c25b50f58a2e2eda71dc04301ed34de1b38bda97d734dc5f58e3aa1e70ecc7a34f5b8a7a15ea675cf5b19d50f1e7ad8cef078e33c2499c36706ca24ca27ac0cd09e943c61ec9056a1df069c0eb50ed88d213ea875c6110cea43a62a48022a1cf0d341ff83e6a1cb13dc28e50e3818a3fe2843c32f210d43862d9854b07da169286fc041011543762ba81e4a1b714340c250d98a12128286bc461090142d60cf90b4a1ab137c28c50d389ee0552868c1d30ad1358603880771ac13d461d68f509a6f05940af8d36942b285434450cf8c1e0bc2866c19709560402865c40d1f062e7c1c74f479e8e0efc1e28f5e81bb11ec06e50c98a0a10c2863c66b00f943160b280a300fd430e201807e943f00bc0518a1ea183158c85fc60b094142be2848467094142b61d890ac8ef30b543bc4f47a15e3d1a85ec5b71f9d078e0cf81e29ed7182c25d4f618e621b941584f5b9ed63d6a7a5c3b50782333279bc3b31e6d0f261e48f2a9e933d847a483cd1e953d861e18f609ea70eb41dc83b71ea542ee0d18788a17306fc15890b7982e15727b5c3b707720ecc7b54cdf99c60ea466b4cd399a6337a85ac1f10f1142ce10f8082987b339c2018c3ca163053c14d8320a15f0f2c7a54f7b8c2a16f47bd4cd399a60eac6784f61878a3d827adcf5b07920f2c7b04f5b9eb60f347af50ad87563342855c53d0ac942a630584b8a13f427c65350a78c323dea71bc67b0d6d351e2848b90943f059450f4c6998d238dc0b18d4698d305940af8d30988737d408a8dae985730ac6228c2902c2310a615cc2b185a058c6344c2b82ca057c6154a1f80fe287c06e4d878b7216bc1fa44858c3e117c6c384849697004c0028b4aa13b0cb484e50a58b6e158a851c36b21431bec32f4b4d969a01fa6d5c3b3076233ca6c6c5bf0c812cf61a58b3c824731540918c769883046c6204d8982263172095c12b026204640928d8c825704ac6d5811f1b1104ae08a812b1be13dbe0f4900b0209318e631811318a13d9624a86409e1f3d947868f030ade3c3a7b2cf6f1ec615c47b24f6f8ae615d47b7509f83e232f25e0c33317814276283814f02fd3a3616a8e8c9b1f04640928d8ea12f07f4644509598fa3a541dc8e9ca1270ca43204f7b86623dea848cc7303fa31d273bc203042a39ba640ce771902080c750508f8a0e1902846c0d7202a1b8c3978c04a117374c62582031b8542265fe901499273abc1018c929d7707ec0fa8ebaa10f16fc0e68ba1058d41fe2df856aa0f707d4677506f8a7a15fa836c0d71779419e331870707660e6c003805e85a7047c16946578cae0792832c34b07520e6a830c0f501de417e285849aa0af00d40354f9180763e4282ace8103f639e2828c5450af5413e20b904d86a20fca27ac4f502b5412e1968f7aa093063c05d8104a08f11c481fc3590c2140de0b780f8a06b1844818c5a1205b0d641fa502b8ece1652814c7670e7d409e3b186daa04b)) (q (ReplayFast.packedGroup 6 0x112c2ca471987c20c6438e8eb70e2e407c544853b0c8a17142ca87650dbe036454789e711ba305238bd01f07c21c5c4dd89711396273c1b3807b0a6e102c38c87510e5615542c289d3136a3efc29084bd1f62270a38bc3e1134e14e44cf836712d601ec205871711d71d8c7d448dd85e6188a455c03f01251c765368b690f6a3afc4788319168a0c645b487b51d7e22cc1f088ab11ba23ac29c81bf06ce34dc3a687550ec61c747a4c5950896101a3dac507065a1ed275fcebf153d3b261ab903e9d7f0c645a28ec907c226c452e807b1d7e2a42764c31913191c7e06c840b0e321c7c39586a9090e2dbc22e813f09f53afe0df83671d7d2d161fa87b98042006c5a241839d921ee43ec818296db13ec300c6010c81060e196814f01ea060a5a2c35906a2434218cc32b16da2d1418c8f489f5316542e286449ea706f44974efd9dfa0aba7a4c28707ea099400d808c9e3309841328f17807e023277ec5fb090d112e2e2844b0bd53b8639784889d7f34dc7d5840a86332db41958ebf14d60c645364ebf96da2d141958ebf06323b8454f821b07c226c45488b610eca1da4395871d1df92f8e14d8be29e230d642a74efd91a6297406c83671df93afe54e8f1116da3afc5a283e104362a944d78eb711a2036454b89ef0a76166c3b286df182a0bd44974f1184362db45a283e1153a26bc52d8f1101b22342788ca8f16c20d9c3b287690e561c7477ec4890a5b14b42034ee18ff2092481685649d93007c1fa4ebf8a7a158c75dc35107e913c60de8bbe863318b430986491236191418c84f120693ade1a086489d6b0d9c7d84e698c5a0a6c5e44b458a0e053c5a24b6d865614145b687b51b772db41958dbb08320a1c1324dbb96da3ad47348343065636ea734c32b063e180c3068b730832105413385631cd13ad6195862d0a0a246c5528b6d0a0a2dcc195860306860c7a734c31f06460a8473481d89d5b2a1c7b88a7a8e771cec5af4b738c5a2dca73bc6270c211f8e01180ef0fc522e645c88c89cd3005c0aa4e3f80360d446e34b7d8a120e1c5be4dc7894202fc0774dbb8c5a19046bfc613154935be7e283109ad312f47df4d61803e006c07a4d57803607626a9c4710045192e1a0864a9a771cbc3aa4d31a05213a2675c35919730d442b141b5836a069c2b24ca1818a0552648cf711f862ef25fcd04707f52f8e309862d0c210f6e03383da902b036406b88148feb13243fa4bdf86ae007c309862d0976411c14d8108971f008c1518b8b88e618421e3cceb078d2e162308b5f1f8612025c0c473020e12ea5bcc0d901ae200a5bbc06707b91cee39d8b6e96db2da413a864915452da613587f896cb2d947e68bee96c70a1c134476d8eda1d942cd4b4589f618043158b7296570e24593c1cf0ad125d6228837d07b922e60cd885890cf03642448fc902cd1fee7b084888ff309dc2f647f7898e12fc55847f5898e12fc43340df8066037a3f8c0ad20cd0b4e0ff82d28fdf39dc82a47ed81660a123f5c44716551f9630691008fbb112c87947bf83fe3aea3dbc3b921591ebe7a98f488f5b14147ee47ab8c2e406a3d4c02f16891e8e2dc88b88f3702bc1424787887e1e1a28ac1990a291e0e01387828f33140c3d441af835e43fa21bc43721cd1dae01790c48e9f16d47d446eb81562f8a367c50717bd1b2606281088ce716dc5b440ff809603fa2cfc073170201d45bc827316ee09dc5c586050fb5167614a874e849f00f44ba41698d9e01cc03b807100ea093c2d785b50b621ebc3f881bf048a1b2437387a10f7e167c0b48d671a66167437541698b3e093c2d785b10fe21b3c3b5807100ee01d42da87af037e091436486e70f421efc7e083fd00e619cc7268eb502d200fc288809309ce053c3f646738b3e093c2d785b10fe21b3c038807700ea16d43d781bf048a1b2437387a10f7e01cc2ce82330ce63904375c31d0d2e1fea2cfc24f0b5e16c43f886cf0ed601c403b80750b6a1ebc0df82450d9a1c7420486c91f8201cc2cf86eb1a561e6428884f709ce1fb23ccc07100ea149c6b446eb849e167c2d785b10fe21b3c038807700ea16d43d781bf048a1b2437387a10f7e3f0431e807302d2144427387ed09ee38fc7d68673807e076a0b4c07700e21dac03a87af048a1b3438e84090d921b9c3d087bf0d4e3f041fe807302d21edc3f6852709cd05a6039807100ea1e640498169007e14a475b424f8d9e01cc03b807100ea19cc3cd87dd0f5a359c69987ab049e1ebc3d186eb0f421efc18e86490ff5093e038807500ee359c3b585bf049e1fc46ab8b630ed21c7420585531afd1eb636786730ed60ff431d87ad0f561ebc3d186a50dd61e843df87e50f321f843db83f68fcb01cc038816b01b203443f287e987ee0fd423487e386a212823f0c3f707ea00841ab8b8504691eae3f087dd00e201d436787ad0b6e07543d58d528fc31b3c3cd876b00ee01c403a82730fc6112c2f184090fc21c5a3f1c27704d617c23f0c5810ec61f3429d859a8fbf15d432b47dd8d9e19cc3ee879b0fbe1dac1fe863b00e601dc49f8091011e00f43f187af0f461bac39f87a10f7e1f843f684e916be117425087e48fc71dac2db807700ea1f8c78b852b1cf91f8e1fe808f007a00fc01a809104e609d413587ab02ba01dc75f8c911b763ab476481fb164e39a23f0c14f09f9) (ReplayFast.packedGroup 6 0x16dc0b88b93059a18442a08f80a21b0fd400d910b81ea05fa884c73d0e56435a3dcc28d03721ee27d4c14f065a3ea2880c511066e192287fc4631ef3144c7da499587c63de427385f7132943467d28562a07f09cc16e831e9f53183c3bf452d8a5a2a84283832d0c5a3072296c52d135d26562888fa88a5b2a147c98995154a3bf42964c0d81ae3032296c64b065a29ac5508a5b153a27bc230876507c60a3409f8f790e7e1c6c81f835d0a5a2e1281fc5b7217a40fc30e8a968ecb16dc3bf876505420a8c7d24efd865a3bf281fc7650ac604fc29a8fbb1ef12ae629e856693eb16dc2b54995935e43447c99109150a192c52d89f5209611844ca83e321fe292a4cac28d157226541b084810e621b9481f82a905ee225a81fc1b912c127d62308a0513ea40fc88051098c9629aa883c46107c6131c87fc361089a43fa880c361089a0f8c87fc481080e1c6c39650f788c21392879c4611ef1439e00c8021071d43461968aa51dfb3bf41a08feea18b29041b08a52a15b185429e8610a0cf145c367505586ee15a2825c4c9207140fe26389f4a05b150c2a0902ca07321b4263887aa06b389418f47f78fee21ec2628aca85df042c177502b88d627262368f80938b272428989c4a0370cb40bf464b8c960e14285901b1f7e125c815502d865a3894011814b0efd3f761968f4902960cb40858fdca0570cb47e2c93f0309389615082a30045192e285864b08d2053c27f8f9311030cb43ec81808c9718b4196850b183a192c7d58aa08c9714647e2864b0c5a0cb42858c1d1c4a126c25080e31f26406c2678fd9021a2202712cfc50c9618b4196850b183a11b42338f93021a406c7ec888188a62a0c4f68a4914ee217c52c80fd0a261134712486f91020f8c437501b865a18b42858c1d154140161fd84328c97142c196834105360c7c7ee82770c96401428c84b30935401623385189fdf09dc34b4fdd85360d045c182f0983b185460e4fcd8c2a18b415085430c213f16285832d0c2a18b432085b715453f0e2db891a9f5b12347df47658eca158a7d5c467099e126a7c9c6150b7a149a7c6cf9903a53d2614d834106413bf614d8341063d3b8639e87371f693afe2338ebe9c7f1cdc39e4dc78336059a5a2c5bb16e52c6e67583f48fc718b45a240f781ee2c6c1fb86170b72142429383fb0042007c00d83570fc52c6e07b85030f3211a427d8e3f16360fd2610c0fd1a312c6e2dc8dbf0b7203dc281879908d213ec61086170c5a190418b86110b723c4400c8dc7081a3e4c58d4ebf899e12da6dfc5d70b0236ee13685ec984316e42818469070a15ac5328dc697ff007c00d80ee97bf016c09e4b8384e60c7a5b6c29b13e123ee0df88fa968b0a6c3d54af58c1a0c7a56bc1bd0dbe1d441578ad70ab510262048bda95af0d7406884a095570a6c19f831e94cb140c2348769808e060e02184a081ef03dc5338aab01ee060c3b4901f14d91da61fd83e115ae17145ef8a650a7616543b4874114c23dc452f4ad78c8a29b2562c5b70bd52aae07b8a6a93ab0a6c19349cf936a3fba4e1c365200a26d661087549333117c56b4997837e06f447b40f7933203da478c7470e1103de0c180f70b720fda420c36706ca2aaa18cc0d7090503de552861301ee0c6429388d28f730bd415445278c5a412a184c047072503de54f8841030603dc3dc83fa81ef0c6442089b1030603dc207830881ef05741fd8021003e006c0ed80f701b22a444c681bf1b7e149c6de484182ba060c6dd83f68e3f0354420431987ee060e18c86350c7616e438f8a6d03060c6431d86350b721c7e31686490c8a0fd4818835709f60c6c308421b84362d820c1c3190b7216ec1f08183136a23c42dc863b13aa265c4e1871f1589270e2db8af4932f16ec4cb49b5863216ec2dc8183136226d44e189cf037e0d9c69b87550eae1cbc37288151df9274e5ff8488939f0c642db8a909387270c18c49cb88be19324e1c5b914b926ee7708754936b0c642dd898c830718ec0c14319863226662ec864492e30a3430e864c90cf15ac2b2838917050c6618c8a6c8fc30a341544409982e0ac218cc4090632234c1968505029e1ed427d860f04ea0c823b2c60d0efd0c6618c84090a0a1d940ae87e1136203640ae8a4d098e25c45db813f01e6219c431497191d62a92433c19b10ce36d41d58dae91d7135c7df47e186fa114421a903912e91d9620485050eca1f8446948cd81ae20123f0c62d065a053c5b64765953e0c6420489b10a0a0c2654880d9061206fc552876511ba0ac23b2c6e10dc61d4c3978bdb177a0d9453d852114990c26316830913323e3448d471d8e621a6409e471981fa1c5e39886990271102e22885ea88130c6438b8b450816230c18c871d168a102c38c8a671d6e0f84531897d149e27840df807b051a1024370844b85520bd449044098a721c6c3b3844b08111c6618c8b451342102e18c871d0e2e102c38c88cd0e2e0f8446488a7118214e40df8d3711d61d3238cc8ad0e2f141c3f087b488171c7480f831907c21c5c38c8a57130e2a2c5498367037e01ec29b840b1f56156a38fc36700f61c7a38cc3190e3a1c5c06c8eb707c21c644b883670eca1b843968489090e12f42fd845f21ee0abc0df897e92e314e44ef897b051a06fc32282af0b8a40ac37047658a721c6c3b38f488897)))) (q (q (q (ReplayFast.packedGroup 6 0x86c20489a715223bf44f38a630b8629f489088588b8714b410d84090c5a0cb4546915122191026316832d043614b45469151081210ec3bd844b8a4229f44ef8a628813086c296885915223bf44f38a71098a187c07e840908f62964386813f20d51026296821b15223bf44f3885914e203f430f84c5065a0a54531845f224629f43bf8513027e38fa1e8cc1717b5086e309852d065a18b410d850b0c820f442e1844b17062a1c52e8a9f131a0f8c32689b1037e1b3c31282f308111b3e4c689b1037e2a1c53d851b0a2603dc0ea8ece8c9b2a1c3bd87368bfb187c2318fba88973bf4893821b0c5a184c196852d07a23f6414a9139097a112c4c38a5710ba24ac523844d06c63492225c3d104360cb42968fd914b2053c225829501d60b340db813f0ef611ec2fe8763170917f6527912c88972a0429c89e087a3086c285832d0c5a453c5518a9b1dfa14e44f683d1181626b453b828d0c3e112c541851308c617f439c8fb510bd112e285814f08d244d427f8b7d22950f4652c877b10be04fc0a78a771dc22a0a10dc21b1386112c326832d07a22a1c4d888631f5644845b643d18436270c2258efd07a227ac42e89ab22422a021e8cefd0436270c225864d07a2341426386cf221e21a4883884f22422772367c9e510ae269417b89d287a3112c32689c304363bf41e8832d155a188c17988411d5a0c6c3674841a18a267a1e8ca5313ca29bc4c08857134a0d9c25f88408437270c225864d0a5a0cb414a8fab1dfa26d410d852107a1086e29c8521098e2784230821b12fa293e48f858b147527868a08a52936b1dfc09f89b514ae29d454084bf221126d66b489b508c2086c8978850936b294c537913106ce117c4da8d3693871934891910c92fb270c4e78a3a889719345368a67149e25f477e89e11e9a26840df828d1f52298422583e30dc21b6c3a98fc117b63dc41b18a5f0a4228f27d4cf4d0c9a44327a6ca6d1dfa19345278a670a5a0cb414a912314c20fdc1f18fa90a4228f41c6913b06c63d327d4d133027e1dfa326c32d0c5a14348a78aa314d23bf44f6864d15063ea44d6912110bd3ea6316832d0a1a453c89e8aa28c9b18b4196850d229e2a8c77e89ed153614e40a7843b14ee217c80d861f08be034460287270c9a0a2c89a4b8388763ea23d2c29b17061e92556c5190c91296628580eb20351b3e196877f052a296221dc6cf065a11bc0a7877f05460a6c14a90670a0e18b421d901b02122ab48a4910a91f706f447d51558a16119c267849d01c644fe08484b89a4b162c02d913f1a491c3e3878754a2a7133c5c8510b87ea12e400d84cf22153eee7dd8f70a2a314348a7511f85fa188a756d11f04351cde14a832d14ba29ec54f88631f560f8c231851301d63ab4164873d05fa1cdc7da89f0a28345045204fab94ba2a1c54f886314da132410d4409899e3eac5c8835d01a210228a4c50d065a3eac07491490efd453e2dc891a9f533ea428f8b86a29b053c89a514b87d638928a4c3751c4908660f08218898f131c264884ea26744cc53051478dba1a4a8a2c019003a03d2835c4630a2638fe8358e3f0959450e76483faa27b0d0c34b82770b3944d6196877ea2430a3417b8c02880f0f8c2034b9d837e1f824efca551486441c5454869947621444bd89df098e0d94420c0d705ee44d2386ca63227a29f21e8c84110d2291c42e8a5712564484226805b173a1c341e85141889a0d8c42b9131124a132c2ad805b0b1644fe3aa870f07a144f628180eb029e406a890ca470b1624aa434c4c7099221a23b1c539052a0cb489d850b01d60b3480d81b7224204fc2ce876304f21d342ad835d06c6128448e860b0b0e15fc522513b947a162c4904b858a720a54196850b01d60b3480d81b7027e155c3b1874c84370f8c1b390d7170a1cb409f876704363e8289cc50b01d6128c1669137808e19d41c849c3898e270a886c32d029e141c8865135837e1fea682c2ff1a0944ce4f0885314be3b862318ee0a2132a2c53a8367221241aa898c98103762492897c9df14a23b862898ee120d544b652a8a510a72155c8358fc10e99265680183dc8ec73f043b189948abb0d9c86b8d3b0ab9273e1b389cea2430c747f74c91860a0b22556c17f03021d9601e80f48c97023c0c2452d8c962ab453687651f262ab48908c910a5944ae06b87fa992326c454f8a8714ba0f8c8838a4d0a4229ec648912981ae218a893c2ff0c45431642889df051a300a4e9c9e5134a215c862828d01ae274a892c563008e074a887c99d220e267a879c61b1ef3117c6114aad8eca14b452cc6231dfa0bfa3b2c64b14b229b452c91231f262a7c5518a8714ba441c3b28a4c94b33e4c3258a5914d6443c5344a5994b2448c7c98a9d15422a1452d91070eca292a52cc32d0c963e4c14a91230efe04fc77e910f1536296442f8a8313da441c879846114921cf429087371ef229da43ac875155a13144325123865a0a540a7877ea2430cb40a785070c9644363bf860f0546443427f511f899212fc42a4aaf89962aba887c32d052a1dfc0a5862d0eca443a88ec5c50a22191288dc4711f014466064810ca0e311c473b502d9c7e3dc23b2c32d052a444481685b70eca42942b2814b20e1445e2388610a22b401c38151139f82139243ac4c3099621d2888c0e703a20b32887c6151f86) (ReplayFast.packedGroup 6 0x3512697cd2f02ca38d26cacd951a151fc63f88cfe9b3f34446cf81611b65366e6cc81611b5936566d781611b351fc66ca81611b490ea66848cff1a16111c0cf834b07521fc2696cd4302be34b28c3cdb51a2a05846d0518582ca058c71e4c6598ca25928c1c957121a06fc4815181837206ec4e6517f80723e32632caf70b0e2bfa62ec58b15ed1e060fd8d62826b0b0c3c04101820204d408e811b198504d60808c5d026a3192080c1330262046470c40bb817604028bec53f0b6241da8bccde90766377a6c8c1191b21441e26f81549b17009c02f4c41802e45e2093c1271881312e6c59107189531060958c41189934ae03a80731a5545ee2af916893ef21cc56080fd13ed45e600f8390854b008400f82a50ce945de2df8562a2eb03140855173806e03d28b8c00d00261e228b7c85503362312478c8630336234a2e4c8f10b9144ce2d89132a2db18f42f9516b87de2d528b4c04703b5459e19482cca2cb151c2bf51638c56141c48d471d8e3a12228b0c5090869457e23984b8a2bb011c814515b882611628acc5750ae23cba8abc231044e086a8aac5b90b820a228a5c0b3089d45267ed81eea1d300a405c815f0152051c874805ea0cb11148325141887212a4832513b887e0d3c1cd468180521a02480c197120144e61a583a908fe0da25a3c76b168e03fa89ac413011a006c1f94d8b824a04646c551338a7e169a898c5d10b4d43b628190ec8bc7178c5bb512fa02a44b65fe8bbc815702ac030512586fe4292888c46f0a2e12ea881c1150226320a834c60d05d9383e07e8e0ea03b185c308848f05992d9e1958b6696d708bc2ce4af583c608bc57a41e38b6a2daa04fc19f013e078a3bec1130ef9295e0448a5693c3141c4f041038a12040a7f7c33122212ed63138c1c965717045954b8d8b7a2e323d6c5b30f591ea605187a8829b141c0a643978b7e0e5a59dc32920d1205e2818bb485430a84881442f8096407219cc18b067110b6217863b08591fc62ba881721b91df60c48fee877f0efc016805e800704643f883b31f3a1df4008800316754486322827d0c91177e2ef8696a23716dc37bc6f70c8d444e1978640a21f01141c74fb99fae3ee480a4fc988c203542418fc91fad4436020804502f5334e3d78cd2a217041c25c4b8b9a4a2e2a884c54106f2158a7ddcfbb0ad5441e092811318b543a634d865e99630e2c65850c588d211b40ad50b780da1b2a813c185030202fc5e84f0b808a03d276ac29f02b511c6238835a9b133b5467881f51e152b3e0e88ace848308741204c4d825631dc6c48c4c8d7b409c2cb46878d8e1af4343508386f211ac2504a4f97ea147c27e414d829a293a81cd0390c8141de13582710b4d1b0e2db85648d7b09d4361823b0d7941ae0d38234835318340d49124a0d30a541644b57803a2d5a825c0470ac540e68348180a0530d44011501b8c1a15927f7c0b702013f4630a86410c0a15927ddc38f0a821592110c59304413ed610f806886af0d5c1f94fab82160bb27d4c615138618545c5911a959f0cc47d441458172051483b908293870a4c3084999938626645674fa99f0238fc5334f939a4a1842533c0e105911efe5338c8b0f7e3a9a7a6c2ed1e4303243084f1f9ec636ac7b64efd87620f2c65f4ee58aca18342a08543059a3b3e07080229d5b0c141634e3f852e0a640114cb186620de46584d25853a3492417c041105d34de16d861096fb12c43084a6796fa299a692c29f0045348622a85f29a0b3c8466581fb1dfd32ee65d8ee5042a329265dc1fd040632ea65cc27d00d132c60758b82970b0b3c166829306092abe8258aaf20712e0e7d382cd052e008a5bec20703e2326a5b6c0eb059d2b7e1e98fbe9593331478f81fb1ded2a6e239829f0c212a2e2858f730046038c24e48758c1e0ba23fac7f510e9222e4458a898a262212533cedb0f7e32c2531c9af125e0bec43042f993de24bc17c886084272af42268ac883f307e410b821304023262060c0c10186184252cc5b50c521902502ca051db6080c6584a578a1a2cc2527c47709f50bbe18382ee940b07f410a8c9a937b0ccc29f85b5045e169c4de814f04fa0c8a4decf930a7e16d411785ab19720fca4dbc9bd089a26da4f5cad511321304570441188221902154d0b70551279e51f89dd01fa213a4f0c14f09fd277e0df81bd1205274e5028adf01fa225a2cac5390b2923e62c28afe8e6b118422f8a6e895b06f447c440988be187c07e8409095a04fc39a817f0e5234824e5c3430e6d270e2308463159526d61a18fef063d26ae285849c933f069c7e843d187a20aa2273c5952052139a4c3c6111303151c87441038b720dec081497d86ea1282440c02103ad1e961a087a490d33f042734847899a2e42420c6470baa09e42c0473993961d3210dc21b0e722a923b1c367137634da39cc34304362a8439bc5d90d2d1c362c3892e8def1754367c26f0bd9193637b86688bfb146475b45c38b72149a204c61f081114b6182871488971324423443ba2261b6a204c0fd1c7d0a3669d8d36843714b410d8a911dfa0cb43168a8d22a20a3421d915508950a36296821b15223bf44f38409134e0a34316832d151a454452a8a8b14e2170c53e83e30bfa14d429d8a890baa15ea2e1c21b0a5a2a342e1862d065a4544285814f08d2220427f45c38a5a)) (q (ReplayFast.packedGroup 6 0x212a8e0c0c519f246ec681826f1a0e09ac680830b04da33fc0d191b5016a007c821869b044a05242c88593237f137c1fd8d0ca377031467c91bb19fe09e468382731a020c2c59b8c29018e46f41938912a37b085468a51bb9a3e46ea85ac8f50aea42d42e68cfca3773dbc02688f5236a031467c8073202e46e636b91b78f3633ea8dac0c519f2061c67d518b87f60fd428284faa17716843084de1895615d46f040ab83f602aa655cd091a160d2c21c804f074a42ec1388d1719f609b4135826f19fe34046838575031632ac696514b815204cc02f51399ffa43e285dc0b119f542461018d14a0930e9c51a48bb874a0f5c68a88bb1a113f962b98d0a9edf111c6854f218ade342a5f8c06718512fa62b682731a0209ec68b804b17e22fa2759c19500960b54759903320c6416400781e89d6700240058f6e9bf309b41378cff1a0e068c16a8de183d2402c82442e78312062c67b82e71a0d35760638f209a5b01d48194bcb8cea2f2a68dc5731a2923f66808cfd1a06097c11c820911f91dbe03a90ba8b9b17341d281428b9b111c2ba8d1f1a361dbc2e64d1f83fa345268dc575088e40bc82c839d0026437263fc40d1d7523d60578cfa8fdb103468447eb8b7217b237ac2751a011b6619690da81673454006c0b30872013c1d886d90fda07f467f827919f6341c0c58c7f178e0d24006834f0cfa23d468686f507fa1fac2c883f498ff1b643f68cfb03fa33fc13c8d07031602cc21c804f205e1c96819807504e6340236cc3b108721b5436886d9205e1c443928bc70fd6452c1a4834f0b220ff41fa8d0c983734540fb900319f92ebe2ba834b088e0e8a5d4c257105d2cd62dc8fe492db010c07841379a5a306a091c12318fe3a2408f8df88247048c09081371be122a65d78ba9080a2cd2452c8a5047a08e468f48a59a3608ec700483794d6234406c89ae90631c7c43e42eb9a4a0baa3ffc7ff106222a406b88a49063034c06a896c8fff20dc3ff80d910612f5e5eb8dda990b32146f084031a1d321620283ff1a1930d61a58bc69863186430983069593184c30c8a62940b011c1ca477581421dd2459c6130c320c1c5318ba68ce319c4227421780220e6a106c20d1d8e3bdc0fa8cc4841b083410181f719150836753820f1935082e1058eb3042e3212105c20b041a329a3c0c781116630d40fe8c309167080c10a8d5c8f0335c43c08c3e83f307e45028ac8902b13bc0ab47ef8fde4244641471f902a1c7c45950bf8352075284ecb211899422e77388189d1b3a3483bcc73200339841018c709d1b37ec7468e7898e7083c0fb8c729dcf066c44f4dcb84de0bc2624d08b1892314c0fd8dca824f16bc0934dc38196054a624cdc303fa3122626cee7189a34fc8004f7d920e265c4934c4d9dce082410781f7193104ae2d79077024f174c2f64117825631340938c45022e3152276c3b3074e335a20ac41509da41326cfcced07723d720b6c07b01b205b25f5cbeb1b3d3d1e1bf879c881716e42054dc3840608546e14ea5847a08ec6dc4e2d8b823df26d9c60d0af51d86013858f1b661d843334d9387723d1a609cc131b25365669e8e2d02c6368a69fc203042a083c75245ef8bde0902644c57319c931a60b18d3e985f31a46ca4b95972a322461782391869322611d823d1911425e67e85531a11400684b8c849a63125c1c94caba05e0e725cacc33190e08fc65548678b7a219a59fc4510c7e18f41be84350ad6416c3d149758b7a25d2593c5bd0ac5276e2dd891a921b14241c290bf171922662df838b164d224e117832b109b0234133483f8a86071c5c648138a2e19122ffc405168d11f602381d88897011c4ed8392825f112c094812f0c2618641838b9488972434309861914c6184c44c861301a2185c43d847f08fa186441f80d910261854447882d037a17fc44985370ab21d343ab86e517de112c4264ad3860e2fb21d0c5c90741112e7e086130c2a223c29b918b213a04fc44484e512e2144444d8eb708952b4659f913a93af40042aa49d18cd61daa02ec65d00b9273659f80628baf1c0437c43bf88422d4a056c0ad077d15f62eb857c921b273456886130c32243406b882c939b2b443098619139a161c4e885ff13ae035c44c45ff8bfe34c24e8c6130c32224c06b89d0939b2b4430a86130c32273406b888e95a31854309861722722b442ff86130c2e161c5698d3115a944e63098617129534c62eb857a8b3300cc89c44e789ce0f8c2cc85f71a61139e1f184e6a36716bc2e891aea36316dc8d7d19d0bd936ee13d8dbaa35b185c1998b16a357030401149638032258a8d4c03d0125427e14b82c6971716fc2b24a939716008a2edc5db0af926164c28a93043a284a773c207213e325a103c20703f607d476142079d66081c77351a7970a0c1a8d2c0490096013c63051a38c7618f40c051a1834a2d428cfc6170c56140c320519d84de1a5a4bac37d12ea400c2b5519b8c7618fc1325199806a023a8cbc03f011d46567da835100d14626022849a9a5b462469681631c65464e36a8282a32316f42b5518f817e030c27d518d8a1612823cec4670f39462e31c863702fd46260b28d2c9a5305940af8d28a1472b6c44984c115a51f7e22387de9c6b00b41a68403214636ce05080608f7f07e43df44a38a12128a6a2c3630aa934be697816302be) (ReplayFast.packedGroup 6 0x5241d2876f094a12ac6808d1308b6147c13a8646800b33dc0c9809719fe003461481fb11ea012416a8d170aea111c0a487cd0f121e2c3a5800501fa017216accf7001a012a0f3c193012e33fc0068c2903f623d41d984391a36195a059c4ef02a9025e13d8d170326025c68780b31a15025e0c9800d1852025c8de827b1a2e09cc68081e721220b5436891b685ab1c442e541e7801a30a447a83a50b22164c6868c7f1a1200b416a8060812f09cc680827b1a2e064c47a800d1852345410a809719fa1b4c0f385910b261b54686866118fe2d046844097832634540068c29042a004c0d2809722ba34245a082d5a372199204bc1a503260034614821504e6340413d8d17002634342c9809716823424023802306aa342c2d683b91271064e68181931a2908962068456832708947f2800d18520b5411282711a2e003461481931a16111c173c3b90cad0b56101822584da33fa006c225001a345c19c8cff1a2a07f46858573001a345c67d82771a0241047d1879a850700ec0334225a0c6003668a8f210019079e11c8282801b34540068d0f1f0a2c8468881e719fe089467e81f7075108960068d0f1a16111c68a8f851a120eac1a5839d0e123ff40f38cff0b9a340c1358d01183641020f3c1e70f9a342c2238d15001a343c7c28d0907560d2c1ce870b009e33ec11282e7201619f2112c2731a02345413690fd1a06097c67e8209047223fa0f3c5c5002616040f38039034a008c2a3857a83cf17142c0800d1a1e3e1455c82731a2a00346878f85212e09b447e400d80de079c6888d0b1a2a003468183d71955079e2978cfa83bb0ad430841a38a7e15a20cbc10b021212c469b419587a611520c9cc29015233ea082c3b9178d025e33286d704da340c47a8215050901360c68be4809709c467d8c291a0609ec13e8cff0ef2341a009cb2f165a007c685801319f2032c066804b088e111421f8d171a26343427b90bb07f5012e02581dd19fe342c0268cf70326025c0ca8d170aea3acc683826f04ea340c6808d1f0166410468786bf0e162f9c5d78d0d1f06342204bc04b03ba33fc685804d19ee02d404b88f51a06212c138826b020a345c680868f0aea44e20cac04b03ba33fc0268cf7016a09f413b8d071a02065416a8be08327012c0ee8cff032e344c0098cf9009a33dc05a84f71a1a01dc0d181e71a2e09f468381950325079e0d1801319f2065c68984f71a1a137c02581dd19fe342c0268cf70aea3acc1f48d070b261bd20d1c04b032e344c0268cf7016a025c47a8d03109609c413581051a2e3404344867b0675012e0ee8cff032e344c68584a5009623d4681884b04e209ac28c8d171a0215d487c8e370675012e0268cf70096062467d404b83ba33fc685804b1a0e09bc13a827d1a06340468b8075034615d468f87888097013467b81dd19fe0b540ee8cff032e344c0098cf91a16007c025807500ee3404686827709ee0fec68b85a30fb5012e19e8d0303ba33fc0268cf70096005c819905903ce345c13b8d01044a1f9a0f3cd0b0aea347c0f3433d83ba33fc685804d19ee012c138826b1a2e34042ba80751fee43e20eec1dd04da340c47a804d19ee09e4683819517d107760cb8d1304e6340413d8d1700ea09b468188f5009a33dc02582791a0e065433e81dd067602d400e869f094a146219dc01319f2342c26f84f70f0e34320f4c4f70a31065e68580b5009a33dc19d8901204607a467f81970096402c392433b83d233fc1368d0311ea0b440268cf7032e00745f481ee83d307a46818d0b0676345c2ba8d0b009a33dc05a826b04de340468382d50fe6240219dc1e9067309c468141e9809a33dc0cb8d0b0956012c05a801711ea07a46148cfb0672345c19d833d0cfa04743858d11117601b219dc07504ee340219cc8f5009a33dc0cb8d0b095605262ba8d1f029107a647a804d19ee065c68584ab03f6079668d814996b645c41d140138292004c1388d168293340c47a80131a2e0cec67f804d19ee063c68580b5003e09f413b8d071a020b5418581e506720524222843f09be344c68683fb033f177428e4013867633fc0268cf7031e01cc6858575088e067c68188f5216a004c61482d51ede341a0cfcd0b067633fc2ba804d19ee063c05a826b04de340468381a31bf20c2c16a8de1094a1e1468986b70d3643540a440139a16111c0268cf7031e01cc025867d0e16405c7fe833b19fe15d405a842f0f1607a4009819f073a33f41d2805b028630a219dc33b201723d41368d028677402c848801d04e609e46808d0706760ce2848cd0b088e418e13d8d168673013467b807300960c2c19c8cfaa01704fc026827b1b6615ec30580ce9edf09bc13a8d031a0223d40fd876e97e3005c036484b809a33dc1378d0704da0b5467f47f3a01643e234fd06306770b440f741e58d3e0cec16a87f2809b342c4258d1704f633fc02682771a02068c00b82711a06089468d81e4844b07ec5f8404d9096345c13d8cff009a031467c827d1a0e09dc680830b034609c468188f5236a01cc05a801f0d6e4164821869b206608940a4843f0b2246fa425d1bb1a0609ac1368d0119fe470435b884b0ada410460d90911851212e8e086b72376340c1368cff009a031467c826f1a0e09ac680830b0346031c19391b500e63dbc8398d0b0aea437460d8c2900aa))) (q (q (ReplayFast.packedGroup 6 0x18fc68680d101b2034c8a988529a1b237427290150dc61a9c7eb819b1816214a50bc32b0c7a285c37b8a1a9a170cbc195899b180609441978c0b1f7e12f441c819b134134266018251065e0cac50889a51a0f249468382fb10ad341e2908a4110ae066c67fc0d3202a451c5efc4cb17bd300e1288333118e0ccc197832b116e22b4468828f115a200c44f82fb1806311660588c2976f0cbc4d749c1a30a353c0af8d3891c722fc069884e90632edc2b1471f8e3e20c447180d313812fd608380ce976f2dec0e7856a96630e5c8684b2f86ae12e2175cd25201e0baa4d0c9a510723f244d047ad85e613968448fca86ab0a3c0a0830f09ca4404552425186560ccc67f82511549097e067898084a30ccc1958cff06560cbc1998251181629b44d888d314360364290862305e64054371872f04be35a45d0425f949a0d8452e425186660cbc195863d0a42302c3118fbf05e612f41288a6d1362293412f88d306aa286a12fc35d06ca3f3c5484251865e0ccc60580f30a4218fc31e825117ea2a8c7ca82870bda1034209827704be050c5368a4d11e21c7c6da8dad078a3112128c63f06560ccc7df8bb70a423fa4128846f0c7218cc3d68dc30c222cc412d919108422cbc5514b719b6a311410a8da8966313dc31f863d166243242af845b0c7a2dc2681cdb5220637ea3d6cdc31f6e054a128c4cf08de0ccc19586390c6618f48b583ef1b86054c30880170a7e28a43d68fb304a216a42e9845a8b9b0a3c2e64d0185b612e267fc46f0c7e145c87a8b3309752dc61438b7097fb145c8904b7196e217b2157cbfd055d2ede2598b33176d2ae60a984fe8a4f2ae42934955830e2552276c3b109d9081e69f820699fb10e4824433b8b820cea4cfc24d133d02ae19780aa92fb14244be46879fc61a1a2edc5450bb533ee0d5917a99f302846c54cf7894e4192668c5af22612dd62818b74999f0f6480c4afb8b622bea655c0711a55102626084089927189c8754c7386623b925b1c29f1e990a862dd8b62835b06b41504145832205124e1c6191385063e0218fd28177063c05d4c3580820d4420b8390816702fc0b880b2985313dc1fd4c1b875630d2600c19918011c3e07480e313010f3e38783ce982f16ec8d645278a4e086a5fdc51721ea19248718fe88a4f17042934be98a161e725f3cf5b04f641ba5f2c33313b50c8e1a18322896f119c25b4be18b822dca5e9c3671d6a2fec3964baf8b1207847824bad8c5611a4532895e974303642444b9981b2059a597c63d1f29155e2ab8c17165d2e16174810896e309dc12f4b5b865e07345c24b4786fa42925a0c509093523f60228d30914b23f44528d1c8aef17142bb433d81fa0cf259ac045092e3ebc07a4b2f851e0aba596ce711c16046464d4b179db20c2c7744b0d85fa2c32571c2931f512ae62d98526834716c40d1444f8872113a200c4bf1d6908066e08e6d1ab2381c7688ed308022d1a0f9c20103e526fe2599174800710e40014955824a43a24a0c60d053e0a7449ccfa5214924de06980d711850aa614782a8926b14fc0a485bd03461eb401f824d011524ce1be9190920333442008cce91eb309c70e48b1916223d44a048fd80f222946ff823f1c2523e600e802121ce219c1c948f5926a22c41b0893691c3011451448bb85862f42458c9331269212e0208a28885b10d428283fb0859018e107855300c642841b6468181721a023f9c44117a51fb60c0803d02fd1f9e0618d528fbf09dc13e831e8fb72dec0e682d48fb30cbc0e68b828f3702fc0aa478b9a9e100c7494789807a023219ec0d305ee04e48a38c14841b0bf47ea420b839a18ec31f833d17420b320eec61903ba188a100c20d0402082a3c3c5850b1225520ffcabb11f22bda0f9c20d041607fc0f98c968f0b008411a827721c115660de855905611de61f78ae88edf16ec59a4725803a005c0eb471196f6159a384c5b5045e0cac13346d78a12453a369c6d30dae400437a852919251bd6758820319291b5e639820f03ee32942948ca28da71b4c7368ed70a523b4a369c6d30dae07d473c85291e191b5e641852919e51b4e83d8f088af7039c2bd46d18ba21a5a35fc62917591ade1978e3f05991a7e2b3856b0c1a18f4166468986ce1552332c38721b1195e07382cc8ab3305c2ac45cd837a2e8a2d6c32f173115ee0e580128adb15b406a80d7116115b647080d3137d017602e8d711ab208e46b5442f898a132456543e98a262b8a1d4c87b097e220a1d1c29b1da90e7e30a8d8c824716ec2e0845682030404091435581b24224244433d86f20e2c24c8b82867718ac28283398c32444a173c37b09450b562df856883cf0cc45b841e589b612720c9c5b5045e16aa0a4c3ef161102ae0e580ed05990276196862d0c2e2c5a04bc0af2065017602e8f13047a3b0a02ec23f04763ae2025c4130fb1004e14a9166801b06945e540059a16004c006809d000900360068c29032623d404b8cff03f6346c1738d14800b001481d805d087e012c686405d8326025c67f800d185207ec47a81e48097079c687800d1852012c1d283ad0fda1152025c193012e33fc0068c2903f623d43ef8d171a2a09dc2b98d0120821afc808870b0cba0e7c00380aa800b003467b80050096345a002c0050ada00346148193012e33fc67b81e71a1e07ec47a87df088e) (ReplayFast.packedGroup 6 0x98417d8264885710ac42584309747346c0c24b63a312127221dc43b20292bd60728022957f45d41784a478682341a0f5c1eb0afd290605e82ec94172d8c7d549e786562bd24eec0bf01e126760b38abe92f30ccc044850d0301238e2dc90a68c8f0a4410e8d4685f700fc0ec42af836608d20b3ca491396292452582af02ce447c52191b305f5165662089ba85f71654505899d148a24746988a47109e0a3c2c382fb174516562ea86470c460b742c042af9486059c52482af0c2e189c2ca846917fa2eb408788412292291448e89dd13ce25e40f081bb1bf9165651f8a4b18160aba0b3c627055e292452585bb182e290c37b85950a062adc0b345958b76189c60b85950dee059e505899d148a24744718166947f146489045958c4e305c2dd8ab7065e14245058595041a12545e245958dee1b4452083f7117e185c3138a450b2a119c8a489dd123a078451d8a47109e0f8c0cd8e748b2b24744ee859508c628fa368cd450da1352e28984631f791db610e876c9a8f0f8c23181411ade13a2687cc170c2e142c1968d0e9a8b09d42aa433d8336131419e443b828210ea69fc467130d2d8610e8b609a730ad45e54d378fd22ae262ec32f09423174236846b039607140114c3d98822f2a61dcf9903b104c60988c3d07fe101461d42a5854a0e42310c3330c4134ce8ba817e9a63265c4ce4d2b884a468a466c83b1199349e0aa879b0e4a004a668c5bb050e17ca157c2af1396292241dc0d901aa20ea60fc5c1067128f632881e28ef3161c4e742af94960abc5fe88ea8eb31de413a86d08e83186419886be855f28f41578a0b148222fc3a0884e8b2b14dc148861d03c2161c7de911d0eb10abe52586130b2a29242dc8627214e38b45058a43148226744bc81bf051e213c264846101ae0abc18c4ae98c1a2ba25c3c53b183d2ba6368827519a124d613b82750d2d17ae2e885ea8c43170404482668b2b28ec51e8a4b1492290c8d98a4109c6291a2aacae90aaa3342271c3e306ce11847df84bd21ae1cb439387671f82165488e84e2862b09e434b41c181ae07020a4c6150b6208cc29f8621029224d2119c32d211d05260a4838904660c5445b47b58ca21842310c5050c4115562a583f286bf15541af44758f6a2e1c11584749a3f0dd45a04d1b81ce3b3a480cd5d021504c64808c36823f319c0988dfa8237047c08d8c829a2f0d2c1b44d158b721d4262ecc5d0599344e07581e70c1e4632688c0eb03ce183c24e4d0f8d7e086a686c5371ef1091e03d82469737140c5cd4d0ba0ee39b464181f51cf134263f781650f01341e19690b099ff137c1f94c5d8c1e128262ac5bf235931161998260982703ac198918d0c1e0b22578cc55075a37d255bc5bb06712ad66098ab515e2162c55b4ab58b12161c55a4c13927a255c2c2895c89db13b46778f511ebd1f76306857f04f636ca276c7dd09da338a601c5bd070a14248604bb786fa2c9a5c7c6150c5a3f345c741a58a8606942b24b99a1b6143431e843495af2b5c6094b919722058c0b08db0972300140af8d4a95af36540b2815f1a4d259655d8c5d12c92ac60bd821b02b52a4e5498b911a8e18ec855839095270e4c1c785bd2155285e03880771a65283631184d8939b0cac18f478b8f163a6a4ddcf73094110be88b8a92875310bc1d4499b84f223d613d8696917b118c530436d88fe00cc1b648b78c56184423ac47708ea008a12fc60b04bd21b661388f51a461014711483da18e1c0a418c0bd021520467518e970aea39e23e9c399185d1eb624b80f28eb70cac11788288ea3185c45e474d81ee2dd2344c037235517d62b6881101b220f22bbcea50009155e2548eec8a630eb42984555898a21b2298ca35005a2732272c5bf10620e5c7d2446586ce26ec344435f9106132c55843559fbe007c10f430f8862437c21542f78b0a14dc6a24251868a177a0e0cfbf097a1eb431141678a6e06f42c38556813f027c128832b06662a1450888c71a0e14c204fca0d09ca29ac31f809f1e8e292c11b8f8b066622dc298892f1336218204fca0d151e28342728a6b0c7e0c3c54b809f1496211c068870d061e2a5c29b82371f1614c47a98556813f0c3c5068a970a6e2a8431f833309ca22dc11b8f8b028229ac2988585154a027c1ae85550e9a1b9c7f983370e6d027e2c2853708ce05043e987d50942034443085570336266c0e081670d461a8436f87510eb63f0437390150aaa0d547f982f706be17d42328337013e15dc34b4a0d89ca0cac1998c0b0a62283445b89210a4228f4429899b83360bec67f48b7988a2342272c53106660cac11b899b142e22dc56b8b7909c92b5e40182fb113d285e06c8fcb0e4e1cc47e086a913423e2c06c8fcb0e621a642908a0b1092066c48982fb17bd26860a08fd70a5643da4cdc4bd1f7e13244304741833613247e4453186660cbc29886e99072066c4564531976e0944197833306563efc60584bd115a26844cd430f865e285c4d7833304a2285c601832f046e3e2c542828f02822b5c41b8a6b0dd20c3c19b874121ee1cf43a1872b0d523f2c2988b988e8314443248aa48dd31ba4376872b0d4e1d047e58b990a4a43da56bca17046e3e2c6018251150a0504147863f08ce2a94550911b0c8e407c54783370a223fcc7e3892f0dd217dc56b4a179ad2285c6858c031a12)) (q (ReplayFast.packedGroup 6 0x21b62dc845106f64582059c0b30efd04c65eb8131022a21b2658c49719612e56452811517292b2e6698acb18a5331e6638cca9a8b09ac6a24cc996ea222a663ccc9198e0ee47a04cc9878a0eac6644cb199623eda592c38b16493a1636488e721d938fe548836514d91e1663b87851d052bc65788df28abb3e241d4411b823615722b8c5710ade3bea1adc60f06b536ae00d80211d9222dc31483f69b3f367c1e58dab19c10fc6133850307e234da584d18b0a011e161d68e8487db0a5471f878507d90fc600f850307e22ae22aec88910f6223c2ae887287db183471f83ed161113ee28f84fa9c370d9c56a411b8236331474581191c353ace0a1901905993a8e7928f0903e23b4a6c9ceb3038a072c6c94c138c46304a6eccf81221218ec8414679830e062433c8ff50d192e360e68b8c9b5f1bc41d586769b3317a422d4d918b5a07343068b8a8e231c446154bbd977a2582674c4e119d1340e74e83b31d2d334e68181251b2132fe30c8e7720e23a8a3d7ccd30f5e3d2c65f4d099a123122642cc2f18560eb469780051b5e05846cc4bd7990a2f5c6ec4daf9b5a0eb46d74f378c5215143d54393803e0e4a4a1c44d12853a7e2b3869f0a86150468d4ad78a1614341c64acba206319a3f8c82d15962442388cad703ea1fc21e4c69f01da1c421d7c3af1d3d0d7e1e4835e90e311344384f318a1210ca654cca90ae215cc7984ca99dda15bc77c4c899912327c2b78ca89c5343bc7144e9f9e5a3cdc6614e298ca2169a678ce9f19e204647144fb7808a0e4a589c41d1625328e64f83b1194532262b88c889f670eb47824cdf80863e64308818f0a82075a660c0a10152350a11ecea71abe08f476c411f881e0fd208dc11b023d220644083929963007c00d80f089db32c422943bd877a13b265fc7af19bd130e38286f1074e1bca1e4c4cb0986220a1d7c3c919820ebc65f43c9876e0f2279cd01902860b3a797c38508a53a967528cc51e720ecc797435b8c1a0d6a565c0fd129d27e656580fd13f12ef64a283e312a52bb62268ac687d30fa45764b87977a117c30f8291170d3e3e16382c900863e3a79fcf311df215cc79f4fab84e2467256ed087039a2b741674dc18c563702486cb7b1a4a1eaa41fc90d070a14242de9083200a00fc4dd883f01153ea65e489811f253dbe5cf8f6f173517de2fb84869f4b24341c2883f039e26ea7d1c1cd0b820b347d1860d20a93e8e0e682cd0d6e18345954f8b813e467a6e0c5bf0c2a423a45ec62b211d0a5e3068299052e15a41bb838900451cd639a88bc84170e145cd40ab8416073405585ad21060e2c71f4ccd8f363e82658ca171f02219a639cc73210d25ae5bc896a8fc306f43f04c73999a0b1a609c4dd227d2de66098379159d2db619482950e2a2cec3bf81d113b92c961bc8e3e926f2de449b885282f305e4150499781d2038c5bd496b96da03ac6098047164917d64cb8f7d037625aa2b6c5f50ada21e2471c62711c52eb63138ab6971b16fc2b2860d1719233641d88cd115d2e367f78c72964f189c60b47db971a370448640ab865e3e9c3ed82d50c1a02aa3ecc5bf22120e5c2b5838b0fb108ce3168232800702a40014867942e219a248ccb11e55030e24880c2942f1504593497d80e6285a133c46b12f9018e134826b04cd00ae015806291f3185c5d64681803223e2096c12d0d01224e2da8892959f2b3c7594add808a2b727bcc01b010e01148024f579eae3d9c1d68cf49e873d547b183ad19e5332e7a28ccb075a3d0a52fc60f056e297a27fc3f509fd3b0e022839499270e041b88fa70c323b0c5c1849119253dbe1bd84da96db0cc45b64f5f8a8e41c27adc62b08de261a7a8c60f14bf25f414b884b0cca38fa45ec8bd14bd3b462858ed09e9b0d0c2ef4f2b81d6344c815918c9e43095c04744b7899a12da789c4cd172d3c361bf89f49a1f18b46874efd8656007c00b822720693b9607b84fc9c5f16ec694c28718d317642f647f18fe234a46348e2e885b16dc228893306fa2d1c3d1905b0a8210b276ac60d052e0a6449c4ed181d6211a767c0eb0662304c1648ec387020dc471f4c0988de05346044eb98c1e0a6489f4eb386622c5416780e71c7d3ac668d82cc9b270cc468d8e3f059121161828b3a906720cc4224c018892300269fc2c705921c944b64d1186ce29723b6c2910ed933761df82689393142c07590831a22272424e47518b821d42666c379052e212a3dbc6171a7d0ef66c987b7199a0ef466e4ea59dfa33041dc8f2a9d4711cc7c0464b9c46192a6cac6150abe365273ac333073d2c9e1bb8b269c6f0fcc5134db384e636ca711c03f0086061270ec2df0c91384e13d82f09bff11cc8854df9868a1cda6fac385164d030e0618f0a9bc302fc3bf4dc18a82150c4254b318b7e2cc26d9c26d04c11f6642587d88d0f1a1c0344da78c2a18a429f8a9a9b2b12343084d5988ce35620d4c60d0351363630a8b7b179642926c5c14320a615aa571cf810a822b8a0d4c1a90ac90bb618382ec9ae3008400d81d69adf119c25d4d6b893a0f4c25044ff88d2140c55c80bf09fd242e47d890a9abb01040c24d598c2e1844318849c9aa7185c31584690c211a1e04186869a9f2d8c0114d47800a3a946d34d458c7a17b2698c33f05d1341e7fd8bc5813e099a57ad01f1549212e0768af485f7) (ReplayFast.packedGroup 6 0x89c05582950652189c30c82f91f420c1438a8b3b0086333405f89dd08d2337a17cc2c90156189c18282950652186438a8b3b0086069c3f38de119bd0b26055829505f245341648e2f154110b631389868753189c51842c987520b240558329052a0c1469f42c985f20ea447c82c887db14140be43a9875216dc55043a981560be4194919f060a2db217cc0ab052a0ca430c81411d5a06dc21683ed08c22a842e18b2707ee0c1408784d907520be47998b3b1c32124406889f713a61d8c43d449195862b941f18af288c30714055857b052a189c30c8b890296008c3288ec903250fb605583ed028110b60558329052a050475681cd07db2a847a0821a859314b405542bd908a02aa15dca5b153a0f8c542414181560c1459d829506521e6a055c1410156238c55042b99f322c720a0c0ab02820ae42838c92857305045fe82bb05720af426c83a9060a0be45358a8f14b6262c497836703763c9c7628d7114090af60a080ab066203ac47c8b9e857702ac0a0830512d60ae45fe8738857302ac0a0850706622ed4550425f807e3c820bcc49116f2272479582b51b2905060558331060a2a840a086f70ede056c5e68a66828302ac55088e302820c1415d8d18828302ac1828aa10576238c0a08331176a446c56782b90042007c00d8939155e137479c825f16b607340bc425f85f20c146618ef304be080c79d42bb964e25aa0a0c0ab1542238c36840ab954202ac0a085d910250506182815705f228644688ccb1c66050454242919d862814166425f92ba244448c89611296254c5de89030c3a14ec230876c83cb07343ec41a38c1a097a055c0ab10822a82055c9ef03ca068c055892f05220cec15e888f0576286215ec1e5034602ac4978291065e1d547d14291857a0a44164435b88be12fc4e742c9945e28945198a2b1446288422f84bf0ef10af61828adc815707945508bad0a0602ac15e42b983de43f484f40ab865e02ac0e6830518e5068e0f281a306b60b243ac83ed143227bc148c2b905222a3c2168a6b0c3e26ec1b390a30a6e161c2b489d68c3f0ae45358bdb152e0a4429b8c230ad3117c53c442d92ba253c4a58baf184a25121f6c1cd0ce50b260d189eb146e0ae40f2835b03460b24503833b05222b5457b8aff15c22bf4686435b834607948d982c9111e28dc4cc88f3140e2b8415c8aeb0a263ef429b8afe859307345a542c783c2383a0d1c1e50b6a0cbc8cf81e503460af64478a1913de0aee46882b9150a2a5c53c85371a95068e19781cd060a068c16342b9857227ec30d8a008573187430f8ada83cb079431382b9057a2a8439c8d1505763d4215ec2b903ca15a416487390532183c2818ab90fb61fa215cc1e505320d6c21682b9057a07441f6820b15422ed4282815917d5082e105883e885b16f480d435b8c4e18640f2860f229210b4455856915420d6c15e82b51daa1fdc26a82f919210d6e2db82b90532467c1fb8f81164a0d6a2b4c1e515d22a82216c1e5053218343078b4b085a2a842db85690c8e3aec55c863f0fe21d5606887548fe30c14167442d8c1a2a842db8b250ad1068e59281a283cb10b439c842d03ca03445508ac10eab27bc54b8a79143229ac5c38a9c885b10b418281e50c4e28b45508755151e0be44c587db1a2a0b143f881bb199639923f8c2f921161fc46f847db945a46a461088608eab03b40728b7b1aa510b63aa87390eaa2a840f280d105923d0421687f7150a29ac7e587270e623f0435488d113422862164c2c915411d5655081e50c4e0b2468a82c50b721f6c3aa8fe710d9223e4478ae5145605044744bf79cda381c08c8c9697d710b43fb84d520d62344542898b14322a740a08bf68e7329ac4c58a8f125e27bc54b8a7914320a4430e85370e721b025d7c94f097e252a49ccb7b12712b0629f812a937712fc5604755933a36ec49789ef152e29e4165c399175d0b26368864683cb26ec18282c9059618f431f81b7154207943928d7117d60be454787551ede13641d48e1a8eab1d5423483f515712fae39285d10eb222ac0a98d7314ca13641d48beb11a135ce3928e2883cb0b24165863f03ca38da648cd731de63754744908b02ca22d40f088ca9377324418282cb137638de26c83a905f2386e70d8dd493770c1431f8e37154246cc17c81e50c8e26ec26d835f156a3cea4ddc3fb020507960e481d113763dcc1bf81e49c6f420c6b84c93975a2a825cfcb9f1736324c26d49f99302407243dc9f910f5386e468886101aa29aa3aac3a90ea9366e35f8aa095fb386c563475597b62bf43aa8a6b0e5e3ec453c4d8f8c16152c1c884a095bb0cbc56e4d2f9c6e0d4451345ab87e616aa68cca8f10c227bc54b8a5b14d6286454283670a6e187414884610992308a473c8e72241318e6978d9b00092f6e52d836714d52bf62ad8bdb0a6e2bf2612c53708be3092616cd8f18c530864c588d113de296c53c8ccb00f6308256cc005185a045468c4647931623444f78a5b14f228645428647153927fe61783b91855258e4b186750a9d223e5728ad9111e3b844ff4def87022e6a25ac473096a3fe43244c75912600f43844c4b989636a463a81151bdd21c6438886a9e973f9c8024499893219026dbc5771b6d3d062e885190c89173e2e790509df745e46294cd38b0a2b2a3cdc79b0efd332e430819b11a1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e1c1448c4d1f7e135c52f894308a633bc7138efb05ef045417b88248af7059c55e43938c320adc07588e082f304d4198861902f2050c16183930f5e0ef426b84530a4e21d21c9c13502f20b0c1c982d50a1631721c9c093026a05e41618143100105e668982d4826b024c30c81790726011c15a8a2907260ad40bc8047057e024c09a882720a618642bd81c51ee620cc1e38a0308a515ee18286190af51fd624681dc8af7011c7d6895e8727024c413878702f2414c421857b0d0207bc1c9810d159620ac3fa84d71b110e4e00b83928af71e1c49d832f059a3e9c52f81af021a114c565887119de3b4c784857b1d3924ee55182891336043c435cc4d15962062421c30519623efa419c4930cea274a400d0fd05121c94435810d1001209e049882182ce29320bcc7fd02f2135a407cec907e520061e4893a8f0f20043c3858b15dd20063c3895a82f3024c0bc8135100105e60bc8801973628fc55141798ffa024c30c8a2d0582123c24a8641154618648a4901902ce0ef42299155023f31348458af111562062049c30502f216dc04983311236142c4754093823e024c3fe909b09ae18642498b2506f20e2c1c2848d1b2a18445a5801316f60fd4087851f1646033a165c2cb100105e608f90530126203c5c68f7b02f20a248738faf03de27ac6268966901f047c3fe909b1b22203c5a582b51b2a135a407c11f0ffa426c14484d720a618645928385091a36544079149189a422c48e89432129201668488d2823f047c79582d589ae1ff208fc80505aa024c18287fd15f61a7c15f81d1154616dc48d90a50a822084045811f09ae3cc422a4821958a09c45d5481b990a234a407c20b08a5127e7b9849e900b0b0c80c86190ad6159c8c889f50b7e182c1449149189a114c1de893a8ffb3efc1824093860a266c0498fbe85ab16b40e6860d05a91f4e40d8821104e1f4c3fe409381ca024c4218805058646444fa8452900b210c0728093021e1a7c15a869f039a07240e884d702f2300c5cd8dd91ee6022c22980cf236204fc13889f310321e046848833100a0b2e40782cb101527ce1e4890f124a3b8449148ab921e03f44914843a1360394049810f09ae05e40f28b25070a0efc6ca8453236209c462689fa81cb40640a190530d3d024e04983bd01c90f266258acb18921fbc10a81fd02263162072c4d702f2210c16180e50791210e0f28afb021e300c5cd869f07ee07440e482b51bb222ac7b980cf027e213c09889f315523b845534093860a043c30c84d702f207947d68b2507160e1424b80930c22365429f8013126a210c1448c4d2116206448e8943117f36c463e81151bed210e562827d13f6210c4278acb20ee066c45f49fba116206456c889f123e01ec47b4843930a27ec77d88031086216c74681e102ca358a4fdc58910b5261602d8acb194616240fb8985190d27de61589a1076630ba4f5c6191a7127865ff80ef1a4a29021afc35f09b6332c74449d7870a46424e9ca590571273e77684451de9272688f80aa93770dfc39c856282fb18540be49b586661704044850d207126865c88e3917222fcc6ce499984e609e418f49979a4a008c217900d10f5261e1cb8023039e219a3b6cd250eda008a4b7c5bf039e0e2c2b5486d8c2621b243dc29f10f525866cf8f1e829b14440a689c483b7158c2b28047085d060e0ed9169030505f6286817c86ef0ddc1c48d2492bb01ac0f9490b8a3e13e246ec8dd0922207247dc9690b0e2c0a40fc6e70b8a34d4186481d91ba298a323c90b11f606ec4b742f79042209c40d82f7103915de0028577047e373227dc81d06ce207a07cc5030c8e13ec07c8153002e363a133cbff04cd253e76483f8929703a41c0918c927303a46f749118c16183c50543cfa2ea13ea17bc363079e0bda486c29b16cd240e14d832b136913ee28184fa91f32bb455d484d8366213247ac50308d234da474c29b06822d9a27dc46909f5223e14d8fa88beb15442fa487b88e62fd2436c6271c5920fe307842e8c030224199850d178221b40c045b38b661434314832d0c0220fa43ac50d02fe431486c486d817e3c2a422c813031d20fe1f789e0902700846ab47f19ac615d46bc47e79e8a15d477f47e18a3e2dd23edc09f06691f663c48062890f0d9c24347b585ea1f823d2c2931d711e6e2358d1e8ef3349c0ab461d86622e8a0a4c629029100ae1e2802a82ab224c30e8c75002e006c5cd81930c1a05545c4419387e6064a3b6c10720b90c8614d8abf06411d6619587a48eab18441ab85a48e73182c4cb918c8deb0e2c1bc890c8c8f11a428186471aa513fe27f8b9a8ca30ccc6e044ff97fe13fa323cdc309f5187e53d8a4d07322a6230ec89300821c222e1c2df00d115ee0fa908a8ad30cc430685410a863ac2296c6f5041e07dc65244b58c521ed2248c0ab1549118613b8d4486533fc416642f9877a0f740b342c990ea12d417842bd88aa0ef214ac63d0ded05c630c895e82830b7447a40ab8156046e6fc8aa081570b24055814120ce0a5419486270c320af407080eb01ce2ecc17c8fa11d5a0c140b881b708c207340e28d93175a1f9c5e58f5f208e12e452b8c65097a400c08d446181560ca40a0829505f20af47d081710c32366c10d42f985f2089c0554141859202ac14a8329028211bc28b84611f421b2425d44618156) (ReplayFast.packedGroup 6 0x2a43648b851066357c38a815d067e054a419c33f206d1c568ba84b1094a1b2477680bd00a2009c4198eef0e2a1ebc46a8eeb2276100c5a64715894a3bb45dc8bbb0e2a3e640218ae31796257c7758f97046e20f451a4833a2ea12c405e8bb917763b240c788330e2b2c5438a8152906701c48ba84a5017a196602487af11aa3bac32c8a3485c701440998ef3111e3bd40c681251b8a2cb405e80a900922ee45dd860d05c6357c038883305261ebc77588d51dda273c4809033094a23d68178a3491ab02f43d78f869067014443a42e380a204cc779888f1dea06340928dc50152012401e860d111e2cb405e8bb9177621d448082e305360a4c41984a5206e03d41a48eed139e391424b80731f2e19641cd48cf809e3bb2001ceed094a12cc0018e0a911f39c44478c9a919b414c77548af99363bb4452c3b91ded228e1db8eec914306340c581891dea3ba470584b3160d223e5968125096620c46e248819c8a26fc70548759ce2326c596812517663712432c5690d85216e30985268bdf17bc5f745b38b66086a1afc82b13ae216c04f84d71f7e298c183835e90b716fc8c8837d0c2a1904213806290870b2c42f483b85aa216a419cd2505d10df63028b2b105616fc50b8b8b0ac60df4419905b0842415c5d587050cee29241d886f2906701ac315862907f61a1a33cc6790d7120ae30a89b4904f169c1fa4801844e09923fec55b0bef1cbc2fb47f58fea22bc41d89b28feb233446a80d310c91fce84e82c307911fa627b83f28c9b0d3420187f30c9a01fa3e9c60b0c1a033a3d7c4971e151de62dd8c448e3f2e542bbc5771b6d17a62f4871f07720ec463e471f9d2a0f2c63d46dd89be146a362c1611ae91af6079871f1ba9136e8c186bd2302277c4b944d989b6449426c46bd92ae46044c84217803618b4313806b0d7a085c00d801f004240a46d786f28d7b189c52642ab8dba1ca4155469f85fa004a30fc62301550c66069819b1f710aae15585fb063117d610e86bd20290c8614d903f0641071e0e781c7004517a66818c828af30cd485f83268a8f16dc5608b1a889f113c2a38ce303fa327a2a3c21503f63c12227cf23196e080c76f411783f2045c40c44119a0a104410a82031db9104665981fd1939103e8be85ec87d342942a0853f07e90f960278077087e40ca18dc185030202fc8b943158bea3df44d381b913050bde31f863b00c50b560cd88ca8597066c467429585960b5414a885e85ab02ac31182cb065e0a5416a8ffb0c7a42ac15986270c323ddc3088315126a3efc4738289151a24b44c4805d114a06ec6db81131cc607f473042d585960cbc14480ab1f7e239c5658c4b125a08541048c7118ae044c62342cb8fba0b32157c0470082018a148c62d111d049e387918c8243455c093411d823a0484641412784d6049c83540f981f20eac1e28c7a8473119c1bc838b171d085e1a3806883cf027c6cc826883bb00fc3628f17179e22f20e2c3a7089d05c618d8bcc823f404c38084ab088a085c86640ed881e1042049c6190cea0a42009c093002618147ba401381262f9c07683050026024c16a8171023e011c0e281d707ca06ac2bf411fa31a182c08f41718fba079a009c3050126004c15f811f0c1614f42a382d503ba011c1c8875102e1077607683050126004c08f860b0a7a0b54250863b21b2050c0ee8453077a20820eecdbf0125047e7bb81dc802703b404982d500de004c34f90ab06f20e2c31e8b8280270b543fe80ed01261f7411c848d059a0cbc00986190c221514157882105960a2417b810f062a3134845882b023e23dc1df8b951a8d0c562bc831485ef0cbc2a2863f05ee0fa463f890a87d30f3c00982890c320abc1f4811f10550fa61e788631596162c57c42f7865e0bdc2298665021e1de40d142f78a360fa44b042cb859a18f46df42bd903223dc45588a484730b3431f8f77094103b616082c3056e024c3fe84d71f4e03b44fc41359242249c48f892b09c6249207cce91077231e2049c0930c1218cc75986270c3e1bca049c0f9056a0afc09a8093060a186411c82cb0286135c36b82bd104108e607c82b5057e0c1409a80930c3208e4165cbd90dae44da11cc0f90286024c3d7882081f30c1409a82d501f20cc48a88d1301d6305c2858fc4823f2b2c62588f7023e30b473f82391cd5047e1e583b1195a08e464740f980de0b54413813501261ff407c82cb023e124c1df848d156e11542dc8a5f081a0bdc1c98c6885ef043c3f082f70ef2033a17bc01302a6218c56589ff11a5047e16580f905aa209c09a809308aa16e486c8dbb08da043417b811f0727179c8ce42f790c62a646698a90859703e43fe82d5104e04d40498619145a0b0424a8cb1091e17a48a4811e835f3b241fa40f98ffa0b544138135012618640d783bd0926123455b914901f209662dc8f9481f30ef40098c411f36043407c91b311ea055c49a89f704b20b2c3e94259959626144508585114503e61de8f9b1882096455c80f90fd109660ac89f711a506be65883bc82f314e4879413581260c1409a8179035e011c0e2888103ae06ac3fa8fbe838b0ad430c81c51c5a30f20d7c135012605e456b905306620c142bd878707260b3414c81af021a20045e0845306723bec12c8c4d128633bc17b8e2684b309640c248018662414c1c982cd035e)) (q (ReplayFast.packedGroup 6 0x23b464d81831dd50dee0018dc507fa104c162c76b1abd025e0018dc50d3a195404b8edb04d609bc58b4097830e08fc77c8eed030e01cc0278447012d08fe01381dd84e203d476d418386a200ec1ea90ca825b000c6e2852f1de202a40968eeb1f063bb426f83b712a9048626f8f8281eb02bc0ce40f199ee445447640bb87823bda016c02d229501965dc8bbb04b901867c28c9a80573e147754003804e0dec1d2800300ca3bac05d802b02ba03c41fe84131abe00c403080a199f2028458540f19dee000c22c80f11abe00ac0ae80651dd60dec1d280271dda0d2c0ee8ef3199e326c67c87830cba08dc3808bc71df2179c76d823f04763a9c0908ed881e300ac07a8002805702ec001802b08261e22015c02b00c103b6539858714e100ae6af80ed030602fc722837b074a009c67c865f0cd602840328eeb0062000c05d802b01e211441f484fb1049060e1bd83a5004e33e432e8ef70e02014400180651dd607e40c185e71df2075e60d8eec830702fc722837b074a009c67c865f0cd602840328eeb0062000c078c45907fa01fc0b08e7081db014401580ed12da07ca076cd5f000602ec0328eeb06f60e94015802701e2010c71d82c5030615441ca8775046e35c487781d71db206ac11d8edb01da11446c385e7104d03b65dc8bbb01da11621cac3671241060e77b83a50ec103c677b83a51abe3a9c2a98760817b09ac76d40bb80ca3bac1bd83a500563bbc05d80bd1fe2326c77b839501e200f402181831abd0e560328eeb1fe2326c0168eef06f60e94013815d072a357c67c80a108062c2a1cac0bb03ba3bcc05e90791dea3bbc0018eed087e3bdc7f88c9b00ca3bac013824f02de39c472284fd0152138459e8823195207e42f3888683bb3fc403284bd07be0dea07ac03d179e093c5dc8bbb132502ee7058eef00ca3bac1bd83a51dee03d477980bb007a00dc0218d5f1936060e75381f30aa638d207ac0651dd6000c1bd83a5004e333c64d8eed087e03d43b2913b0a62357c38381f903e63e740c1905a81eb00ac2ab40bb8176129425e802b0ab902ee7058eef00ca3bac1bd83a5004e3bb489d87030e0e19ac7ce80bb1c8a03d40ae816f1ce2357c01880a3218503d6013837b074a3bb489d87071f3a02ec722802b13b90196001837b074a00ac013804507a60f547798c9b1dda019470584a901ea3bbc3b2913b1abe1c1c1df8f9d030705bc41940f599363bb47798e0b0952077407a4065800601140158065081a03d61a884590a8e0e52032c02b017a01140788eef06f6000c1ea8c9b005639c405480bd07a63bcc02283a501ea15747768c9b004e12943d2876522762c546af870b1752199c0fc806480073bc400181831de5001e77b8c9b004e40bc330805f00ca001c0fc877704e232a2001cef100c239c4294802b000628322abc4a514190dee311837a879f1dbc48d437b86f600ac26e437b9de600ac7c48aae83bb009c210840d1abe20f477741838a5e39c2015c02b02573bc42998e7080570dec22a858102563bbc0158eeb06f6009c7c481831abe100c4394183804e0dec0958eef0b0200ac40b81dd03060f3c7798bb91776093c24d89112232155c70543cf90de21fa0eec3a51dd60d3423d84a50f3a093c6af803108060da437c870122763bb20c1c67123661162015c5811dd604ac777834d06f611ec0138ccf099a134c64d8ef700563a9c0c181dd15f60f3a0eeceef004e2ee4439889708060f8c6af81dd11110f3e77b91b30bb631920c1c7e10ce104ae1bd802708aa11640958ef3099a134c776818307e60fd444191b3079e382c2558874830704ac7798ccf1936009c23d85811dd60dec22a8ef71dda0d2c0158ea708b20fa42698495091e2eec44d802101562ffc60b81828ce3009c28d888b1de904ae1bd84590b0212f440b83f307ee0d6409543a18b223bb42e98ef91952111c1d0458186f619c41ea849708b2009c7c485810bce07e4416467186f611522c0cef71f1216046548a9686f73bb43388ef31ce20dec5a0881708ce149438a437b9ce219c4779802708420dec20683851abe3bbc7c28c9b076e20f40b38525094a21d628f8ef4907b0edc3b24833817639123b2cad119f119c61fe847b092e3bac6678c9b1ce2394433847158a323bd2338c0a9005a009c02f8eed0cbe1bec68b4027804e39c2053c0a70ce201fa171c6930279009e0138c9b05c6382c0898ff11b8914a62948ef485c7009c64d82e31b8a04a47798659966e41e477a806f07b212c62948ef085c7009c030cff11935009e38a805102663bcc44789cf1dda0b8c77a818d024a371459680bd015201245dc8bbb021612942588b7d004e357c01e8b7b0cb220cc3b287af099a3bac7cb802d146a1c2c3338061108a2572419ceed17722eec58a8f99133e2f2c76c8eeb1f2e23d46964659824a37140288b2d02663bcc44782e30e2a21d40138d5f007a02f408589e101e2066c41e402797762ee405e810b16fa12c45c28e45139e3bb477a818d0152009c0b086591066391444e8b148cb302f408584a500e6196244ecbb917763e640c78bcb06b23bac3268eee906701e405e8051106620f40788f8f0086027c13a826f047a1efc44e483d892e133475f8f9701562362419c8d501e6133475f88d68e2b01440998ef3111e273c1718ef5031a04946e28b2d017a) (ReplayFast.packedGroup 6 0x3baa03cc18b00ca3bbc03b874b0d5600b46af90330dfa009c07a852f1db63bc458f83d51dee01f4775402d8316000c6e2802702ca0772007c0111dd2062c0038ef300ca3bbc03b80031b8a003c775802d1abe00bc051812b00f2018402480ac80f3001c77980791146326a03cc3a5001e2332016c0071de600b44518079193500b60088ee90316001c77980651dde01dc0018dc5005a02f664d8049005202a4056cfeb229500b60078eeb000e3bcc2978ef108422822007c8cf00ca3bbc03b80071de60044774818b005a326c0018dc5001e01e46af80a308062744839400f800e3bcc0088ee9001e028c0578d5f1db63bdc03e86f90e02075a03ec0651dde0d340018dc508fe00cc1b683690aa60ff412f8ea6801f01947778077031600b464d834d0006371423f8033004e40cc8398b590d061bf482186ab06d20ff42018d5f006a2ce48cc815d046e03d44768edb001e08441108ed8805b01241e180a91fd600b2008c01104fa3be2008c01104ea3b640328eef0b263bac77b8eed183615bc2e44011815a01840038ef3114602a40018dc5005202b413a80071de6452c32f866b017a357c0b2807d047a004477b40bd8cbe401c32e864f0cc202a40018dc50052012413a8ed9066e01947778027105e0efc13e826f046e057477c8e1f1db6088469682230342003c0c38904815b001c779852f1de101e61d29056800f001c77680ad00f23baa056c0071dda3e444528c9a800f3bd400380031b8a009c05680bd193600a4054805f0cbe19ac095845507fa108416240bd815a001c82940ad800e02b405cc0a30152357c82b8c9a815b01947778eed087e0d3c00380ad1dd602e4027807720e6061c0c4888081731bec33d80031b8a00cc0328eef017a3bc422a83fd01720f9a05ec6fb0cf60ffc21b80b986d6137c2a881670a3502b677680651dde000c0568dc4800f3bb40328eef000637141d28007017202b625284b3227602b47054007874a01947778eed069e10fc02780031b8a009c1e983d71de2326c77b80b10052017c003865d0e020e74654827d1dd2062c69682771db102e60328eef1dda10fc0278077004e3bac05c83d919363bdc0548b3d20fa32a432e88a10e9502e677580651dde3bc41ff80b11dda0714391867b21aa10da032ce710256019408f8110815b3e7c3be40a18cb2382a04bc4df07f501e61d58ef680cb01e46af8097006a019477a8ef30006371477684a7014202341fe8413082e3bc47758cfd0bae1662050c0651dea3bcc7768097000637140658e450172009c0ae80f11dd6060c05e409780ca3bd41f080a080cb037403c8d5f0006371477984171dd611fc01984131de20eec1fe80cb1c8a02e401380651d4e025c47686850dfe3bdc2a9836e812f000c6e2815f1ce1019606e80791abe025c20c8064812f000c6e280791abe037420b8eeb08263bc425183fd0196391405c80ad012e022a056c0031b8a3bcc23f80330776009c01a803f19363a9c056865f0df6401c1b780df037e12b206ec0031b8a037477580cb1c8a01e46af8ef3020a006c01a83f31936137c1e189551ce1041606e8eeb00f2357c046809782ba39c40018dc51de6032c72280b9004e23b4341809681bb01e46af8bb9127e105475d8b5301b70ccc52c40cb80f2357c00180dd1dea13dc06d815d21a6055c00e8017003e032c59d808d011630a45b3841b044e0cac13e826f0e9e0bea06dc0db1de23bcc03c8d5f01ba3bd427b904f1dd6000c6e28027020a382c05b88ed0cfe1c048a08eec820b037477a84f7018a3fb4084829b1a61037606d8ef10a463bca050cc9b014202a473840db80f2357c06d8ef51de6149473840db882613dc3f48fff003e006c2a5815b011e067c0f140799de6000c6e2802700f239c406d812b1dea037472284f71f063bac23f81051c1602dc50f83fd165e07a2082c4f7028e3fb41fb823121ca155422c40dd9ce2000c6e281650256025c341812c812f1abc04b40db8a4a3bca050ceef1de6028405ec5231de1028677980031b8a326c01480270142115422c83a500be197438080bd18fe3bb477b84a7074102f67798eeb19ee3bb2050c0031b8a00a401383fd082610346af8eeb078602840b28e70802304ac030812b000637140178027014233e43c183fd0cba197c380900701b63b6c0018dc5004e02f40ca8ef9033a3bb4082834900220374502419d9df244cc63f8eef1dda0d3c08241958bce116206dc237008e000c6e2802f004e08ec76c907521de069c1538b3b0ac2157c06d8277046a02d481485a4814f10e420283a7014d051e65086d91fd9047e209837b1abe19b4337866b00e2028c81186b1028e047c72241478146000c6e28165004e061c0ce411f8006371408f84f70a321294259877d1c15047e776804f1dea273c0c69072822304441ca8c9a8223051c77680031b8a009c02883b70cba198c38086b1032a05740b28d5f011a44d41df8091003613dc7758f9707ea3bd44e7834b023e0e6c70584a516660444117832b155506560ca8eeb1dee306c77c88a1047d0ede05480031b8a00a47768027114a017a0a3c0031b8a009c72280b902be061c1ca8c9b005202a41db86af0d5a198434d805f028e04847cb43b7872a326c05480031b8a39140c3815f004e06721cac3d908a904b60018dc502be02e40138ef3025a))) (q (q (ReplayFast.packedGroup 6 0x158c11ec7d316f508ee055861f056a0b0c17e862702ce3efc2db81c903a2239c2b187d31b1908d61989162846314dc3da81bd0b0e3062105c0270a12099c10583851e9508762dd91ae830703640de82b10ab217dc371414784423dec17f412d925a16dc0c1814711ba08741188931126e248489789131b7604b2118c21d11ba1294498881912423f748468912843b447c4834147925a051c10e862284470f4c7ca421d8b6e0bfc1989163094a14648908930828f24b40c1908b113e12f431182f31242129440c88ab028d060e25284d3043a060a110d08b020703e4081421d9bf224c20a3cd4d01aa1c5a086c14707e9029e2de8296805f11a40534029805200ba063c0c7021907ae2a481ea816718fc05940a7803e0fc2018c031014d08460698dc683c71dec60b801312d5077617e8c0b0025075e12487f883a71f7c09541c589260e320d3c97509ca005c1cb8fbf0c2619cc29f8afb116e0f4c69782491755064630a86270a7e17443aa41638bba44ca052c32b050e2002019c1bf0a720a3c10e8bef16ca0f4437086db0066171c3b386e70f6609042cb859b061a02940b184030886064481e41a1843a237480a85f5103e1b6a0cfce17197a04546e9400f801e256a0cec0ab1609065650b8986831314247d241838306188a0c3cc37075630e20c1c01305fd057e3f88d84805f00bc0198c3682a324dc45641039d2e3a4c1d68c8280c3177451e402d89a6018454284d3154a040c01684d302be02ac4d784cd14f2234419e8df913dd00b60818151164e24e40c18df909a6057c74280ab060623740ea8e0300ce00b20c1c103164e054426980ab09b5040e2698aa080c3134c550810300c1059681690fe8207134c55285b908a217ac26985b90dee2a5c313810307c2137c2668617153a14ec53c84630a26186c588828b228501862698061153a134c55284df0da1018626684d314f2134c0308491135d0186030859109be134c15d8aa511a23dc459381511a1e1cfc4c58a8f14321d9c5b040618a26118c0af84d301a60cf446e8aa513de10ec0308a1882bf134c43041518b6e26ea0a4c4d3060a3b3a0a3c02707f504b675b83410536032434b82f1137e1f92064cbe306820a6c16490cf01924092086c2db021904ae14385ec824731ec08fc11318c104463fa8c48820b2dc43b040df91de23941f188da81bb412c2b240bb9cb21b1474540b98c5a02ea058c5af081d001e1808006804f02c42dc85050c5602ec01385b303aa2d5c30a8c1d02922cfc06e80f70e9a3b9427c80b9062e0c4c237800d01be23ac17740df903a192447584d50fee0c0435e40dd804e02c431585050b7202ec2d981d501ba02e402381d300be075430a80df08de147a06fc62b1f310376282862b004e02c42dc80bb0b66075460e81491fc230a45b480f50af102e68228432804f009c0a480270172009c2dc86c30ad6182c06e8b5518fe2b1206ec27d0fc902e60a88866804f02e413685b9004d02e62dc85050c5602ec05883150b72141431580b901ba037c05d80f707d630a407885b90a0a18ac05c80dd01be02ec07b83eb1852096422880f5064e183440e82ff1d8e188c2be8ab481eb09f436740f1867e275206fc5b90a0a037c07a8f4d0c5602ec5278317062604140f680f0820b449c55240f5817218ac28285b9017602c48a786411556298c18084db174d037e31585050b72272c52780df0c060c5c32040df8b72141431580bb1396293c06f833f1b7603c617880bd1f7e45d44df8b2881bf16e428280b101be114431580bb01e2449c55a40f18c5602ec40e831505fe3b1a06fc0b901ba16e4058821b0a0a0c3a06ec5b907de174c2d440cb8f36353a05ec30705d102ee30c9092817309ac13b87ea816316e4282832b0c5619048a782270c0627341a18aa4800f001c00140af80f6091c0b586a70d9902b66fa83850e7100d60c087ed006902a68cc831a8143415c18d408f8e3a1194107876280fb011c1c884d3140901e6305855f094101965f28aa280c30d0439b405f8bb246c2003c007152d00b664581191cc900ae1988656804f09ec2f64011802214845524011805a009c2db80110a4202ac6dd802a809b02ac17f402d8a4224ba015c30703e5004600880278a422a82008d00313ea0e0c033400f8006001e8ac8f3e800739c400384b1000e06340328eef00063714013800f1dd600cc0158011074a0f6464d8eed0152017c33083e48023003c77580651dde000c6e280111abe100c3b5866b005a3bb2008c02b001e3bb400890f11f2d00460018dc5001e3bac0198007031a0194777802701720f94817866100be44ec0088c9a806b1094091808e805b019477780070882063403b804f017241ca015cef30a4a001a008c007094e12ac0508ef2801f003c7c288ae801f01840328eef000e000c6e28027009200a4054805f009a1972003c0651dde001c21f8eec800f04ac0038ef3001e228c64d802b000e3bcc05d800f80223ba40c580071de6019477780770006371405e800f1df200d4467802c806b001c77980031b8a009c05880a3015e3bc46af8edb006a179c1318ef7161e3e14753856b20ae3bac22c855305ce11fc43b402d801e3be40088ee90316001c77980651dde01dc0018dc520661d2c37e86ab005a357c01a807902ba02341fe852f00d63bc41ea8eed0b32) (ReplayFast.packedGroup 6 0x266c05589c90122029c290810f005603463f9885e814f02ac048861f026a272401586190c4e05e413f80a7056a266c0a180d102ce2f6417c845301ca21b40cf822081cb266c13f802b10be1c9408487f3125903464e4861f0026029c15a814313360afc0bc802b0c4e0724524827f077a114c0be819f028d029e0bc827f0c3e00ac0a4860d056e0a64159899b0322039405385670aca2e2c2768c4d0c763f1406841919392187c0a482b7052a266c04888e702f209fc01581670f0e01bc43541498156187c04889c911ce05e413f8013026a00ac30c86270322059c10e8f91029223844cd878710d508760c8861f0122272489e88e7002644440158627043a0cc403782cd05f20384229815b1a56429a10ec19102ce05e413f806f0442266c626419182f209fc01580e50322464411d85668323187c04880ab01ca272489e88e7002644440bc827f026a00ac30c86270cea266c6268191059a18f4198856502ae03443e984ec83231a0407282c11a36443c06885bd083a3f420bcc21d032205e401580e520fe46442b382890477266c2298c4d0ad2034210ec06f043906460c88143043b05e4015845b05f1067e42187ee8323187c01582b5058616b4144809102f2050c4e488e708b6312c1de884e82f3272430f80130156024409a86190c4e05e415a81c917b105e605580911392187c4cd8f91026a00ac30c8627032219d40bc82c1221e23842de817d1fa2107406888431a1505e601582cd11ce0cbc0bc4191815602444e4861f002605244cd8f91026a00ac30682b7053204240c88167071a1e1c0cf845b051217a44368842833f31340cf8818832300ac5c58179851231346258818829302ac09a86190c4e1f747af81491eee42b20a4c30911fa0a52098c02b125904160e8806681f33eac62640919f7e02aa02ec85f005721040558fbf01f2266c02e802b0a420644048916d213a05e2048c05d0c7a04c2015c0ab1f7e187c17e805d11ce0acc71791b308c20b0431f863d133604d402f80f90c32189c009816717f62fe40158091072601bc1de842b071902468b6909d16422064493871f1596161447f402b8c32189c055861f05fa004c8d9805d056618fc5fd8bf900be059c7df863d133604d4717802b01f23fec048842b105e0e4c082405d933601740a481919c5e00ac04885d908150526717802b1fce3fec717802b0c32189c0a486410122108c7ca414981563efc30f82fd11ce04d402f802b01f216e40c8823a80bb02ac30f82fd13363efc09a802b00be03e430c8627029219048a7805d071a239c0c8821d00de08ee1c68c4d1032422c4588262843b017c0b3802b01f24064082cc4d0441017631380ab029218643208521133600ac717805f01f224d40c8817903ba00d402e8105107500d601a883483bb077410e8e6f041239e210ec1f703e23a020eece631cc207f47364179815638bc49a861f05fa043c07c82bc829318ec07a8736826b0bf47ec84cf002504162c388b881a3247484585e8806b066c453402b81f221940828e2f066203e4055861f05fa189c31d85af1f7e00d410d802b065238bc47191990662187c15b8184806b05240f1402b81f206444cd8c4d0c760cc447180ab0c4e05e4166809301c200ac290813502ce00d41de402b866203e416680d111c6189c055809300563efc25e861f05fa1a7c0ee85110bc619120eec819124e22ac48f8923121e24841b3848482f302ac30f82fd01f20adc14a899b05320a2c7df84bd0b5e18ec19888e302fe04d40bc8c4d032317948ce4179924e24ac48f8923125224841b38178826b2ff40ad41058156266c07c8fbf020a04c484e85f282630e4c7ca4105866202ac8b191b30c4e238c30c86410a1604d207cc0f911c6087422a80ab01f2187c17e821d00262ff415a814303ba0b0c4718105077a097c42781671f7e16dc0c88b1b11ce04c451d421d83ba265407c88e30c3e0b0c15f821d0c7616ec325421d81f2187c15f80ab22c646cc17e8fbf11c6017c0a4821d10ba214c42b885909c6214210ec0ab0c3e03e41c982fd13360afc8b18fbf07b2017c290810f2366052447187f30269077607c88e30c3e0ad415f80ab0c32189c33a81dd1f7e148403e85b722c628fa0e4c55f197d03e631380ab0c3e03e40e48619057e0ea420e82588393011c30c82b50cea0afc0ee8fbf1fb201f40e4855f1f8622dc28741dd808e07741c740f98c3e0afc30c80f9043a3c5c21183a8843b03e47fd905b132a04161de8bab02cd03e607c85d9227a46c410e872502a503e605580f91f7e04145908994820b02ac30f82fd01f23efc47382c307ba08fc05580f92366189c30c861f056a11440d782fd1f7e239c7ec83a5058608ec1c98241117221646258ad9020a237c4a482151855041646480d5020a30aa120c0ab0c3e0b0c07c82fd1f7e239c22891b30c4e186415a81af04760e4c29082411896091c12488c106ce098c845916f042a22d407e8c5e84c737cc63c81151b590926055861f05fa03546158c07042a22aa123c0ab1fb2230c6158215124109062288fd910a2214c1b38c63100508ee8d985211fb22b2c42e823b18c621443c5885306ce22e211dc80b101a20241ad880681f3187c16180ab028608ec6428fbf0c3e0b0c05582fd11ce088411f82410b1622e407c42419596200a11fc5b703a2)) (q (ReplayFast.packedGroup 6 0x3fb40c0408781d2142c0838063007a00bc23386170c56354c23a8f5b09f243b4788903703662f12031c063010e16fc05381070dea15aa053c09f007a018c3d590a9014e124c1cf40a7a0fe021e0e6811d007a018c3d585430a8225bc3b6406391ba181431888991e8e42dc3188f470c0a2264031806900da020c363867904fa10f2031c37d0c5616fc0178ceb07f100662a782b90032213201ec03d014e18348bb403d810e029c14f829300c600f42668f1317d202ec0774063810e029c14f829308ce133c05d9061172d00f6043803d0c1201bc0658293060d00f601e8293005e0a6c0a180a709fe081a01ec29b053e00bc053829309fe056404f846700c612840778bff0fb200f41fc85bb12ca114c47c8e9d1ed239746c0816101bd018e46e8293053600bc05384ff03be027c31d806320ae0642043c0a7053e0a74149860d010e42bc01180ef08e225e41f583a28197305c46e84531d4a15ea053c609013e185c06585bb0932032c2dd809f233e027c1d180a70a1605fa053c19f053a0a7c053802306ea0232065c1e11541029e0538467033e0a7414f802309720b6c172811b0526032c1b8845302a62374409806f075e07cc48e4153853e182437a411b853e182437a829d013e0a84149819f03b1032e23385090195029e30b8609013e124c0cf84cd099e125c0c2829f0536054c0538641053a0a4c60740a780c60a842e080a70235067e14f829b013e021c02280470702010415780bb054218ec26780a7030a054c08dc8f9134223ca043c09f08ce170404386650086018a05dc09f08ce2d8c31d850b055e2e5c39087d8806f16ec550402f817600dc14f85b5023600bc31491ad01dd02ee01785b50c52185c0228043007a02ec51c850903ce10d205dc02f006e010c2da860d007a02ec04f826900360fcc13885a4805f16d401b860d005e006c2338665017608a42d540bb8b6a3e2a017c5b50c5246b401b829d053e027c2da80bb0046067c0f0860d205216940aa829b0236237401781df199607220f0c467099e340431241c98b6a072403585e883932c7c66e419f806e0a7414f802302aa0a6c08d88dd08ce2e6c24f918d099e077c0368191860e332c3c2415586e23c4a05dc0370c1a046c2da80bb0ac60a740ec40bb806e0a7414f811b0c521bd40ec4037823618a43d5854d0a7e00dc0cf890c806f05540c884cf099a00dc31487ab0a7e3cdc08d88dd0392142428585030926055c0f0803f00720c1c55a80bb1bae3ca46628e8b024a22e44278363100d078629f854d03b1072604f861714b105560c88037013e119c30b8155096a21ec0e48467173642bc8c6889302ad05560c884cf099a00dc08d84670cca07845cd918d02aa01bc103c8dd03be07d6665810283c3027c30b81c9892629620c8c0370c521eac2a5853f0a9a3cdc08d85b5013e119c4d58b9714060644083847d00460e040208269050e14fc2298fbf199607fc0fa41918c5242a43d5408b832220e201bc6290f563cdc08d88dd0392078426684cf0a9614fc2a685b50046010c01b803d01d2022c5e241f591f23a720f0c11b0c521eac0e4853f0b6a237404f84670c2e21146d984b5008a00dc01e80e916822f142d18fbf060e332c0018e831cca31dc7438d4303ea100c4a241df9566213c4dc8a1d0632235a0e4c1070c521eac854809f0c2e125452c419f813e16d413a826f05f5046e08d862908ce270c2a5854d1095046e00a809f041a2a92045c30704e62ad40f9908b1d1501762a98a42802337fc268811b002e017404580111bfe133414083d302f221ec23981070976147487290c90b72072202ec01f020e005c0bc887b08e612ec1758dff0022133414084d1201a17040cf881500b907266ff84d11541067e19f8efc83231e344244011802205f60bc801f002e007430a855f132d05e6083915f02f21334268849101e50476605830681cf33c408e80e682f3005c083801f05d6041c0bc87ad22bd05e6083915f05fa42620a4c61506ee157c2174111822224720a3c8910b0e2232098c2030b1a39cc2b78e7a82130aa4424410581e63fec18d40e798ce04cc6fd40e583362f7a070c1bd06ce0ab437086e30ea61ff2068d10517a102ae0f082f50005029e20f84528127035441c409181ae3d8202ec339060d00ae10b8fb4802b00ac05589c9014e1484087892d00ba0384068899b002a2e345468a7713da2a542c382c6802b2724068899b01c200ac49680150122187c1798289189a081c7c88e9f0125034606880e1805624b400a899b10863eac0ee40d18c3e272400a829501c2039c15b86191eee10b2014cec11dc607dc75140158156272430f80a70a42043c161801501a200ac0e68289133600a449640d1820a005604880a7002a2c847c8803916ed024e54a8a8d13da08644c440158156024430f8135057e189c15a80150126034419d80a70a4228fa068c0ab0c3e2724053852100560a244cd82c3021e04c4014c3c910bd0056015892d0156187c01580150512024405383dd13921484087899b01a10056055861f014e0f744cd82c31392148408783a50c4e08dc0728109103200a460f84231f56469400a844e8053029c1ee802b08b100563f78c490f02342401480710f061ea462d8cb5193219a45a480b70696077c00a41099f56312a072c0a707ba00ac496827f0c3e) (ReplayFast.packedGroup 6 0x2fc2c885a1000a35b46a0877d0d1e1d1c2e5400980e601dc03a8009126a3932004c00900170054313861302e605d4017400980e201dc03a89351acd000600480110002010c4be8fed0016017425d847302b50176000807100ee010c008897d00123fb4691800b1afa1f242558d7680870044004800100ba010c1998cab04e220a435a405d84ee010e00586450fad00f671f8a4c8017002400885190a3a003c00a800a8023216c01e80110c5a00240008613008601746558171101d017618e817a80870004004803d07ee1c244de89e716d640c44098192807b00040388011000a002403b80751ace25f418e822f0fae01cc03b807100ea2ab432486970a2217146a4803d0f261e442738794807b01dc03881130252348c2598d7a8023000403b807100ea00441138d66805f05a432040118012000404a809900e201d41fb83f306ae1c243ad8011137a08bc2a58be304da400c6558c330d92356c68e82d316a23592004c3330c26002400a802e801318ac283806480030ccc30987d7002a00bc00087d7002a00242cf80890666184c039807700ea002c28591ad14b2094c1fb8e4c80171f143e5807300ee2d7c3d887430dde1e843de40018fae00240428089046e184c04a800b000201cc03b8075008601741fb8e4d049a092c01e8e411caa15441398e4703e2070c3599192807b184c00487d700ba38bc01e8a8c80bb0ccc1198253064500f604280430b3e0224039807700ea0fdc7268253235a00f2021cb890546018201ec7c30f961f1427187ce801305bc0ba808501120ccc309815d01b600f45f2864104ba094c021800902d2005458682cf21ca1a7c60483f6801301dc03a8e7d02d201dc03a8dcf0012415c0928cae8087094c03b8075008613448ba81690d6e01746e78e7d1c2a044c004405da2b60d445bb404384a6010c8ad81690d6e0d441ed404380ee01d46e78e7d1e2a04a40b4800980ee01d46e780950012000404c82a7201100f603b80710c56167c021803d1685010e3158089008609d41fb80688087167c03b807506aa2f5201ec6531fbd00e606b84c916fd00de0b4919e805f05a445e401f8ae63cb200ccc2d117d003e2678f89002a003c17f4011804216d42a6822d0b55003e233802f001e00442668019003e12e402388dd020e019c043401f801e185c01e80110032119c7cc84cd0972041c5e54019899a3c4c5f488170086133423384b9096e041c07780150a39004630b8467005e00f4031800f0022302c00c82b90922204a00ccab5028619da008c00f00c6302c01e802f08ce185c00887ab03da007c01281cb008e010c5328039007e2e5c332918d129e237418390690966328409b8af512ca0064794401f9816124423386170022018c61d800e803333146ba8f3d1e6a3964660864c8023237400784670c62018c0a186cb0022468416e91950941004646e800f08ce18c40318011003e050c36580210c561814313862f013e160c138827716a209942508c350a3a029c6b740118c56189c46e821f0a3a2e046b78143014d003e6058019001e2c9c550400f80ba00645f4837108ce252c00880e31da2302c46e86170046003c1398fdb060e18bc68386ca801f017400c8ed1181600f4176802f00ba00645f4846712960dc400880e3004600dc7688c0b007a237430b806b0366237418380bd04de0a0c3bc87bf001d01ae7f88086806f017400c8be906e2119c4a5801101c607ac011401980ba00442668a39007a119c035849b16c60dc401b80bb003100de04f862f0fb10066605802f1472018c01e809f08ce185c3d58037003101ae02e80111472027c31d87d88023133451c8063007a00bc04f84670c2e211c0aa8f131ab226ac31d8631070200443db801880bb302c01b80631816027c02e88dd08ce01ac8c68ccb151e469c7418e8b0aa63992035c06b013e00f402e8c0b11ba119c30b80830c62142c2498bc91526332c01d91a71d12292c74583cd18ed020e04f805d1816237430b808304d2415c06586408107027c031861701be415c61a80830c81037e1358bc48197469c365406b813e01ac3a8805d00c6302c06f406b813e00f402e8063181600bc2338617019616ec08d918d094218c44ce87ab0032006c03581f4823701740318c0b007a00bc08d80df956a037a08dc61712c61eaa065c05d00c6302c0ff845301be032c2bd40df88ce18c433b90530941032e031803d005e185c3d58963007a1eac02e8063005e027c2338617231a12841de863b00d6006c00c405d80ba16ec2e080630196059c229901905f2125c1e3400f8bc2003a065c05d181617042dd819d11ba406418384571d4a2af202ec05d007a032c3d5809f0c2e3d9485440cb80ba18ac313851d1add02ee23386170f563ea4387817880bb018c605803d005e23742338617020e017424b804500d6021c3d586751f520e4401181b3036218845e283bf156a0f1c49e884f1a163624099852f19dd021e31580a706a20fea02ec063181600bc04f805d010e18ac31880bb1ef21f6205dc60511ba01ac365867705c215fc55a408780ba027c3a887d880bb041c46e846720be03a4259806b010e01748d680a78d963fe4034405d80d6018c01e802f0c2e029c0448fff129e130c35d86f100ba19da053c50b020e018c017809f08ce185c5e280a70fc60a441158f10814f)))) (q (q (q (ReplayFast.packedGroup 6 0x3492053cfad11d502362df856500d209542f98adf22ed01a62df80dd072e185406080690c560fb40468fbf014e135c30a8941116d02362df8565039a449a034c5bf0aca073489380c100d216fc06e91770aca400c06688eb12ea04cc48d904d011a1a1a066c069018216fc2b2917702fa065405340c180d216fc2b281cd22ee18548848df51f5a467c060891b0d7e3efc3118609201a0fe424b82ff038e170c06740c1a2ee124c7df40698b7e458c4158565039a03748bb8397200603048848c0b1fb201a45458c550a162cd428d87130d1634cc445868d02261ae2060c5bf0aca07348b191271056029c2df856522ee400c30a88eb1f7e0dcc272894107a6069c5d583f904ae1a1c30880c1019a05ea053c5bf0aca45dc80181cd103a18542908fbf17262e947d78623010e12ec0538196804715041cb85bf038e008c157856a813316fc1978099156e109c6cb40b38b7e18545a281550c16183429f8003039a21946c88099016601144ee80f5020e10747ca41558b7e15940e6800282a716fc884837d0dae0e140c491910a12065412d918f200903d65848ceb0a01021e095851f010e16fc0a980a59f7e188c6dd84b305fe03d41784007813e001a043c12b0b7e183406e91770c2a02941418155010e0bfc18389411a4a442447540878c1a188c26c808682ab18343048900814b2a9430691770a42188c17f837701c9000e00180a50c1e183414d82a322ee0bfc27282391825029619585bf03a5001e095851e80070564837800702aa05642df8161014a059c88491270005007e781820319c1000e531830109aa1fdc54b8003003e3cea0b3c32b0b7e03742b281d7206902960aa85bf000e45dc13e826f014a42042f84161800e45dc095816106a62f8c5524161853616fc06e85650c5a18540e38161064a03347c941618b7e075c2b2415986560e5c0ac81ef053626620acc32b04f209cc3ee831e82ab001c8bb83730b7e03742b2832b02aa1394712814b03ae3e820aac00722ee2d1c2df8b530149054e0958aa4800f001c3068227139904de096892282673f644ba850e800f14f4195860d0fbe16fc2f6826d067e20748938006825716fc694412994e6284c095812913d20cf454c88cb00d32c9c034412b9bf22a62094d08d0201047e5d58b210fdd04761a08320823715c43f34107865618b428789da820329a4536810100e229aa080cdf914d9012e7068c590ade012c70840ef825a2422034c5b718d201a41bf8f0d07262652034c06901cb16dc22a8f9481c3006456585e907960ec408f8c4e81bf16dc69040cb87720eac66a406980d216dc00a86271a2a02b41058334817b3c047d98ca6817700543138f8c812b25fc4748a0e8067181404a4001800200ca058c00118010276000867c813700043a54099839a15aa04ac45b22a21372044d11f0921021e080886081070d9c0de88dd01c217e42fd855b1a76121a03bca911a2229b2026c015134a188c1798a83236601340448585010e01dc00a864701061d5c3728bef1422086c15888c701a6215a044ca7f010f2104541408398222b9c4c786c112a101de7178a8280eb01bc6714071802a449a026ca83150e46cc543804d02ce01c42dc85bb150a29f454080150c8e3f642908a6f14c2294c039c28d080101c6543804d02ce2a1454080731fb23efc25e862305e6148400a89a514de294c42b8a610e6a29f437b8eb5211a14e40388a7e80e73f6431182f31502148420585d5002a269453f8a6f10ae298439a853b20da4234038c727142225c42fe89e4809b446c2db80151bf236ec8938015138e2a5c4a9804d015627f2035c5b704ee04aa034c5d10161019e06b82aa80c716e4853806f0ced018645d8617031d017622484450a563a62025c203042a09c47044043888a11247b3820304da3c1a01ccca719c615d467a4037a25a0ac2017c0151039004600a82fe801f161c278400b865a143471140098c7a10a48d18185017e1eba000c00b0f1e0004069802f0f61000600487c50f3e1e3c00580010f4e1f54039807100ea05ac35186a50d2a171c0078245040a3f6407287c0801f00043d3807100ea090a004c78f00161f54039807101aa05ac351872b1a9a1f2400485210f810026005807300e21e3c06a816b0d421b9c03a86a30e5601dc7e08b5f0f96132424185fb06221ef424483610f86009c3e8400180021e5c00487cb0fae1f54008800f00e601c43e4851308c640840cd878e80231f5c00a87b10012002c3e287cb00e601dc038873a80131f5c00480150f610026004807300e20a9c00580110f7a0cac01b87c516de036435186df182a0bd43cf40118fae00243de82a702d21f54309832b16e61eec7a484ef1d6d002e00087968013000403987970fae00543d887a10dda1a9c108878e80031f54004861300021f2c89181690465000600587bb00021e9c0048011005f00543eb401180e601dc3d88169013a1f145af873d0dbe1ee43cf400b8c46002417e878f0f62002c3e5803902d202743e2400b948e1f5a004c7d72242002434b85d90fa100260398075001600040048935195600440258e4f0a6638c2008c00b126a190c03a80731ca6005400881690b4d004603980750a8a1f34725857504f2390a005c9350012002c309809b00e201d489084f703d213d47f6815b179a1ad42528e771a3a) (ReplayFast.packedGroup 6 0x92011c023025e00ac00f86150c72184c31a86191762136c7fd8268804700ac31b86390c2e18640828635003e18e401c82690c2a184c30c8022806700ac00f86370c2a18e430986170c6a18640a19057014209a441b8033004500e67fd802b805600e42ec8d7e8073007c01586350bd900ce30b861901e500ae6188ac916322fb400f8bdd042a24b2012c613158d007e137801f0bbe35fa00fcac9003e1854309861918ca2b4a011c4db169d007e30982870c2a18640ea84db1165006e525882100062922005cbef1091001e2598900800b250c48e40038046000c4ba8be7002a00142db8dbb0c2a001c28f862b046a0fb47df84b300de188c00d8271057e0b0400a8863002a2b2c012800b003e2472012c2d51a1624a200fc5891261000e0118005003e000c2db81a900be1854003862b07da009c19a80ad014a23aa011c0e5003f017c00285210a3d002e56580390406012c08c81151b49001e28e80058006008c13f85b700562374311911f1f7e06a401984a509a2133c6c5800700c241bc5c080790c1614d429f8b7b097609c47ca82df08aa0e2443381b717a200fc0028819123a0884663810300162ac40c588f709be01ac00f8959135217bc48b401f9e1e00e402e85150092015c3a4809c800b00cc01585b70006447c7df84d1000e008c31181a91b1601848378b8100f22dec7ca845510ce00fc2678bd107fa09c430584bb05be00942a8801f109e2914787804f0072010c002804900aa026a01ccc890071013e0c6819902363a3a002c0550cd21d740028131102100160cd812500fe001200fc033005616dc001911f1f7e1344003805f0046188c0d48d8b00c241bc5c0807916f614fc7ca845510ce00fc2678bd107120ff4138860b09760b7c01284a5198e040c0c5801f0092016c02c88951e1e16240218f57017a057c04d85750cd21dac6ef401f8206021c41d815d1562137c0278187014601fc3348745003e145466c83ab19c9007e065801e809f01d47ab8f43187e013c05180b0810f162401c40798046000c2db802b1f7e00cc2688d8b223e001c31181a900c242cc30a8b7d1b9501a640c80e11239018630a82e1034a0b747b58fb503b500ce011826d0056000c2db911f0352008c0198b570216372a019cfbf0b6e01847ca88eb13ae1152015c0230006017c13f85b7005615ac85e8563036e09b42a081ab04e2188c7df82ff0ee204d47c080330a4225d408787d300d208d453d8a991e1e144c5434069827e218c536898d11a603540578a5c806716dc01585630046000c02f8f950c460bfc019856b16d209bc2ce81ab0ee2400c22a85050a1a108c0ab881b149900ae011800300be09bc2db919500d236ec1388f85105e09ac8998c7f00563efc36180610c1615042a184550c46107417f8c1d0172187427c8157058224c438888d28057449c034802304de465403c8455083a00aa03ccadf00d3008c1388ac480c316dc111856a80473efc00185b70be617b400d81a9004614841e9856b16ae09f408586231b760bc417f4023804616dc00d85f3164217b406f841d0a1a1424079827b0222040c11086e9126e3122011c5b70006006c00381a90be62c842f685c50c460bcc01180df07fa01a42b5856315f62d5c30585350c0a09f40308b7b04f601e401f8433021a01ac208844f0f02312408f804f01461dac0c586690136111465d80cd1e86213a035c81911ee248448389131256035c2fa40698c2a0e14206838909ae32e45c0827d16f6065c7094023a24e006e2db85f3164217b488f827b0036008c01983d30026135c24b810f022d00ce2db856b0ac61814015cc1d057e188a011c5b7003602e42f6911f04f617cc590805f09a2188c1a3802b183a0afc6268930803716dc2f6827b0be62c8402f801b09a2133c31189310c2a313415a81d10586008c3188b12804718fc2db85631a4200cc2118804803716dc2f6911f04f617cc590805f003631340fc82c3021e0f24431401b800616dc88f85f31642154440c801b074a1e8c1e9856b232e188c08782c31596312c2c786eb0ebe1b54142401ba23e18c459084d703c624742498220800f006c7f09109142e3eea001c0690006188c04c8b8d103a021c19980a7000e0bfc0118b811bf201ac05989c480d70304001808d00d202645c686050b6e021c199827d1cea01ac2f3826502ea3efc5908dbb019e20644248cbb0822397c1858f1c819f01a430280991cea000c04685b700d60ccc06085e704ca093c5c680870c460bfc0118b811f7e2c846dd80a7000e0334077812d129a24540e08946819b32ec6408c49024a33ca060c0690a7a16fc04c8b8d010e188c17f80030666008c5c080a71bf2001c1798dbb01823c3c44a8129135103060a680b39116040450d908d14f5026605380690c0a3efc311806b016625d404c808709ae0bfc1af8b81039e2dea059c0690c0a3efc05380070a1e16fc48d809f011a02cc12a856b07a623aa059c0690c0a3efc05380070a1e16fc48d809f026e02345908dbb0fde04ac47840a780d202347ec853f03ca021c0a98454800702cc0f28002800f16fc328800700d2181430a83ed00d60a1c78c400780d2181429f860d0c16185431f809f000e13e40d7815312ea23aa046c5bf1f2901a604685bf0aca01a48bb809f0c660734053912701ba185447586112212)) (q (ReplayFast.packedGroup 6 0x126a058c11709a623c40e38103022e134c032c1c711e224c40918017039e320a009c0130341013e08b8065009e05bc2698179016203747c8893110c6016c0e440b18396045a036c3330309019608b811d210a0192027c1cd022e03a407280f109a601b4842811d17ca03ac0718e750132037c31182ff02ea013c058417588a624c40ba81cf19de325c0d989b6839f016c43141cd81d603a443181c1022e24c4036805b0392072e0018aa2839326c4498898d037207545488157192d03be0c9851f01dd071e829901901b9070e4d6802f136107067ec8116832312ac76b41599382461a06ac15901aa006c0c840d581aa33820d9c1bd15f1035666d84e118d5023e06a819b011d06c608b91a3084a0f3c22941199d3a33bc08c8e26835f055c44641ad808e02ea0bac16b02e9063e0c78bf68357006454481aa831f063c0a98155191d010e0158042804f009c33b4191832231b20d5cf4f1eda054c67641a981ae019c17141a783f620620d2ce2102ce389a0d1cf0902ce3c120d0c623022d067e883877e833b045c7ec800308a505e60c981788333189c04c40d381ca034a03dc50d00f5049e2df860b024e2cc45c941978156131c86b408f8a720d9c047419598a237a40af8ddc8327302c08b419199ce1384676417d82fa2a320c7ce67191a0464702418d865a455c19140bf817e441a0b8cde31bda13846d0415999e633a4637412382463a5474e815f18f9048e09181670036320a091cc7b02c23a5a022c0191596058400d8122804f1bcc00d8704802f045c00b800302e1005e02280170312142c0ac818d13021c3c6b5802700fe116a0c6cf7502b106267d68116808b045c56f804481e33efc08b404588b6045c0ac802f1816173c7d68c7f008a147c069404582b203c4022413582be310a078d10700fe3102065c1170c463efc09a82fe808b045c0ac8c0b005e1b747df8f850b9e31fc3b98623026a005c022807f0722032c027805c80ff107c6df4045822e0564605802f0dba3efc7c285cf18fe1dcc24b8fad077e005c022810f034601541518188808b01fc1c8841f16d203c200bc11702b2005c1c08387007601140208453181600bc2e7851f1f5a31fc0c680d28317005c0c5418d8312062e8868d0f025d062688388d3030f30ac0af8c2e81a704740694179802625aa0acc179152e061c017896911f605641bf8a8e830f05e40b88c6482f3061c0bc802f1532161c498418782f2000c0bec02f152105e60b88adf02d624b40bac15715dd05c61bf8f2e82df039408e849c82d705644964023804603da00dc3b1003505a61d6801a82cf0ecc00d405380a6006a0b0c3cb0035057e1dc801a82b70ed400d405b80b6006a0acc5890035055e2c5801a82ab0eac00d4153878a006a0a7c3990035053626f850e826f137c23c413389be0fda098c4df07f104be26f815a80470fbc011412d89e6008a095c4eb004504a60a78022824f11dc011411f8a0e008a08ec5030045046e23780228097181c02540b986b202e2070c53d01c1045e552802f154104465908fbe8207040c00d4091820202446064107877a006a017c9cb1bf200ba054c015015100be00a9127005d04162bb8bd712f5037e02c80de80bf145c011402f80be00545478105151e210454b802f0dc21d4c3868bbe805f00544d78a8f005e23743da8106805f24640178bee820f2fbc4ec41059ea626ba07ac44d003503be3cc802281db161400d40e588d2008a070c62d0536015206fc76903b103765cd802281b7049c02a40d389f2008a067c0391b2903367248e5703f631ba055c3610035025606a8d4d09821c6203dc5b900ad009e00e8594803f0ccc813400191ba29e40678a7114ee0004491801f13c6447c4d1807b01da29ec04a8a750b9a283c01385fc812b29dc8d98a7a80f729dc00085b900f5007e066892314ee00042dc8a7b054e0b4437b899b14e60bfc0554001924629dc0698a750b9e29cc00f89a30002033c53881bd0462003c4f187570dca2fbc04a8a7a81a7007c4d1800112fe033c5388a7701a629cc49180ed046217344f18a0f14f60cac08e875881a716ec03dc6f714f5000606682a7019e29c44d18a7701b6173c53a8539046e1f1c0ea807b0436283c00081a114f501ee42a80cf14e206fc11b8a51118a45bc03d80d31b463f9c69e40db846e033c5388a7914e6036c4f1911f1346248c18a86c10eae1b945f782b114f6283c7ee88c501a6215206dc0cf14e229cc29b80db01da248a06dc0cf14e2007c4d181bf18322e72067ca79000629da066c9a3003f005453d4007803e001a05dc01f0175032e00f82a48183007c06d40bd803e12d205cc01f1b5502ce00f8ec88163007c7d440af803e2402053c01f0d11029600f8be08147007c0cb400d803e0032050c01f1795027600f8f928137007c8bf4099803e38b2046c01f1535021e00f8b4480ff007c7344079803e39da03ac01f035901ae00f90ea80c3007c12e405d803e19d202cc01f1f31015e00f864080ab007c308404f85b243ea026c831021611b4250404b803e182c41f40498a0a008a021cd0f08a500e61bc838b1a4900ce265801a8057007c29340138112004a012c3650035008e5418a85000629f40268a86803f00ac80180330056007c31b86150c72184c31a861900460f641eb85f31ff609a421a84db1152) (ReplayFast.packedGroup 6 0x125c0bd8c35082e019c1fa4019808a006c00c401182ae422a002c0050021016646e810880972374047404991ba0252023c8dd030500fe06381a0806f2374154403391ba04ea018c2d9034100a646e82b080430f74083401f80e2006e00f801b02c2313a00fcc5302ce377a00ec01b02be33b2006c0d5025a3db40af8f5c80172374895400791ba002c41c400581e200dc0038193001a0374002808908963e440178fab189a24b2006c00701ba00bc22d800701ba024a002c00d000e037401786270112157c2b0808d0f5e00a400e812f000a114c210841d02f61f6c02b401d8c4e023414d8341019201d405040058342001c006855f008e0224313808d0f5e028c7d580dd028600bc002816b003a01e404e82d922ca01a41e48890803b03740b5804b03d62a52002c1a1000e189c006855f011a00a4097801f008e008404487af01463eac06e8143000a12bc00e864902e2035409682dd022a068c0d38f24800b06840038627001a157c0468029025e02243d780a3008e3eac06e8143032600bc1688059035a01e449a809f05ae0b641cf8149000a05341e48411189203340ae8871028a3c6a014c1a100be046c0ad40218c4e0d4404b811b0139007e2d8801f036a058a00fc00715f6369c006915d126a289a00ec1a518cd001600380dd005e114c40c8005023100367d58007001a027c2df893504c10036003819301ba00bc01b892d189a00840538d8a800f00340038f91022e00dc07c400d800e189c044800d091a124c06780de801b003400380470c4e022426b83d30052182c1a9801f176e170488281d9026e0124030801c803f2374006800709ae00a40448353120606dc1ae84bd005e01f4093801f107221245f786e30e5e435c43c401f91ba001c26b8029001a0d4c03e8127003e06dc0484029808e189c044805903b2157c1b9809c803f02240b7400d836e001c1ae8627011206b467d8b5708ba183c24680c3001a032400f88dd011212f441c884917de1b8c39784810201007e04480071f2200bc1448117007e3122003c117005e0224058802d003e00cc1448021000e0754014863b0c7a16f405483dc805302240ea86270ac6182c04d83dc800f068408b80b1005a00cc01782890042007c1ee8037014e15ac0038175006a00a4017828903ba15ac01a8ffb02ba0b440188ebd1aaa38042ff808a806329dc0188ecd0322381a045cff11b71001e058802d022e00cc01782890042007c1ee80a70ad63f7401b8ffb000e183401a8ff1011500c60fe8eab1aa200c4754408b973205ec09f89bf03d20bc419b827501160412053cffb011218ec31e831a811707741688201015e022a003c1170162007c017803305120f740168021006e07747fd862705a215fc0038567006a029c5cc817b03d208040a38935020a02be0898e0103fa37f2053c089228a3584053403581120c52010c08901e6008401a87ff1b6a36a405782091b4500ce01980b1003e2652057d00316e100ce058802d011200cc0798117015e3eac05d8da91b4608246da40bb805e210a057c089005e15b2019c01f016200b401983dc807f00fc080408b91ba0224045403f81ae26b2019c33301123fec18d900305ed007e058802d022e189c0448fab003e03cc0198037213a034473a8935049e466a019c1a1011245147d58771006e427200fcfab016200dc088802d022e02243f78c49015e007c49b86e8803f045c84e81110c4e02247ee80fb0c9200fc0bd89bf05e200cc08f9027003e18f485f403f805e00fc22c8199017503ee0d088dd00b206dc044833705ae0b7c02a83c9107221243c6813f02f600fc11e81d8815f189c30580af068a433a058c02f08b6024e037810680cf2bec0678b4a806f05040d04033a1aa1922010c021020200cc40188dd107220640dc8037000203ac46e81b905621b8c39784c701262164001885e80672374080802101e602c403381b905621b8c32d872f20da0004075805b006604f43fd80251172000c165406791ba03cc0108101016208dc773889f00ce03ac000906d006e1cc40db83150d5224cc0b6891e80cf237408084c900ce1a4c09c80fb1b6a04d40d440b1846e237448386e9099236d405880eb0002301439889b10d3200bc09e828900a22dc200ec01d2241042601590b9037e035c0844151830e0562096c0d502ce05847ac8f6309c2396a095c11f02a9024e0128ba0804324dc0a8809302010076010801d026e04ac096843082df00bc4d6415b8c920b5c03c4117805e24b2055c02501562952088c111022d000e00181168193032408b407d80fa045a0aacbe5022d03762688116810b449c08b401180220682038cde900e200bc498815b1ba20214628820304da3722042cde900e200bc498815b1ba209b46e481f702a901c60388de9051206546e84071822e0214038825102f1021606e84a51bd22d74498815b1ba2147c6f3851302de047c1998099030a015c0428bc282f333446f4817919a206cc7d58dd0836737a40cac15b125905e60bc8deb1bba15bc58041799bd224c4138815b1ba105d608b8e1d00e105be4788db081bb045c06e85210001056e10a820918a205568018dbc81d7148408b40dd9bd237740ca815b02aa37947c88dda8163045c4d681570006269a014c0291da607f475740659ad2045a027c04f0382047407280b100ca))) (q (q (ReplayFast.packedGroup 6 0xcc439487331d6a43fc00c8a5c800f0034017886280070034001802300de00544988a9110c6001c0ab805b1906335c0cd802100c6234a011c0170009001e003803c8043001c1c6401d800e21f2005c0071599001600381c3020205f400d81bd001a03c401784bd000a002c0128157008e234a005c007020203ac000893708be120c00e8730800b0014006800b00231e8c138840a8017001c002817d0056070c00d81bd020200940ab800b006e01644bb400b800e05f400d8157000a0264300808100210016006800b02fa001401080f10b9e12f4003810111a6297454f8863009624c2005c023000a003c0058013004f009c54c800701d6000408080f10b9e12f47d887271f823dc452e83e3153d009e003800500ed002e003817d000a01dc07884bd0015008e002800d004603d452e4023800e05f40808025000a131c52e800b000e04040e1802301b2020c4984023800e040401280210b9e008c00988d28047001c08081970e5a1c6c2038a9e8017001c08081c3131a218c0df800a80432a64007c00f003f005c0be400f8012007c0e19129001d007e0e1800f01ae00bc42f400f8386006c00781c3003606f43ab801d8dca00a200dc92d005e24c200cd08500f5005e001800c802742140954011800e0404037867719ae0264055400d800a2a8a004c101000f00b400f8007038243648298009001a005c0e0801c800f006400881930382004c016800701c2021200cc02d003e006c2508009001a005c0e08c410032007642181228033004401680070c5a00ec00c806a8037003400b80f10382001c31f811d0926008400c8bf1033d00660c981c1002600740034009801a03c40e080030036008c00481c5012500260c98011001a006c01181c1000600b400f84a11882042c2e7802f00de147c75d801919920022011c193002207042e780170026001c28482670b720434218401b803e005c01680070036142405290df21b1006e00b80f1000e006c24980871f35006e0e09057004200360138011038200c428480f1004600bc0c985cf003e006c0e280070a3e004c07b80d3002e0032018c007004600440c9802f0a3e070400985cf01ee034c00f801b002e00b42508f85077e00c4620910702a2234a018c02d003e1284008807f0047070422d401f8382406407881c1092e008422d801701e2125c0e08103005e23c200bc0070a160cb400b817f01c6007a00bc193000e0704009814b002d007e0c981c10026001c00bc017003b0a6c0424017802203c4003832d0a1600b431680db092e35740354011838201bc0e080230326004400286dd0012144c0004011800a070400884530a120ff4003804301e2008c00e8017092e210c08140178382004422985090046064c86a8007008600b42508225002e210c01a401d832643540038043005a11ec8ba80bf220e128400e80b5002e0efc5448d831d42287c6f64011838200e40c98023005e1b748ba80110062048c00b8ea11512007c07340398326008c01786dd0382004401881230242005c01acea11d36138471e40318326008c01786dd000e343c00181c1000220ec45c8513029e03b47b14011800e343c01780030382008c0c98011020620ec07688b8804707040c9803501a6001c009803108aa008c22d4031806a4484091803111e100d60c980050a3d00c60038129031a03ba016c0f1091e00b40728189032600140138031006a006c006c00d002100d60138189004100c6013819301ca001436e80f10916123c0168189000e0cb40158d0f008634cc10981aa804f03c4016806e803f125c00ec019002e2b2a003c0050382001a00dcc030339004636e80010a263d8c7aa816919e5003603780170206004445c4009801200747ae816119c100267b68cf302ce3d8a003c0070012013c003819320a6003400b88f10dba320c7508a8900b624c2006d053000e23c4091400980de23c40814007809e03c4065806f00120034003801b082605ec24780e301d2007a00dc1930242142c044819d19fe04cc05c8813018200d400d401f8326048428586dd011202b420989790302075401a8633003602cc05e918a80371b7401f8031031e2064544852d1dad001e090850b000e006c2504007832645d409f806f02420f84044845d0c0e11ac2748cff008a1cf47bf81d5006a1b7c0c78006801b0024065806f02ba064c02786dd05a211ec00691750036007c00b8acb10322a246798e2b1d4237b402980ff016e285200fd0c52319006e071812e801b142c004804f019601bc0c986dd0ee6006c199863d011200340bd882f009a4634305856303aa00d40c78a891dae32540a98eca801b142c004804f01e201bc0c986dd0ee6006c24b81770019006e0d88056801b002428591a308661152004c01b019603c4037804f032600840918027092e1234004800300720e2c02a801f16f60034062801910bd002607880cb00de00842468497004e048c00d850b0326013c36e808901be007c006917500d21b4c018805d00be01040b983910012015a006c6dd001a03540928a8880bf009c285808901be00841688193030a05ec02f863d22ea0804218801900d206bc0c583908037032c078806f0a16013c044819307c20084013849706a2006c09f9175008a30d402f8019000e2a2443486da80bf01b401a404580ce02b4098401b86a2) (ReplayFast.packedGroup 3 0x2443189f100022a7c0078a5d0b72429c478804911a5003e00f800706b6083c039400b803e000c010800f002a0224005800910c627c446980eb000223c4024400b8042003c0118003002a03ac005801d097e2212005c4c9098a002a011c0030042003c19880151262161c29b80070102002455180eb00f600045e98a5c8043008c00a8a98800f019400b817d002e000c003801b01e2003401780dd00120014000808913e2006447883310026144c36e840919e614342c380268027005c0028331001200bc842811f002601ec3a0898d14ba2a7c0dd80728033005c0178005011227c407e8009009200cc46986930d22)) (q (ReplayFast.packedGroup 1 0x6c08789f11ff6218c0888a5d07ae03f400c8c2711e20594009400b8022000a004c051000f005c0028003001600342e7802f01d6001c04080890036) (ReplayFast.packedGroup 0 0xd002e000c0038009005e03ac00f8065000a0004044800b01e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28533 : (runProg 6 (evenMask 217) (s28533,get4 s28533 0) p28533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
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
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h48 h64 h76 h84 h87 h96 h99 h112 h116 h123
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u80 := (R (R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96) u112 112)
  have u23 := (R u87 Z1129 87)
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
  have u63 := (R u64 (R u62 (R u48 Z3267 48) 62) 64)
  have u60 := (R u64 (R u62 (R u48 Z3276 48) 62) 64)
  have u56 := (R u64 (R u62 (R u48 Z3278 48) 62) 64)
  have u32 := (R u64 (R u62 (R u48 Z3280 48) 62) 64)
  have good : Claims4 f s28533 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4736 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z979,(R Z5501 u60 60),Z979,Z979⟩,⟨Z1928,(R Z6604 u99 99),Z1928,Z1928⟩,⟨(R u121 Z2952 121),Z7204,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z270,(R Z4872 u76 76),Z270,Z270⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R Z5628 u32 32) u96 96),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6790 u80 80),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3413,(R (R Z7442 u80 80) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z515,(R Z5069 u84 84),Z515,Z515⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5867 u56 56) u63 63),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2347,Z6889,Z2347,Z2347⟩,⟨Z3642,(R Z7610 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z5239 u32 32) u96 96),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1753,(R Z6268 u99 99),Z1753,Z1753⟩,⟨(R (R (R Z2664 u99 99) u116 116) u123 123),(R Z7029 u116 116),(R (R (R Z2664 u99 99) u116 116) u123 123),(R (R (R Z2664 u99 99) u116 116) u123 123)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4759 u76 76) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1046 u23 23),(R Z5540 u60 60),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1963,Z6688,Z1963,Z1963⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R Z7276 u99 99) u116 116),(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4915 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5650 u32 32) u56 56) u60 60) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2187,Z6812,Z2187,Z2187⟩,⟨Z3451,(R (R Z7486 u80 80) u116 116),Z3451,Z3451⟩⟩,⟨⟨Z555,(R (R (R Z5117 u32 32) u84 84) u96 96),Z555,Z555⟩,⟨Z1496,(R Z6004 u99 99),Z1496,Z1496⟩,⟨(R (R Z2453 u79 79) u103 103),Z6909,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3689,(R Z7703 u116 116),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5342 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,(R Z6348 u80 80),Z1790,Z1790⟩,⟨Z2757,(R Z7066 u116 116),Z2757,Z2757⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4798 u63 63) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5590 u32 32) u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z6731,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7314,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4980 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1326,(R Z5723 u60 60),Z1326,Z1326⟩,⟨Z2246,Z6843,Z2246,Z2246⟩,⟨Z3509,Z7517,Z3509,Z3509⟩⟩,⟨⟨Z609,(R Z5142 u84 84),Z609,Z609⟩,⟨Z1592,(R Z6076 u99 99),Z1592,Z1592⟩,⟨(R u121 Z2541 121),(R Z6934 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3739,(R Z7769 u99 99),Z3739,Z3739⟩⟩,⟨⟨Z884,(R Z5381 u63 63),Z884,Z884⟩,⟨Z1832,(R Z6424 u99 99),Z1832,Z1832⟩,⟨(R u126 Z2818 126),(R Z7093 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4423 u32 32) u96 96)⟩⟩,⟨⟨⟨Z164,(R (R (R (R Z4836 u32 32) u60 60) u76 76) u96 96),Z164,Z164⟩,⟨Z1124,(R (R Z5609 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u57 Z2089 57),(R Z6757 u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3353,(R Z7398 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z472,(R Z5018 u56 56),Z472,Z472⟩,⟨Z1375,(R (R Z5814 u56 56) u60 60),Z1375,Z1375⟩,⟨Z2310,(R Z6866 u99 99),Z2310,Z2310⟩,⟨Z3568,Z7582,Z3568,Z3568⟩⟩,⟨⟨Z654,(R (R Z5188 u60 60) u84 84),Z654,Z654⟩,⟨Z1723,Z6172,Z1723,Z1723⟩,⟨Z2605,Z6965,Z2605,Z2605⟩,⟨Z3800,(R (R Z7828 u99 99) u116 116),Z3800,Z3800⟩⟩,⟨⟨Z926,(R (R Z5433 u32 32) u96 96),Z926,Z926⟩,⟨Z1871,Z6504,Z1871,Z1871⟩,⟨(R Z2872 u103 103),Z7158,(R Z2872 u103 103),(R Z2872 u103 103)⟩,(R Z4543 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4741 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z983,(R (R Z5507 u56 56) u63 63),Z983,Z983⟩,⟨(R (R Z1948 u46 46) u54 54),Z6628,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2960 121),Z7216,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z293,(R (R Z4881 u60 60) u76 76),Z293,Z293⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R Z5638 u32 32) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6795,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3424,(R Z7449 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z5079 u84 84),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1447,Z5960,Z1447,Z1447⟩,⟨(R u126 Z2391 126),Z6893,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3649,(R Z7625 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5244 u32 32) u56 56) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1757,(R Z6288 u116 116),Z1757,Z1757⟩,⟨Z2676,(R Z7038 u80 80),Z2676,Z2676⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4764 u76 76) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1053 87),(R Z5565 u63 63),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z1969,Z6713,Z1969,Z1969⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7288 u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4927,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5655,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2198,Z6817,Z2198,Z2198⟩,⟨Z3458,Z7493,Z3458,Z3458⟩⟩,⟨⟨Z559,(R (R (R Z5122 u32 32) u84 84) u96 96),Z559,Z559⟩,⟨(R u126 Z1533 126),(R Z6024 u116 116),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u48 Z2463 48),Z6919,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3708,(R Z7746 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5347 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,Z6370,Z1820,Z1820⟩,⟨Z2769,(R Z7071 u80 80),Z2769,Z2769⟩,Z4211⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4813 u32 32) u76 76) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R (R (R Z5595 u32 32) u56 56) u96 96),Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z6735,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3260 u123 123) u128 128),(R Z7330 u116 116),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4985 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1337,(R (R Z5751 u56 56) u63 63),Z1337,Z1337⟩,⟨(R u48 Z2255 48),(R Z6849 u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3527,Z7533,Z3527,Z3527⟩⟩,⟨⟨Z625,(R Z5151 u84 84),Z625,Z625⟩,⟨Z1659,Z6104,Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R Z6940 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3757,(R Z7799 u99 99),Z3757,Z3757⟩⟩,⟨⟨Z899,(R Z5396 u63 63),Z899,Z899⟩,⟨Z1836,(R Z6444 u116 116),Z1836,Z1836⟩,⟨(R (R Z2848 u23 23) u56 56),Z7102,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,(R (R Z4435 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z4845 u76 76),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1128,(R (R (R Z5614 u32 32) u56 56) u96 96),Z1128,Z1128⟩,⟨(R u121 Z2115 121),(R Z6764 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3372,(R Z7405 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z484,(R Z5045 u60 60),Z484,Z484⟩,⟨(R Z1389 u123 123),(R Z5831 u63 63),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6872 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3593,Z7588,Z3593,Z3593⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5192 u60 60) u63 63) u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1734,Z6192,Z1734,Z1734⟩,⟨Z2611,Z6979,Z2611,Z2611⟩,⟨Z3808,(R Z7835 u116 116),Z3808,Z3808⟩⟩,⟨⟨(R Z943 u23 23),(R (R Z5438 u32 32) u96 96),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1897,Z6524,Z1897,Z1897⟩,⟨Z2920,(R Z7165 u116 116),Z2920,Z2920⟩,Z4607⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4748 u56 56) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z987,(R (R Z5513 u32 32) u96 96),Z987,Z987⟩,⟨Z1953,(R (R Z6648 u99 99) u116 116),Z1953,Z1953⟩,⟨(R (R u121 Z2964 121) u123 123),Z7226,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4895 u56 56) u76 76),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u57 Z1248 57),(R (R (R Z5642 u32 32) u63 63) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,Z6800,Z2171,Z2171⟩,⟨Z3432,(R (R Z7461 u80 80) u99 99),Z3432,Z3432⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z5100 u60 60) u84 84),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5976,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2401,Z6897,Z2401,Z2401⟩,⟨Z3661,Z7637,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z719 7),(R Z5301 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1761,(R Z6304 u80 80),Z1761,Z1761⟩,⟨Z2719,(R Z7051 u116 116),Z2719,Z2719⟩,(R Z4007 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4768 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1064 87),(R Z5580 u63 63),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z1974,Z6718,Z1974,Z1974⟩,⟨(R u126 Z3198 126),(R Z7295 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4949 u56 56),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5678 u60 60),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2219,Z6829,Z2219,Z2219⟩,⟨Z3472,Z7498,Z3472,Z3472⟩⟩,⟨⟨Z563,(R (R (R (R Z5126 u32 32) u63 63) u84 84) u96 96),Z563,Z563⟩,⟨(R u126 Z1545 126),Z6040,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u64 (R u48 Z2473 48) 64),(R Z6925 u99 99),(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩,⟨Z3715,(R Z7753 u99 99),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5351 u32 32) u63 63) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1824,Z6386,Z1824,Z1824⟩,⟨(R u126 Z2803 126),(R Z7077 u80 80),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z4263 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4827 u32 32) u76 76) u96 96),Z141,Z141⟩,⟨Z1110,(R (R Z5599 u32 32) u96 96),Z1110,Z1110⟩,⟨Z2068,Z6743,Z2068,Z2068⟩,⟨Z3319,Z7339,Z3319,Z3319⟩⟩,⟨⟨Z440,(R (R (R Z4989 u32 32) u60 60) u96 96),Z440,Z440⟩,⟨Z1341,(R Z5777 u60 60),Z1341,Z1341⟩,⟨Z2276,Z6858,Z2276,Z2276⟩,⟨Z3545,(R Z7555 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z644,(R Z5168 u84 84),Z644,Z644⟩,⟨(R u65 Z1692 65),Z6120,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6946,Z2560,Z2560⟩,⟨Z3778,(R Z7810 u116 116),Z3778,Z3778⟩⟩,⟨⟨Z910,(R Z5410 u60 60),Z910,Z910⟩,⟨Z1844,Z6464,Z1844,Z1844⟩,⟨Z2853,Z7123,Z2853,Z2853⟩,(R (R (R Z4459 u32 32) u56 56) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4856 u56 56) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5619 u32 32) u96 96),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u121 Z2123 121),(R Z6779 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3380,(R Z7413 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R Z488 u76 76),(R Z5053 u63 63),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1393 u123 123),(R Z5855 u60 60),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2326,(R Z6879 u116 116),Z2326,Z2326⟩,⟨Z3610,Z7592,Z3610,Z3610⟩⟩,⟨⟨Z685,Z5204,Z685,Z685⟩,⟨Z1740,Z6224,Z1740,Z1740⟩,⟨Z2620,(R Z6990 u116 116),Z2620,Z2620⟩,Z3823⟩,⟨⟨Z971,(R (R (R Z5442 u32 32) u63 63) u96 96),Z971,Z971⟩,⟨Z1914,Z6568,Z1914,Z1914⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7192 u80 80),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,(R Z4683 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4755 u32 32) u76 76) u84 84) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z994,(R (R (R Z5519 u32 32) u60 60) u96 96),Z994,Z994⟩,⟨Z1959,Z6664,Z1959,Z1959⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7253,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4901 u56 56) u60 60) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1271 121),(R (R (R Z5646 u32 32) u63 63) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2180,Z6807,Z2180,Z2180⟩,⟨Z3439,(R (R Z7473 u80 80) u99 99),Z3439,Z3439⟩⟩,⟨⟨Z551,(R (R Z5113 u60 60) u84 84),Z551,Z551⟩,⟨Z1484,Z5990,Z1484,Z1484⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R Z6902 u80 80),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3674,(R Z7676 u116 116),Z3674,Z3674⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5312 u60 60) u63 63),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1773,(R (R Z6324 u80 80) u99 99),Z1773,Z1773⟩,⟨(R (R Z2743 u54 54) u61 61),Z7060,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4111 u56 56)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4786 u32 32) u76 76) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,(R (R Z5585 u56 56) u63 63),Z1077,Z1077⟩,⟨(R u7 Z1984 7),(R Z6724 u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3206 126),(R Z7302 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4968,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1319,(R Z5703 u60 60),Z1319,Z1319⟩,⟨(R (R Z2239 u99 99) u123 123),Z6833,(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨Z3501,(R Z7510 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z569,(R Z5134 u84 84),Z569,Z569⟩,⟨(R (R Z1574 u23 23) u32 32),Z6052,(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨(R u57 Z2512 57),(R Z6930 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3722,(R Z7761 u116 116),Z3722,Z3722⟩⟩,⟨⟨Z875,(R Z5361 u60 60),Z875,Z875⟩,⟨Z1828,Z6410,Z1828,Z1828⟩,⟨(R u126 Z2812 126),Z7084,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4303 u56 56)⟩⟩,⟨⟨⟨Z160,(R (R (R Z4832 u32 32) u76 76) u96 96),Z160,Z160⟩,⟨Z1118,(R (R (R Z5605 u32 32) u56 56) u96 96),Z1118,Z1118⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),Z6751,(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z3328,(R Z7360 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z459,(R Z5001 u63 63),Z459,Z459⟩,⟨Z1369,(R Z5805 u60 60),Z1369,Z1369⟩,⟨(R (R Z2291 u76 76) u112 112),Z6862,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3551,Z7568,Z3551,Z3551⟩⟩,⟨⟨(R Z650 u69 69),(R Z5183 u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1704 65),(R Z6144 u99 99),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2584 u58 58),(R Z6957 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3786,(R (R Z7821 u99 99) u116 116),Z3786,Z3786⟩⟩,⟨⟨(R Z914 u84 84),(R Z5429 u60 60),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1862,Z6484,Z1862,Z1862⟩,⟨(R u87 Z2860 87),Z7146,(R u87 Z2860 87),(R u87 Z2860 87)⟩,Z4499⟩⟩,⟨⟨⟨Z247,(R (R Z4865 u56 56) u76 76),Z247,Z247⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R (R Z5623 u32 32) u60 60) u96 96),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2131,(R Z6785 u80 80),Z2131,Z2131⟩,⟨Z3386,(R (R Z7421 u80 80) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z492 u76 76),(R Z5063 u84 84),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1402,(R (R Z5861 u56 56) u63 63),Z1402,Z1402⟩,⟨Z2342,Z6885,Z2342,Z2342⟩,⟨Z3632,Z7596,Z3632,Z3632⟩⟩,⟨⟨Z696,(R (R Z5235 u32 32) u96 96),Z696,Z696⟩,⟨Z1746,Z6248,Z1746,Z1746⟩,⟨Z2652,(R (R Z7020 u99 99) u116 116),Z2652,Z2652⟩,Z3833⟩,⟨⟨Z975,(R Z5471 u60 60),Z975,Z975⟩,⟨(R Z1922 u69 69),Z6584,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2946 57),(R Z7198 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4723 u56 56) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4738 u32 32) u76 76) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z980,(R Z5502 u63 63),Z980,Z980⟩,⟨Z1931,Z6612,Z1931,Z1931⟩,⟨(R u121 Z2953 121),Z7205,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z271,(R (R Z4874 u60 60) u76 76),Z271,Z271⟩,⟨(R (R Z1205 u23 23) u56 56),(R (R (R Z5629 u32 32) u56 56) u96 96),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z6791 u80 80) u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3415,(R Z7445 u80 80),Z3415,Z3415⟩⟩,⟨⟨Z517,(R (R Z5071 u60 60) u84 84),Z517,Z517⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5868 u60 60) u63 63),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u126 Z2380 126),Z6890,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3644,(R Z7615 u99 99),Z3644,Z3644⟩⟩,⟨⟨Z703,(R (R Z5241 u32 32) u96 96),Z703,Z703⟩,⟨Z1754,Z6272,Z1754,Z1754⟩,⟨(R (R Z2665 u99 99) u123 123),(R Z7034 u116 116),(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,Z3861⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4760 u76 76) u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1047 u23 23),(R Z5549 u60 60),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1965,(R Z6704 u116 116),Z1965,Z1965⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),Z7278,(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4916 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5651 u32 32) u56 56) u63 63) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2188,Z6813,Z2188,Z2188⟩,⟨Z3454,(R (R Z7488 u80 80) u116 116),Z3454,Z3454⟩⟩,⟨⟨Z556,(R (R (R Z5118 u32 32) u84 84) u96 96),Z556,Z556⟩,⟨Z1497,Z6008,Z1497,Z1497⟩,⟨(R u48 Z2459 48),Z6911,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3690,(R (R Z7716 u99 99) u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5343 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,Z6352,Z1791,Z1791⟩,⟨Z2764,(R Z7068 u80 80),Z2764,Z2764⟩,(R (R Z4179 u56 56) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4800 u32 32) u76 76) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5592 u32 32) u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z6732,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3257,Z7320,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4981 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,(R Z5741 u60 60),Z1328,Z1328⟩,⟨(R u48 Z2247 48),Z6844,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3517,(R Z7520 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z615,(R (R Z5145 u56 56) u84 84),Z615,Z615⟩,⟨(R u87 Z1594 87),Z6080,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u121 Z2542 121),(R Z6936 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3741,(R Z7774 u116 116),Z3741,Z3741⟩⟩,⟨⟨Z887,Z5386,Z887,Z887⟩,⟨Z1833,Z6428,Z1833,Z1833⟩,⟨Z2821,Z7096,Z2821,Z2821⟩,(R (R Z4427 u32 32) u96 96)⟩⟩,⟨⟨⟨Z165,(R (R (R (R Z4837 u32 32) u63 63) u76 76) u96 96),Z165,Z165⟩,⟨Z1125,(R (R Z5611 u32 32) u96 96),Z1125,Z1125⟩,⟨(R u57 Z2095 57),Z6759,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3355,(R Z7400 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z473,(R Z5020 u63 63),Z473,Z473⟩,⟨Z1379,(R (R Z5815 u56 56) u63 63),Z1379,Z1379⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6867 u99 99) u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3569,Z7583,Z3569,Z3569⟩⟩,⟨⟨Z657,(R (R Z5189 u63 63) u84 84),Z657,Z657⟩,⟨Z1724,(R Z6176 u80 80),Z1724,Z1724⟩,⟨(R Z2607 u116 116),(R Z6969 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3801,(R (R Z7830 u99 99) u116 116),Z3801,Z3801⟩⟩,⟨⟨(R Z938 u23 23),(R (R Z5434 u32 32) u96 96),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1879,(R Z6508 u99 99),Z1879,Z1879⟩,⟨Z2907,(R Z7161 u116 116),Z2907,Z2907⟩,Z4575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4742 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z984,(R (R Z5509 u32 32) u96 96),Z984,Z984⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6632 u99 99),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z7217,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4882 u63 63) u76 76),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1235,(R (R Z5639 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2163,Z6796,Z2163,Z2163⟩,⟨Z3425,(R (R Z7451 u80 80) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z5080 u84 84),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1461,Z5964,Z1461,Z1461⟩,⟨(R u126 Z2393 126),(R Z6894 u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3651,(R Z7628 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5245 u32 32) u60 60) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1758,Z6292,Z1758,Z1758⟩,⟨Z2682,Z7042,Z2682,Z2682⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4765 u56 56) u76 76) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1054,(R Z5575 u60 60),Z1054,Z1054⟩,⟨Z1971,Z6715,Z1971,Z1971⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7290 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4936 u63 63),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5659,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2207,Z6818,Z2207,Z2207⟩,⟨Z3469,(R Z7494 u99 99),Z3469,Z3469⟩⟩,⟨⟨Z560,(R (R (R Z5123 u32 32) u84 84) u96 96),Z560,Z560⟩,⟨(R u126 Z1535 126),Z6028,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6920,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩,⟨Z3710,(R Z7749 u99 99),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5348 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1821,Z6372,Z1821,Z1821⟩,⟨Z2770,(R Z7072 u80 80),Z2770,Z2770⟩,Z4231⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4821 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R (R (R Z5596 u32 32) u60 60) u96 96),Z1105,Z1105⟩,⟨Z2030,Z6737,Z2030,Z2030⟩,⟨(R Z3261 u128 128),(R Z7336 u99 99),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4986 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1338,(R Z5759 u60 60),Z1338,Z1338⟩,⟨(R u48 Z2260 48),(R Z6854 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3531,Z7543,Z3531,Z3531⟩⟩,⟨⟨Z631,(R (R Z5155 u60 60) u84 84),Z631,Z631⟩,⟨(R u1 Z1663 1),Z6108,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),(R Z6941 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3763,(R (R Z7801 u99 99) u116 116),Z3763,Z3763⟩⟩,⟨⟨Z907,Z5404,Z907,Z907⟩,⟨Z1837,Z6448,Z1837,Z1837⟩,⟨(R (R (R Z2849 u23 23) u56 56) u63 63),(R Z7105 u116 116),(R (R (R Z2849 u23 23) u56 56) u63 63),(R (R (R Z2849 u23 23) u56 56) u63 63)⟩,(R (R Z4439 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z4846 u56 56) u76 76),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R (R Z5615 u32 32) u60 60) u96 96),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u121 Z2117 121),(R Z6772 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3373,(R Z7406 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z485,(R Z5046 u63 63),Z485,Z485⟩,⟨(R Z1390 u123 123),(R (R Z5835 u56 56) u60 60),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2322,Z6874,Z2322,Z2322⟩,⟨Z3594,Z7589,Z3594,Z3594⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5195 u32 32) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1735,Z6200,Z1735,Z1735⟩,⟨(R Z2612 u116 116),(R Z6980 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3809,(R Z7844 u116 116),Z3809,Z3809⟩⟩,⟨⟨Z958,(R (R Z5439 u32 32) u96 96),Z958,Z958⟩,⟨Z1902,Z6532,Z1902,Z1902⟩,⟨(R (R Z2925 u116 116) u128 128),Z7166,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩,Z4635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4749 u60 60) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z988,(R (R Z5516 u32 32) u96 96),Z988,Z988⟩,⟨Z1954,(R Z6652 u99 99),Z1954,Z1954⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7227,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4896 u60 60) u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 Z1265 121),(R (R Z5643 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2173,Z6801,Z2173,Z2173⟩,⟨Z3433,(R (R Z7466 u80 80) u116 116),Z3433,Z3433⟩⟩,⟨⟨Z547,(R (R (R Z5102 u32 32) u84 84) u96 96),Z547,Z547⟩,⟨Z1476,Z5980,Z1476,Z1476⟩,⟨(R u48 Z2402 48),Z6898,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3663,(R Z7641 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z720 7),(R Z5306 u63 63),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1762,(R Z6308 u80 80),Z1762,Z1762⟩,⟨Z2735,Z7054,Z2735,Z2735⟩,(R Z4019 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4769 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1067,(R Z5582 u60 60),Z1067,Z1067⟩,⟨Z1975,Z6719,Z1975,Z1975⟩,⟨(R u126 Z3199 126),(R Z7297 u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4951 u63 63),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1315,(R Z5685 u60 60),Z1315,Z1315⟩,⟨Z2222,Z6830,Z2222,Z2222⟩,⟨Z3491,(R Z7499 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z564,(R Z5127 u84 84),Z564,Z564⟩,⟨(R u126 Z1546 126),(R Z6044 u80 80),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6926,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩,⟨Z3716,Z7755,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z854 65),Z5353,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,Z6400,Z1825,Z1825⟩,⟨(R u126 Z2806 126),(R Z7078 u80 80),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4271⟩⟩,⟨⟨⟨Z157,(R (R (R Z4828 u32 32) u76 76) u96 96),Z157,Z157⟩,⟨Z1112,(R (R Z5600 u32 32) u96 96),Z1112,Z1112⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z6746 u116 116),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z3322,Z7342,Z3322,Z3322⟩⟩,⟨⟨Z452,(R (R (R Z4990 u32 32) u63 63) u96 96),Z452,Z452⟩,⟨Z1349,(R Z5781 u60 60),Z1349,Z1349⟩,⟨Z2282,Z6859,Z2282,Z2282⟩,⟨Z3546,(R Z7559 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5170 u60 60) u84 84),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1694 65),Z6124,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,Z6947,Z2576,Z2576⟩,⟨Z3780,(R Z7813 u116 116),Z3780,Z3780⟩⟩,⟨⟨(R Z911 u84 84),(R Z5413 u60 60),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1855,(R Z6468 u99 99),Z1855,Z1855⟩,⟨(R u87 Z2855 87),(R Z7126 u116 116),(R u87 Z2855 87),(R u87 Z2855 87)⟩,(R (R (R Z4461 u32 32) u60 60) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4857 u60 60) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R Z5620 u32 32) u96 96),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u121 Z2125 121),(R Z6780 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3382,(R (R Z7416 u80 80) u99 99),Z3382,Z3382⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z5054 u56 56) u60 60),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1394,(R Z5858 u60 60),Z1394,Z1394⟩,⟨Z2332,(R Z6881 u116 116),Z2332,Z2332⟩,⟨Z3611,Z7593,Z3611,Z3611⟩⟩,⟨⟨Z686,(R Z5206 u60 60),Z686,Z686⟩,⟨Z1741,Z6232,Z1741,Z1741⟩,⟨Z2623,Z6997,Z2623,Z2623⟩,Z3824⟩,⟨⟨Z972,Z5443,Z972,Z972⟩,⟨(R (R Z1919 u69 69) u103 103),Z6572,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z7194 u80 80),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩,(R Z4707 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4756 u76 76) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R (R (R Z5520 u32 32) u63 63) u96 96),Z1023,Z1023⟩,⟨Z1960,(R Z6668 u116 116),Z1960,Z1960⟩,⟨(R u57 Z3032 57),(R Z7255 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4903 u60 60) u63 63) u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1274 121),(R (R (R Z5647 u32 32) u56 56) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2183,Z6808,Z2183,Z2183⟩,⟨Z3443,(R (R Z7477 u80 80) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z552,(R (R Z5114 u63 63) u84 84),Z552,Z552⟩,⟨Z1485,Z5992,Z1485,Z1485⟩,⟨(R (R Z2450 u79 79) u112 112),Z6903,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3675,(R Z7680 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u48 Z771 48),(R (R Z5327 u32 32) u96 96),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1787,(R Z6328 u80 80),Z1787,Z1787⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7061 u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4787 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,(R (R Z5587 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z6725,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3207 126),(R Z7303 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4971,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1320,(R (R Z5705 u56 56) u60 60),Z1320,Z1320⟩,⟨(R (R Z2241 u99 99) u123 123),Z6836,(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨Z3503,Z7512,Z3503,Z3503⟩⟩,⟨⟨Z571,(R (R Z5135 u56 56) u84 84),Z571,Z571⟩,⟨(R (R (R Z1577 u23 23) u32 32) u63 63),Z6056,(R (R (R Z1577 u23 23) u32 32) u63 63),(R (R (R Z1577 u23 23) u32 32) u63 63)⟩,⟨(R u57 Z2518 57),Z6931,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3733,(R Z7764 u116 116),Z3733,Z3733⟩⟩,⟨⟨Z877,Z5369,Z877,Z877⟩,⟨Z1829,Z6412,Z1829,Z1829⟩,⟨(R u126 Z2813 126),Z7089,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4319 u32 32) u96 96)⟩⟩,⟨⟨⟨Z161,(R (R (R Z4833 u32 32) u76 76) u96 96),Z161,Z161⟩,⟨Z1119,(R (R (R Z5606 u32 32) u60 60) u96 96),Z1119,Z1119⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),Z6753,(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z3337,(R (R Z7381 u99 99) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z461,(R Z5010 u60 60),Z461,Z461⟩,⟨Z1370,(R Z5809 u60 60),Z1370,Z1370⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6863 u99 99),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3563,Z7578,Z3563,Z3563⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5184 u56 56) u84 84),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R Z1706 u99 99),Z6148,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6959,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3787,(R Z7823 u99 99),Z3787,Z3787⟩⟩,⟨⟨Z915,(R Z5430 u63 63),Z915,Z915⟩,⟨(R Z1866 u99 99),Z6492,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2862,Z7147,Z2862,Z2862⟩,(R Z4503 u56 56)⟩⟩,⟨⟨⟨Z267,(R (R Z4866 u60 60) u76 76),Z267,Z267⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R (R Z5624 u32 32) u63 63) u96 96),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2136,(R (R Z6786 u80 80) u99 99),Z2136,Z2136⟩,⟨Z3388,(R Z7422 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z493,(R Z5065 u84 84),Z493,Z493⟩,⟨Z1408,(R Z5863 u56 56),Z1408,Z1408⟩,⟨Z2344,(R Z6886 u80 80),Z2344,Z2344⟩,⟨Z3633,(R Z7598 u99 99),Z3633,Z3633⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z5236 u32 32) u96 96),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1749,Z6252,Z1749,Z1749⟩,⟨(R (R (R Z2660 u99 99) u116 116) u123 123),Z7023,(R (R (R Z2660 u99 99) u116 116) u123 123),(R (R (R Z2660 u99 99) u116 116) u123 123)⟩,Z3835⟩,⟨⟨Z976,(R Z5479 u60 60),Z976,Z976⟩,⟨(R (R Z1923 u69 69) u103 103),Z6592,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u57 Z2947 57),(R (R Z7200 u80 80) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4727 u56 56) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4739 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z981,(R Z5504 u60 60),Z981,Z981⟩,⟨Z1937,Z6620,Z1937,Z1937⟩,⟨(R u121 Z2958 121),Z7207,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z290,(R (R Z4875 u63 63) u76 76),Z290,Z290⟩,⟨(R (R (R Z1207 u23 23) u32 32) u56 56),(R (R (R Z5630 u32 32) u60 60) u96 96),(R (R (R Z1207 u23 23) u32 32) u56 56),(R (R (R Z1207 u23 23) u32 32) u56 56)⟩,⟨(R Z2160 u58 58),Z6793,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3420,(R (R Z7446 u80 80) u99 99),Z3420,Z3420⟩⟩,⟨⟨Z519,(R (R Z5072 u63 63) u84 84),Z519,Z519⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z5872 u56 56) u60 60) u63 63),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u126 Z2382 126),Z6891,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3645,(R (R Z7616 u99 99) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5242 u32 32) u96 96),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1755,Z6276,Z1755,Z1755⟩,⟨Z2669,(R Z7036 u116 116),Z2669,Z2669⟩,Z3866⟩⟩,⟨⟨⟨Z35,(R (R Z4762 u76 76) u84 84),Z35,Z35⟩,⟨(R Z1049 u23 23),(R Z5557 u60 60),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1966,Z6708,Z1966,Z1966⟩,⟨(R (R Z3120 u123 123) u128 128),Z7284,(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4921,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1282,(R (R (R (R Z5652 u32 32) u60 60) u63 63) u96 96),Z1282,Z1282⟩,⟨Z2189,Z6815,Z2189,Z2189⟩,⟨Z3455,Z7490,Z3455,Z3455⟩⟩,⟨⟨Z557,(R (R (R Z5119 u32 32) u84 84) u96 96),Z557,Z557⟩,⟨Z1498,Z6012,Z1498,Z1498⟩,⟨(R u48 Z2461 48),Z6912,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3696,(R Z7725 u116 116),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5344 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,Z6356,Z1818,Z1818⟩,⟨Z2766,(R Z7069 u80 80),Z2766,Z2766⟩,Z4191⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4802 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5593 u32 32) u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),(R Z6733 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3258 u123 123) u128 128),Z7322,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4982 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1331,(R Z5749 u63 63),Z1331,Z1331⟩,⟨(R u48 Z2249 48),(R Z6846 u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3519,Z7527,Z3519,Z3519⟩⟩,⟨⟨Z620,(R (R Z5146 u60 60) u84 84),Z620,Z620⟩,⟨(R u87 Z1597 87),Z6092,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u121 Z2544 121),(R Z6938 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3750,(R (R Z7780 u99 99) u116 116),Z3750,Z3750⟩⟩,⟨⟨Z895,(R Z5389 u63 63),Z895,Z895⟩,⟨Z1834,Z6432,Z1834,Z1834⟩,⟨Z2825,Z7097,Z2825,Z2825⟩,(R (R Z4431 u32 32) u96 96)⟩⟩,⟨⟨⟨Z166,(R Z4839 u76 76),Z166,Z166⟩,⟨Z1126,(R (R Z5612 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u57 Z2102 57),Z6760,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3357,(R Z7401 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z476,(R Z5034 u60 60),Z476,Z476⟩,⟨Z1381,(R Z5826 u60 60),Z1381,Z1381⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6868 u99 99),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3570,Z7585,Z3570,Z3570⟩⟩,⟨⟨Z663,(R (R (R Z5190 u56 56) u60 60) u84 84),Z663,Z663⟩,⟨Z1726,Z6184,Z1726,Z1726⟩,⟨(R Z2608 u116 116),Z6972,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3805,(R Z7831 u99 99),Z3805,Z3805⟩⟩,⟨⟨(R Z940 u23 23),(R (R Z5435 u32 32) u96 96),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1885,Z6512,Z1885,Z1885⟩,⟨Z2908,Z7163,Z2908,Z2908⟩,(R Z4579 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4745 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z985,(R (R Z5511 u32 32) u96 96),Z985,Z985⟩,⟨Z1951,(R Z6636 u99 99),Z1951,Z1951⟩,⟨(R u121 Z2962 121),(R Z7220 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4891 u56 56) u76 76),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u57 Z1239 57),(R (R (R Z5640 u32 32) u56 56) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2164,Z6798,Z2164,Z2164⟩,⟨Z3427,(R (R Z7459 u80 80) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5086 u60 60) u84 84),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5968,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),Z6895,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3653,(R Z7630 u116 116),Z3653,Z3653⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5246 u32 32) u63 63) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1759,(R Z6296 u80 80),Z1759,Z1759⟩,⟨(R (R Z2687 u56 56) u60 60),Z7043,(R (R Z2687 u56 56) u60 60),(R (R Z2687 u56 56) u60 60)⟩,(R (R Z3979 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4766 u60 60) u76 76) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1056,Z5577,Z1056,Z1056⟩,⟨Z1972,(R Z6716 u80 80),Z1972,Z1972⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7293 u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4939 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1312 u58 58),Z5663,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2212,(R Z6822 u99 99),Z2212,Z2212⟩,⟨Z3470,Z7495,Z3470,Z3470⟩⟩,⟨⟨Z561,(R (R (R (R Z5124 u32 32) u56 56) u84 84) u96 96),Z561,Z561⟩,⟨(R u126 Z1536 126),Z6030,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6922,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩,⟨Z3712,(R Z7750 u99 99),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5349 u32 32) u56 56) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,Z6380,Z1822,Z1822⟩,⟨Z2771,(R Z7074 u80 80),Z2771,Z2771⟩,Z4239⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4824 u60 60) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R (R (R Z5597 u32 32) u63 63) u96 96),Z1108,Z1108⟩,⟨(R u48 Z2041 48),Z6738,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3317,Z7337,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4987 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1339,(R Z5760 u63 63),Z1339,Z1339⟩,⟨Z2270,(R Z6856 u99 99),Z2270,Z2270⟩,⟨Z3533,(R (R Z7550 u99 99) u116 116),Z3533,Z3533⟩⟩,⟨⟨Z632,(R Z5157 u84 84),Z632,Z632⟩,⟨(R u1 Z1666 1),(R Z6112 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),(R Z6942 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3775,(R Z7806 u116 116),Z3775,Z3775⟩⟩,⟨⟨Z908,(R Z5406 u60 60),Z908,Z908⟩,⟨Z1838,Z6452,Z1838,Z1838⟩,⟨(R (R (R Z2850 u23 23) u56 56) u63 63),Z7107,(R (R (R Z2850 u23 23) u56 56) u63 63),(R (R (R Z2850 u23 23) u56 56) u63 63)⟩,(R (R Z4451 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4847 u60 60) u76 76),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R (R (R Z5616 u32 32) u63 63) u96 96),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u121 Z2119 121),Z6774,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3375,(R (R Z7409 u80 80) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z486,Z5047,Z486,Z486⟩,⟨(R Z1391 u123 123),(R (R Z5836 u56 56) u63 63),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2323,Z6875,Z2323,Z2323⟩,⟨Z3595,(R Z7590 u99 99),Z3595,Z3595⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5198,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1736,(R Z6208 u99 99),Z1736,Z1736⟩,⟨Z2613,Z6981,Z2613,Z2613⟩,⟨Z3818,(R Z7846 u116 116),Z3818,Z3818⟩⟩,⟨⟨(R u87 Z961 87),(R (R (R Z5440 u32 32) u56 56) u96 96),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1903,(R Z6562 u116 116),Z1903,Z1903⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7170 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R Z4639 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4750 u63 63) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,(R (R Z5517 u32 32) u96 96),Z989,Z989⟩,⟨Z1955,Z6656,Z1955,Z1955⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7232,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4897 u63 63) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1268 121),(R (R (R Z5644 u32 32) u56 56) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2175,Z6803,Z2175,Z2175⟩,⟨Z3434,(R (R Z7469 u80 80) u99 99),Z3434,Z3434⟩⟩,⟨⟨Z548,(R Z5106 u84 84),Z548,Z548⟩,⟨Z1478,Z5984,Z1478,Z1478⟩,⟨(R Z2427 u63 63),(R Z6899 u116 116),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3670,Z7674,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z722 7),(R Z5308 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1763,(R Z6310 u80 80),Z1763,Z1763⟩,⟨(R (R Z2740 u54 54) u61 61),Z7055,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4035 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4771 u32 32) u76 76) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1074 u69 69),(R Z5583 u63 63),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1976,Z6720,Z1976,Z1976⟩,⟨(R u126 Z3204 126),(R Z7299 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z387,(R (R Z4953 u32 32) u96 96),Z387,Z387⟩,⟨Z1316,(R Z5696 u60 60),Z1316,Z1316⟩,⟨Z2228,Z6831,Z2228,Z2228⟩,⟨Z3498,Z7506,Z3498,Z3498⟩⟩,⟨⟨Z565,(R Z5128 u84 84),Z565,Z565⟩,⟨(R Z1547 u96 96),Z6046,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2507,Z6927,Z2507,Z2507⟩,⟨Z3718,(R Z7757 u116 116),Z3718,Z3718⟩⟩,⟨⟨(R u65 Z856 65),Z5359,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1826,Z6404,Z1826,Z1826⟩,⟨(R u126 Z2807 126),(R (R Z7080 u80 80) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4291⟩⟩,⟨⟨⟨Z158,(R (R (R Z4829 u32 32) u76 76) u96 96),Z158,Z158⟩,⟨Z1113,(R (R Z5602 u32 32) u96 96),Z1113,Z1113⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z6749 u80 80),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z3325,Z7347,Z3325,Z3325⟩⟩,⟨⟨Z453,Z4992,Z453,Z453⟩,⟨Z1358,(R (R Z5786 u56 56) u60 60),Z1358,Z1358⟩,⟨(R Z2289 u112 112),Z6860,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3547,(R Z7562 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5180 u56 56) u84 84),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u65 Z1695 65),Z6128,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6948,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3782,(R Z7815 u116 116),Z3782,Z3782⟩⟩,⟨⟨(R Z912 u84 84),(R Z5414 u63 63),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1857,Z6472,Z1857,Z1857⟩,⟨Z2856,Z7133,Z2856,Z2856⟩,(R (R (R Z4463 u32 32) u60 60) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4859 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R Z5621 u32 32) u96 96),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u121 Z2126 121),(R Z6782 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3384,(R Z7417 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z5055 u56 56) u63 63),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1396,(R Z5859 u63 63),Z1396,Z1396⟩,⟨Z2334,(R Z6883 u116 116),Z2334,Z2334⟩,⟨Z3613,Z7594,Z3613,Z3613⟩⟩,⟨⟨Z687,(R Z5221 u63 63),Z687,Z687⟩,⟨Z1743,(R Z6236 u80 80),Z1743,Z1743⟩,⟨Z2632,(R Z6999 u116 116),Z2632,Z2632⟩,Z3825⟩,⟨⟨Z973,(R Z5452 u60 60),Z973,Z973⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z6576 u99 99),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u57 Z2940 57),(R (R Z7195 u80 80) u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4711 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4757 u76 76) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,(R Z5530 u60 60),Z1032,Z1032⟩,⟨Z1961,Z6672,Z1961,Z1961⟩,⟨(R u57 Z3033 57),Z7266,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4904 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5648 u32 32) u60 60) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2185,Z6809,Z2185,Z2185⟩,⟨Z3445,(R (R Z7481 u80 80) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z553,(R (R (R Z5115 u32 32) u84 84) u96 96),Z553,Z553⟩,⟨Z1487,Z5996,Z1487,Z1487⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z6905,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3677,(R Z7685 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z5340 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1788,(R Z6332 u80 80),Z1788,Z1788⟩,⟨Z2749,Z7063,Z2749,Z2749⟩,(R Z4127 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4796 u56 56) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,(R (R Z5588 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u7 Z1987 7),Z6726,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3208 126),(R (R Z7305 u80 80) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4975,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,(R (R Z5706 u56 56) u63 63),Z1322,Z1322⟩,⟨Z2242,(R Z6837 u116 116),Z2242,Z2242⟩,⟨Z3505,Z7514,Z3505,Z3505⟩⟩,⟨⟨Z572,(R (R Z5136 u60 60) u84 84),Z572,Z572⟩,⟨(R (R Z1579 u23 23) u63 63),Z6060,(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨(R u121 Z2535 121),(R Z6932 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3737,(R Z7766 u116 116),Z3737,Z3737⟩⟩,⟨⟨Z879,(R Z5370 u56 56),Z879,Z879⟩,⟨Z1830,Z6416,Z1830,Z1830⟩,⟨(R u126 Z2815 126),Z7090,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4371 u32 32) u96 96)⟩⟩,⟨⟨⟨Z162,(R (R (R Z4834 u32 32) u76 76) u96 96),Z162,Z162⟩,⟨Z1121,(R (R (R Z5607 u32 32) u63 63) u96 96),Z1121,Z1121⟩,⟨Z2083,Z6754,Z2083,Z2083⟩,⟨Z3351,(R Z7390 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z462,(R Z5011 u63 63),Z462,Z462⟩,⟨Z1372,(R Z5810 u63 63),Z1372,Z1372⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6864 u99 99),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3564,Z7579,Z3564,Z3564⟩⟩,⟨⟨Z652,(R (R Z5185 u60 60) u84 84),Z652,Z652⟩,⟨Z1712,Z6152,Z1712,Z1712⟩,⟨(R (R Z2586 u54 54) u58 58),Z6960,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3793,(R Z7824 u99 99),Z3793,Z3793⟩⟩,⟨⟨(R Z916 u84 84),(R (R Z5431 u32 32) u96 96),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R (R Z1867 u99 99) u116 116),Z6494,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u87 Z2866 87),(R Z7153 u99 99),(R u87 Z2866 87),(R u87 Z2866 87)⟩,Z4531⟩⟩,⟨⟨⟨Z268,(R (R Z4867 u63 63) u76 76),Z268,Z268⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5626 u32 32) u96 96),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2140,(R Z6788 u80 80),Z2140,Z2140⟩,⟨Z3390,(R Z7428 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z503,(R Z5067 u84 84),Z503,Z503⟩,⟨Z1424,(R Z5864 u60 60),Z1424,Z1424⟩,⟨Z2345,Z6887,Z2345,Z2345⟩,⟨Z3635,Z7599,Z3635,Z3635⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z5237 u32 32) u96 96),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1750,Z6260,Z1750,Z1750⟩,⟨(R (R Z2661 u116 116) u123 123),Z7024,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3837⟩,⟨⟨Z977,(R Z5486 u60 60),Z977,Z977⟩,⟨Z1924,(R Z6596 u116 116),Z1924,Z1924⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7202,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4733 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4740 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z982,(R (R Z5506 u56 56) u60 60),Z982,Z982⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6624 u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2959 121),(R Z7213 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z292,(R (R Z4880 u56 56) u76 76),Z292,Z292⟩,⟨(R u87 Z1212 87),(R (R (R Z5631 u32 32) u63 63) u96 96),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6794,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3422,(R Z7447 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z535,(R (R (R Z5075 u32 32) u84 84) u96 96),Z535,Z535⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5956,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u126 Z2384 126),Z6892,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3647,(R Z7617 u99 99),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5243 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1756,Z6284,Z1756,Z1756⟩,⟨Z2670,Z7037,Z2670,Z2670⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4763 u76 76) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1051 87),(R Z5558 u63 63),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1968,(R Z6712 u116 116),Z1968,Z1968⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7285 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4924 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1288,Z5654,Z1288,Z1288⟩,⟨Z2194,(R Z6816 u116 116),Z2194,Z2194⟩,⟨Z3456,Z7491,Z3456,Z3456⟩⟩,⟨⟨Z558,(R (R (R Z5121 u32 32) u84 84) u96 96),Z558,Z558⟩,⟨Z1499,Z6020,Z1499,Z1499⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6918,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩,⟨Z3707,Z7744,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5346 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,Z6362,Z1819,Z1819⟩,⟨Z2767,(R Z7070 u80 80),Z2767,Z2767⟩,(R (R Z4203 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4811 u60 60) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5594 u32 32) u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z6734,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3259 u123 123) u128 128),Z7326,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4983 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1336,(R (R Z5750 u56 56) u60 60),Z1336,Z1336⟩,⟨(R u48 Z2253 48),Z6848,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3521,(R Z7529 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z621,(R Z5148 u84 84),Z621,Z621⟩,⟨(R (R Z1602 u79 79) u96 96),Z6100,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u121 Z2547 121),(R (R Z6939 u80 80) u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3756,(R Z7798 u99 99),Z3756,Z3756⟩⟩,⟨⟨Z897,(R Z5395 u60 60),Z897,Z897⟩,⟨Z1835,Z6440,Z1835,Z1835⟩,⟨Z2837,Z7101,Z2837,Z2837⟩,(R (R Z4433 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z4840 u76 76),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1127,(R (R Z5613 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u121 Z2112 121),(R Z6762 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3359,(R Z7403 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z483,(R Z5035 u63 63),Z483,Z483⟩,⟨Z1384,Z5828,Z1384,Z1384⟩,⟨(R (R Z2319 u46 46) u61 61),Z6869,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3589,(R Z7586 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5191 u56 56) u63 63) u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1729,Z6188,Z1729,Z1729⟩,⟨(R Z2610 u116 116),Z6976,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3806,(R (R Z7832 u99 99) u116 116),Z3806,Z3806⟩⟩,⟨⟨(R Z942 u23 23),(R (R Z5437 u32 32) u96 96),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1893,Z6516,Z1893,Z1893⟩,⟨Z2914,Z7164,Z2914,Z2914⟩,Z4603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4746 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z986,(R (R Z5512 u32 32) u96 96),Z986,Z986⟩,⟨Z1952,(R Z6644 u99 99),Z1952,Z1952⟩,⟨(R u121 Z2963 121),(R Z7225 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4892 u60 60) u76 76),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u57 Z1242 57),(R (R (R Z5641 u32 32) u60 60) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2166,(R Z6799 u99 99),Z2166,Z2166⟩,⟨Z3428,(R Z7460 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z5089 u32 32) u84 84) u96 96),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5972 u80 80),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2396 u112 112),Z6896,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3658,Z7631,Z3658,Z3658⟩⟩,⟨⟨(R u7 Z716 7),Z5288,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1760,(R Z6300 u80 80),Z1760,Z1760⟩,⟨(R (R Z2692 u56 56) u60 60),Z7048,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,(R (R (R Z3999 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4767 u63 63) u76 76) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1058,(R Z5579 u60 60),Z1058,Z1058⟩,⟨Z1973,Z6717,Z1973,Z1973⟩,⟨(R u126 Z3197 126),(R Z7294 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4940,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5670 u60 60),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2216,Z6823,Z2216,Z2216⟩,⟨Z3471,Z7496,Z3471,Z3471⟩⟩,⟨⟨Z562,(R (R (R (R Z5125 u32 32) u60 60) u84 84) u96 96),Z562,Z562⟩,⟨(R u126 Z1544 126),Z6032,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u48 Z2472 48),Z6924,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3713,(R (R Z7752 u99 99) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5350 u32 32) u60 60) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,Z6382,Z1823,Z1823⟩,⟨(R u126 Z2800 126),(R (R Z7075 u80 80) u99 99),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4243 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4826 u32 32) u76 76) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1109,(R (R Z5598 u32 32) u96 96),Z1109,Z1109⟩,⟨(R Z2053 u56 56),(R Z6741 u99 99),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3318,Z7338,Z3318,Z3318⟩⟩,⟨⟨Z436,(R (R (R Z4988 u32 32) u56 56) u96 96),Z436,Z436⟩,⟨Z1340,(R Z5766 u60 60),Z1340,Z1340⟩,⟨Z2271,Z6857,Z2271,Z2271⟩,⟨Z3534,Z7554,Z3534,Z3534⟩⟩,⟨⟨Z635,(R (R Z5163 u60 60) u84 84),Z635,Z635⟩,⟨(R u1 Z1672 1),Z6114,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2556,(R (R Z6944 u80 80) u116 116),Z2556,Z2556⟩,⟨Z3776,Z7809,Z3776,Z3776⟩⟩,⟨⟨Z909,Z5408,Z909,Z909⟩,⟨Z1839,Z6460,Z1839,Z1839⟩,⟨Z2852,Z7112,Z2852,Z2852⟩,(R (R Z4455 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R Z4850 u76 76),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5617 u32 32) u96 96),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u121 Z2121 121),(R Z6777 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3376,(R Z7412 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R Z487 u76 76),(R Z5052 u60 60),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1392 u123 123),(R Z5854 u56 56),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2325,(R Z6876 u116 116),Z2325,Z2325⟩,⟨Z3596,Z7591,Z3596,Z3596⟩⟩,⟨⟨Z683,Z5200,Z683,Z683⟩,⟨Z1738,Z6212,Z1738,Z1738⟩,⟨Z2619,Z6986,Z2619,Z2619⟩,⟨Z3821,(R Z7852 u116 116),Z3821,Z3821⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5441 u32 32) u60 60) u96 96),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1905,(R Z6564 u116 116),Z1905,Z1905⟩,⟨(R Z2928 u128 128),(R Z7191 u80 80),(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4754 u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z990,(R (R (R Z5518 u32 32) u56 56) u96 96),Z990,Z990⟩,⟨Z1957,Z6660,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7246 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4899 u60 60) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1270 121),(R (R (R Z5645 u32 32) u60 60) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,(R Z6804 u116 116),Z2177,Z2177⟩,⟨Z3437,(R (R (R Z7472 u80 80) u99 99) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z549,(R Z5110 u84 84),Z549,Z549⟩,⟨Z1479,Z5988,Z1479,Z1479⟩,⟨Z2439,Z6900,Z2439,Z2439⟩,⟨Z3671,Z7675,Z3671,Z3671⟩⟩,⟨⟨(R u7 Z723 7),(R Z5309 u63 63),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1764,(R Z6316 u80 80),Z1764,Z1764⟩,⟨(R (R Z2741 u54 54) u61 61),Z7058,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4071 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4774 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,(R (R Z5584 u56 56) u60 60),Z1076,Z1076⟩,⟨(R u7 Z1981 7),Z6723,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3205 126),(R (R Z7300 u80 80) u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4966 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1317,(R Z5700 u60 60),Z1317,Z1317⟩,⟨(R (R Z2236 u99 99) u123 123),(R Z6832 u99 99),(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨Z3500,Z7509,Z3500,Z3500⟩⟩,⟨⟨Z566,(R Z5132 u84 84),Z566,Z566⟩,⟨Z1553,Z6048,Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z6928,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3719,Z7759,Z3719,Z3719⟩⟩,⟨⟨Z864,(R Z5360 u56 56),Z864,Z864⟩,⟨Z1827,Z6408,Z1827,Z1827⟩,⟨(R u126 Z2809 126),Z7083,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4299⟩⟩,⟨⟨⟨Z159,(R (R (R Z4830 u32 32) u76 76) u96 96),Z159,Z159⟩,⟨Z1114,(R (R Z5604 u32 32) u96 96),Z1114,Z1114⟩,⟨(R (R Z2079 u72 72) u103 103),Z6750,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z3326,(R Z7351 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z456,(R Z5000 u60 60),Z456,Z456⟩,⟨Z1368,(R Z5794 u60 60),Z1368,Z1368⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z6861 u116 116),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3550,(R Z7564 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5181 u60 60) u84 84),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u65 Z1703 65),Z6136,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6953,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3783,(R Z7817 u116 116),Z3783,Z3783⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5415 u56 56) u60 60),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1859,Z6476,Z1859,Z1859⟩,⟨(R u87 Z2858 87),(R Z7135 u116 116),(R u87 Z2858 87),(R u87 Z2858 87)⟩,(R (R (R Z4467 u32 32) u63 63) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4862 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R (R Z5622 u32 32) u56 56) u96 96),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u121 Z2128 121),(R Z6783 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3385,(R Z7420 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z491,(R (R (R Z5060 u32 32) u84 84) u96 96),Z491,Z491⟩,⟨Z1397,(R (R Z5860 u56 56) u60 60),Z1397,Z1397⟩,⟨Z2336,Z6884,Z2336,Z2336⟩,⟨Z3620,(R Z7595 u116 116),Z3620,Z3620⟩⟩,⟨⟨Z695,(R (R Z5222 u32 32) u96 96),Z695,Z695⟩,⟨Z1744,Z6244,Z1744,Z1744⟩,⟨Z2635,(R Z7016 u99 99),Z2635,Z2635⟩,Z3830⟩,⟨⟨Z974,(R Z5462 u60 60),Z974,Z974⟩,⟨(R (R Z1921 u69 69) u103 103),Z6580,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u57 Z2945 57),(R Z7197 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4715 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4758 u76 76) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1044 u23 23),(R Z5531 u63 63),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1962,Z6680,Z1962,Z1962⟩,⟨(R u57 Z3034 57),Z7267,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R (R Z4908 u32 32) u84 84) u96 96),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u121 Z1277 121),(R (R (R Z5649 u32 32) u63 63) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2186,(R Z6811 u99 99),Z2186,Z2186⟩,⟨Z3447,(R (R Z7484 u80 80) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z554,(R (R (R Z5116 u32 32) u84 84) u96 96),Z554,Z554⟩,⟨Z1495,Z6000,Z1495,Z1495⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),Z6906,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3679,(R Z7695 u116 116),Z3679,Z3679⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5341 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,(R Z6340 u80 80),Z1789,Z1789⟩,⟨Z2755,Z7064,Z2755,Z2755⟩,(R (R (R Z4139 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4797 u60 60) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,(R (R Z5589 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R Z6729 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3209 126),Z7308,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4979 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1325,(R (R Z5707 u60 60) u63 63),Z1325,Z1325⟩,⟨(R u48 Z2243 48),(R Z6841 u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3506,Z7516,Z3506,Z3506⟩⟩,⟨⟨Z599,(R Z5138 u84 84),Z599,Z599⟩,⟨(R u87 Z1590 87),Z6068,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u121 Z2538 121),(R Z6933 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3738,(R Z7768 u116 116),Z3738,Z3738⟩⟩,⟨⟨Z882,(R Z5379 u56 56),Z882,Z882⟩,⟨Z1831,Z6420,Z1831,Z1831⟩,⟨(R u126 Z2816 126),Z7092,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4411 u56 56)⟩⟩,⟨⟨⟨Z163,(R (R (R (R Z4835 u32 32) u56 56) u76 76) u96 96),Z163,Z163⟩,⟨Z1123,(R (R Z5608 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u57 Z2086 57),Z6756,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3352,(R Z7395 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z464,Z5015,Z464,Z464⟩,⟨Z1373,(R Z5812 u60 60),Z1373,Z1373⟩,⟨Z2295,(R Z6865 u99 99),Z2295,Z2295⟩,⟨Z3566,(R Z7581 u99 99),Z3566,Z3566⟩⟩,⟨⟨Z653,(R (R Z5186 u63 63) u84 84),Z653,Z653⟩,⟨Z1715,Z6168,Z1715,Z1715⟩,⟨Z2596,Z6961,Z2596,Z2596⟩,⟨Z3795,(R (R Z7825 u99 99) u116 116),Z3795,Z3795⟩⟩,⟨⟨Z919,(R (R Z5432 u32 32) u96 96),Z919,Z919⟩,⟨(R (R Z1868 u99 99) u116 116),Z6500,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u87 Z2869 87),(R (R Z7156 u99 99) u116 116),(R u87 Z2869 87),(R u87 Z2869 87)⟩,Z4539⟩⟩,⟨⟨⟨Z269,(R Z4868 u76 76),Z269,Z269⟩,⟨Z1182,(R (R Z5627 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2151,(R Z6789 u80 80),Z2151,Z2151⟩,⟨Z3412,(R Z7429 u80 80),Z3412,Z3412⟩⟩,⟨⟨Z514,(R Z5068 u84 84),Z514,Z514⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5866 u56 56) u60 60),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2346,Z6888,Z2346,Z2346⟩,⟨Z3641,(R Z7603 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5238 u32 32) u96 96),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1752,Z6264,Z1752,Z1752⟩,⟨(R (R (R Z2663 u99 99) u116 116) u123 123),(R Z7025 u116 116),(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R (R Z2663 u99 99) u116 116) u123 123)⟩,Z3840⟩,⟨⟨Z978,(R Z5497 u60 60),Z978,Z978⟩,⟨Z1925,Z6600,Z1925,Z1925⟩,⟨(R u121 Z2951 121),Z7203,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4734 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28533 ok28533)
