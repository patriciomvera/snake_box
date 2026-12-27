import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s24872 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981883680853491723) (lf 90117) (lf 90117)) (node (lf 123708011454621) (lf 981879283612598316) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691389089) (lf 128650377511012) (lf 106115691389089) (lf 106115691389089)) (node (lf 2007221) (lf 8191102054232423186464) (lf 2007221) (lf 2007221))) (node (node (lf 81000834017446539126980612) (lf 7516880907) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10994466657705893576714) (lf 8633941017687197483062) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966972619) (lf 1103473178908606496) (lf 14966972619) (lf 14966972619)) (lf 3293449)) (node (node (lf 46730922074131) (lf 83568521478168) (lf 46730922074131) (lf 46730922074131)) (node (lf 11216124826914795126800) (lf 981890279399964736) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 794653) (lf 747685501624123400) (lf 794653) (lf 794653)) (lf 3309887)) (node (node (lf 10537361555) (lf 85768618475548) (lf 10537361555) (lf 10537361555)) (node (lf 106115288719541) (lf 119854284357716) (lf 106115288719541) (lf 106115288719541)) (node (lf 61030076604459) (lf 8191102047635353419796) (lf 61030076604459) (lf 61030076604459)) (lf 3473785))) (node (node (node (lf 1138823) (lf 100062269456395) (lf 1138823) (lf 1138823)) (node (lf 6644097059) (lf 819754093865517108) (lf 6644097059) (lf 6644097059)) (node (lf 5570601027) (lf 134700509380616) (lf 5570601027) (lf 5570601027)) (node (lf 25233924214) (lf 101166210400294) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187979) (lf 1144034161180262490) (lf 1187979) (lf 1187979)) (node (lf 26941055082509) (lf 1053942375477051446) (lf 26941055082509) (lf 26941055082509)) (node (lf 102157552558725185994768402) (lf 134701180911652) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3227927)) (node (node (lf 6641530511650192507012) (lf 8043744270026546003992) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691405331) (lf 123151745450060) (lf 3691405331) (lf 3691405331)) (node (lf 123710025195735) (lf 130849266237448) (lf 123710025195735) (lf 123710025195735)) (lf 3162443)) (node (node (lf 86322065875085) (lf 8265123215508996046876) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466222563498) (lf 8053899348) (lf 104466222563498) (lf 104466222563498)) (node (lf 1071986469458493610) (lf 6051252714582900473878) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 702645114081869848))) (node (node (node (lf 2483134469) (lf 117656804573260) (lf 2483134469) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 98962892226612) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217821735768159698950) (lf 1103469879031496716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1720444884026638398) (lf 111063023042628) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1140957193) (lf 702645111464624152) (lf 1140957193) (lf 1140957193)) (node (lf 8707655931444491223180) (lf 9371954895824997842998) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12618104419007622332438) (lf 134701986119728) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3195173)) (node (node (lf 100615985504407) (lf 1143997876692451352) (lf 100615985504407) (lf 100615985504407)) (node (lf 169328347742228) (lf 1053962166686400588) (lf 169328347742228) (lf 169328347742228)) (node (lf 9371954918370892693662) (lf 8191020978444014092300) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3162463)) (node (node (lf 6375596055) (lf 8043591158634331406380) (lf 6375596055) (lf 6375596055)) (node (lf 35738356211759) (lf 1144031961552814166) (lf 35738356211759) (lf 35738356211759)) (node (lf 69826438291535) (lf 747680006213517334) (lf 69826438291535) (lf 69826438291535)) (lf 810733703893778460))) (node (node (node (lf 9739988966106397196292) (lf 139647037456460) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144912193109417990) (lf 981883681524891700) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921869) (lf 1103503964429336596) (lf 44535388921869) (lf 44535388921869)) (lf 3187075)) (node (node (lf 3422724115) (lf 810731502655930392) (lf 3422724115) (lf 3422724115)) (node (lf 11879702695) (lf 105561169952832) (lf 11879702695) (lf 11879702695)) (node (lf 6107521051) (lf 792714901499052040) (lf 6107521051) (lf 6107521051)) (lf 3178801)) (node (node (lf 88520954929301) (lf 810733702350274588) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437512784544503480342) (lf 8053899340) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6913024067) (lf 999900281742016524) (lf 6913024067) (lf 6913024067)) (lf 3441003)) (node (node (lf 53328528777241) (lf 94564845715500) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819292319) (lf 119854821310554) (lf 12819292319) (lf 12819292319)) (node (lf 974947) (lf 82468741365782) (lf 974947) (lf 974947)) (lf 94567060373548)))) (node (node (node (node (lf 155659) (lf 98965107032116) (lf 155659) (lf 155659)) (node (lf 123708011454609) (lf 9371927868729675431980) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115288670369) (lf 139646433362020) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121147479) (lf 999900283084193824) (lf 8121147479) (lf 8121147479))) (node (node (lf 702640716170477700) (lf 139646433132555) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 129204361732267) (lf 981884780365316150) (lf 129204361732267) (lf 129204361732267)) (node (lf 62128917192781) (lf 134700912377888) (lf 62128917192781) (lf 62128917192781)) (lf 3244301)) (node (node (lf 46730922074117) (lf 83569729437720) (lf 46730922074117) (lf 46730922074117)) (node (lf 106114751783085) (lf 105559962189888) (lf 106114751783085) (lf 106114751783085)) (node (lf 1826911) (lf 90164651393032) (lf 1826911) (lf 1826911)) (lf 3473729)) (node (node (lf 14698111123) (lf 85769960652828) (lf 14698111123) (lf 14698111123)) (node (lf 106115288719513) (lf 123152148201556) (lf 106115288719513) (lf 106115288719513)) (node (lf 1630361895557480490) (lf 101165002424340) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3219847))) (node (node (node (lf 1204363) (lf 100064618807350) (lf 1204363) (lf 1204363)) (node (lf 15235063971) (lf 864790090139303988) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 134701583253512) (lf 15235375299) (lf 15235375299)) (node (lf 2105589) (lf 1071957877524906022) (lf 2105589) (lf 2105589))) (node (node (lf 1695889) (lf 128649974808587) (lf 1695889) (lf 1695889)) (node (lf 97318390292645) (lf 963870382527004726) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 1103478676869480486) (lf 14698569923) (lf 14698569923)) (lf 3490073)) (node (node (lf 810733704834072708) (lf 981868288362102808) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12148170915) (lf 7516880972) (lf 12148170915) (lf 12148170915)) (node (lf 140202833862871) (lf 5682263784414951669772) (lf 140202833862871) (lf 140202833862871)) (lf 3178833)) (node (node (lf 846764701413228684) (lf 1008892085283848220) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 104465551409306) (lf 8053981268) (lf 104465551409306) (lf 104465551409306)) (node (lf 15906717868) (lf 720658408315027478) (lf 15906717868) (lf 15906717868)) (lf 819738704125280280))) (node (node (node (lf 10000375941) (lf 123151745384459) (lf 10000375941) (lf 10000375941)) (node (lf 12148056227) (lf 1144013269854945332) (lf 12148056227) (lf 12148056227)) (node (lf 99740291233317385855918090) (lf 1103478675124649996) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140204310388927) (lf 1071967769371164742) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3288473609) (lf 702645112806801432) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 1144014369366769718) (lf 1433647) (lf 1433647)) (node (lf 14967038103) (lf 134702926594110) (lf 14967038103) (lf 14967038103)) (lf 3211559)) (node (node (lf 7896026202252887867526) (lf 774704902915325980) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101716973625493) (lf 123152013983820) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332689952801) (lf 6272568601973985820684) (lf 53332689952801) (lf 53332689952801)) (lf 3342687)) (node (node (lf 12819112095) (lf 819749695819005996) (lf 12819112095) (lf 12819112095)) (node (lf 69823216672799) (lf 117655798153302) (lf 69823216672799) (lf 69823216672799)) (node (lf 140203773485263) (lf 8781415873493153955862) (lf 140203773485263) (lf 140203773485263)) (lf 85767007469579))) (node (node (node (lf 106507) (lf 119855827861588) (lf 106507) (lf 106507)) (node (lf 11879637157) (lf 9371927873127721943092) (lf 11879637157) (lf 11879637157)) (node (lf 44535388872717) (lf 1103473178237517846) (lf 44535388872717) (lf 44535388872717)) (lf 3293443)) (node (node (lf 10134659219) (lf 819738700165857304) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 105559962058816) (lf 12819226795) (lf 12819226795)) (node (lf 122610245001371) (lf 81369229328392) (lf 122610245001371) (lf 122610245001371)) (lf 3326257)) (node (node (lf 10805780631) (lf 819740899725983772) (lf 10805780631) (lf 10805780631)) (node (lf 105015777091735) (lf 8053981260) (lf 105015777091735) (lf 105015777091735)) (node (lf 15772442819) (lf 828744804740546580) (lf 15772442819) (lf 15772442819)) (lf 3375473)) (node (node (lf 87045020344130017658339344) (lf 981879282807242796) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 140200551833775) (lf 1053962167089184858) (lf 140200551833775) (lf 140200551833775)) (node (lf 1666396739890462770) (lf 8191075029336124031002) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1053936877918584843)))) (node (node (node (node (lf 548883) (lf 100064618446902) (lf 548883) (lf 548883)) (node (lf 8265006124671624773776) (lf 1053936877919043628) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9445602264933595545776) (lf 8053981286) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8523800631) (lf 855785095276511268) (lf 8523800631) (lf 8523800631))) (node (node (lf 253969) (lf 117656804786262) (lf 253969) (lf 253969)) (node (lf 11745452195) (lf 1053942375476985910) (lf 11745452195) (lf 11745452195)) (node (lf 12396716473473078755344) (lf 1103512761327796256) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 3211535)) (node (node (lf 83418980840616371454885892) (lf 1143997876692156440) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106114751766673) (lf 1144019866924908608) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332690001951) (lf 909818389160312840) (lf 53332690001951) (lf 53332690001951)) (lf 3227973)) (node (node (lf 18143888236557) (lf 1008892084881096732) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622745) (lf 1144037459110920276) (lf 12416622745) (lf 12416622745)) (node (lf 130307900334251) (lf 999900282278887444) (lf 130307900334251) (lf 130307900334251)) (lf 3408255))) (node (node (node (lf 1597587) (lf 105562176651328) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 8633941016587685855284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 16442228744) (lf 55531042086981) (lf 55531042086981)) (node (lf 2007229) (lf 8191264187117543702566) (lf 2007229) (lf 2007229))) (node (node (lf 1302663) (lf 139647037456484) (lf 1302663) (lf 1302663)) (node (lf 103915460059277) (lf 981884781036519478) (lf 103915460059277) (lf 103915460059277)) (node (lf 5704818709) (lf 1103492970520854566) (lf 5704818709) (lf 5704818709)) (lf 3244315)) (node (node (lf 30238650343447) (lf 1053925882802765848) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388627) (lf 117654455763020) (lf 12282388627) (lf 12282388627)) (node (lf 140202699612375) (lf 6272559594774731063308) (lf 140202699612375) (lf 140202699612375)) (lf 3293521)) (node (node (lf 2214846491) (lf 1053928081826021404) (lf 2214846491) (lf 2214846491)) (node (lf 1548445) (lf 981902373356781654) (lf 1548445) (lf 1548445)) (node (lf 69826572574823) (lf 8191075027137100775446) (lf 69826572574823) (lf 69826572574823)) (lf 83572212531224))) (node (node (node (lf 1105927) (lf 9060532300) (lf 1105927) (lf 1105927)) (node (lf 99517413499013) (lf 98962758074420) (lf 99517413499013) (lf 99517413499013)) (node (lf 129207314800843) (lf 1103464382010146836) (lf 129207314800843) (lf 129207314800843)) (lf 1153061708850118846)) (node (node (lf 5436219409) (lf 774702703892070424) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 100063612108854) (lf 7449485359) (lf 7449485359)) (node (lf 1843415) (lf 16443179088) (lf 1843415) (lf 1843415)) (lf 3326247)) (node (node (lf 18143619768341) (lf 774704904525938716) (lf 18143619768341) (lf 18143619768341)) (node (lf 9002857884217955877012) (lf 123153356161100) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 141302345490593) (lf 675616915288408076) (lf 141302345490593) (lf 141302345490593)) (lf 3424613)) (node (node (lf 14966579355) (lf 864785692092792876) (lf 14966579355) (lf 14966579355)) (node (lf 12953575607) (lf 1008926170144309338) (lf 12953575607) (lf 12953575607)) (node (lf 131407344681134) (lf 101165136658454) (lf 131407344681134) (lf 131407344681134)) (lf 85771235786780))) (node (node (node (lf 1155211) (lf 6711574535) (lf 1155211) (lf 1155211)) (node (lf 1450151) (lf 9371954894725486215220) (lf 1450151) (lf 1450151)) (node (lf 5436465223) (lf 134700241387542) (lf 5436465223) (lf 5436465223)) (lf 3482023)) (node (node (lf 10403111059) (lf 819738703118647320) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 1144019866924777536) (lf 16040583343) (lf 16040583343)) (node (lf 122060489179290) (lf 747680004065902600) (lf 122060489179290) (lf 122060489179290)) (lf 3424565)) (node (node (lf 12416393365) (lf 864776895462899740) (lf 12416393365) (lf 12416393365)) (node (lf 105015642742935) (lf 117654455763028) (lf 105015642742935) (lf 105015642742935)) (node (lf 1603336999258325028) (lf 6125039689778361270292) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359091)) (node (node (lf 87046201075363972785569808) (lf 1053936877918912556) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 35738356162593) (lf 1053965466160939104) (lf 35738356162593) (lf 35738356162593)) (node (lf 2007219) (lf 8191210137324945391642) (lf 2007219) (lf 2007219)) (lf 98965106819124)))) (node (node (node (node (lf 1138821) (lf 963870384875814966) (lf 1138821) (lf 1138821)) (node (lf 2885984291) (lf 94566053969964) (lf 2885984291) (lf 2885984291)) (node (lf 9445602263833815416992) (lf 1144042956669255786) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 17114783959) (lf 828755801064947750) (lf 17114783959) (lf 17114783959))) (node (node (lf 385055) (lf 119853479051275) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 981884780365381686) (lf 1417261) (lf 1417261)) (node (lf 5704933443) (lf 134702523777060) (lf 5704933443) (lf 5704933443)) (lf 3326223)) (node (node (lf 86321931657349) (lf 1053925882802634776) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691421747) (lf 105561170247744) (lf 3691421747) (lf 3691421747)) (node (lf 69825364451407) (lf 12348604424) (lf 69825364451407) (lf 69825364451407)) (lf 3227975)) (node (node (lf 1946329101) (lf 85769423847452) (lf 1946329101) (lf 1946329101)) (node (lf 12819259563) (lf 8053882964) (lf 12819259563) (lf 12819259563)) (node (lf 131407411765419) (lf 693636810684973078) (lf 131407411765419) (lf 131407411765419)) (lf 3539327))) (node (node (node (lf 1409359877) (lf 105561169854475) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275619) (lf 963869282075770932) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687948871) (lf 134705073340424) (lf 56630687948871) (lf 56630687948871)) (node (lf 69826438225983) (lf 1071957878195994672) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695903) (lf 139646433427463) (lf 1695903) (lf 1695903)) (node (lf 103915460010125) (lf 981884782378696758) (lf 103915460010125) (lf 103915460010125)) (node (lf 47834326425623) (lf 1103478677137915946) (lf 47834326425623) (lf 47834326425623)) (lf 3178785)) (node (node (lf 84022336846697872777953286) (lf 83570937610264) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 29140480991253) (lf 117655797940300) (lf 29140480991253) (lf 29140480991253)) (node (lf 9371954918371161194702) (lf 666609715228344332) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3391829)) (node (node (lf 2080595991) (lf 1053928082228723740) (lf 2080595991) (lf 2080595991)) (node (lf 12685058221) (lf 1008923972329013334) (lf 12685058221) (lf 12685058221)) (node (lf 61030076833871) (lf 738672806958759958) (lf 61030076833871) (lf 61030076833871)) (lf 83571944243224))) (node (node (node (lf 581639) (lf 9060614220) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 98964100251700) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053962173398212746) (lf 1103478675661520916) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 17249067201)) (node (node (lf 96767761850508) (lf 7084360455804573614104) (lf 96767761850508) (lf 96767761850508)) (node (lf 4228243495) (lf 105559827775552) (lf 4228243495) (lf 4228243495)) (node (lf 1794139) (lf 1103512765488545886) (lf 1794139) (lf 1794139)) (lf 3309867)) (node (node (lf 1261025489527685140) (lf 810733700471226396) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11437260579116744491030) (lf 8053882956) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6913040483) (lf 8191102043237306908684) (lf 6913040483) (lf 6913040483)) (lf 3424615)) (node (node (lf 1318945) (lf 94563637755948) (lf 1318945) (lf 1318945)) (node (lf 140200686117047) (lf 9371954915616207143002) (lf 140200686117047) (lf 140200686117047)) (node (lf 62129856716849) (lf 8191210135125922136086) (lf 62129856716849) (lf 62129856716849)) (lf 819749699241558060))) (node (node (node (lf 1155085) (lf 6845792267) (lf 1155085) (lf 1155085)) (node (lf 1515685) (lf 1144013269855240244) (lf 1515685) (lf 1515685)) (node (lf 6375989323) (lf 1103473178505953306) (lf 6375989323) (lf 6375989323)) (lf 3178761)) (node (node (lf 7748434236364146507923) (lf 8633941001194523066392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416605713) (lf 963875880890449984) (lf 35737416605713) (lf 35737416605713)) (node (lf 745549) (lf 855766396733407240) (lf 745549) (lf 745549)) (lf 3424567)) (node (node (lf 85232590831888008332066826) (lf 8633941003393546321948) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651925142) (lf 1008926169741606996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 61029808136231) (lf 720657309608706068) (lf 61029808136231) (lf 61029808136231)) (lf 3375481)) (node (node (lf 106113677893785) (lf 8265105209906579554348) (lf 106113677893785) (lf 106113677893785)) (node (lf 1441187619047604256) (lf 128649974825060) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1859795) (lf 747685503637438496) (lf 1859795) (lf 1859795)) (lf 98961684070411))))) (node (node (node (node (node (lf 155653) (lf 981883684142137396) (lf 155653) (lf 155653)) (node (lf 106113677861009) (lf 8634058105779951190060) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197744825) (lf 128650914381924) (lf 141300197744825) (lf 141300197744825)) (node (lf 2023543) (lf 8781397864592202580000) (lf 2023543) (lf 2023543))) (node (node (lf 95118293082253) (lf 9060679764) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 864791192066850870) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 1103475377931894816) (lf 16040714443) (lf 16040714443)) (lf 3326217)) (node (node (lf 29139004497941) (lf 963853888912982040) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124835161333678096) (lf 981890279936835648) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 696397) (lf 792721498568917000) (lf 696397) (lf 696397)) (lf 3350935)) (node (node (lf 120407060603027) (lf 85768752693276) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639157) (lf 119854821228628) (lf 12416639157) (lf 12416639157)) (node (lf 1630363545429098570) (lf 828755799856988180) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506553))) (node (node (node (lf 1204359) (lf 100064618659894) (lf 1204359) (lf 1204359)) (node (lf 3422904355) (lf 8043600170231632674868) (lf 3422904355) (lf 3422904355)) (node (lf 5033746499) (lf 134700912082952) (lf 5033746499) (lf 5033746499)) (node (lf 25233924214) (lf 909828290939273254) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187975) (lf 1144034160575987723) (lf 1187975) (lf 1187975)) (node (lf 1351106279510458404) (lf 100063075008566) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698602707) (lf 1103503965503078436) (lf 14698602707) (lf 14698602707)) (lf 3277079)) (node (node (lf 702645114753925252) (lf 8265105198911463276568) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11289650596080848748562) (lf 6711574604) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 123710025195727) (lf 5369282568) (lf 123710025195727) (lf 123710025195727)) (lf 3195211)) (node (node (lf 88521223348365) (lf 981870487385358364) (lf 88521223348365) (lf 88521223348365)) (node (lf 104466222563482) (lf 128650377510996) (lf 104466222563482) (lf 104466222563482)) (node (lf 1062978719843958954) (lf 6125039690877872898070) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 774702707851493400))) (node (node (node (lf 4630618117) (lf 119852807847943) (lf 4630618117) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 1053941275965358132) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663051) (lf 1103472078054785036) (lf 1663051) (lf 1663051)) (node (lf 141304358887647) (lf 12348686404) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 3288473613) (lf 702645111598841880) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488486540) (lf 100062404050998) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12618104422856248573974) (lf 134701986136112) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3227941)) (node (node (lf 118209782161559) (lf 1143997876692516888) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973740181) (lf 119854284357708) (lf 101716973740181) (lf 101716973740181)) (node (lf 9371950412022486253726) (lf 8781316788803793485836) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3244383)) (node (node (lf 6375858207) (lf 810742498980167724) (lf 6375858207) (lf 6375858207)) (node (lf 35738356211743) (lf 117655798071382) (lf 35738356211743) (lf 35738356211743)) (node (lf 69826438291503) (lf 747680006884605974) (lf 69826438291503) (lf 69826438291503)) (lf 810733704162213916))) (node (node (node (lf 1188959098322862084) (lf 117653516222471) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12282290339) (lf 981883681659109428) (lf 12282290339) (lf 12282290339)) (node (lf 5167996997) (lf 1103512760522489876) (lf 5167996997) (lf 5167996997)) (lf 3195139)) (node (node (lf 5570207763) (lf 810731503327019032) (lf 5570207763) (lf 5570207763)) (node (lf 12819243183) (lf 963875879145603136) (lf 12819243183) (lf 12819243183)) (node (lf 52232909905995) (lf 101165002031112) (lf 52232909905995) (lf 52232909905995)) (lf 3211569)) (node (node (lf 101715094462613) (lf 810733702887145500) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091763) (lf 128650377510988) (lf 105015777091763) (lf 105015777091763)) (node (lf 6913024035) (lf 5903633724897170210836) (lf 6913024035) (lf 6913024035)) (lf 3457387)) (node (node (lf 53330676293661) (lf 94566053675052) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325175) (lf 1144034160576069722) (lf 17114325175) (lf 17114325175)) (node (lf 974899) (lf 999881586957139990) (lf 974899) (lf 974899)) (lf 94563637493771)))) (node (node (node (node (lf 286731) (lf 98965107179572) (lf 286731) (lf 286731)) (node (lf 7084274890716363292816) (lf 8634085127377715462188) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 141300197695649) (lf 139646433427556) (lf 141300197695649) (lf 141300197695649)) (node (lf 8121147447) (lf 1071957877122252832) (lf 8121147447) (lf 8121147447))) (node (node (lf 774698310208405636) (lf 981902375571374166) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11611234467) (lf 1008906378532192310) (lf 11611234467) (lf 11611234467)) (node (lf 12396644407632502292496) (lf 1103492970118201376) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3260685)) (node (node (lf 46732801155093) (lf 1053925882802569240) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460911) (lf 1053947873035321408) (lf 12953460911) (lf 12953460911)) (node (lf 53332690034775) (lf 101166210138120) (lf 53332690034775) (lf 53332690034775)) (lf 3522881)) (node (node (lf 8043492070650799079562) (lf 1144000075715411996) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416639129) (lf 1053965465221333076) (lf 12416639129) (lf 12416639129)) (node (lf 131407546245347) (lf 101165002440724) (lf 131407546245347) (lf 131407546245347)) (lf 3416479))) (node (node (node (lf 1335435) (lf 105562176585792) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 8043645206227906461748) (lf 11476983971) (lf 11476983971)) (node (lf 124258908455107) (lf 134701985955848) (lf 124258908455107) (lf 124258908455107)) (node (lf 2105581) (lf 909818389160575014) (lf 2105581) (lf 2105581))) (node (node (lf 1302667) (lf 9060614244) (lf 1302667) (lf 1302667)) (node (lf 97318390292621) (lf 963870382661222454) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 134702523793446) (lf 14698569875) (lf 14698569875)) (lf 3522841)) (node (node (lf 810733705035423876) (lf 9371927857734559154200) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12148170899) (lf 8053751884) (lf 12148170899) (lf 12148170899)) (node (lf 140202833862863) (lf 5903624713299868942348) (lf 140202833862863) (lf 140202833862863)) (lf 3211601)) (node (node (lf 846763051944411276) (lf 8634085118581622439964) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581245) (lf 139646433362004) (lf 1581245) (lf 1581245)) (node (lf 1957999) (lf 720658408449245206) (lf 1957999) (lf 1957999)) (lf 83567984181255))) (node (node (node (lf 11074117765) (lf 6711508999) (lf 11074117765) (lf 11074117765)) (node (lf 12148121765) (lf 963869282075836468) (lf 12148121765) (lf 12148121765)) (node (lf 99740291233317385788735498) (lf 134702523580428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 140204310257855)) (node (node (lf 5435957257) (lf 9371648634557661675544) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 100063612026934) (lf 3288719403) (lf 3288719403)) (node (lf 16577650839) (lf 16443179076) (lf 16577650839) (lf 16577650839)) (lf 3227943)) (node (node (lf 7896026205551489900678) (lf 774704903452196892) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9002857885867424759972) (lf 123152148201548) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510223393) (lf 675616914483101708) (lf 6510223393) (lf 6510223393)) (lf 3514795)) (node (node (lf 14966595743) (lf 8043600165833586163756) (lf 14966595743) (lf 14966595743)) (node (lf 11732417495893667069982) (lf 1144031961552912470) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 140203773485231) (lf 792716002487304214) (lf 140203773485231) (lf 140203773485231)) (lf 85767544340487))) (node (node (node (lf 221195) (lf 119852807913483) (lf 221195) (lf 221195)) (node (lf 12416508069) (lf 8634085131775761973300) (lf 12416508069) (lf 12416508069)) (node (lf 5436448781) (lf 1103475377260806166) (lf 5436448781) (lf 5436448781)) (lf 3318163)) (node (node (lf 10403094675) (lf 819738701776470040) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 1053947873035190336) (lf 16040452267) (lf 16040452267)) (node (lf 120410684874907) (lf 999880487445102600) (lf 120410684874907) (lf 120410684874907)) (lf 3195187)) (node (node (lf 12416393367) (lf 819740900799725596) (lf 12416393367) (lf 12416393367)) (node (lf 135802505339063) (lf 139646433427532) (lf 135802505339063) (lf 135802505339063)) (node (lf 15772442787) (lf 675621312663830548) (lf 15772442787) (lf 15772442787)) (lf 3408241)) (node (node (lf 87046200935750735069642768) (lf 1008900880974118956) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 140200551833759) (lf 119854821408858) (lf 140200551833759) (lf 140200551833759)) (node (lf 2023669) (lf 828753601236353050) (lf 2023669) (lf 2023669)) (lf 94567060602924)))) (node (node (node (node (lf 548899) (lf 100060658843659) (lf 548899) (lf 548899)) (node (lf 8265006124671624741008) (lf 94566053871660) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9445602264933595545760) (lf 139646433427558) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7986798679) (lf 101166076264484) (lf 7986798679) (lf 7986798679))) (node (node (lf 647185) (lf 117656804851798) (lf 647185) (lf 647185)) (node (lf 15772016811) (lf 100063074943030) (lf 15772016811) (lf 15772016811)) (node (lf 1728595) (lf 1103473179177041956) (lf 1728595) (lf 1728595)) (lf 3244303)) (node (node (lf 86321931657363) (lf 963853888913047576) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953460881) (lf 105561170165824) (lf 12953460881) (lf 12953460881)) (node (lf 69825498701855) (lf 91264834125832) (lf 69825498701855) (lf 69825498701855)) (lf 3342661)) (node (node (lf 15944730714125) (lf 85768618541084) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526425) (lf 6845923412) (lf 12953526425) (lf 12953526425)) (node (lf 130307900137643) (lf 1071957876316946452) (lf 130307900137643) (lf 130307900137643)) (lf 3441023))) (node (node (node (lf 1597603) (lf 105558753935371) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 864790092555223092) (lf 1351717) (lf 1351717)) (node (lf 55531042021381) (lf 16442245128) (lf 55531042021381) (lf 55531042021381)) (node (lf 1941693) (lf 999890383050244134) (lf 1941693) (lf 1941693))) (node (node (lf 1433735) (lf 139646433263627) (lf 1433735) (lf 1433735)) (node (lf 130303739125901) (lf 981884781170737206) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531270608053633044) (lf 134701315129382) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3277083)) (node (node (lf 47830836387863) (lf 83570400722968) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466531) (lf 117654589980748) (lf 1466531) (lf 1466531)) (node (lf 122610245099679) (lf 6493920523659648335884) (lf 122610245099679) (lf 122610245099679)) (lf 3342673)) (node (node (lf 2214846487) (lf 85769423978524) (lf 2214846487) (lf 2214846487)) (node (lf 12953559221) (lf 981902374027870294) (lf 12953559221) (lf 12953559221)) (node (lf 62129856897103) (lf 8781370837496880168982) (lf 62129856897103) (lf 62129856897103)) (lf 963853892201398296))) (node (node (node (lf 73735) (lf 6845726731) (lf 73735) (lf 73735)) (node (lf 810742502000967812) (lf 98962892292148) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 129207314768067) (lf 1103469879568367636) (lf 129207314768067) (lf 129207314768067)) (lf 1153061708849987774)) (node (node (lf 10805715085) (lf 774702704428941336) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 1144014369366933558) (lf 3154468903) (lf 3154468903)) (node (lf 15101255833) (lf 134705074077790) (lf 15101255833) (lf 15101255833)) (lf 3162411)) (node (node (lf 13745439023113) (lf 8633850931400998748188) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857885867424645268) (lf 1144037459110920268) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 17248821409) (lf 8781325796003048243212) (lf 17248821409) (lf 17248821409)) (lf 3457381)) (node (node (lf 12819095703) (lf 8043645201829859950636) (lf 12819095703) (lf 12819095703)) (node (lf 12953575599) (lf 8634085152666482901082) (lf 12953575599) (lf 12953575599)) (node (lf 1144045712696787118) (lf 101165136740374) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 963856091224653852))) (node (node (node (lf 1269899) (lf 9060515924) (lf 1269899) (lf 1269899)) (node (lf 1515687) (lf 1144013269855141940) (lf 1515687) (lf 1515687)) (node (lf 6376005711) (lf 1103503964563554326) (lf 6376005711) (lf 6376005711)) (lf 3514795)) (node (node (lf 12013723795) (lf 864774696439644184) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 8043744292016778559552) (lf 1450033) (lf 1450033)) (node (lf 120410617757850) (lf 765694402843820040) (lf 120410617757850) (lf 120410617757850)) (lf 3473717)) (node (node (lf 12416458905) (lf 864776895999770652) (lf 12416458905) (lf 12416458905)) (node (lf 135802505322663) (lf 117654589980756) (lf 135802505322663) (lf 135802505322663)) (node (lf 1603336999258325028) (lf 6493974571253223391252) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391859)) (node (node (lf 106113677910173) (lf 94565516869676) (lf 106113677910173) (lf 106113677910173)) (node (lf 175926223028272) (lf 123153356292192) (lf 175926223028272) (lf 175926223028272)) (node (lf 2023651) (lf 6125057710773940551712) (lf 2023651) (lf 2023651)) (lf 98961147199499)))) (node (node (node (node (lf 1204357) (lf 981884783385329718) (lf 1204357) (lf 1204357)) (node (lf 3422855203) (lf 1144008871808729132) (lf 3422855203) (lf 3422855203)) (node (lf 1597507) (lf 139646433427568) (lf 1597507) (lf 1597507)) (node (lf 17114783927) (lf 828759099599880230) (lf 17114783927) (lf 17114783927))) (node (node (lf 647199) (lf 119856096378970) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 1008906378532257846) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 1103486373316771876) (lf 6107619411) (lf 6107619411)) (lf 3195157)) (node (node (lf 99516339658901) (lf 83570400591896) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187619) (lf 1144019866925072448) (lf 3557187619) (lf 3557187619)) (node (lf 105784551419033653416149022) (lf 12348686344) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260743)) (node (node (lf 10477894764999764770828) (lf 85769960718364) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12819259547) (lf 139646433263700) (lf 12819259547) (lf 12819259547)) (node (lf 129207851638955) (lf 7453178242589612261398) (lf 129207851638955) (lf 129207851638955)) (lf 9060384779))) (node (node (node (lf 2483101701) (lf 5637767175) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 981883680853688372) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027664488512300269574) (lf 134706147213320) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1720444884563640414) (lf 104465953325118) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1695919) (lf 139646433427467) (lf 1695919) (lf 1695919)) (node (lf 130303739076749) (lf 9371927874227233570870) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232641372183) (lf 134702523826218) (lf 52232641372183) (lf 52232641372183)) (lf 3244321)) (node (node (lf 84023517438318590189256710) (lf 1143997876692369432) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 169328347856932) (lf 1008926169741606988) (lf 169328347856932) (lf 169328347856932)) (node (lf 8265145767599913156766) (lf 666609715362562060) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3490133)) (node (node (lf 4228112411) (lf 1053928082765594652) (lf 4228112411) (lf 4228112411)) (node (lf 12685058205) (lf 9371954913417183887446) (lf 12685058205) (lf 12685058205)) (node (lf 61030076833839) (lf 738672807629848598) (lf 61030076833839) (lf 61030076833839)) (lf 83571944325144))) (node (node (node (lf 1237127) (lf 9060679756) (lf 1237127) (lf 1237127)) (node (lf 10846928735012479320070) (lf 1144013269855010868) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634058124478159274122) (lf 134702523645972) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 17248821441)) (node (node (lf 1204243) (lf 810731500911099928) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 105559961993280) (lf 7449468967) (lf 7449468967)) (node (lf 6376087635) (lf 666609712007053320) (lf 6376087635) (lf 6376087635)) (lf 3391789)) (node (node (lf 1261021641035644936) (lf 8264952078723155656732) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11437512784544503578662) (lf 139646433263692) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7181475939) (lf 101164465553420) (lf 7181475939) (lf 7181475939)) (lf 3457383)) (node (node (lf 35736342749209) (lf 963864884029259820) (lf 35736342749209) (lf 35736342749209)) (node (lf 140200686117039) (lf 119853613351002) (lf 140200686117039) (lf 140200686117039)) (node (lf 202317723713616) (lf 909809593067536406) (lf 202317723713616) (lf 202317723713616)) (lf 94567060308012))) (node (node (node (lf 42334217805837) (lf 128651921014868) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515697) (lf 864791189114060854) (lf 1515697) (lf 1515697)) (node (lf 6375989319) (lf 1103478676064174106) (lf 6375989319) (lf 6375989319)) (lf 3211529)) (node (node (lf 1220629) (lf 864774698855563288) (lf 1220629) (lf 1220629)) (node (lf 62126769446957) (lf 981890278594658368) (lf 62126769446957) (lf 62126769446957)) (node (lf 745501) (lf 82468069883912) (lf 745501) (lf 745501)) (lf 3522871)) (node (node (lf 10404368998033136959498) (lf 85767544733724) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9076626847213796245654) (lf 119853479051348) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 13208400242012121219142) (lf 828752501322055700) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408249)) (node (node (lf 123705863938201) (lf 8634040091381441675308) (lf 123705863938201) (lf 123705863938201)) (node (lf 175926222913568) (lf 7517028452) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859763) (lf 747685503771656224) (lf 1859763) (lf 1859763)) (lf 98965375320116))))) (node (node (node (node (node (lf 286725) (lf 98965107015732) (lf 286725) (lf 286725)) (node (lf 123705863905425) (lf 981879284283686956) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691323553) (lf 1144042956669141092) (lf 106115691323553) (lf 106115691323553)) (node (lf 8523817079) (lf 855785095008075808) (lf 8523817079) (lf 8523817079))) (node (node (lf 95118293049477) (lf 8053751819) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994736874783047434250) (lf 100061195894838) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040845519) (lf 1103478676466827296) (lf 16040845519) (lf 16040845519)) (lf 3178765)) (node (node (lf 46731190542357) (lf 981868287690899480) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124835161333661712) (lf 9371927879724791709760) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 696349) (lf 101165807435784) (lf 696349) (lf 696349)) (lf 3408193)) (node (node (lf 14698127515) (lf 1053928081825824796) (lf 14698127515) (lf 14698127515)) (node (lf 101717107974297) (lf 1144034160575987796) (lf 101717107974297) (lf 101717107974297)) (node (lf 1630363545429098538) (lf 828759098391920660) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3539321))) (node (node (node (lf 1335431) (lf 1053942377423388726) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 9371765743541136310324) (lf 11476967587) (lf 11476967587)) (node (lf 5570650179) (lf 134701180551176) (lf 5570650179) (lf 5570650179)) (node (lf 25233924214) (lf 101166210482214) (lf 25233924214) (lf 25233924214))) (node (node (lf 1302673) (lf 123152013983755) (lf 1302673) (lf 1302673)) (node (lf 1351106279510458380) (lf 1144014369366638646) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14430134467) (lf 1103512761596231716) (lf 14430134467) (lf 14430134467)) (lf 3293463)) (node (node (lf 810733705035423890) (lf 9371909843336049639448) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12282405043) (lf 6845792332) (lf 12282405043) (lf 12282405043)) (node (lf 140202833862875) (lf 1071967769371164680) (lf 140202833862875) (lf 140202833862875)) (lf 3244363)) (node (node (lf 103914654638221) (lf 981870488190664732) (lf 103914654638221) (lf 103914654638221)) (node (lf 104466222497946) (lf 128650914381908) (lf 104466222497946) (lf 104466222497946)) (node (lf 1071985919098699946) (lf 6493974572352735019030) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 810731504870522904))) (node (node (node (lf 2483200005) (lf 119852807847947) (lf 2483200005) (lf 2483200005)) (node (lf 10773348927598900822020) (lf 98963563315252) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99739700883462732043010058) (lf 1103473177566429196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 141304358887615) (lf 111063023091786) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 5435957261) (lf 8633778871607937433624) (lf 5435957261) (lf 5435957261)) (node (lf 8707709974640019669132) (lf 100063075139638) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134423) (lf 134701986218032) (lf 14430134423) (lf 14430134423)) (lf 3309861)) (node (node (lf 6715326495144419672198) (lf 6641602571436743295004) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 99517816152213) (lf 119854821228620) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843297) (lf 6051207673089068548108) (lf 1843297) (lf 1843297)) (lf 3277151)) (node (node (lf 10805829787) (lf 9371756731943835041836) (lf 10805829787) (lf 10805829787)) (node (lf 69823350956087) (lf 1144031961552830550) (lf 69823350956087) (lf 69823350956087)) (node (lf 110621361578709332567638062) (lf 8191102048734865047574) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 819740903148535836))) (node (node (node (lf 1188963496839159814) (lf 117656804573268) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12282355879) (lf 8634058110177997701172) (lf 12282355879) (lf 12282355879)) (node (lf 42336231399437) (lf 1103469879702585366) (lf 42336231399437) (lf 42336231399437)) (lf 3227907)) (node (node (lf 1812127763) (lf 810731503863889944) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 981890277923520576) (lf 16040468655) (lf 16040468655)) (node (lf 52232909840411) (lf 855765297221763080) (lf 52232909840411) (lf 52232909840411)) (lf 3244337)) (node (node (lf 10268893333) (lf 9371756723147742019612) (lf 10268893333) (lf 10268893333)) (node (lf 101717107957911) (lf 128650914381900) (lf 101717107957911) (lf 101717107957911)) (node (lf 7181459523) (lf 6124994653782087483412) (lf 7181459523) (lf 7181459523)) (lf 3285391)) (node (node (lf 35736342700049) (lf 1144008871808434220) (lf 35736342700049) (lf 35736342700049)) (node (lf 17114325167) (lf 119854284456026) (lf 17114325167) (lf 17114325167)) (node (lf 811059) (lf 909809593470238742) (lf 811059) (lf 811059)) (lf 963864887317676076)))) (node (node (node (node (lf 548875) (lf 1144013269854748683) (lf 548875) (lf 548875)) (node (lf 8264866511433774596240) (lf 1008900882584829996) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 141300197630113) (lf 128650914381926) (lf 141300197630113) (lf 141300197630113)) (node (lf 8523800679) (lf 1071944679626932256) (lf 8523800679) (lf 8523800679))) (node (node (lf 774704907479523466) (lf 117656804687958) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 129204227498147) (lf 100062269636662) (lf 129204227498147) (lf 129204227498147)) (node (lf 12396716465226540220432) (lf 134700912476192) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3326221)) (node (node (lf 46732801187861) (lf 83570400526360) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460909) (lf 105560633278528) (lf 12953460909) (lf 12953460909)) (node (lf 69825498701915) (lf 91264028819464) (lf 69825498701915) (lf 69825498701915)) (lf 3547567)) (node (node (lf 1286173) (lf 963856087936303132) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 123152819290196) (lf 12953526453) (lf 12953526453)) (node (lf 131407546245323) (lf 909828289731313684) (lf 131407546245323) (lf 131407546245323)) (lf 3359103))) (node (node (node (lf 1597579) (lf 105558217064459) (lf 1597579) (lf 1597579)) (node (lf 12013887651) (lf 864790091213045812) (lf 12013887651) (lf 12013887651)) (node (lf 55530505150531) (lf 16443179016) (lf 55530505150531) (lf 55530505150531)) (node (lf 2105533) (lf 91264834388006) (lf 2105533) (lf 2105533))) (node (node (lf 1433739) (lf 7517011979) (lf 1433739) (lf 1433739)) (node (lf 95119232770189) (lf 9371909859828724056118) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933445) (lf 1103486373450989606) (lf 5704933445) (lf 5704933445)) (lf 3162395)) (node (node (lf 1237015) (lf 9371954879332323426328) (lf 1237015) (lf 1237015)) (node (lf 1499315) (lf 139646433132620) (lf 1499315) (lf 1499315)) (node (lf 140202833862815) (lf 6051198665889813790732) (lf 140202833862815) (lf 140202833862815)) (lf 3244369)) (node (node (lf 846764701413179532) (lf 1008892085954936860) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1548469) (lf 139646433427540) (lf 1548469) (lf 1548469)) (node (lf 62129856929895) (lf 7453205264187376533526) (lf 62129856929895) (lf 62129856929895)) (lf 83571944030232))) (node (node (node (lf 11074183301) (lf 9060515916) (lf 11074183301) (lf 11074183301)) (node (lf 11611185285) (lf 981883680853753908) (lf 11611185285) (lf 11611185285)) (node (lf 120410416439491) (lf 1103486371706159116) (lf 120410416439491) (lf 120410416439491)) (lf 140203773386943)) (node (node (lf 3288604689) (lf 6641602569237720039448) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 1144014369366786102) (lf 3288719399) (lf 3288719399)) (node (lf 135804653068439) (lf 16443179078) (lf 135804653068439) (lf 135804653068439)) (lf 3260711)) (node (node (lf 7896026205551422750854) (lf 8043555121041219354652) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9002857885867424759956) (lf 1053965465221333068) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 17248821471) (lf 675616914617319436) (lf 17248821471) (lf 17248821471)) (lf 3375461)) (node (node (lf 10671579287) (lf 8264961094718503436332) (lf 10671579287) (lf 10671579287)) (node (lf 11732696719620923834398) (lf 1144031961552978006) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 139654017663182) (lf 792716003158392854) (lf 139654017663182) (lf 139654017663182)) (lf 85770967351324))) (node (node (node (lf 352267) (lf 123154362794068) (lf 352267) (lf 352267)) (node (lf 1368229) (lf 1008905280094470196) (lf 1368229) (lf 1368229)) (node (lf 1695823) (lf 1103478675795738646) (lf 1695823) (lf 1695823)) (lf 3326211)) (node (node (lf 12013707411) (lf 819738701910687768) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 105560633147456) (lf 12819226791) (lf 12819226791)) (node (lf 122060489244874) (lf 1071938082556772360) (lf 122060489244874) (lf 122060489244874)) (lf 3375413)) (node (node (lf 101715631349909) (lf 819740901605031964) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107859607) (lf 981902372551442516) (lf 101717107859607) (lf 101717107859607)) (node (lf 195719848542276) (lf 675621313334919188) (lf 195719848542276) (lf 195719848542276)) (lf 3457393)) (node (node (lf 87046201075363972919820304) (lf 94564711563308) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9371810785588483047582) (lf 1144034160576168026) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 2007267) (lf 747682205236772890) (lf 2007267) (lf 2007267)) (lf 94567060668460)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618512438) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8265006124671490523280) (lf 1053936878321745964) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 9445602264933595480224) (lf 128650914431082) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7986798647) (lf 999900283352629284) (lf 7986798647) (lf 7986798647))) (node (node (lf 385035) (lf 1144031962157006934) (lf 385035) (lf 385035)) (node (lf 15771984035) (lf 100063611813942) (lf 15771984035) (lf 15771984035)) (node (lf 5839167571) (lf 1103475378200330276) (lf 5839167571) (lf 5839167571)) (lf 3260687)) (node (node (lf 99516071190675) (lf 83569595285528) (lf 99516071190675) (lf 99516071190675)) (node (lf 864788446912544912) (lf 1053947873974894656) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909938767) (lf 999890383049900040) (lf 52232909938767) (lf 52232909938767)) (lf 3162439)) (node (node (lf 18143888187405) (lf 85768752758812) (lf 18143888187405) (lf 18143888187405)) (node (lf 864792845495992472) (lf 128649974808660) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 131407411962059) (lf 6125012669280108625942) (lf 131407411962059) (lf 131407411962059)) (lf 3473791))) (node (node (node (lf 7158066364012550996100) (lf 963875882433953856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140078338083) (lf 9371810779537410097204) (lf 29140078338083) (lf 29140078338083)) (node (lf 11953868503918561476612) (lf 134703730999304) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 140753864851644) (lf 101166881570864) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 1695879) (lf 139647037456486) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 8634058111277509328950) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 1103503965637296166) (lf 1761367) (lf 1761367)) (lf 3326235)) (node (node (lf 47832447000599) (lf 83570937593880) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466515) (lf 1053959967663112268) (lf 1466515) (lf 1466515)) (node (lf 140202699579599) (lf 828743704692031500) (lf 140202699579599) (lf 140202699579599)) (lf 3277139)) (node (node (lf 4228128799) (lf 1053928081826037788) (lf 4228128799) (lf 4228128799)) (node (lf 12953559213) (lf 981902374564741206) (lf 12953559213) (lf 12953559213)) (node (lf 62129856897071) (lf 6125057705276382412822) (lf 62129856897071) (lf 62129856897071)) (lf 83569594793991))) (node (node (node (lf 188423) (lf 128651921014860) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 1053941275965423668) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 1103472078591655956) (lf 981897982089117834) (lf 981897982089117834)) (lf 1153061708313116862)) (node (node (lf 11879456909) (lf 774702705502683160) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 105558754033728) (lf 4228243499) (lf 4228243499)) (node (lf 1843353) (lf 134706147819630) (lf 1843353) (lf 1843353)) (lf 3195179)) (node (node (lf 18143619768329) (lf 774704905868115996) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499191) (lf 6845923404) (lf 1499191) (lf 1499191)) (node (lf 140752589668512) (lf 828753600296828940) (lf 140752589668512) (lf 140752589668512)) (lf 3539301)) (node (node (lf 14966579351) (lf 8633941012189639344172) (lf 14966579351) (lf 14966579351)) (node (lf 12953575583) (lf 1008926170815397978) (lf 12953575583) (lf 12953575583)) (node (lf 139654017433774) (lf 999900282413105174) (lf 139654017433774) (lf 139654017433774)) (lf 1053928081825431563))) (node (node (node (lf 1400971) (lf 6711574539) (lf 1400971) (lf 1400971)) (node (lf 12416589989) (lf 1053941276368257076) (lf 12416589989) (lf 12416589989)) (node (lf 7449747535) (lf 1103512760656707606) (lf 7449747535) (lf 7449747535)) (lf 3547567)) (node (node (lf 14161207443) (lf 864774696976515096) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622125) (lf 963875880219361344) (lf 35737416622125) (lf 35737416622125)) (node (lf 794715) (lf 792716001010696200) (lf 794715) (lf 794715)) (lf 3522869)) (node (node (lf 1269787) (lf 8043645193033766928412) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 1053959967663112276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 195719848296484) (lf 828750302298767380) (lf 195719848296484) (lf 195719848296484)) (lf 3539315)) (node (node (lf 123705863954589) (lf 94566053740588) (lf 123705863954589) (lf 123705863954589)) (node (lf 175926223028256) (lf 1144037459111051360) (lf 175926223028256) (lf 175926223028256)) (node (lf 2023635) (lf 6494001599448057430048) (lf 2023635) (lf 2023635)) (lf 98965375254580)))) (node (node (node (node (lf 1335429) (lf 981884780365135883) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 1144008871808794668) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 134699569741832) (lf 4765294659) (lf 4765294659)) (node (lf 16577650871) (lf 855785095410728998) (lf 16577650871) (lf 16577650871))) (node (node (lf 647215) (lf 119855827959898) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 100062269702198) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151171) (lf 134701180813348) (lf 5839151171) (lf 5839151171)) (lf 3277077)) (node (node (lf 99516071190661) (lf 83570937462808) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557187603) (lf 117653516222540) (lf 3557187603) (lf 3557187603)) (node (lf 105785658228184424664121374) (lf 122058139484168) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3293511)) (node (node (lf 88521223397525) (lf 1144000075715477532) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819194011) (lf 128649974825044) (lf 12819194011) (lf 12819194011)) (node (lf 1071986469458690250) (lf 693636811356061718) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 117656804573195))) (node (node (node (lf 4630585349) (lf 9060384844) (lf 4630585349) (lf 4630585349)) (node (lf 55528357404677) (lf 1008905279020564532) (lf 55528357404677) (lf 55528357404677)) (node (lf 12027736546106338197510) (lf 1103463281961631756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1720444884563640382) (lf 999903583229689918) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7600842271574581133446) (lf 6346382606463792283672) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 6936768500368374268044) (lf 8634085132875273601078) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12618104422856248672326) (lf 134702523875376) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3277089)) (node (node (lf 84023517546408279848181766) (lf 1053925883742339096) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 169328347856916) (lf 119853479051340) (lf 169328347856916) (lf 169328347856916)) (node (lf 9371954918371161194654) (lf 7453151215494289850380) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3359063)) (node (node (lf 6375596059) (lf 85769960947740) (lf 6375596059) (lf 6375596059)) (node (lf 12684992669) (lf 117654590095446) (lf 12684992669) (lf 12684992669)) (node (lf 69826438324303) (lf 6494001593950499291158) (lf 69826438324303) (lf 69826438324303)) (lf 83571944390680))) (node (node (node (lf 1368199) (lf 8053686283) (lf 1368199) (lf 1368199)) (node (lf 10847144907794593103878) (lf 8043744285419708792884) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921925) (lf 1103486372243030036) (lf 44535388921925) (lf 44535388921925)) (lf 141304291655872)) (node (node (lf 1543675923) (lf 810731501447970840) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 1053947873035124800) (lf 7449600047) (lf 7449600047)) (node (lf 6376087627) (lf 720657306387382280) (lf 6376087627) (lf 6376087627)) (lf 3440941)) (node (node (lf 1261025489527685128) (lf 810733701544968220) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11437512784544503578646) (lf 128649974825036) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6778806307) (lf 909828289194442764) (lf 6778806307) (lf 6778806307)) (lf 3359083)) (node (node (lf 53330676293663) (lf 981879282807177260) (lf 53330676293663) (lf 53330676293663)) (node (lf 140200686117023) (lf 1053962166686482522) (lf 140200686117023) (lf 140200686117023)) (node (lf 202317723713584) (lf 82468741349398) (lf 202317723713584) (lf 202317723713584)) (lf 94563100622859))) (node (node (node (lf 80999653353768227677749252) (lf 128649974677515) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101166882275492) (lf 864791189650931766) (lf 101166882275492) (lf 101166882275492)) (node (lf 7449731143) (lf 134702523695130) (lf 7449731143) (lf 7449731143)) (lf 3227913)) (node (node (lf 15944596496403) (lf 864774699392434200) (lf 15944596496403) (lf 15944596496403)) (node (lf 62126769446929) (lf 981890278728876096) (lf 62126769446929) (lf 62126769446929)) (node (lf 794709) (lf 82468740972552) (lf 794709) (lf 794709)) (lf 3162431)) (node (node (lf 10671595675) (lf 981870486714155036) (lf 10671595675) (lf 10671595675)) (node (lf 9076653869361651826838) (lf 119853613269076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13208400242012121219110) (lf 828753600833699860) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424633)) (node (node (lf 106113677893777) (lf 8265123224305089069100) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691421881) (lf 8053899364) (lf 106115691421881) (lf 106115691421881)) (node (lf 1728691) (lf 7453232291282698944544) (lf 1728691) (lf 1728691)) (lf 963869285364187188))))) (node (node (node (node (node (lf 548869) (lf 98962757812235) (lf 548869) (lf 548869)) (node (lf 123708011454617) (lf 981879284820557868) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744801) (lf 8053981284) (lf 141300197744801) (lf 141300197744801)) (node (lf 8121147495) (lf 101165807747104) (lf 8121147495) (lf 8121147495))) (node (node (lf 6346382602072256233604) (lf 139647037456468) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745468587) (lf 963870381587398710) (lf 11745468587) (lf 11745468587)) (node (lf 130856783569098) (lf 134702523744288) (lf 130856783569098) (lf 130856783569098)) (lf 3195149)) (node (node (lf 29138736029701) (lf 83569595219992) (lf 29138736029701) (lf 29138736029701)) (node (lf 11879702701) (lf 9371954901322555981888) (lf 11879702701) (lf 11879702701)) (node (lf 630813) (lf 87966299193352) (lf 630813) (lf 630813)) (lf 3440961)) (node (node (lf 14698143899) (lf 85769423781916) (lf 14698143899) (lf 14698143899)) (node (lf 12953526455) (lf 123152013983828) (lf 12953526455) (lf 12953526455)) (node (lf 1630363545428901930) (lf 855785094202769428) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3187075))) (node (node (node (lf 1597575) (lf 100064618741814) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 864790089602433076) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 134701314785288) (lf 14161633475) (lf 14161633475)) (node (lf 3080313) (lf 999900283486847014) (lf 3080313) (lf 3080313))) (node (node (lf 1433745) (lf 9060532324) (lf 1433745) (lf 1433745)) (node (lf 1351104630041640972) (lf 8265105215404137693238) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14430134419) (lf 1103475378334548006) (lf 14430134419) (lf 14430134419)) (lf 3326231)) (node (node (lf 810731505810817156) (lf 8265123213309972791320) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1482931) (lf 128649974677580) (lf 1482931) (lf 1482931)) (node (lf 123710025195679) (lf 5534689831825006821388) (lf 123710025195679) (lf 123710025195679)) (lf 3342667)) (node (node (lf 846764701413228692) (lf 1008892085149630492) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 103366039781530) (lf 1144042956669141076) (lf 103366039781530) (lf 103366039781530)) (node (lf 15906726061) (lf 828750302432985110) (lf 15906726061) (lf 15906726061)) (lf 810731505138958360))) (node (node (node (lf 4630814725) (lf 123154362794060) (lf 4630814725) (lf 4630814725)) (node (lf 11611185315) (lf 98964100186164) (lf 11611185315) (lf 11611185315)) (node (lf 99740291179273090748661770) (lf 1103475376589717516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140204310388959) (lf 122058139484240) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2214731785) (lf 702645112269930520) (lf 2214731785) (lf 2214731785)) (node (lf 8707709976289488437388) (lf 100063612010550) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16577716439) (lf 1103503966308384816) (lf 16577716439) (lf 16577716439)) (lf 3162407)) (node (node (lf 7895918115861830975622) (lf 6715389547731715719196) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447573) (lf 1144034160575987788) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510338081) (lf 6124994649384040972300) (lf 6510338081) (lf 6510338081)) (lf 3318163)) (node (node (lf 10805829783) (lf 819749695282135084) (lf 10805829783) (lf 10805829783)) (node (lf 69823216672815) (lf 9371999949413457674326) (lf 69823216672815) (lf 69823216672815)) (node (lf 110621361574202983892762670) (lf 765694404723032086) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 85770967285788))) (node (node (node (lf 1138699) (lf 117653516222475) (lf 1138699) (lf 1138699)) (node (lf 819750800901554310) (lf 981883682330198068) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436448837) (lf 1103472078725873686) (lf 5436448837) (lf 5436448837)) (lf 3260675)) (node (node (lf 3422740499) (lf 9371756720948718764056) (lf 3422740499) (lf 3422740499)) (node (lf 11745452199) (lf 105559827841088) (lf 11745452199) (lf 11745452199)) (node (lf 122610245066955) (lf 81368558239752) (lf 122610245066955) (lf 122610245066955)) (lf 3309873)) (node (node (lf 101715631349911) (lf 819740899189112860) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091751) (lf 1144042956669141068) (lf 105015777091751) (lf 105015777091751)) (node (lf 7181459491) (lf 6493929535256949604372) (lf 7181459491) (lf 7181459491)) (lf 3309935)) (node (node (lf 53330676293657) (lf 963864884029325356) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325151) (lf 1144034160576086106) (lf 17114325151) (lf 17114325151)) (node (lf 679987) (lf 999881586957221910) (lf 679987) (lf 679987)) (lf 94564711235595)))) (node (node (node (node (lf 286739) (lf 100060658843655) (lf 286739) (lf 286739)) (node (lf 8265006124671624773784) (lf 9371954890327439704108) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 7121298999747529801888) (lf 1144042956669141094) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8523800663) (lf 828753601907441700) (lf 8523800663) (lf 8523800663))) (node (node (lf 139271) (lf 117656804704342) (lf 139271) (lf 139271)) (node (lf 15772000427) (lf 100062403854390) (lf 15772000427) (lf 15772000427)) (node (lf 12396716473473078771728) (lf 1103503965234642976) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3162383)) (node (node (lf 83418980732527781374738436) (lf 83570937397272) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686289) (lf 105561170149440) (lf 11879686289) (lf 11879686289)) (node (lf 69825498701911) (lf 91264163037192) (lf 69825498701911) (lf 69825498701911)) (lf 3178821)) (node (node (lf 18143888236565) (lf 981870486714220572) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288703129) (lf 123153356161108) (lf 106115288703129) (lf 106115288703129)) (node (lf 131407546245291) (lf 101165002522644) (lf 131407546245291) (lf 131407546245291)) (lf 3383707))) (node (node (node (lf 1335443) (lf 105558753935367) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 864790091347263540) (lf 15235113123) (lf 15235113123)) (node (lf 55531042021443) (lf 134702925594632) (lf 55531042021443) (lf 55531042021443)) (node (lf 2007277) (lf 999890383050162214) (lf 2007277) (lf 2007277))) (node (node (lf 1695883) (lf 9060679780) (lf 1695883) (lf 1695883)) (node (lf 130303739125925) (lf 8265123229802647207990) (lf 130303739125925) (lf 130303739125925)) (node (lf 5704933397) (lf 134701315031078) (lf 5704933397) (lf 5704933397)) (lf 3195163)) (node (node (lf 47830433718291) (lf 83569729634328) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282388643) (lf 981902372551442508) (lf 12282388643) (lf 12282388643)) (node (lf 122610245099727) (lf 6124985642184786214924) (lf 122610245099727) (lf 122610245099727)) (lf 3260753)) (node (node (lf 1302559) (lf 85768752889884) (lf 1302559) (lf 1302559)) (node (lf 1548461) (lf 8265123247394833252438) (lf 1548461) (lf 1548461)) (node (lf 69826572574827) (lf 720658409120333846) (lf 69826572574827) (lf 69826572574827)) (lf 83571944095768))) (node (node (node (lf 90169886736517) (lf 6711509003) (lf 90169886736517) (lf 90169886736517)) (node (lf 12148056197) (lf 1008905279020630068) (lf 12148056197) (lf 12148056197)) (node (lf 129206509461699) (lf 134699570298892) (lf 129206509461699) (lf 129206509461699)) (lf 1153061708850118878)) (node (node (lf 5436088337) (lf 7084324427007554584600) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 9371999931821271629878) (lf 4228259887) (lf 4228259887)) (node (lf 1108007568553951382) (lf 134703731900490) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3309863)) (node (node (lf 1253401) (lf 8264916049926136627228) (lf 1253401) (lf 1253401)) (node (lf 9002839869819446395028) (lf 123152819290188) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101321377) (lf 7453160222693544607756) (lf 15101321377) (lf 15101321377)) (lf 3391845)) (node (node (lf 12819095707) (lf 9371765739143089799212) (lf 12819095707) (lf 12819095707)) (node (lf 11732696719070564040734) (lf 1008926170010091610) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 139654017663150) (lf 855785094336987158) (lf 139654017663150) (lf 139654017663150)) (lf 85767544340491))) (node (node (node (lf 614411) (lf 123151745449995) (lf 614411) (lf 614411)) (node (lf 12416589991) (lf 1008905280631341108) (lf 12416589991) (lf 12416589991)) (node (lf 5436465227) (lf 134702523662358) (lf 5436465227) (lf 5436465227)) (lf 3449251)) (node (node (lf 14161191059) (lf 819738702581776408) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 105561170018368) (lf 16040452263) (lf 16040452263)) (node (lf 122060489244826) (lf 720658405899026440) (lf 122060489244826) (lf 122060489244826)) (lf 3391797)) (node (node (lf 10805780629) (lf 819740902141902876) (lf 10805780629) (lf 10805780629)) (node (lf 105015642841239) (lf 1008923970718318676) (lf 105015642841239) (lf 105015642841239)) (node (lf 195719848542244) (lf 828747003763834900) (lf 195719848542244) (lf 195719848542244)) (lf 3482023)) (node (node (lf 87046201075363972919787536) (lf 94564845781036) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1581121) (lf 1144034160576233562) (lf 1581121) (lf 1581121)) (node (lf 2007251) (lf 8191102050933888303130) (lf 2007251) (lf 2007251)) (lf 819754097288069172)))) (node (node (node (node (lf 1106053) (lf 100061195714571) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 9371999926323713490988) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933327044768) (lf 1144042956669190250) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7986667575) (lf 1071957877390688292) (lf 7986667575) (lf 7986667575))) (node (node (lf 385031) (lf 119853479051271) (lf 385031) (lf 385031)) (node (lf 8633859947400709554314) (lf 963870381587464246) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107603027) (lf 1103478676735262756) (lf 6107603027) (lf 6107603027)) (lf 3293455)) (node (node (lf 99516339626131) (lf 83569729503256) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 9371999937318829768768) (lf 1466419) (lf 1466419)) (node (lf 69825364451415) (lf 104465953177608) (lf 69825364451415) (lf 69825364451415)) (lf 3211591)) (node (node (lf 2214830101) (lf 1053928081825890332) (lf 2214830101) (lf 2214830101)) (node (lf 12819341483) (lf 7517012052) (lf 12819341483) (lf 12819341483)) (node (lf 131407411962027) (lf 7010456384819777716246) (lf 131407411962027) (lf 131407411962027)) (lf 3506559))) (node (node (node (lf 872488965) (lf 105561169854471) (lf 872488965) (lf 872488965)) (node (lf 55528357404707) (lf 98961684267060) (lf 55528357404707) (lf 55528357404707)) (node (lf 56630687883331) (lf 16442327048) (lf 56630687883331) (lf 56630687883331)) (node (lf 2089087) (lf 999900284157935664) (lf 2089087) (lf 2089087))) (node (node (lf 1433759) (lf 128650377510923) (lf 1433759) (lf 1433759)) (node (lf 130304007577741) (lf 981884781841825846) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641470535) (lf 1103512761730449446) (lf 52232641470535) (lf 52232641470535)) (lf 3391773)) (node (node (lf 47832447049751) (lf 1143997876692353048) (lf 47832447049751) (lf 47832447049751)) (node (lf 1482805) (lf 117655261069388) (lf 1482805) (lf 1482805)) (node (lf 140202699579551) (lf 7010429357724455305228) (lf 140202699579551) (lf 140202699579551)) (lf 3342675)) (node (node (lf 6375612447) (lf 85769960865820) (lf 6375612447) (lf 6375612447)) (node (lf 12953559197) (lf 1008923971792142422) (lf 12953559197) (lf 12953559197)) (node (lf 69826438324327) (lf 828752501456273430) (lf 69826438324327) (lf 69826438324327)) (lf 83571944226840))) (node (node (node (lf 319495) (lf 128649974611979) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 98963563380788) (lf 56628540137507) (lf 56628540137507)) (node (lf 1053955576127045770) (lf 1103473178103300116) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 17249067233)) (node (node (lf 11879587985) (lf 774702706844860440) (lf 11879587985) (lf 11879587985)) (node (lf 7449468971) (lf 981890277923455040) (lf 7449468971) (lf 7449468971)) (node (lf 15034138776) (lf 1103512763341062206) (lf 15034138776) (lf 15034138776)) (lf 3244331)) (node (node (lf 18143619751945) (lf 810733699934355484) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638307581975) (lf 128649974808652) (lf 34638307581975) (lf 34638307581975)) (node (lf 1859683) (lf 747674508655378444) (lf 1859683) (lf 1859683)) (lf 3359079)) (node (node (lf 14966841503) (lf 9371810775139363586092) (lf 14966841503) (lf 14966841503)) (node (lf 17114341567) (lf 1008926171352268890) (lf 17114341567) (lf 17114341567)) (node (lf 1144045712696787118) (lf 1071957876451164182) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 85770967646236))) (node (node (node (lf 1663115) (lf 9060532308) (lf 1663115) (lf 1663115)) (node (lf 1450149) (lf 98964100481076) (lf 1450149) (lf 1450149)) (node (lf 5302214727) (lf 1103472078994309146) (lf 5302214727) (lf 5302214727)) (lf 3383707)) (node (node (lf 12013756563) (lf 864774698050256920) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446959) (lf 8634040102376557953088) (lf 62126769446959) (lf 62126769446959)) (node (lf 745557) (lf 101165136265224) (lf 745557) (lf 745557)) (lf 3359031)) (node (node (lf 10404098780955983101962) (lf 864776897073512476) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653869361651925158) (lf 117655261069396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 56631493189671) (lf 720657308937617428) (lf 56631493189671) (lf 56631493189671)) (lf 3252619)) (node (node (lf 123708011454623) (lf 1144008871808499756) (lf 123708011454623) (lf 123708011454623)) (node (lf 1441187619047604256) (lf 1144037459111116896) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 2023603) (lf 828753601639006240) (lf 2023603) (lf 2023603)) (lf 98965106884660)))) (node (node (node (node (lf 1597573) (lf 100064618643510) (lf 1597573) (lf 1597573)) (node (lf 3422871587) (lf 819754093328646196) (lf 3422871587) (lf 3422871587)) (node (lf 5033730115) (lf 134700106678280) (lf 5033730115) (lf 5033730115)) (node (lf 139654554370230) (lf 101166210383910) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 81605370723245044590002182) (lf 119856096477274) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 100062403919926) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151123) (lf 1103492970386636836) (lf 5839151123) (lf 5839151123)) (lf 3162391)) (node (node (lf 99516339626117) (lf 1143997876692221976) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691405347) (lf 119852807913548) (lf 3691405347) (lf 3691405347)) (node (lf 105785658223678075989245982) (lf 130854232637448) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3342663)) (node (node (lf 88521223397517) (lf 8634040082585348653084) (lf 88521223397517) (lf 88521223397517)) (node (lf 12013887643) (lf 7517028436) (lf 12013887643) (lf 12013887643)) (node (lf 1071986469458690218) (lf 8191048005539336503318) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 702645113813434392))) (node (node (node (lf 1409392645) (lf 5637767179) (lf 1409392645) (lf 1409392645)) (node (lf 55528894275589) (lf 98962758008884) (lf 55528894275589) (lf 55528894275589)) (node (lf 12027736550504854511622) (lf 1103464381473275916) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1720444884563509310) (lf 1071961177267748926) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1187857) (lf 702645109854011416) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486564) (lf 1008906380142968886) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12618104422856248672278) (lf 1103486374122078256) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178789)) (node (node (lf 84023517546408279781031942) (lf 83570937692184) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1387137825643986964) (lf 119853613269068) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9371954918371161129118) (lf 666609716033650700) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3490135)) (node (node (lf 4228112407) (lf 810742496564248620) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 1053959967663226966) (lf 1564735) (lf 1564735)) (node (lf 69826438324271) (lf 828753600967917590) (lf 69826438324271) (lf 69826438324271)) (lf 1143997877296545816))) (node (node (node (lf 9739988966106397196292) (lf 139646433067015) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144912192639614982) (lf 8265123228703135580212) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436448843) (lf 134700107169812) (lf 5436448843) (lf 5436448843)) (lf 3162371)) (node (node (lf 1812111379) (lf 810731502521712664) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 105560633081920) (lf 11879702699) (lf 11879702699)) (node (lf 6107586635) (lf 747678904554258440) (lf 6107586635) (lf 6107586635)) (lf 3522861)) (node (node (lf 1261025489527668744) (lf 810733701679185948) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 11437512780695877238806) (lf 7517028428) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7181492323) (lf 101164465651724) (lf 7181492323) (lf 7181492323)) (lf 3391851)) (node (node (lf 35736342732825) (lf 1008900880974053420) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819292335) (lf 119854284439642) (lf 12819292335) (lf 12819292335)) (node (lf 202317723467824) (lf 1071939182068793366) (lf 202317723467824) (lf 202317723467824)) (lf 94563637493767))) (node (node (node (lf 81000833945388945089052676) (lf 9060614228) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 7896071254737473241142) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 1103472079396962336) (lf 7449862223) (lf 7449862223)) (lf 3260681)) (node (node (lf 29138736029715) (lf 9371810764144247308312) (lf 29138736029715) (lf 29138736029715)) (node (lf 11215908654132681342992) (lf 8634058116775067467840) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 794701) (lf 1071939182068416520) (lf 794701) (lf 794701)) (lf 3277119)) (node (node (lf 120407194837147) (lf 1008892084881031196) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653868811560468630) (lf 1053962166686400596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925227) (lf 747678906701889556) (lf 1925227) (lf 1925227)) (lf 3449251)) (node (node (lf 123705863938193) (lf 981879283478380588) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691389105) (lf 139646433280100) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108019663920054450) (lf 747685504442744864) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 981883683873701940))))))
set_option maxRecDepth 524288 in
private def p24872 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dfc3ac46f98efe1be23a5c77f0ea11b6e3c586da8d6f1e2c35b46658eee1992361c7770d851c863c38f028cbf1e1c32f470d8f0e1c82385c70d0e151bd638686f48dbf1c3436f46ab8e1a1aaa39dc74b0e751d5e3b787628ea71dbc3ad47498ede1d4a375c78f0dd51d1e3c7875c8e071e3c3ab44a18e0612823a2c7030e911cce38187328e271c0c38947378e8e1d9a362c7470d8919b63b2866c8e6b1d943a246bd8eca1af2191c7890645198e3c486628d831e2436045e98eea17a2375c7710bd1128639b84a08cdb1cd425043238dd60c8a00ac66d002919a633480148ccf199c00a46658cca0052331c6630029197e32f801480bf031c029805e9deb06ec16a83ca8e47015c3914e8580ea3a12740c0751d0139e60268e7888ab01dc22a434f8c020d3a1a8c60106a1115e03b845684cf0174133429780ea0a5a0a2c05b0289052e02d814a829b016c0a6408780e2021a046c0710119052602d8148828f016c0a3434d8c020d321a9c60106a50d2e300834a831701cc0c5416382c63bd2734c6011cd1392e02e8e4a8113068c0444f2d8cae18d2369c6d305053bbe02d81c702ce051202fceef00bd3ace0e3805b02c23aca795c56900693ca60248ebe8dc70b3c06683f105fd1b5637186d4811301c40698088811701c40454f278396153c1064f258a9e083a380c53f0a8218b625184f2882f1d1c380440f882e18b420747278e061c9a356c7870d593c8e03480c30542010403e4f2181ba054409c4f1f838e02f2770cee105091a5617585d684bb015c12e409f8d2a027a185c30b01791a763b2869c9e3b176424641e987e207a278dc7150cf13c6635787169d4b123c27f848c8d8f1b1c04f472385a63a9238cc7890e451a3e029809f0d1e1e1c33c8063000a3a9a350c09f0d4204ea349c09f0d1e1a4c3c387770cf21c64030800708753c5e04f868f0d261e1c3bb86790e323c5c21d445b80ee116a78ac1bb00d63c5278bc00700c51a961ab86a49e2b03941ab8ed89e2700dc0404f118cfa1b5a787c46f00a6108c21e4f0d80a610f2785c72909191a6634c809e9e13027c34787870cf2018a783c05302aa04ea779c5491de53c1633e872c9e071a3c04f4ea79d4e09723b9c78b0ee617a277cc0531df13c0633e86e49dff055477ec0c700cb014c0324efb82e2069a77cc03b00bd3b2e0aa80c7059a1a92758c3f106051b3e2a4848e8d4b014c35287470d9e096c00780051d611a9602986810d4a3b2a363c6c704c11bfe3b286fe9d6b027c75a81ee9d6f005404f8eb70cc51b663a386d89def016c0ea84c9028d1c463bb87109deb03a4771471f8e061c7a348c691013d3ae604f8eb902ed398604f8e6109153bce04f848f1cc339843474ef19dd20fea777cedd03d13bb633e8688850301b41404eeb8e661c0c3464ee98efa1c1a3cbc7970206042c4cb47979232043446246738ce61cea3bec77f0ef91a5e34b809e8e7f1cfc3a587968e731e2c39c4e7382a20cf2369c6d31ce60bfa773ce9706753b96307850f0c7d1db6069876c8f1b1e3c3c68e9a9dc7016c0e9836902893b8604f8eb70da93b7e3c386d28d971ddc3654edd8d7619f63bb867c9db705540f44ed980aa027c350813e9daf0cec76ace970c451a1e3c486869d433a841804ed39cae1d32763c6c91d871e2436a46c79d8e1b2a335c2010831116603b84588cc31b1c36786610cd619e438e8ec29da31a4c04f4ec39d86018a767c7770e313b3636787470e39022e14c808a9d97017c00181389d9301f417f86870dc71e243714ec59d8a027a350c6a11d8f1ddc3494ec58d2a1a8c09c46e78cd61b9a761c00708793b06038808a8edb01c40d1876c8d3f1e1c34f4e9f80be027c74f86788d671d943594e759cea0bfa75fc07101113abe75786c69d7b1e1c36346af8f121aba38ac7870e293aee0bc809f1d731abc75bc7890d211ae635c81ea9d6b3a7c35c4eb381d20512758c13900be1a7c757c7870cf11a6e3c4869a9ccf01dc7334ead8cd61b3a755c2010aa93aa63c8875f8f161d7a753c6cf013e19ac34b4ea5843a096a751c2ff1d43027c3708e9f8f0e1a3a3b6c049010d19c6338876c9cb3181472c46fb93fe13dc4f646758cea1bea339c6730f0519de33b878c9d3b181c3104e9b8c0a18fa74cc625067a3a5e3bd86ef8f161bba74ac6011d2919be3be866f0e0e0fca33bc6770ef2189274ac32506993a4e30286249d23089c01a4e8f8c2218fa37bc78f0ded3a363c6878f0dd93a2e18c833c9d1304d41ae46a98ce61aa239ec78f0e793a1e1d183a506660a5a378c77f0de13a1611782eb052d3a0e17e81e507f53a0617382968e1f10d400a870f0f0e197a73fc78d0f1e1da273ec611078a0d6a73dc3a3074e01d411282e9052d39e61a280ed024139de300838d07660d2a73ac6c71ce71e1c3704e71875e0e9a37ec7870df939be1da86349cdb02a405c820c9cd71c6c351c7650d4539a61d68327069508a605780b50069089e11382290bfd399e240845a9ccb121405e4e63839614ea3a0c7870e8108560748122841f0854052820e9cc31e1c394453d85ca175229cc53d017214e272fc3b70c693976311856f1cb71dec3a7c78b0e9d3966311863d0ef2395e3c7878c9cab18243124e538c161892728c6251c9f178c19d4e4d85f6177a725c22b05ce099a151c2fb0545) (q (ReplayFast.packedGroup 6 0x13940bd5053885217fa0b0c161028d41460f3904b9f12189a4b6d04b1e9a182c1f1852920a225b47f5904ca0a3412c3058f4d07c61414551504f890616542148456a09b413427c84f7165141365c085031685412e3048b770a062cda7dac3870825237e1d58fb49183237c82488c10216264a824c103021a245246fc8df12ba041452850478f3e1ebc08687a4a08b41143e0810b0f99411608281030fed410e3bd874f0ad941062ad855f16a940fe1d58634a07b18742ff4e6f8cb639ba81dc5e5067d40e62ad856ca03f0e147de4f938c360f6480f46f38de61d242b785e10bca188c74b833e8de71bcc3c08f93067d3d3e31981a91e9e069a7d3c55b1f4e160a81bc5ad0abe160a81ac3c507e940ce2ad90318ade3e967d28754a05f092c15e502d84960d4a7accf5900c540ae39e84bea0530efc328502780ee01cc2784d4ba04e354422e8d4aa04f11842328ddca04b108c75b5023840e1062810c5ab0c791fee0858e988fa31d2437947c380e201cc0d547a7876e01c403987a68f6301dc039852509e11e9e10081a88f431e843e187a7021a1ec23e1c10502061fea3d0c7a10f86042c3e84e898c2e3a2280fc6590ca5406e1dc901aa03b156c2b7501b84960b1280cc60b06ba189433a87849f3b18047ce462d80ee01cc3165017806e01847768758a02b07e4209501380e201cc0fd81a89f630ed47d85011845a08bc2ff500f80da0b2c34b500d8a9e1502805c057042e197a21fc579087d402607286a0825704ac22d500780de11e4390500585b2070c7685003842e0902800c0491fff03541558ec09ffb183431e4ffb81ae3fe60e480bc9fef035c7fac1cb017939461fa87050e0e1bbc3be8e509fe33fc45d6478d8f1a1de27f9c55b1cb93fc627b8bee9fdf15d47f6ce5b0c453fae2518f968ae7156c2b94fe99f9602f403983a69fcf118422e8d389fcb07247f1c4d104253f865bf8fdf89f22c9a7eec4f715fd2d162818b449fb717747ecc6710f013f5e7c48e529edf3dbc21d436181a634fa1acc3590bc60d827eac29b05013f4e01b846100fd3f4627284449f9f01340934fcd9dda01f27e5c07505d202f27e4c0dd01ca34a27e3c6630cf51a8602a86a09f8b195c32745d38152029c32685d28dab0b2c17f86d505013f0e165821905360a0a7e0c5d906053efe0e680f102993ef619283bb06993eee2c28fb9877e09fc1d0439b87363cf27dbc0d51d813ed61e8832d0741146628c85bd0c753ece2ac856e9f630c3420c4faf82360d327d6c24b069504ae25184ee824b04ac00d81249f5716bc31e4fa985d20fb27d3c56d0e961d827d2c6f506753e8e19383a69f4318741bc4f9f86320f141ae4f9d876618d20a1c61d02860de27cdc28f1ce1161e2d785869f3308042094f97830a13ba7cac33d1f27178c3124f9180de01b42c34f8f90f215527c6c6091f1718947c4cee907e921e60ff81f501790a9617d82a490a7214c28188789f0f0efc1fa4f85851e167a7c1c28f07413e0611282969eff01bc03685889efb1df43b04f7b861a10426f8c64b074516262ad85889bb3015c38e8ecf1d5a3b44005825c9b3f01c406980bc9b2f365c0dc8dd89b2f367c6cb81c11be1367e0df81bb0386367a6ecc1bd037637627bcc6870e2d3dde21e8f759e36018a7b9c2cf07e21a5c20b83ca9ee300f421e8f6f9e3601827b6c3f1036a017a7b5c1bf06ae04e27b4c4a30a4213b27b3c4c902993d9633c80629ec7071c20282129ec300ec0314f2b8ad63caa7afc71f08753ae603682d51d713d761dd834a9dc301b416a8ee09eb71b143344f599d5e09727abc17304253b3610b8ef91d5e096a12fcecd04bd3d56192834a9ea711cc3904f5180b6074c05e4f4f80923b027a6c6190cae14a43294f4b806e11a40308eed00fd3d260ea81449e8f059c1054f3d87da0ec479e4f1f80b63c7a7a2c2d71da13d0e26c817a9e8319643284f3f837605da79ec32d074d3cee1ea80bc9ccb075c7324f39883a10ea79bc4851e6d39961788e649d9b3b3421f4edd9dba07aa79bc64d1e613cd6234807e857713cc2a142b985760ae431a4f33897604fa35cc7210d713c2e3908f0a9e630bc42ea4f2f805e094a2e2c7370b893c86264814a821f043c34e8666844f089c1294f1d8cfa018a78ac60107293c4e37586ec9e23074c160c0e902890af6160863305793c36394848a9e0f1934781c2f107d93b2e0698ec09d9319f403042c38b4e0b0a369c06d053608643694eb19e22018a753c70b07e91e3e0de87208c8b0bc432283ec8f17195c30c85290c9d1e2602687888eff030c02082a10efd0df61be81468113012404447898692049a1bec61d06ed0dd61ba85f706f91e1e766843c8da70b2c369477f80d23b223bbc0571d4d1b1e02b86c68eeb034478e466180b219823b8c0cb09151b3e23986ce8edf0b3c758476785b23c523b2c1b31e411d8e0d98f068ebb06cc765475b88e23c323acc0691e25018e029806280c3014c030417780d605da12dc05704b502060348080850701b4141417980d605e20bdc06b02f510f602c843c80fb01a403e444780de111a21dc0590875110602c8440887f016421f425f80ae097a130c05704c104fe02a813e8277015409d413d80aa04f209cc055027111160378444889301bc224407f80d201fa142c06d0509112e037844a8ea3) (ReplayFast.packedGroup 6 0x141c4ac49898a06262287bd0f72202120c87d51918a0626128c7c50512914636281850512ad462e2818a3ea313140c52051878a062922381c7030ef13e1e0ec8f86a30b08ec8c1c5590c0e39728c0c3190c2a1baa8bfd071227d45f605b820aa2f708ec773cee71ca545e611d8ed786323b5a2b9c6250ef61d3c377857309620d028b5c3b1030a45aa8bbc22b21d145d6115838721d145ce0ec83faa2e3141c591516f8a0626028b6c23b0ab6181472e516984763fca87fc23b21fb0c6419d50f5876243d2829c42720a505b62af85b70b05058687e90ff220608ac03b9101076206147f581a9017602e4226822909de06ac743822d0bea049c0b0816d03f245a28b5c4ef0bde18d28b4c37b07d9459e1d5832d07a20e8a8b2c1fb024d43f6017803121f925fe4bf916312f613fc4c851638a02141c590497f8a0613f4282897ea2c3266c2838b2aa2bf2b542838972a1c343842c4515d895606242774ea787c6186c32947999d4e1e62878d0f10ca5456e54c83c51709456619683e107413b9e18c8ee6a2af18642ff511b876a446a8aad08f0c49454e74b8626a2a302e41f641e383c623128a7c38706e945363b0874b2071452e1e28fd6a29300c400f8126a28f16dc5ed433f86320cfa8a2c1d907e9450e2528034a2833bc4312513f8c220f1431e513d8abe181c848513b8c0e438481b5139a252445688a8792a26f16c472c513586f244ce0e680f1031544c67738626a25f1df4313512d8ef6189a895c75f0ed6176a894c60d0b6218ea378c6f10681232e086810b11953ba677483faa11f423c3bd5127806a0cd4892c4a70bfd448e0688f0aa24317ac31a511f86220b1a88ec5af2171446e18682c6a23316bc72c46778cee3b9288bc5870b5e1d5e3ab87950c7944563be8e92a22716c47fe5111838a02f2887cd8f1aea15246c8510d9efa161a108c1c5042128967498e5314493c760658f1c9ecf07547b34eb983763ae2770c1bb1dc13a062418e80a13b183484e50658196419282cc41f20b13f060688fc0a00b015c802510b88ea1dd2866c609219942fe2d390be9ec7035c7b140818082020282ac1bd20a9442601d9002887f11f421f4f35818a3cd27fdc2e31ff540360e5900c9e9703147a546cf819e1b3a3b7c0cd0edd431623790c4a18307448604faf83a242da2a9c3bb1f5d102e2a9840a82c3071c0b05107878a3a3a783c1d71e0d1d9602a87648eb303043ac50e78cb2439a872c32721c9407e08d901e9d0b165c74251058b260acc881d0f321fe3b02880c45908ae109c7cb50ff803a007c87ec2970176115a87dc62b0c9e19542fa839d09dd19862bc8660a1f3061427850f78c6643d60c284ef0bfa0e9a879c0a701520a5c0198456a1e317dc1d050ef85e61052876c23b054d43ae3f385a7115143a61968376a1cf0f6482b50e5875a0e82349c693000200347b74f418c323d02871c721001a10ea870cf7d0c49437e2ef90dd9fb2189a86dc0c90cc143662fe837a9fcb10047f250d782ae00e47b650d5864e0eb41d150d389060bac2cc85d08cc33ddc33050d1890a075c326853ea19f195c329497d89ee25f2866c495098125f6282850312f9432e30986090c1e304a486c933121a10c448d50c9874e0aa473d50c7842e0b6412d50b98c0a42e2862c41f08ba1112861c3ed07560e9a740c599025508ae1158e80a1831204274853e8b9f03c477145cd8b9a02ec2e750bf851e0afa122c21704b6091436086c8a17b0834737820aa087181c2ac90430c45416e2bc905a8d871a243618242a17713bc22d50b98cee18ea7abc6c904b5102e2058f56832f065c0f550b789d2062a807c2810db2403a85ac1c1097604ea774cee90c4d42ce1508217059a1dfc85983ef0d121b0c365900304b60cdc1aa8394a1670a8403e50b18f5e140c3d650af85f60fea856c1a50c6942ae0df86a49dbb06cc0638edc9d933b2435d50a98046005c3008c1f02e2049a853c3570eb93b760aa8edd00c102061508080a14b1e0431350a386aa1b1a850c21704b5427e0cf8ebea13b16c42bd509b8b620f147fe5099816602c432d865707d9425e10e87768fa308ec1a087d10ae91e363c68e929a1309e468450958c163b5676a8e8a906b224441a82fb0fc9424e0c2832d074541ae30d906a8443088410f86eaa123188437587788d4b0b64352508f8dde0d027abc0b101463d5a846c6050c75418e10b9062a117108c222500983724022457c7ed101608ec45750898dde0cea843c5590ad9421611d8574a10702c4051814f042641d27bbc013000a3dda83ac05b20e9420633c871508753de67bc807ea0ff3be433c82590e413dc620e8f70a0fb3c4c19d507b9f4a3eca83ccf01060141d667e907519c6016c83bc15119ed41d602d8cfd1a09369e011801702460eec0934cfd99fa05540ab8d6899fb35d40a98da699d333f40a88ce8a0e70554704507187e61c2c3cc506f876206140d3506d8dde0cf26b6c15502ae35b2823c3d707561052822d045208d41ae02e805b07c60cb41bf4e07826a208a68cc05b1ba234640aa8e06a0d3017402d832506f5419e02e805b07b20dd2832c67f0e3610ec0038060a0c70b343bb46618cc20972830c5f90bfa08c282fc32d20bb0ebc1d1505b85b6097278ec48b1e3a1cb282cc46f08ba111421a87110e49415e30d8650a0ab))) (q (ReplayFast.packedGroup 6 0x185e55383b10c2e47a40c289f9147a13dc5d74a3d8c2e2af44fc83b123d206145539199092a28f455f84f7155d2afe537855b234128f65538617076247a40c28a3d14bd2a9e1d8861723d206144fc8abd17162e3c4f58b6f16f22a6c2ad8aa7093628f483e8a4e93f313f44fc4a6f8c1642424fcc617076247a40c28a3d13f229bc8fe4abd87ae0ec430d91e50712473a537cabd14de474a55ec4f516d929be304916909ea27a251ec617076247a40be818507ae0c9c8728f41044a39da4fcc3b1240e47a230bd25522e60ec472e8617147a471c4fc8a0b941645ec55e49f9954e156c2b9823b13f2273424a9090947b49548b98a3d1cb9185e1d88bf1141a2ee4537823b0c2e471c55f4e5d97162e3c4f58a4f1cba2dba8e3c3e30c3647941c591cea2e713f492a922122e613d48fe91d3238e2db472ec23b0ab6182472e5173a4aa48841d881850de645cc9125207830a481a72dce5b203949568d683270762494e0c28e7b06a2046c26b46178632156c24a8616a4a3140c5a451f7813e1cd428d51cf865a473c874507d84760c6483e507185f641c2789c3b1005e47da30bc6171e2643f2927c16f035149361099234a4970c64924c10b06793cbe0268f2e976714342878bb2a48f13d45f651c989fa4722922c4fd13d13a368838e8d21f92486286850f12411d5e3ab92438ab6161236ec23b0dba0a9a36fc23b054e1b7c80e4161830a05842785241830a0ec47cb84f322b60a4236fc6df0ea948fe5ef84f7172d40ce11d9032a47b120429d523b89fa13fc5915031863208ec8185239a1fe276291bc5a90c69489e00e802f244d48d60d381a9246701240934403815215021eac18507aa100c200903f1e9e02a4879870121f11c2633887089e830f5c872829701760bac7a05231890a14ea7a0c6591e8214ec32a44a5894a455a917c3910aa548b625285fea45716bc8ed522983420d42913c1271d9547665c082fb13d12a665c089e915ca16bc54c51978b5e44fa7d4c3a71f520e8a7ddc2fb0bb93bee0b98efa9723465c5c84b4f971a1da62818b4e8c83042c1a0463b8ed61da43af8e570c7619042f08fba8b0f1dac3b4875f1cae161c7dc91d8a44b13f427f8a36a447293c51ec50314792d469118b50a3d30f5c8f4522389fa4882743c3ed1d0d488627f8b2a96a32e3c2818b50a43f120422b5173830a0ec427f89d915aa2ca454282fb0632182c3128e990f0a03ec3859173034d487622b84f2a43713fc59351df8b5e477a90cd17f1fb23a7290bc7810ea615f290ac2190cca1b5c14041438712050a909c31906b93b2e0d38ecb035548462d785daa35b2cec8d6520f8a623faa906c2fb0cdd482e3058607153d48262af85b70b090d6e18c860b06b5456e055915a852312042a0402180e600848fd4231804a08c414880bca40f13d45c1402b80e600ac8e6520589ea21a2566c6050c16181c56652038abe16b42c25201876247340d381ab003a07f476051ff876247bc1d181c9034d47f627f84f5147547ee1d183a500ea47ca8fcc07300ea0e928fbc181239947961d886f303020ec437991e502fa051a8fac0a90a7547ce1998335006929fe305860914fd47a61d283a300ea17dc8f451f187ae104a8f7c1a70356034c10951ed89fe13d454451eb85f60fca8f4c65907ae3a1c1d291e785d61942553c6090c162a9a8f2c32d07c6186c8e7837ea3c719641eb8652a3c316bc8464ffd8abe16dc7dd8ffca3bf0bec8ed51dd8b5e1dec3bc875f1cae161c26e908ca3b73f6c749517f8b62176a8adc0b703ae3a1a54cca9905f6456c8bf508f84fe423a28cc5af0c223a4c72c877b0f021de41e383c90ebe19c472b85870b0617742ed85190ace034480746f1955e13e454546dd8de21b728ecc5af0b06178431e517587a2237c30e9174a2ef03ec0ec81a68de70cb41f183a28bc708ec2f184b10de5454e5c585031699422646f83d122ed3e9611d86051f492b3e302860b159d42168a983409f4b3a4c72e877b0bca42222f1c23b1fde42142f18fa4a3af06740c551d58db61dea5e9cbd323a713fc27a8b4097a72f4c27c8b4c935726ac28084ff130926ae5a6850713552c0e55c8b03078a2fba8e8c5170a1a2ee28e7c22b07414566196915901d60e9a8e6c3a707460ba414b4b4789ea13fc5a34b5396a613e45ec508f877e0e92747c5fb0741269e3128233211d151e1e28e5322961de42a38e571d1d256e4ad84ff0a0226024adcb490a0e269a4abc957147a141c4ad495789fe14044ab495d947e141c4ae51cb8b6e05b47548ffca3932a6427a8a9aa38f27a427a89eaa38b13e44bd51c3950a13e454c51c18936279a4c8d1c109ea13ec4c851c196f214044c751bf85e619be3378622a37b2b948ddc4f915a946e61f683a0a36f2df427c8b24a36b2e1427c8b2ca3672dec27c8b229fdb3fb481c51b189f22caa8d6d1ad09f213d459051af964a13fc5c451ad963e13fc5bc51ab949a13e451b51a98a0a25da4d0c5051341469e27b8503167946960859154a34713dc2818b40a34313dc27e8bd2934313dc27e89a0a33713dc8cd519f89ee140c5a3519d8b6e183431d5091863242428cdc5031475466627e84f717ad297e27b84fd14bd2cee27b850309fa2cea8cbc50316a5465627b8a68a2b30cb41d391590315239e08288e6a327141c4ec50fb946e) (q (ReplayFast.packedGroup 6 0x2bfc0b089d28a3328a457589d102c308ec51e401d805605941ea83b1030a146455a83a3074e00741df827f00f22fc40b086df1d261dec4f386db14ea43b450a46df94f2286c60b8bcb047618242b9416187620f540b2802b030a146455a83a3077e0e9c13f801d00f22fc428189d50dbe285c74987791cae3a6c2848160942f285c5a98bc713af182433746df876206141d183bf0a3244644f283b1030a0e9c13f85190dbe29224eac9d714622c5c4ea90ed23aa3a4a4ebd119146a1b7c4eb4bf197e2397472d8bab13e6394452b4e5d94aa27c45d38e51847618147284e5ba232296c36f89f697e328a457586df13a100ae0b283d50762180401585a90c6a195c5f884f7233e140c3a48b4313ba477c5a04bf1a36a46f47f08b8f17b32e0427c8b28971f3a4c3c086710ef61d7c2ad911d0b5e17742c184dd23b12e0e4e7834a960b0f141f94af386423ada3a4cb0515fe2c042d78e591d260efc3bd87490741125e24b849515e5161e5728aed15e2161c30285af1d263fcc2ee8b79853647725b6d0dd0bb900ae1d8802b030a146473d83a3074e0d2c1748a6d07063a1a5a9cc1705f62c5a0b2c1650be20ec42d486350de22d1e1ea865b0cae0cb42fe83b1030a3e5c27985270a46154403b845703523a1c00f8b45814e3b02521ca430a062952583d19b23552b3e00c81270f852b062928f96957b0f5c7a64ab58a423faa2f4ca19047629da00ecf1307aa0ec48e681a9035600748b244db8476184487f8e8d06321bd426d85e895332a645c24a8b83f63f924e6c3d50cb608041d891cd074e06a4913801d1ffe3bec20c4165939a05945458a9b830a1bc2545c3d50cb608041d88e7b239a0e9c90081a9003a3ffc20c81711cee489a0b2c6f1076206145368fa9171e0ec41ea8185239a007476583a7045600cc91381610a46115c0b2817109e617d41bd4a718a062da2536c3d50172149c88090f894d7297c27b8fde94bf2d042818b7e949f467c8da4a0ba33e2e1231dc5091d55161e2d7863b09ba161a4fec3c50f3244fa4e6c5190de31bc427b91b08de32d145c1461787620f9c0be83a28a8f125c8e0452f87ca479c1d0451987aa195c29290f921ee45aa1eac3d516de48ec1eac3d5064e0cb42a3852f14d6282c5f844e38ab629bc88e84e30a3114be5a8854707aa0cb437886170ab614bc4f589cd157a27f230bc6f116a22db42a383d5065a17f40c28f9709e6142422183b10c2e08ec7738a0f9536140c5454617939a185c50746f18a8e0f541938a4f14be2d442a383d5064e2db453885fd1f2e142488e8a6c8c5b2ad48bd8a028a8f0f541968b510a8e2db456786f109fa2a848bc89f08a8f0f541968b510a8e2b04316854787aa151c7f58509241e2d4437881850bfa13cc221832d160d2c8627e84ff15092c1e1d88b0709fa27dc4e486178c2e394a583c23b09fa3b9c55286050c2e1892378c3d5064e489230bc77b0ef21d7c72b8589211e3a6a2a3cb5107aa0cb42fe85470c2e1bc4560c4f51cb527164e289f68de30f5419385fd0a8e185c8fe462d87aa0c9c8fe45478c5a2d441ea832d16da151c5a3462d87aa0c9c3164617876206148f492408a5f45ec37843d587aa454c2978b510c2e0f545608b070c0a2f62583cb7909f22c82560cb530a5f2db4583852f2482124c5a883d5030a459c1d883a704fe0e8c1df855b0c2e29bc8078ac097b313dc5ec4b07960e46b25eccb7913fa2eee11d8572960f2db45a8861707aa0ec40c2852f07460e9c1df827f201e283c5838bbb04761824728461787aa185c8a94bb9830a0e8a30bc61716a246b430283b1030a0e8c1d383bf04fe397230bc61709b22d4e1ea8b6d16a5185e5dc83d50c2e14bc5ec4bb987aa0ec45b68a7124a62f624fdc60f026a441c39fc73f097d0f5627a83d48e9309fc3af92428cef1d242b743d58cee27ec8ba8b51177218141ea89fb1e8214bc76b9244a0fb0b3c0688ea29daf08ec76b91c89e8314bc8fe4e5b9cb649124fdd1ad16a22ee41ea83b1030a0e8c1d39225077e3d0483e89fb222a3b9283ec27f077e0614807c9e71d253d06302823b09fa13fc7f98b269cbb18944f3c77b0ef21d7c72b85891d36110c28484f08cef19dc5a883d5177214bc8fe9245047618147f991d28cef2ee472e91ad16a20ec40c283a3077e3d0427e86050cee279a7a0c1850c0a0ec411d84fd1ca23fcc5754e519ca245dc8aa4e5d87aa489272dd17b23d9151e27e85468a5f0ec40c2852f23992df61f1861b239d0f5627e83d4939f0924127803487ab0f548e983d516a22ee430283b109ea18943bd87790ebe395c7fe8b7c8a8f13d48e4854715c90f565a88bb916da0f541d881851cf60d4408d8e69139e2bac48c81e722960e0c55049cf8762061473d8e69074e09fc30289cf22b60e0c7d449cf830a13c422190e0938b282424b89c514de273a5dccb6d175f13f45d74b8f876206145c74baf89fe2cb2297c18500663fac251852f243918b60c28b6d076217f4196833524823e5c279862d0a5e14cc74380a7249a115c00f8ecb1d82493a1eac3270c020ec40c290d5074e39ec1ea8e68971f39ec1c18e6896db185c5b68b6fa4a22e1a5b6c61724752afe775848a957b125c5374aaf8e1a1a123a4c749214914d629a864e954f453492146178c2e483c8d64a3d9cb6189a4fcc2cb201d) (ReplayFast.packedGroup 6 0xa6c36a510180da0b2c14d8ea28d1b1c4c34650f7a3de071c0d34a8181e22a02877cdd9087a4396006877780261dda2e3c47f0b8d438602a805706bd437629284eea1b703a40a450cb83a6052a836c10b20d941e6064907900c519ce24a810b096619cc72a50bf88de1232859c9df214b13f44ec5091875a0d42847c48108a941fe2d78fed005611742ed507d88e6070c83e438187660e0283bc45309d93b4e8898ed31f6541ce1c481f9081d0e061c08f54a0cb03442398ea2a07b44ac2c15033859a436a807c293050e0f52784c0531e110c060688301091a1ccc3744b8f82f22e3c030500988ee108c21d4f3383823cca7f0c5990d293f7e0ab81551acd3f6606480629f8f06142fe83a29be317dc2fa81851f2e0ec46f8425984b215f26eacdd520e634727e0c1851f730ec41d14fb588fa085c3c34fad89fe1f1a7cfc4fd0a021f325f4c31917d13e763c18e9c8b1b02d4059858d0ba13e162bc90b89f07211c27e84ff10793dce27e87f69edf13f44234f658c32016c298c4a30a613cee30e8f3a8a6314c42674f419fb2188a79dc38320d13cd601d900b1ec93c4e23d851c9df712d426b4ee19f8e018a436c4bb02aa339a423c8470a0621b276bc3af1f053b16755828f1d1d3aae2d38f849d370b447e04cfd82a233f25e3c659178d249e1dd89269d1b196c75549a18a0a458a4c8c9a113213a1e1d790be8103030c0404a75875a29d272ec0c12165396e02b907e9ca301547624d05836a3dca3c3c5790f0e416a67ec1b314d10c4601e80608007055483286a30ec600440018f6e86130c4418480bc97af195c5eb4aa187723eb2548caa10a062a4260bc52d0aa92fc614383a487ef0bec1fb4be982063a625ecc2e51fed0f761ee83db01792f5e2928554978f0eac8f84bc58106447a5e1c37904d60dfa5ddc47909ca422a518c32f14610dae1b585fe8e0301cc03b80ab0e02409a5dac5f50bee03e2010c3b100e601d405580ad1e7a00825a9cb53175f2b5c2818ae49723055c0a88cf4971f1abc33d44db8c0a136a5c2c1ad035203ac7e7492ba3a224ac5eb4b79806a06048fd4b6d8c3a48b24e6d0cb13992d4e27b91ba968f33f4682907719c52c5e0398075074d2b3e5d78b909577075c1d14aa58776060408b81aa93cf060c4f34a99894640f2544c2df05ca167a540c1cd028d29e60218f3494eb0c9c1a64a6d839a03c40a24a6981ba04ea213c42708a9136e86584da94cb0a4427945d785e2175a52ec6111f3d295625d900886fb0df41ba4a3d8956060c51e921f09e528f627684ef08ae060c114417f82fe13ba51ac0f50bfd28c630e91248663045c01a432b86520cac01a432f865e0cc21b2c3650bfd289626584c50bfd288605380a90bad0cc61988034941328248f7492b8a1e2ed2493c11b06a5248e2fe837692432484493851712452496495850b12491a4e02c8692943703b407785fe942f02a405c8212942b0cc41bb4a098396069a4f9c21d1dc127c604181a893cf12ac27749cd8c0e2f124e2c3d31e7525b62d38e6e8fbf279c7d54749878a396236fc029159d178e54088f9026a2bda2b9c18509e514660fa819d1f51138e28b8b3889b718345e1422f814e02941f6416585da09f20b0c45d1e3900ae2ad8582803b00744b6802b07aa007432d816507621b7c11781610e9215ca118cacd0c4100ae1ea801d0cb60ec4015822f8be248da015c01d0dbe1d241ea865b040205941d8822f12da00ac2f1874912da00ac1ea865b04020ec427b851922f6299c26d8a688057156c01589e913e61f7c4df89c909c62712015c02b046125b61ea86178cb608041d883d11f6900ae0158a2122da2a92015c60b22f6295c52d802b144908c6526916d170908be1ea801d0f4e196c10081650762185c1eb83a1082a09fc11582df052e189c11782250ef61d7c92185ab0caa14ac18982308e9306144e646df803a0f5432d85a91f39178e27b8a0509b6282228ccab71576136e88c922b077e43ba015d22b16f23fca00ec165003a0c9c19684db0bc6146436f84f700551b7e27b8a548c5b13dc2818a8889b7136c00e832d064e0c5c0b2862d0e9213dc36f4749a06613dc2ad89cb0c1629bc2568fec8dbf156c511860b1ca63fb43bd84ad0ee518b600e85e38be20ec42d48b470c69136e0b2801d065a0c9c2f185f107aa0ec42d486350cae2d1c3a48a9913e62a8c2ad84f9236a136c51b45e3945227448bd8a7c8b0f29b47d4457389ee14663168a6482c32954015c9f122f62a8200ec165005600740b0858717b2285450b8519047613dc2b9860517d9161e00e816102ca00ac1d8858712da178c1d886df0c4e13dc3bd8a090ebe16bc88c89e79f72490a36fc55b0dbe0bec915919492db1d2452a89f11f4a2e9a3a4c749171e27da3a4c55b171e1b7c52d45878e9213dc575858713a1058600e802b02ca0f540b0896d17b228544f38a1789ee2fa250ac4f71409279e5dd851989ee299a0b0c01d005605940b0851913ce178e27b8a650bc6280a4f3c4f70a0627742ad82fb0dbe13dc1ea84d114ba182431087810ce217742d68a628a33146452a89f113ab08ec33bd1310bca19da28cc51913a727a427c89d88a33156c17d85190dbf08ec33b451987aa14643c585ab16d9146652586090c421e0433885dd0b5a294a0b0c165003a00ac28c84f71456)))) (q (q (ReplayFast.packedGroup 6 0x34a40dd87370d66036c270817a9d03171c33280f11a52129c697803101ea1ac439b86b301b6350404b8d29217627ce02b857f0b3227cc698477788e234fa39bc66501e234a40dd84a71a5e015c0358095013e1ac669f84711a75171e2e386659f9234fa2e3cd4301e234a40dd84a71a5e015c03580950a823b4476785c7096a34ec2bc87770881171e0788d2900d602540dd84a71a5e015c2a086970e6e1ac46a085c70af234ea2e3c639012a171c2bf86648d63150469d8d350d6205ac67046b1894e34bc2bc80f11a5201ac04a81bb214519960788d2903760efc2538d2f00ae03cc04a802f099a34c410e8665050a160469e9097006211b422b466580d6025476186910a8311f469d44cda0ba0a5a253d1ff22f1112e66d844984e21dd21b3cff70ee90256164802f012a0d9c133413f8ece3ccc09c813f1a8212d42a0854f24c234aa1b3c09524be34cc1678366812f415469e4095859234bc16d8d43012a174469782d31a620b6469b839d006200a4011801b23e6025416d8d43005e1d9c61e8597012e350415d84a7224e133407c42bb8c9a0aec2558542812f34bc1698d3105b6350c2cc8d3d0afe0b6469b839d1a5234fc04e80db09ca415435a87271fce112204acd2f05b6350c2418d3d1a76108c2428d4100460b4c69882cd1a660b6469b809d012e025406d8031003600a48f9839d072e34a427290550d621ad4393844b0afe432469682170cca00ec66d412b8a121d9c61e85cf06d23b8c694814b01b603cc25384b5099634ec2ff812b1a7a3c64804412b9dc600c43b383690296173c7408d330256350c16d826f1a5d04ae241859502553a0616882cb1a863a046984ef3836e3bca934c47505ba3b42933c57908794996399848a9f93032c66d47679a7634fc3b38d27038e34ac0678471039a34a403581af23b234bc0e98d3705b2336c784803d1a711d9e69f847123b234bc0d787671a56033c93284bb1a82075c0e88d371a523f2416c835700d6498472852659a7e1d9c6958471019e000e0018cda8ecf34fc23891d91a5e07140e581c919b634a46a08d37019612ec3b350c786ae431a931c0c919b50d9e1b38d36a4c3055466d525f84de34d292ec0cb1e11496e0e9814ca4b3053c09c81b302e634aa92bc38b1a69495606b8f1ea4a711bc20f8446a4a309c4699524f9a6609ec69a51238bb2448a0f7d24d03dd28d60798a3487ff0ffc783524d829e0554922c1451a4d3f561658fd4a40f12d425d9206a48300bc176836704cd3bce2398ef28577075c3268599057509ae69a826b1a5948de0da82cf0e410b5603682d51da13abe7578260a45b096c7578064a44f05a477b436d9a6a0db4693522183aa051a90fc36119b6487601d9200a40f053469352018196018a8ffc36d1a690d9e1b38d34a12f01b484b51fd9a6247ee1ce8d28a3e347a466d51ed8026416a8f4c0d105b619827acc00100163d628f3c64d201947961d881aca3bf059c69a47759a660b4406886611a5e1dd48eec26b1a691dd669985d908e20344696803b00c61a0c399877509fe123a8ecc2731a693c86790870182d634d2107c2f10c9a1c042eb4167835e47646958eef02ce03cc078814b1a5206f40dd8d411a6e10047f2822f0a5247fc10751d9836234a40b58a6ca3ab416c69d4e9586963a540268122a3a713ec59e50bf9ca62b2276dcca1193a11a462149bf818e3b6a473c3af11cd251661583f1185d2336465891e917b22f4466894b02162512466c103020a26fa45ec8d3117a0434466413d82aa04f280bc0c1202d3bae22e90be92cb05c4616495f9dd612320c3c18721a9239e73881cf0741230e46189950216257a465c8cb11ce2592380c5fb0b2e430a29fc53f0e0202f28e8c5050a0e2c9280dc07100ea406a8e4c0d122291c060578700a38f0eac58b4f1b806e3c6c7a04e058baa16826e7ce0502aa373a812c477204947061968b16a37b01d4039832d1ce13dee1da8f7aa3770eac1d24fa380ea01cc1d68fa29e333c6482a49278496249a8dac3af05560b8c1d381cf017946c614783af1d0e0b1406a8ebea3570ee412582be94ef0bc42cf4a47948e2962492c60114ee24945d44a478862291a8d0c4e91cc5467e06580c919890cee10b821f0675466e2f2833aa33306148b3519581a20bfa8c0c28f11bd45ee166825c9ef309e4616499b8ab246024b1c0c5201211847bc431181960c423e1c99b0216258a3d0c0fb0c6218043e187a0a2f300bc133492d89fe2c92492c10b127d24864908925125945de32c83b507b23dea8bac3d7082140a61f985ab205145ce1458e70a2db16ac8734a31946200d25ecc48517b12aee0e88aba9b6306e40d881bd1b6145960299164a2d3032406680d11a0d459602a805919f5458e0dc81b119dd07b62a481eca2b7014c06482cb013d454e1d883a706860cd4093477f859e1dfa846c63303511cfe7808ef88c7f1434846460f8c1e1cfc31f45858b5e16128a6c4850bad3d561c18f54a25718c40d351259da6250a491c5f51245198623e86609e83030403147878b9a174424286528d8711f43c345df9e82177a020c04105421b0c040511f806e01f24a6c4f9129904ee072813a9d9303940bc41f19d9207c288ec1b302aa017a780cf0105fd3ad61678eb49fbf108c23b843c99c307540a54b919fbe2e4467051158432) (q (ReplayFast.packedGroup 6 0x34dc2a7844119b610f46a18d3d0af2108c0c18d3f23d21d6c699871b1fee10143518a1724b234d20c1c54f014e02ec8068e6307b6060c10842e1882e059c69382e1026a015404a8ed10cfa019466d42e1879634dc0bb8d4105c20bbc6a184850c9a17521e5c1671a4e04fc6978055012a0d5c1778d4305763b4433e86cb06cf0b7c66d42ef827e34bc69d80950af21b1c69d813f05de34ba170c13f1a5e34ec170806d1a620bac6a182ef8af2214a170c13f1a5e059c6938055012a3b4436582e11a860bac3918d3085c334ec04a857904c104fe66d813f05c20bbc6a18d3b0eea34fa09fc1671a4e025406d802f0cca04fc1b38d430576099c1aa8ed9037e490469b43679a7e336c2248d3a827f34fc69d813f0896350a09fc1671a4e0d9c099813502ee350433280971a5203dc69d8055012a036c0118029005e1d9c15d848504ce1c8404f80bd0cf21a8c09f864d0c362f0c1bc8d2d04de487c06c436799b6059c69384b51a7e05dc6a08665012e34a404a80db005e105c1e581b3037e34ac69b854f08820d9c054845b031214e222dc1771a82153c017876704ce439c92b821286cf12d469d84411a86008c0148366888312148f3443d8902468220bc1771a82025c694803100de34f41ffc48107fb13a422a43cb9ca20d54133417782ee083e8ec8d2e82ef199469d820f1a8615e40b38d27038212ec04a8176841f083c69981671a4e070469d84bb012e34a404a80db0ece199415d86a11db20f2c0a783571a5634dc20280d70302082a15dc0971a5200c415d43cb8cca059c69381c11a7612ec04a80db24c21a82107ccdb24c6059c69381c11a7612ec04b8d29012a00c40bb85791a86083c15dc06d00de34c469e84830b32062422d420f82ce349c04a81c11a6a34ec25d80971a5203dc06d86a11db2053c0aa835506ae34ac69b8401072a09e484841779bb243942204097812e0f2c6a191d91a5e059c69381b900d634ec04a80db004600a43b382e50cca05dc05e80d719b634ac69f815508e234d452a8e511a820d541ab83ff1a6d05de1e58d4302ce349c0dc806b1a76015404a846d0906121434c8d3d1a821c7c0bb40978796350c0b38d27037201ac69d8055012a34cc931847d0d321c7c04b8483090a34f46a08177884612ec21d40979a66498c0b38d2703720254035805508fa1a643a286911d86476469781771a6a0d5c69b8355082e0f2c6a18175176a00c400d802300521d9c61e820f1a82025c698843d23b234bc10e8d3b02ce349c25d81b9012a00c431b851f09b213944f98d3c812f34ec0b38d27187a1d9c0ba8bb50796350c699841702ee0d548ec8d2f06ae34dc69a820f1a8212ec0148023017a498c0dc809500d6015423e86990e8a1a4435780db0062025c31b851f09b2139469e859908b5025e5108599012d083e0148023017a00c400d802f0ba63c1c10783fd23e6449c15d83a688fb059c69391d91a5e05dc1ab8d3706aa34cc20b83cb1a8605d469d80310036008c014876708da11ec23b80bd1a8234f432685d30b3210f68f990c282ef34cc20b91d91a5e34ec0b38d27004600a43b3817708da11c405e836119b61d7469541779a6605dc69b92630796350c0b38d27037201ac69d809501b6008c0148ed9096a12ec6a084851cca193480680d882ef498c3588176882f498c1e58d4323b234bc0b38d271a760bc41758d371a620d5c3bb843c8797199469d847d23b234bc2bc81671a4e06e40358055012a1a5c34c8ead0e3e0f2c82d8cdb0026001422081351d3d0f2e69d847d02ce349c0dc809500d6476469785790d8d05de69d81671a4e01ac0dc80db012a3b6425d8d411ca2053c02a8697082e1a443578d05079605dc69583ef031a3c9221ecd3b02ce349c03581b901b6025476c84bb1a8239440a780550d2e105c34886af1e7e3bd40c68d0507de3c9469543a99eb21a3a16fc2df00c50b9e7ec82df800a096a135d25f1a5d05ee1ab825a82cf059c0bd8d4305d60bc407880f3075105ee0bd86c902ce09ac69982e11a5e0b7c698821d23a905ee0788d2902ce09ac69982df1a620b84697821d087a02ec04a80db00623b0c357828502f615fc2c084d908b634f2135cd3b094e34bc66d805301e234a40b382ed1a6e0b9c6989263014e036c3b3847d1d72063413583ef07e234ac7a38d3484d7498c88a826a894f498c2538d4108fe336c21e805701e234a403580951da23b3c34b8ead0ece34ec2bc905b0d8e004c002835508823a7c25a814f0295129e2a09263087a03c4694806b012a1d9c69d85790d8e0d54790443d82ce029c0788d29012a008c0148091037a06ec6a08d371cca0bb46a18cdb1a5e198469d4167887a350c01480230ece059c05e84a71a5e025469d80bf09c3198466d443d887a059c2ea443d8052008c3b38167017a02fc2708d37094e34bc02b80f11a5201ac07a80f3012a036c0188c3d0c9219342ff8d41037a10f469e8479013e1acc82a443d8b2a42ea0b3c66509c234dc21e8d3506d2059a21ec46d094e34bc02b80f11a5201ac04a809f0d2e3b443598ead1d9e171c6a18d3b0af247b4236843c8b8f036c73344e181e234a406d85c70e6e1acc2708e67890a120c04b8d4093e7116c2bf828489c31cdc35985c70cca03c469481bb094e34bc06d80310d623a042708d3d13e63d0c73344e181e2) (ReplayFast.packedGroup 6 0x450a2ebc6950bae0e82319c0eb0315171e2d383148b2b24ac5fb45818b4e0a3c1d782c48a831d3c377903b0add147e5f1914717b9094608f82508a1f047c009438587720cac1a8434f886215b208ec325070a04741a744e183be412a253c62702b21aa43c1444b889618143038be688fb0ee41258f5484a30944009445b87b23d321fbc2fb07ee1c242ee444b8c12181c3058ab317a22ec432b85291e9a3e4c1df8afd0aaa076482544498a062cfa220c031003e048221fc43f020a042c4b0443f9332040c52b443d9432283424489e2882f01dc2408ff487fb18ac319841087b7374c6c781531a350f362858bca87972f545d98bec86db0eac209436783a248f2027c37506ce0714138804f031600c41d584110cb639b422a404f86ce0dd402e81c504ca098c138826d00ee0edc1b081fd033e067405e84110c56446c1ea8181089e013c01a436786ea09c420743618cb60edc7cc42ef85a6425a173c5ad0bb509ae1d8826a85c30334750426b9f2e09ac2b942df8ab629ba148c31920da1dec72a426b95760a42108c5a7051e168a107c1c514ea03ac8eb41ef8bf617cc1bb41bf88e6070c390417785e23fe20b3c0cd02ed04ae1db8414800f11cc062846109ca05e435a86b30e4e1a2c222800700fd03660678f52812b17342ea84830b45000e1078d3500060b3413d8d3280071ac40014013864e4242001c003041d002610c8fd48007336c06c8d2d042e059c05f8003025619e475e825b037e3b7c0048d331faa34c412e80131a4e02541ce8e5b037234a20dfc0d91a5a085c09586791d7a096c0018167017e336c02982e1012a1c82095c0d91a5a336c01d8167017e018a06cc2791a6900260018009012b01b403591fc8013004c693816701ae34ac0d980bf19b6014c390867900c9000e0098d2702ce02fc66d8d37037e000c69980d71a56055404a92510007059c05f8cdb00a6004c6938d37037e00243908679025634e466d803d000500260958d370026349c000800b001234b469c80030cf23af40bd91dd1a5d000e0b380bf19b6000c3b3836500c20d8416f40098256004c6938d37037e059c05f8cdb001234ac1b091d91a5e0d5c06c400999b601ac694806f1a7a002400080131a4e06fc0b380bf00061d9c0aa83f11eda3be40c686790cfe3ebc37e869f0d7a35043b181ef0a1e0f32095c12b041d060e2a7843c8257004c6938d37037e059c05f8cdb0d4a0d540098d271a6e06fc0b380bf19b60554695836101b334e401e83651e1219e40058ebd04b5004e0b380bf19b6014c001876705de12d400980d71a56036438a86b1025649341088d351a5e0da469b8d3b036a0b64871412b82ce02a4053812b030634bc13582db05b2350c69b83e30ba909ae0c18d2f01b23af409583550e4634c40b3801305de187435880d71a5602fc66d80531d9a096c696800b04ea1c8487481b123f5060e8ff812b802609ac69d80d90e2a059c00980d71a5634fc17784b5017e336c0018471087e40246a18d3d21a634c41698693036e060a06cc01304d619e40b3801301ae34ac69f82ef096a02fc66d84c91a76350423881b700ca0d9c0a782d91a6a04ac69b40139a760bbc25a82e70cf21c54699836d1a5e0b340b38ebd000634fc06c84710876004c12d83551dde34d2173c0030ece0b9c380814485cf34cc1b68d2f05de12d41aa82e709923502173c2cd19b6059c23d8367036e34ac1b0920105ce001c7af86d086cf059c05f8cdb00a60d9c69f436d80061d9c38091ff02890d9e78b800124010bbe001876705dd059e0b38d3a86cb00f490042ef8e02051a170c35500061d9c0a781312489059e69f924f23b234bc1668cdb24c61d9c8f4816708e2350c1708d3100ea0bac05e805b1a4e0bbc1b2806f21a634f21b2c0530e423b447848f170cf21b2c0028065026a096a177c1bf06ca34da170d1d91a5e336c92791e91a86059c00182e11a6e0bc417783651a4e3d440398d29037a06c46a092271a550d960e08f371a810bbe8ec8d2f043a01b42388cdb249e0b34931805300061d9c3908ed11e2e19e436584b500ca096c0a7813505dd0b868ec8d2f043a01b42388cdb249e0b34931805300061d9c17087211da23c5c33c86cb096a019412d814f06ae0bbe0a38d2685c311c466d924f23b234bc166926300061d9c0df8d2705c2096c3688ebd0cf23f640328007029e051c25a8f5e85c306fc693835523bd0b7e9268d2a82ef0b4476841679a7634bc16680591f9211b4001876723e2350c24184851a7a3504037842302ce1a5c3908ed11d5a19e4767843b240e0d541b3416780061d9c0db81c11a56349c0b38cdb20121c7438f8ead0d06019416f814f02ed0aee1c5840e842305541b641839ece35020bbc355028905ae0b58147028a1314265836482cf000c3b384b5027f05a40a34097836e401a04ac6a51a5d000e0188d3b012e34a4001846d08f611dc1708d40800734fc33281831a76059c6938095000634aa04ac2111a860aec0bb8d410cca060c09f8d2f1a76059c6938055012a008c0148bd919b634cc78b82ef0e3a1c7c756868305ce04c403242ef9a7608446a181771a82060c24280971a5200c480482e187fa34f2108cd3b027e34bc332809509c1060e3328d3b02ce349c25a813f1a5e05dc6a080971a52036c011802905c206cc0df81371a56))) (q (q (ReplayFast.packedGroup 6 0x192c284814f1b6e135a434c05b1ca61de439e860b029e375432584d710ca149409a8869093612fa325c4d11eca481442346399b1a0fe402d805d0c723754450864b06ea36c445a464b91420fe402d86391baa36340a78023002e41d4091864b20d222d4268920f167522d60a784d71a86149431284f711161de440d8495026a40aa450c3f900b618e46ea8d8d029e008c00b90750246369c68c805d05da20ac45089f30f1a22d42bc8f3713c5228602e805b077e0dd445084f7078a218440d48a1877e13dc4508861864e2ee231cc82b1b1a053c1fc805b0a1236c426b8dcf0aaa2f4484c89f30a0618e42d588110e92218231ccd1900b6017417689e30c7215e445a4bd19b9e14240a78023002e0fe483a81231a32016c02e82ed016a0dd45e88f311f2e13dc4f185791139373e0a783f91b62135c2848db78cae15526d8c4d11edd0fe61fc8d8d9106140c42d48358a063c721fcc0b10146053c1058a75033a03ec10983bb03b218044158d8d0c1636c46db8f2d0c4a1e0c3c283271cd20e8c1d386a90e160efc157815907f204d441a4db79b1a0d5405880a3029e082c53a819d01660fb486a4db18162028c0a78fe29b1b0764415805d00b6363440a8503102136361ba9069077e180c7c54d8986ae3f5a6c3c5791cb135ee1e289f29aeb186c83448318ab2485a415c8310a0620aa6b7c1fd13e1353e2fe8d351a970a541d346458b4e0a3c7cd83a50be217ec19681d70c6a1914755439f873e17fa3b3c3ab07ae47e43b34d438c12182c40c4d4183ca4504064815e8b0716b42c185da9a7f11843ac4d3d80e6444269dc6290c62106204bc549012d2ab63048aac96db10c47f74a3196da28c2572c49b15c934e62ff8d35895612a401a46b19a961ac46a784691bc904b609681b31b6207046f44d318a0e2ca2697c47108ea11bc7244d2d88ea17642474bbb81ae101418a478f8c0e16b474e837123062acc3c091150ce203442ed45118e9e1d7c81c8463206d0a0e10884831d55087610e82d305050b0e1d7828f058510361dc902c855334bc1548d9085b701ac3c742a99b1e11cc02b8d8b19c6032c1548d85059a47a46c98d89083a00f41b2868b1e3a19e433e8511200e285c6968d8c8553032c239805701ae2eec24585451a6a34c438b8ecf0e3e1c64341840d1ad2070469c8699200a0b2416982db1b0e360c6c981c9080a0aa41098d7b029e3be269cc00100c5103606b805718b6071c0b48f63041a084c6c3840d0386401416a806900de360c0018d8d1a6f44148564d358a8a035c02b84b5097614442858d69027e071c0b48f6301b603c41068d871ade063416c8d3380d63aea5ddc0570e5a1cac3948ecf0e3234c425a84bb1ad204fc01480f11ade01ac0de872105920b6c92a8d9309062eec6c64d319e723622697cd911b1e11cc6ba910f019e122c39587191a5e0b2416982cd05b6360c6c28d931b160aa46bd8d3119c50aa611282a9052e2f542bf8d8d0846111a698c03b1e3934be6c7910f1b2211cc6ba80cf09161ca43968ecf036e015c04b87211b1a00346978d9324ce362a697c06d1a5b434c6c1409788de033c04b8f0c8b0711742c143719d3a3df4901426786e2099a4c4c98922c1238e2288a58918f10fc463810d11c534ae2838b2c931314144c44d2988ea448a693d1f31f510dae197836a95af02bc22884f109e639942fc85a494b3148c2784a1780da0b2c7684a0d942e28324cec65907ae04aa4bac3831f791e663cc911292e7186c29290ce919b13fc4c148cb89061152464c8cb119a26740818a5a8e0f232427d850715ad091e123824d00691c161fa87050e0e1bbc3be8f9491cb47144c748c992ea13dc4b947c3933a140c4c5410591921f0c082810314b1232648e88c9021a239268dc0f324b52ab6305860515592fbe4958bee82f70b640bd413d836604f24dfc1b3137d345e036915a947b00bc51e4bc5876e2f12682c4772115336e22e9252987b11c479c413f838e04fa493c391124d1936326914c97ef0e1c8bb4bed806e3d0226dc4831fc100b631b84da804300b40104b7987622de251ec01b14792a2e0ff8a8a8043006401049cd8c0a27325f3c0d3213d0d9e274836697c70134748413b837204ea5eac2eb0b323e025e8c5f521b1078e0f181e103ce25e20f1c1e311f12f2e17b85b50bb91ace1c386b2894f04d42534bb587b210421c4c3b707112ec613285d095fb186c379832d07c644d2559cfdb0c45295607d84a6944304cc0978eb68e771cec7ce4a19877e412a50bca17182216dc60a4a178b5e16c46064a0d9826306c2d68c1893e7373c68b49e39c16375c0aa8d1e86fb0df40a24961836e06d43c645338a6605fa461c2eb0ba91dde1d8818523990bb66fb8dbf02aa342a133c2ed04cd0d3e2ac834e8eeb16c48ed476787ae1ace35991e28ec719641d591748eb711c4246468d808610d4346807e8e6f08ec3a786ef233615ba2f0c5570bc240842cf47279c1e38441ab8db68e03132454046fd86261062363c1b303d51ad62648ce08d671964209841117b21942358cd4b1bb51a96053917c8d43230c3508105021a2382350c9170206294a34ac0d301191a4e32d903e8d2316bc921438987124052347c2d924b911e623c8fd08d17480423890808ccb06a402481a68097013402581aa8cc301bc81240ef81de) (ReplayFast.packedGroup 6 0x2f9c6ca408b80ba016c0078cf11b821a3c05880a30116097c6d1878304261aa42a28dc302b221dc23880391069022e02e805b001e33c46e0882b1b1a1a3c1548023002e079c0f281db02ae211c6b284d10f12049c44788771b6a0e0c72a8609092a00ec411877909ee018c37b873d0cf20d6425f8741078a3c4a007c82b1b1a022c0d6800f03ce211c268888f10ee395430484950ef21cf4866847b097d003e0d68093013a03840458d8d01fa063434782a904be1dec3c186ef0d52056401c80630cf219ec75e869b04c209741aa800f042e087c1ca90fd20320eec1938111077e2ee427b889c84bf363434780b10146016c01180171caa394c447882309a23cec43b8213024e20240858d62835b03840458d8d0d1e0aa405880a300b606b415582131b5640cc6d282751b42085c1698e551ca6097a169cef110550aae04580e1035a20ac6c684d1111e21dc72a86090ef21cf48669033228106b64158d8d03ce07940ed88470752134416c82cd13ae223a070c08b1056363402d8cfb035a079c42384d1111e21dc72a8609092a1e143bc86ab0e7a056c25f80fb08f603820d6cd8d0d1e02c4051805b02ba33bc35582130f0a134472a888e81c3016c67d808b01fa20ac05980a303b207940ed90ef05de0b641668cf319f233d41cb82ab0359022e4158d8d055202d4059805b0c0e18943c186a901c207640f38847011633ec0ad857901f633fc13d8b910baa0fc432b8cf91e6e1552045c82b01c2079c42384d103b607940ec82a91b1a181c312877b0e9e1a3c02d802302ae0b4c261808b007600f42058d6b0f1236e2205c4d10aee10e42b8888c8117211c2688d8d1056181c31287810ce203f40c680630cf61a1c360846b0816022c28a847b08723e1444a8bd71115145634782a900b6008c00b8d6b0f12049c6dc83372005022e05180170115130e30386250ef21cf427b886508721454261446b80fa01fc268805b0cbe11ac6f0465f8af210e47dd88908817016c6a684711aa10b4e1548d8d1056181c31287850e161e0433880fd031a1a3c02d8023002e0b4c20580630cf61a0c34386c10e66197c358879d000635340938579066e44247dd848f1aa11e760348e5d1e120b641f946b19b1a20ac30386250f0219c407e818d00b636e46a2857900fa36ec7dd848e8cbf0aa420580630cf61a1c07e818d0d1e20ac02d80230f12000c13a806900fa359c17a8f0888171a3c154805b004600ec01b80030f123512169cd8d1056181c31287850e161dec39c874f05a615dc32f8001007600f42b8840b00a23c5c43984950965197e42382d30af213446c6882b0c0e18943bc873d00c619e475e87410cbe3c24005879b0f3a13dc12d84950e92147425f465f9b1a20ac30386250f0a1c2c205c2d9059a0fca169c0fd0d1e0aa405980a300b6008c6b58789034236e46cc803b00d63c2416682d31b960aac6e340e19b1a20ac30386250f0a1c2c3c186a90f0219c407e818d0d1e02c4051805b00a2005c0ac815d007203846d582130a9e15146f08de3019611cc90086790cf61a0c3438733091e42bc03e8bcb1a9a0b6c5f38d9881c302c434780a30552363430386250f061aa40ae8159007215e42bb88690426153c3bc877b01fa016c028840b1bce377423d841d04f637341668fd9019219e438a82db1e72367425b819f04421dcc6a880e100d2197a205c0b10d1e028c1548d8d1056181c31287830d5205740ac80390af221a410985450a9e102c3c2870b0f0219c407e818d00b6005c065847124023c7433c867b0d063b7c3438733091e42bc03e8bcb11061ac45f388a111264972450c06f00d6366a449cd8d1056016c50c8d96910702d40138457110615fc10e488380b6220c63a8d531a6e3722441c05b0b1a434c6a48c6b215921a634780b50166016c0138db31b5e36a4238841d0d1612d426b85451e3a11746d685d517ae11523d7cb911e6e0fc467240fd81fa1344423850101fa13447d688468f5b09e400940fd81fa1eb43e640fd8d1e03f428287ae81fb02c4051868f0416008c00b812310560aa402e805b03be141443b879b1106219430388691b4633bc6d58d630c7210dc07e8f3504f23682434c82b1caa1e0c35488770c0e1e6c3478023002e048c05880a304160aa402e8135025e20541c187f7208a45546a08cdd1ae235dc21b8f348f8f181c2d68ab28f5b140c3e343f981220182154c2a907f21a3c3d7479f8f5a141c3cf468f89aa3e0a325c7c50a0e204218ad0d309d90aae15583148c73031c064914087f30aa427e8503108e13543d642a99056016c0118017029e0fe43258127168e420c2a784d10552202c449810b1ad2362c25d8d908553016c00b814f0046049c2688b470a9e01743478639021635f428182a88c73016c00b814f0046049c5a381d900ba18e2347c05b002e053c011812707b613442a2860b1ca61dec3bc86ef0e7a492c3fe8495026a12fc6e88cf71ad211ec08488348c970fe40a7882b00ba016c011801711061fdc093879b168e420c0ec84d107b6219472a877b0f0a1bbc38583f5077e0dd440a8e8b026a0f0c0838dd119ee36fc238868e8c731fbc3fe83751caa0efc7c443f9905602cc058805d00b60fe41768d191b1a18e4325888710d220541f68d7a90d3017402d8375077e361c43b464b8c9635d440a464b90d2)) (q (ReplayFast.packedGroup 6 0x16c011801702620484081815f043e41d420283751a8601ec3ec81590fc901ee081805b02be01740038025002e008c34781310242087c83a840506ea0f6c051830d010e4114001822100f611a43e087d30ce61f32110c8410fe22044148883c843f057c081868f0262001c10f8051a0ce001c02e805b229e0efc3478050843f1ecc304821f0f51057e347815f0f3d087e3d28319208a3a620afc103000e0e1c6a181310c9605643e98be90ff905660ac87c105221f320accbe90a0a1fda081c01700461a3c098812101460094003830d010e1ef43f687d71016040c0ac80028263009400383b3071a04c413b835282b301ec42d4133883a10d2098c68f0046005c0914129883a3ed2058c65b040e104a012c129004a001c1c680b114e904a60128d8d000e01747b7838d04fa21cc43b8233230502ce3058607104500966c68007004a02cc1c387ef0c1618943bc873d07261e943fb8f6f000e196c30584d10fee1ff424a8505026a1f0431d84be8167017413e8233100a460c40440259b1a02cc012800700ba016c0948387229e2fdc13e83bf046619dc45588b1226e229a094c02500ba04a413e8233025f207c8c188228253001c1f78279103e209c4118e870f1e2092012c007004a0e4c1c38023002e049c40a800709fa141427b88470f8a206c100906e804b017400b802504a609f207ec0fd10e502ce6c6860b0c4a1dec3c086710ebe1bbc3a780b310e621fc43b90ff1f6615643f09043046620f42c18e8710f502ce30586250ef61bbc3a78503016503f692487b68167001c1f7885910a221347d990ff04661f6c3c78e8710a902c60038023002e196c049812902460ecc81140938cb60edc335408b871e29d40b78bc680a31ef43dd87bf226e1ee2013c13103864062005c5ad1f75001e003868f2161001e07e868f055202cc058801700163e0c268802703b205440aa90a9000e219427b888b00a20eec1c1832720de2ee40c283ed22a606a42928f2d220a13c2028c68f0046005c093906e800f002c013815502a2001c6c6868f0552008c00b813500a221dc40a8383024e339c436906b1f0a221a028c2a9001604d4045850300a1022e6c68609092a0aa44158f8309a2022c3bc80070ef61ce4005802702a2088425981550d1e016c0118017024e339c436841d0d8633ac676827b0f5d01461c18810804f0aa46c68f8309a2022c3c186a90ef61bbc0058027026a024c40a83830fee0144083815f00760d02028c00710560aa46c68f8309a2022c3c2870b0126002c0138135102a0e0c3fb83f50ef61bbc19d817b1d7a19e436887330d9a1bfc36483fb059a1e6c43b812f026618243bc873d0f021d4c2a280511fb2198c24e84370ac212f469183cf01a211cc84e848e8127002c013812f026a363430482a910563e0c268808b0f0a1c2c3c186a90ef61ce43bc8007092a05640a9810b0212087c049825f044205ec364832305b21dcc2ac8577048a342212fcf8309a220ac6c68f890115087e4158d8d1f06134404587850e160fd44158d8d000e3e0c268808b0ef21dec39c87830d521e143858027001604d40ac810b077e087c27b87fe843f1a3c154839501fa06b61d8909282b318240ac815e804f36344158f8309a2022c3bd86ef01fa219401387fd021613dc19e870511160c5c1df8fc082b33e3424a82d9044212cc12d83fb007a02d675e86791fb1024e44783831c0d022e3128e550c0e223a013c00700163634154882b0706362440c400f88e210ea003c68f105602c4051805d000e211c10981e71bf634046ff8df9007a107477d868a800f002c00784d10a8a3634415805d000e05440ed81551a1e009c25d888f10ca1cec049402780ba002c00381550d1e0aa4011815119be005c0938da71a2642a441581e503b2003c07e8545016a028c0138d150a9a18d40458d1108ae11542d384e91e9d022e02e8d0f0116122c396872b1d9e1c648048d05026a13dc1c1881481c30bdc3e3408b80ba117468640078016003c07e85451b1a1a3c154882b00ba008c00380e102b2054c0458dff1ae2380464080cb1b4e1e242a686351be600ec90086790d061c54399848f043e37f480481330359087e05a80b301460174013858d08ae380c2e385d91be906b60378fdf1e12181c17b85b51565022e2a2818d016a0174013854f1c6636040ce81a31bde35640dc80e5006e2fb478e867908c21ab40458e3082b30174680854f1a290386005800f09a215146c681c10976223c43286070c4a1dec39c809301f6042c3fe80130466460c446409389ee146c3a18ecf1e7210ec24c84b2800f063405a805d004e38b46878dfb02a6153c6bf8e2f033a068c0e08ded1aae03945f680070cf238ac356808b88aa13640bc400f80ba003c23884731a1e38bc0aa854f1bf5003e02e8d131c5a055423d8dff0a9e38ca005c05d00b6003c6e0800b08e2370a005c05d00b6003c67882a91056024c0f2868f0046079c0ab8d650f1236d401d80630d061ccc33d86c1002e049c19b81db1b1a022c30386250f0219c46e1848f179609ec7848dbd00160bec12040939b1a20ac04586070c4a1e1438587830d521e04338805d00b6003c6788dc101fa063434780b10146014400b8da302b2084c2a780390a8a370c6e29201019611c433c867b0d061a1c399848f215e01f45e58d4705b6) (ReplayFast.packedGroup 6 0x96213ac2751189259e31087830d521de439e8135094e13040ad81e5083a239a364c77b0dde1de487e86c91d15258e0ec8db689c3077c270835702b909d613a84a681670c9c05948118cae2042393cfa30e4d061e045818680a3409c0284245a04e091207ed02701f9251e1da8d6e925b034469641ed819e07b2155c3af05550b8e1718bba921300c451e43eb8cae0faa483c36f1a35015602a8a2091f3016478b48e780a63b82472c0371cb9198602c8660919b0c9474a48b785a234a20f8c0c703e115c60388570916b182c5f448b1819a48da06cc1b701b122be2d391b08e7f032439f41ed836e07b2455caeb20da23e2364c0450dee0c6487086c891430ebc45048a784ee024a450c8e72371227620281a6912b04d40ef8a549127156c7f684ad0dd50976023825c91231e1438587810ce20bec8148fba911f1414462488d939214144a3488b95ca2b8a364c0ff04bb1bdc09a8e8906be085c16c825d0d92198c2b2849d0dd5221e28184fd1691220e90d8b8a90ff30045fd85b7181121ee45b8f7f11590ad615a8fb681670e441d680b314e91ebe3d7850723a520f64be883d0a0e13ec58f487790ee21e68c8899690ef14142838b26907b25f4472482b905620f2384c3b5061a1c22439c93711d60f1447b486d859a41e2434cabb1f511fbe8d391b28fdb1fbc3f648478c0e211a432c3271ff92186912922290b729f42818a7a90ab2c8450743538656093c124885486570eec7ae8353023e0caa42cc02506a121561dd802506560d323e1c7c30a0a34aa428d15f0a0a140c4b8484d909a2a142838968909b141428189668b6f16dc3a448478c12182c55548419082261c27c89a49083141c27d8b42907b34c44cc4835824a000a415c5050a06261a414c3c50ead0b8672987850e161d2423f914b160a06dc17047fb8c161fea413ce8b14ba05448a548258a062a32411c50512d5207e10083d48ff70c643fd481b81d2488240cca811785205628184f913d1204629485549017140c5af48098cb6397a402c30d01251fae3f587e48f831f043b4c4fd0ed11f860128974828305041f083748fb71f6c3f043eb8c360fac29686528f531ea43fe47ff95ce13dc57d47fda2e2264a3fbc50312111fc6574850315b51fbe282850313051fb68e889948fd713f449647b98f7206b23f2cb4b0a062e223f0c9a90a0a2e223edc501119914ce25185328fb317e42764403814a100a3ebc3df07c202f23e9c32506d2051c074834c8f9b463487d47c5a30e296a3d1c7a317351f065c684ff16511efe52b87bd8a0629123ddc9e724691ee67c3906e8f6f3e4c24290e68f670cb41e8913522cd0c4e4d98505172d082610483870626103a3d7c9a309f226021b6c3d106d91ea6282916e8f4b140c48347a38a062d6a3cfd23b16dd1e76540837e8f370f8c0d646b38c360f8c3598afc8ecf03a41bd411d849e04723b1c3af1d891bf610486fc8e870c9c1d58e77071a093c73d8a750e7703ac091472b8b521a4a384c3930e111c9e19382511f3606041cb4719830a0ec4193886101fa075c7d4405d840e0172095c65b040204aa384c65b20451bfe01d8edc8da3181c7f946cd87263dea335c7870ca1061e33581868d67028c8e746b1802e0dd2355c0a90172082a184c17d061100fe01f89628d371a6c355846108ba356a355ce4108d2357234dcd5f1c8a1194721468f8076017a339c3b70661083e53690f6830f0f5c1c6820f0ec62f1c0c3831304190c2e189830a8cd7083c03dc52500f5083e1eb90d5071a083c5e3465f84663eca003c0071a9d192e0038d3c8c8b001c69a463b800e1d9a2e3c0071461163e0038be2848f001c123458d800e2b5a1b5c00706d515e60038d26870b001c1c24417800e105a077c00701dd15de0038f8e82ef001c0bb4571800e46d229fc0070a7d0c2e003830a8613001c18443dd800e0f722b0c00717b114560038b788987001c4e2432b800e0caa197c007065d12f600391f2894b001c7fb4499800e3f2a244c0071fd111ae0038ffa8817001c6cf4405800e21e205ec007017900d6003803487b70f8c7a643cf8ad212921d4cfa30a4a09121cbc1591d550e3e1b490ca86b345145eb43318c36001c1ec86b2864714ac74643158b561e2a177c5091d190b4e1d7864485570a3c747821085530ec47e3857284eb03ec0094245800e0eb40c282451f2e047c6a7426183b241ba12fc0071a6a41dc01a424580260c9c1d6818500963e6c76542218b1e195210fd0f922d6164c87a415f8bfe05660038f2a82633e5c0c28a0881670454059412f897647da081c5251f8903f612880508167001c5c140a3800e09244e785691a71021e85787091f7501ee8f185f50cb20f5c32a83ab062a43c202ec393081d016e2d3863480a3001c87a8f97051634d2012c007023e0cc2011c0e9028d005e51a8146800f009413d8007004a09dc7344007804a001c186868f002e1e8c3db87a50476014200bc02504ee005c3478023024e01ec003830d00ba016c83a83db080a08041ba8847010e22bc05986210ef61bbc0518f73004a001c186868f063203f411d87eb09121f6a051c7ef103e08ec3ec408780b601740038025002e1a3c011812720ea10141ba8727025e20a2028c0070d1e1ef43d28ee700a21ea203dc07b1f3e1344423407b804a001c186868f00ba))))) (q (q (q (ReplayFast.packedGroup 6 0x41e72987790c16041a098c8f7249628b2088c0270a062b7c3c78ada820f0c644494027804e0054268897e804f041c00a8111122a009c82883c51736483c3f741119ca61e04338860b002a3fcc7f6804709a246b48d787c109b244ec82c82e6820f182c5738ae90ab618843bd87810e9e1d7c338903915aa160c57640e1a1fe011c7bf855b0c160c64745823914de438421080e30cd2199c36c866d09be00ac2c482d70501009e2688b86802b009c00a8a9080ab426c5d34027804e211c00a86210ef61d3c02a80e1020e2efc00e8505133d041e00a8027108e0154310877b0e9e03840838931003a223a083c015004e211c310877b0e9e1de402a80e1092a041c3c2870b0e7a1e043388505026a433425f805908f604444d889b50faa254c13a89b90a063a0c0f181db179639847264111908e125431087790e7a04d425f85090f0a1c2c72b801d17f2300450883d5213642bc4b18c04820f2c2c282801d12f103865ca891915d62dd45ce8fb3046600740098895132d015600a8027108e1884070810700aa140c59a4055802a009c423862101c2041c02a8015004e211c31080e1020e12543bc873d0a0a04d425f850910f203f48d14107908e18843c186a90f0219c43a9877b0e9e092c5ca887d12322dd45ce8559002603ec5d18bcb210e3ecc02385bb087216cc2bd40e18ef21cf44238aeb0bc62bdc282849512f212fc28480fd1fb9009e00a8a91002a189c3c2870b0f061aa43bd86ef0e9e290c18c88ab22623a2c01386ef24960156281890a804f01143cb80fb172a2c9c43e891916ea2e8c5ce9087047213e421681351d0603fc4738b7f04c2057200ac0150222137401388470c421e0433887530ef60cdc083849509fa140c4098a9320822a3454780e106e20b9c3b98fed085e10cc2dc82231e3a12c447487850e161e0c3548e8300aa056a083c8470c421e0433887530ef6095c5544015804e005454b8503150d00560888027020e044426e8027092a182431387830d521e0433887530ef61d7c32f8ff30ab63fb47bf8503085e10cc3b98a1f1526203c547833904360c7427e85b905ce350493280148223009c5518a9d0c4e1dec5428511153d041e28188e8804f009c08389130a06240a083c4dd1ca61dec3a7875f0f0219c4013810702620cdc72987810ce21d4c3bd860b0222095e3af8ff30ab63fb42818433166e2ccc00583710b5a40dc10c857b2012079612086c50e3904c65bb8b730abe2c742c1903916e104462818b30820f009c729877b0dde04440138e530ef61bbc52590fd1d16041c07f8b7110ce218c305855b1fda08e45378421002a2c7427c84a08223492c2818a38804f137472987810ce21dec3af874f0262009c0888109092a1fdc1dd83371ca61e04338913d062e0c8418f81e51266002c1b887c711aa09fc179824b205e48a473841e59ca61dec3af860b1fe63fb47bf8503085e10cc00e829904821eac7ad4111922e246c2af89010b0640e448a41098a06141445f4027822204c426e8e530ef21cf409a90cd092a0424429880b004e0c8418f81e501f61eb453a41e5892a04d472987830d521dec39c860b0966056c01e8966804f182c09a8e530ef21cf425f847b0dee1e04338877b1d121dcc1af8027078215942b386c321de0bf42ee41098c1604d426e8e530ef21cf424a84bf219a11ec02c87810ea61dec3af82590dae44f421b887b06420c7c12b887f0c6e04240ed81e503ce1a643a284f70a39042609a8e530f061aa430584a702ba042416f42578c1604d472987790e7a125425f90cd08f61e0c3548fed086612c42dd411189ba04c41d681111ca61dec305825710a62e4c1938ff30ab63fb41198773008e0d44190831f01f6259a12bc60b026a394c3bc873d097e130423d87830d521e043a982590dae44f44408b97062e3fcc7f68233008e0d4407d85ba82230cdc72987790dee182c2f3849f21c204444298b931fe609747f641118c1604d472987790dee179c1af849d093e1e0c35486d704ae04444408b9709c23fcc01d82df8c72239a088c6d7172e182c09a8e530ef21bdc2f3835f04ae1e043a985b91d120f04870849d093e1e0c354877b0ebe3fcc7f68f7f008e16ec333869d022104c609884950d92198447082df125d19862af86608d9304c426e8e530ef61bbc92587bd0dae4622330ca6f0973140c46d413189ba394c3c087530ef61d7c377860b0262245c48d88dd0abe09642d690370f8e0c6487e8e8b14de15f42bd82fd042e011424f84b90cc20f0c80c41319ca61de437b877b0dde182c09886d710a61b2452946d7826a394c3c186a90f0219c43a9860b0abe09642dc800b06e216b43e382e70afa0bf402b825713f20a040ed86d7094e057433e8039240104c609a8a57173e0c647458a5d227a03ec21f8bab0926126c1d88b81158204c226ec85b14fe18843c086710ea61dec3af84d70a8a13745718af515f2157c2d690370f8e0b9c2bd846f20120344767872d0a06122a26eca7f0fe218843bc873d0ef61d7c479813511ea0dc481b827f0f1e2b9c24a8505097e25dc28490f509ba2bea47acaed0a062b7a479c8fb0f1e23da462c8f50a0623ca32fc6210f0219c43bd875f15862a3456285ad206e117c2ed42758cbe09d22ddc135094e056c0ed81e51e1116e62af85b9087215ea12cc55f0b76) (q (ReplayFast.packedGroup 6 0x545068215010e3054608893f16322b4460d860d13fa0f140ef8757137a09fc54d83a6810f085400a80871832304c50e8b1b00161dac2888b6a810f0c9c1d68015141a0c5400a80870de206142c34087894e021c4dd896f12aa465c73f800a810f14144fa891d03be021a18ac0150629124e5d0850316c109160458493048a12fc04586f1048b0c9c1d6818510d2091225fc4bf0116293c56686230f0a1c2c3bc8e57209a041c5a98b0521360bec40a89e0897f0c9c045824b051e3a1c18388a08927022c3e18989159a188c3bc8e570fda20ac428909b109910e627686f087db2e642818b588797077c4dd42318e321bc210ac015042a08c46038a13158e302c5879071227d0f061d083ed06730e840e783a6862b2bbc2818ae08503169c8d54231961e2b1c1e28c0a842b0854603422f92de141c54a4229927a08a43ab8934845324f449f85af128503be2b580ee81270eb404940ef82b208a403a8338812703bc1938aa11cd2024c04580150492061e3bb86f081270c9c30080ef1f460d4c27085330c3e414c0458e6914ea146408b824f0466154c55084dd02b217fc249822f074209fc04988c5062a2b3427d8231121a1dec36d82a311a2140c46940938466024c0c389f2845f08bc1e08ec1097d061e1df83a30742068413f869b05020f2c118877b0a6a1b6c27b84392306061a1e5c69b1fe20f2c57089fb16710a06271853509ee0a045964535967e460c59e44e39fe2138c581453389a2138218ac31511e2250c1e288fc89f718843bd874f0aea1fba270c0ef1f460c9c1a98aa107aa137e8d684dd830a12a422984f2897f15a425f859d08570e7484640bb817645421eed24717e90f0679882f122a10ece28f84f717262e6c2d88b96871b12d43454345814e02a42ea42298b9a05642cb858b015a08a2077c0ef09aa25fa191c453085503be04583271cd2093c0778abb1cd2093c53a812322ba20f218ac93f1272449449a4187973e27bc1518ae881df0c9c53a873b1f51024e5368f110745022e04983b3071a3e8c045831501de0d8419183dc81df061c049408b8126022c07784d6856b18642e4853481df0e3404986190c75024e04984d501dd085660585af1805024e1c68a75071a03bc1e088a7078203bc049834504660ecc1c6865b042a09ac208826906e9024e1e0824b049203bc3008fa309ba0094395838d012608041b08fa3049e0ecc18a865b0c02202415a84c3211a113c1ce85551e6e12fa135c3bf04d5137607783c104961d0c127812301d60ecc1a283a70c021a4c2c884d10c3e286a135c7a910561fb476987c281df0e340778a74845315a419c82290ba903be1e08fa3068a093c124897f01de46b4322826a897f15a42d240ef8782092c7d1824912fe009412780ef07aa46b422985728967299427744a796c2141c4db44a188622ea224eca711751125e495859517de142c5e6443f921e140c48e44398d362c8a21bd16707a20f36540837487971a6c54a43c1871a39a21afc0950b3d0d3619c853d012a15a411443398b3e168403b8158855b0ab41d3431f807200dc00143158cb61bf2189c313176e2fd428b83ca86272ecc1e683ca842b0d2c1a6804d04290b7e17285d085032c7428b8b1e84eb1c0c3114261a326252a12ec185076215cc52c864504af101433241e383c6141c4a641e3929213ec4ee411b87c625ca083c62d23850056083801481c308cc33b401590aa09740f180e1002a21dc08d825684bb038452183190c163a6407d81e3002a21dc12bc1fb20de29aa111d1a3164d078e11180e103c6140c111c0e11105086e03a80710589038608380e107aa25fa070c0e112fd00ae7bf802b0b120b5c90a40e1802a249c07041db8a06277a087d18b14a10386070810789aa0052070c10712ae041c00a814f12b6268407041078f3e063400a814f10c203863058ff31fda011c311877b0ebe3dfc2ad87790dee1bbc18c8e8b047229bc08390e101c2127424f810e826f0f0c09b835c82b7125c44541119212061491a40278bea433a00ac02709a20052013c02710a901562d7922b2232478483e85da804f0154013887680ab056c013801500aa182c31087791cae1e0433883d5003a28446008223062a3eea02ac1db049600540ad80270c1618843bc8e5703ca044402a85030435088e6008bf92136301210dcb6316ba426c5b34055974601545ce41e59106140c0f1c4fd1699076e30580270c421dec3778a431d1603ec00a83af03b62ad453541db97a614cc0c291ee82bb1074345415b804e2b742818aea8263231c21f891a82233d344088a8b1cd1009e305802702b604c431087810ce204448d485050626254400589ae8223182c31087810ce204c40ad8027002a044428284fd09a226a44a7800b135904c60ad80270c16005409883bb03b6078c310877b0ef21d7c72b815d1612219458841e382b60072098c15b004e182c00a84b50c421dec3bc87850dde395c38581e3003a04c427e84f70a06079488387490b7a16fc8a58b0512c2033428d87351096213c04f41e594e6492c49b41e382b6009c00a81db803a483c8d3415b802a13440ad8887004d05762818b5b0b6e2d520adc015004e182c0838fed1fe6156c14c815b09a21faa0adce530f0219c43a9860b096a056c268876882b7011c2d6837105ce15ec10c81e51879) (ReplayFast.packedGroup 6 0x3b5c74382ab0036073c0c582830a4611443ec4309877e46fa09bc13712fd08fe28287c8826f04dc007884d0f9a1fb430583191daa410c7738e9d047208fc2ac84b10ef61dcc41f883b0842038c3874137801e04242818507105621344ac88510fda1f2c3e7920b09a20c6433b8239047e410c74e8559131a10b4233877b0f021de42ef87730ce21bdc17b82fd093e176c09b85b31d6d0a260598eaa821304244bf411587b2186c87383870b96099408a86b084c3186c31d41098f520424184826105110c261c3865b07a23dea144c10907021f32130c9d504530984281918e821308a41448709001e2b34310877b0dde0c8418487a91056410c3e181092432119c48043218f52003c56686210ef61bbc41587c30f9a1fb442692192086492c45a846712f50c2635088e11d1623b2144c22909aa0a22151ca511d162a72144c00f0f861ea4302828905450c1e32b8c168577074c15d4227801e089a173c0cf1de50aee3e990ca856b02a42c642ab81aa15c2151c8bd111a3b543e642899f4a1f32140d039210e303a137c1af0a7509ae2d38e870b022f14038808504d6130c14185fb02b206047cd41178062045c1c2426b851e0aac8dd876309060c2212fc5a7051e0d7a12cc5ab0ec5093e4ea824b93ca140c4fb4249865a1e741d1424583f21062099c61d0265046e08d883c848308041b6422b865a0eac1e888df045604ca11eca1524420dd208ac3870be617ec1ec81150cd5081e10382ba846f13dc4ec4231902a2772117c45f091508a603d883c844302948fa421d8c360dfc77b8652830f1c8c763821c8167172c2e480bc811713fc85240138bf21672007c013001e0c9c5508e690492022c0c3808b001e004c05986f0841f12845b440fd8906193a049cd6d19d1003e0098b510126004c1c1808b001e1bc429280fc8127004c5a883830f5a024c1a3800f0c0216a479641899e92062208ec1c90ca5024e13c8383001e180408e820f0f5a0d0c7d1808b0a1e045c0ac8092841f004c37841e38b3e16842b4845483133b8c329411f99c2194a08ec3bb01172624009c01308fa003c300808b002a169c1dc81891e5a092c0f1834b0bf6406c195840d023e0ca408e41e38312004c045847d002a169c80d800f0496180411081e30686047c08b83cf02b200948ab828d20c209bc14041e384420e440c4827b0026092c1dc83510bf611f40078601011600542d38f2d20360b1c1408083010a0a241c281e3017a14dc2fe8619041e133a110c01308fa003c300808b002a169c1dc8f2d0722135a0f1c44f0b9216720c4c97f0026022c23e80150b4e003c1dc86011e5904d65c88d731a06054c6d24133879a0e8a08ed1ad0c8a0c8a08ac61b07d209941bb40b39f4613741a940a38c12181c5de401382660c9409a80131eba09241198975023e045c1dd901f011618047d187e1022a028c00e877701661e04338923f0ffe1bec1d98fba8147056426e85c7139a18843bd87ef0e9e3ecc05141158c362df437983e3079e2062059ce931d3a2ffa051d1b709ee1122009c0a3002604cc1928135075a39a453a88cd046603ac13583a2814704d40998013075a2bf437981891199004e04581350266047453a8115044239a412482331f4602cc1d683250c02028c8ac801304fe15a42e389cd0c421dec36d870703c60a8c42040a3826604747d181351cd229d408a822104660c9430082290c3a134c05187db12b61b444d54229939a1ea4310877b0e9e3ecc3f642219cd20eb47d183250c021aca10ac5b11f7504ce007808b002a0c9c7d18135044239a49178249042a093c11483ad002a04cc3f742218116003c09a8e690492005410a8fa3049e08a441e42158116085400a41358706022c00a800f042a08841d487ef0442003c1d6821507220c9c7d1808b02672d4c083904d0c16394c3c087790f0a19c4385822f026613dc281890513ba211429a8b2f167e210c741823d046e48347dd84950ab2410c5e583c30b661bac2178af28267394c3c2870b0ef21cf43c086710c1646dc8219183008e08c427c89d912022c7441f883b241a3eec7268e83026a126c1e1926909821c44099423193d22c7c2338e4c845f195c30c8529056a14bc2bb42298a4a457412f42218c02003c1d682150cae0c9c045883d0a4a18d4268884710a218943c2870b04420efc1ac422184420e8210acfa312fe085426f8352842b1eb44bf800f0c023e8c1d68327023e045c0ac91ad012737c40c280070bfd021e34a80028027473431980b7052e0ce2007c08b048a00540498a0d0722021c009827f001e30546088c0716322b4460d860d1051003e045809307220914043801304fe0a6400a8a0d066e085460c8c131176302c45c8b1b15a6157c9218aa70c2a1d843af874b0df21d443b58fb304b215ec2be82e70bba011c20e8471042e0bf412086bf0e2a402c390800f064204da10ac08b01260e441228087002609fc14c8327075a3e8c00a8a0d042a0c1c253823104520f1411742298c1a1d5c11483cb0f31129e5658c0d0c2220a2183cc0317fa2b1c2af91971d521612009c24b00260c9c1d6808b11420e9c0538307057a0c560d08f28842b005458a8b13161e2a0c41b8839042a1e443ca874f0ebe19c47d9920305ce47242ee42159ffa444c894875f07920f1c3b582e720ca1772043c327075a))) (q (q (ReplayFast.packedGroup 6 0x294655843b096a12ec6df90d3068a386431b8d170e6a147426c842708aa17fc018861b029900060698df71a1601647128473017e1cb43948ecf0562036400082db001a053c1768deb087612d454042b181aa386c0548cab059e0b441658e1d1c5238642cc845721e6414c15886490bad0c4e33e8bec8003014c39687290cfa03640008060861716642e942ad831a06446f580eb216d09a60a782ed02ae132440d8d7c840713246df41e59bee342c1768157058235f2045c00f10c22d4404589d50f3d022e0458b51235a25fc8cc821f0f3d022e4bf808b16a246b410182690ef2395c3cd81ad03f22b3c1df81e50c0a3eac3e042698c4e2d42101d1ad16a2022c4bf801503f3061414781f883fb437c2a58ee881f31aac352864b1e3e03e20fcc2d321e9045e12883270762060455282ad022d07be1c38fb0839f073c76b82f10e4d050e06386b88283003c5214133883e119423c8aaf00fd023630388311d3901560368f44809f2b4402a8ac4807f0eac1e8800f070e013c01f83610162090430e8f690f6500fe4bf919907560cb48e38331009e0e1c1e8803f0826103c31582f3026602344e686230f0219c413881ef0b3a16ac2ee831321720f72046c32d070e0f4401f808d081d04ce1f7832d07560f448e38331070e25fc8cc803f081e063400781330482125c0a785391c7a382413b81b51c2a1a3c68e413387a20e1c207832d011b050c1c2403f870e25fc0fc813322ce067c0c683d107de00fc71d8d5f04da09c4709877f1c6900fe196838707a2003c4bf81f904823e8425a88df0526459c0fe864b033e06740c6804f230202347428a25199e312c666803f18b502362648486809f013c138804f04d20e1c19691c722ce0f440a0404f84d2013c8b383ab065a471c19883830cb643041c3800f11be0a4c8c083d1081e0c2c7d082410406192c228808d0212125c70a8e471c6e3584150843c84d346641c1865b2359013e13b88df22ce09a48cc83830c52166c1c3832d001e0f448398241144a013a134d167065a0e0c32d8387001e237c14983d104d2103c1858fa10482080c325845113210c2e1c1865b0c52237c2cd83ab065a471c198829322ce44cc54c84eb08a20cac101864a84d30e1c19691c722ce0f44134814182660dd40a0913308a20c2a1c1c38307560e1c1e8841107120e16138813287070f441d583870826459c208832d238e0714185845111be164c89087b2848b07f405e413387a20eac196813304890d8e0eb849886b30d8c1ca431f863e01821a9c05900de11dc7684351859a42821a6c21f00290d2e0258225001e094a108cf9b0bf608421a3c46f08ba1dc21a1c03d00c20c440638dfe867335e468381531b5d0cbe46788d911ee3e9447f432b838e0aa2127c24f04f90ca62208121065e1d9a190c2c7117908f630d83d9047a3e4a120c387086e135c32d838706420904092432187a20c841c3836104da046a190c38706c20414138838718b60ff4349402f805e006c12942ef9c4211ec71342ab82162e5a12fca890699091e1968ed704123e6c1ef825f0ad206040ac8247010a1602115d0890c3a08aa154ca81096509ae1968ed684b32dac2188bac84130cb41f18ed6822b196c22d83d90f6e0fac1048115017901761ec87b707d60c2c02e424f809a094a122c3d121d108a6782806484473bb45f6421f801e0152089c1810226069a07ec41701f90446186811083b703a491a4111876e0e4c122408f88c6162202ac055011e044432c813707ae1b3411491ac82230c341278136811f0154313877b011e1cdc09b811103b61cdc85941db93b208044e38abd178e276c1c9829111a1044602a808f0c4e1dec28187370ef2272408884ff13d504462818737157a01ec4f489ef0a8e266a047c861026e080402a899d04f62f1a02ac111159e0aac74987791cae1dec3a781db061a0a64088813707de023c1c981f9081e0efc3c68e590a1216ac1778ee50a1a0c8402a84ff043e3a1c0f2421f846609342b780510aae3aac5a0408f9d261de472b829907de04dc17787c109fe015404783bf0f1a444c77285090a1a087c59a8feb0445087e10f8b3e811f3a4c3bc8e570452023c58f8b2704b218fa047c26b0551015674987791cae1e04338877b0ebe18149158ff31efe1a4411c8055011e1b52154c4f7168108a61db818505523f0411491bb128e17f480784171f2d09ae749877b076e09ac1478233074a15040c284f502162412190c3210a062cdc7f58b4286432ddc7f58b8085df3a4c3bc86f70c0a0a6409b83ef141e0c648708b4f05de0c82191c233077e17842b743219d261de472b87810ce20c84281884900aa2d32190c86f00aa2e2a177ce930ef61d3c13582331f661f92155c11110c1076e08881da800f06147cb8665000d076e43089d50117022c0ed89ea843f0edc0c289e7043e101c91a4229830a3ee419a9234822304dc114830d02561c2410083b707a60aac1778111149d0bbe4b685ed04bd058e0b185cf034d08a609b822905560d8413d812a85570efc177878c849f0f5c0954229849e1f120e7c28f078104de007811b046619dc3e6411b82361ea2015c4430055046e007897f026e073c08d87c2839f073c09b8e930ef61de43af8e570f9a21dc4ea8229065a0ebc7fe87ec839f04dc3e689d504520cb42c088af1f36) (ReplayFast.packedGroup 6 0x6340d1819f1afa37ac06f8d0b0196054c6df81c700fe084c0768e1f083a02dc71380f71c3a04cc77d843a826701ac38b8ecf0d5e3b449348179059238a4272840b0906388a07bc1c7007206941c6814f02960aec12040b7838e489c26486b501ea08f405b40ed802237dc0a78001038e084c0de81bb1c4e387491384c90d6a0f6407a80b7855214e2054ce1b2202386203fce1f002e00446fb819f1bd6068c6be8d0b0a9e389c0de854502a636fc0e3803901be01ac710841d019611c40318f091e3a239c34182c908ba3ddc399840b1c46123c24185b51c51017e0448d7c802f005c70f4019818a257c03f40179aaa11a402180a900be005c03b8e23083e10d400780290032053c3fa8127021635f200bcd0b08d2010c0088df7002e0d9478e867b0d0e140453c405f9a163554389805e8153342c70d8d55062611a434487250e5a1d64040910b05320a747078e291c3208945ea82eb052e388c2bf9252814f04fc6df401788ea11cc71485611c4d0046685801703b209a40ab8d7d05da053c05380a90022029600781248023003c0e9818d017202dc0558deb1c4e06dc07480c71c3e00f40088149124605fc8a492331aaa04cc22a8e228023387c70e8deb05de38840748053195612d426284cb014a3554024801102be404426640a983b209a41778e2102ae35f417680e9018e053c0a384b51c3e00f47ba8f38814f076413482ef002e389c0db81571afa0bb407480c700a6053c0008073039a29b4540837d096a0c546aa8069014e06340f09133073a13643eb8e1923ee146c16b87351c521cbc2418e251c46118424540a79c422a0425a8e1f1e721c5c3438a791c49005e19680171aaa076413481571afa0bb40a790db096a38841778e1f014b107478d843a80bf1a0c5f6401783b209a471381b702ae35f417680e9018e014c0a780010092017c0e981cd1bd6005c86d8ebf05de388425a806b1c3a0124038818d002208b401a841b08763b3c76882cf2002386a008ce211c323ae416a80111d9e10ea00bc04901d2005a02fc04905da03a40a781e5002f0c9409340018142029400085f7014e37dc0768d551a16017c0c68017029e055c0f28d7d064a0124194401781da355468580d51c36005c71380a71bee389405f80f70152386207bc053036e11cc50b867d1df902a60768d551a16014c06a8e1b002e389c0538df7036e38942a48473000217ec2fb85fd017e32ac1cf83991bd6387403583f11d69017e68580a700be1aec33e80a90686387a054c001014e02940a7832d03c9017e0768d5500be035470d80171c4e029c6fb81b71c4a152400080bf014a07b40f583f1029e38741b781e4814f029405380a908163554076c0171c4e3884158816081cb11a455f8a7880bf389400b8e2701a637dc2a480bf1b7e0bb436386bb0cfa0ab200bc0011c4a02fc1ba80ed1bee089c70f8d0b002e0d0c01e86790cf619fc35686870d7a03dc6f5814d14f2017c0f58d550a8a03541108e1b09b20fc40bc8e1d01ca088a0a6c14d0616355207bce1f01da005c68583430cf21c340b380011c4a029407b818b1f5e0e0a0a6ce1f01da005c68583430cf21c340b38df7000238940528191029a37ac71180f7031613648624167831a387c7128d0b002e3d2c0b38d54844f06d40d98e1d0447241c6df414d832a053200bc0ed06ea00042fd85f7014a32ac0a7801705d903b670f80a10152029c2528e1b014a102c6aa8d0b000217dc2fe8e25195611a41958deb01da3d2c80b819305320a846be8e0f009a089a076c0a5014e02a42058d551a1602842528e1b06ea00042fd85f70bfa32ac0a780171b7e054c2a78d7d044203b411182990542383c2c78e7909ba0f52111ce2508d2088a195c0a5014e02a42058d551c4a11a405084a51c36342c1ba832b0eb21a14386854f04420d9c1c1c4d907050cae00085fb0bee17f4655829d06550e0e8628e2286eb12d41a2ce1f1c4a342c710803d02b90cae1cf8e18855b3bf4685414d855a35f2000c0011aaa3884685814d1c4a11c405f8bed006e19ec34186870e6601fc280848a829b00040a68d5480030004185c0d304d2387c0b3c0d31bee035470d8d0b1c4a38842388059017e02a4053803d00c219e4341867d0e1a1ccc0b385d91c523cdc2e88e1d0afe06d416a8cdb1c32166471141679c4a1c5461e84b501a637dc06a8e1b08e2016405f8eeb091e388c2a283671bd601ac0d888b102ce285c70e8e2906163862134cdf704d2342a000c0011c420ac605280a70152389471385491bee102c6aa814d0562388c05280a7015238942a48df7081635540348d0b00a6035c70d847306560a64150829d1c1e38645ea8f811c5215fc16885d9116e442c28985c50e610cae05280a7015238942a48df708163554685822384461d62158ce250a9237dc06b8e1b014a029c054840b1aaa342c239842308c20ac469f86890d0a3b3c38690090a161112158ce2508c2029c14c82a1053a383c70c8f810afe111c18987248003389c0008d5502c3342c01b8e2508e63c740a6ce2508d2387a000ce211c4e00047118d0b1c4a389c70f8473007a0582006cd0b243a383a000c0d31bee06dc06a8e1b00b2389423980bf000224b471490d31c32285c0a68ecf0019053620e8e1e801b389406a8e1b125a38a4239904f01a637dc0db8d0b0152)) (q (ReplayFast.packedGroup 6 0x4262cf88cb0b45040e268808a81fb316c31a40918396024207cc2c708560af207bcddf1a42055470640f5867a290a075c6570a5a047418340a581d6067405240f39fca0e3a02dc3bd00b503b60078394819308cc00640c58c16484a060c1b5026500a60148116817f03147e940b9807e08aa05bc3b1022501fe303807e816b06e4764407b8086051a02fc03b016a0d42008c2fb03f9003618683b507de459c1e88bf7070e0ff4208840f2236196c0cf80d3038a0834084814f1d0e173414c8a0d1c2e38e471f82cf0e7e347a001cbd70f62149432b800300be07fc0ce90dd09e217d400680fd0021017e001800f02de0492001c5250cae3a9c001402791ae270c08589f48007017c0018525219e17d403d90dd038a13540c2820a8007017c7a68525219e17d486e8fbf0cae195427690d3001e009c03d80bf040a07fc06983950146000c6c78d831b0a338c6b48d911b1601a423982cb038212ec47c40a3820a04dc460405f804e076429281c9016e02fc10281ff01a645740a283bf0172040c2fa90dd073a1e2c292916500f6003c1ca854509b2028c02f810500d2363c6c18d851ad236446c58d9308ea030205cc07b001e0e541df85250a8a136426891650172434c051805f020a01a46c78d831b0a35a46c88d8b08e6030616581c1025d028e09b80a302363e2c46089a7145902e61ca869b131204dc0518f8b15b102de0e4807b0f62149405b80c102ed02de0e483e5020617d486e807b0f6202f426a80b6804f01ec3d880d7004e072423580c9020637c405c40c9839201ec29280c1890643e405cc4d50415009e06b85250cae433c32a85f505ca13b42418026816f061435540278f6214943258177004e4372059c0b3072d02a62f48c06814f08cc08d409b8cb2411a04cc03f043d01fe3068613179901ae31a85f107410186865811e80bf041441a4055807e290a024c04901d60684090401f8972237200dc60704ea15f200bc0c91f8600ec7584011880a0036292810305e2433a000c345001a12d400f8df700aa071c04c8001027e05a401480f501e6004407c400d896a007c6fb8055038e006c71180991afa00340c68d0b007204fc0b480a7029a03d40a58deb002e153c7138e25037a13940658b8e802f007c6fb8001042608f4259801680ab36fc710801b1c4602646be800d1a1600e402a805f2011015668580551b7e388425a84bb1c4e007c6fb854f039602646be80390036388c710842308ee003471280cb00c219e434187150e1a1ccc7ef8d05088e12342d684d9246238a202ac0551c49017e38d871f0d461a0c1fc8a6880ab006c711845d1c3d007e70f801b1c46007c7128549001a015200fc01f1c4d01663b788b10dc1007e710801b1c4602646be805f003e12d4264900900b236fa02fce1f0036388c00685451c4a01560768d0a803f387c00d8e231c42108c23b800d1c4a033c22e8d0b06223dc433c86830cfa1c543868733218a111c3ad84d90b5a14e471486470c861214137805e803702646be80551bee006c6aa81950291006e02a8df71c3e02646be800d00023894067801f017211b424084831c42389c04d8e29036e15240f5818d031e3afc6f58d0b00360c447b8807f031619e436784d90e8216c428e401f9c4a01546fb8e1f013235f4054801f096a13247108dbf08e23ce402cce6b19f9007e7108d0b1c4a01546fb854b001a389470f83110cfe1af42388059015201546fb80cf00ee02646be800101ee02f4164806b1bd613a41ff854308b2007c21480b31d563b02035c06b0362063c0a140a980aa37dc71280cf013235f40068e27036e15240cb809b9c3e003405b40559c4a38840068e1f1a160c4433e80cb00a602a404d8d55000203046df813f02d205340e3814b003637ac0358055037a06ec7138e1d0902105c1f4900c80ab11c403b80011da20b2405e84831c5201541688e191ffe386a060c4710152029c0068e1f1a160c4433c869f0cfa032c0298001216a389c2a78367082e37ac164806b03723b42053c0991afa036c06e80a68153387c00680c10cf202a2060c4b51c3e1c5461e8e208137057c03c8d0b0182342c25a8e1f013235f40068e21063e19e438a869f1e72026c1778a690405057e04c8d7d02be37ac0c9814882bf05346df81831c4e02646be80dd1c3e00347128e2108e242d425d86a70e3e3ce20a6c0f1027d0526712800d1c3e3d2c685414788e211a400c4133819a07a2091c4e502f103de04c8d7d001a07540e581d11b7e37dc6f5818f0d8d03b61888f05068d02960928123009a39a204cc08b01321354052409981161514006818d013235540d181a11bee37ac0d88e1f1c4a033c0f580b78d7619f4054c3111a15026670f818d001a342c7a58e248123121405e407f819e0034114405f88460d4c7ef8d05088e0b242da84d90afe38a48688786802f003429c89211c4d0046007824102950036712807f002e00446fb8695029e000403f80111bee02dc02f820b0152024404c865b07de32ac00b8299217a0ae415b8e1b1e02003202fc01100be37da054c07f002e00446fb8695195600040a780111bee005c03f80b703ee342c065865b07de38842388059057242f470782b3056e02a205bc0111bee00040a7807f041a017e0e38dbf002e342c0a9805e80ff38842388059002e00446fb814f0002) (ReplayFast.packedGroup 6 0x16e02d808a8097012c12940738666352a030c18b051e0ec42d380b3058a0b0c187824d00c2084403b80ee80c30a3c1d885a701660b1412682c3061e01cc03040b3876201c4041808501de01860c0817d0165016e26a8195019e003c0c78195077a065c08386570316016c0a2818d0a8a134426a80ed00c231bc0ce8c87199630b401e8edc833b195c02d85ed03ea07fc14440cf87b6033a0cbd0130dbd06560018637032a205411b8010832b0654313865700060514083889116a50656001904c83232c1c3f7873713a5063e001883c820f022c00181070c6e13dc008418b828a0052083c08b00061bc404580032366022c32b861b028a005409b85eb00b6003c00186030c6e0044311877b0dde13e45839239020d052632984850ca105160a481450307087c3f74145828a0f641c38361011505160a2803f0116003c0a287b707b2439c22d82df040e09020a2c149043e1eba066d13f220e11fc1e283190e161bd433a83f307ea43f473e80cd036e05120bfcae915ce03041aa8aed0ab2003c5148aef0c4e460c4ea87810ce205fc00d85dd0bb603441a882cd1ce905fe0bf8af1001e28a457680c115de27544e885ad04122baa0bfc0c115da2bbc0bcc5b10ab20d54313801b22721dd48c18e590f020d443a986710d9642748bf847101a204ba0adc5fd1f5103065778ae701822bc45748aed14fa182c31187791cae1e04338882f22fe44a4889877508e603440e183c7001e03848c28a2881832bbc5738a7d0c16188c3bc808b001e000c2688a2902b60c64375855915d1027e0da82cf01821af404f41779622446458540f18116000c378405981e23d5a02ac05500b105be02a870e82d70154170416980aa1ae206cc05501b1059e02a81be82c3015492e415f80aa0b9a0a6c0551d6d052e02a8f08828f015479a414580aa418a0a1c055201504be02a900482430154785411580aa199a078c0550cc5027e02a809e81d7015439040e180aa3a8a06ac10b21090046008904c819300dc43640bb94ce017650289d517bd004650580110de20174064808b017603841d7800f0cae046c26a86df09a2033c00a85a70b023a1c02d912101aa17b40758288819f0ebc32b861b07c60824753824920ae14ac5d840bb967a140c5bd405d819e017405d40cf81922fdc384821f15620484494405d97ee087a008c6f114160174064823113aa00442d580f115f5004606783e320ae195c4ea8afb00222f3a067c9d5002a15fc57d8ab100aa182c17d89d5112e3b9c33790950c462acc2ef823505ba0f0c07d877b0f0a11d436d870b215e076406786970db20a141528079032a47944d140f185f62acc0fe844a80bb032450580f117c2226c09786730662268c318805d022a050a02ec89b0ce6268c02e81438a022f3a097c12f1252135405d412f956204863fd8b7a81e303c410f8ab90632281c11d907b092503c61c382608193003c58340bb979e13fc59e4099870e0db2037c06f053e0a8465c406f992a0a7464b406d8c5218c420a8f1480d748d409240698f120d24797406781e20734661816a80ab04bc896800f00d2019c035812f00aa08cc036806f04123a4c444406f80aa08cc0368067025e0264312405580aa1bbc03787f921fa205a04cc12f0c16205a037c06900ce1bbc035812f04123a4c3118e4f1019015604c805509ee01a4377806b00de082487e881c8133052402ac06900d601541f7809903f2050a04cc4f700ce04bc74988a280db13dc034806b00aa0fbc097811b0a0607e442240698db60154034806d01321f8c15288808133140c04c406780ce20fc033809909ee01ac02a83ef108a14140fc87c88133213c36d806900da1f74876800f0fe5019e033850310e9019e3bc8e570db60154097806900da140c03381370116205c04c913f0c6e16ac05d87e321da051a05dc06b00aa0fbc2d3828f0ec607e405d40678a061e14385806b00aa0fbc033806900da0cb40a285070f9e07e426e83b1030a1ee43f183a701f61b7414a80250ff102664448003028901ae03588570a0621f2035c06b025e3dfc897876080d7214c097806d11520dc44564055825e189c0a5877b0ebe015409788ad013221ea02ac77b029604bc02a821f019205340908659053243ac1da88a907ae0a3c03541218ef603240a6812f043e1de472b88a91166057c1df8121114a13fc427415fa226214a0a6c75f00da480c42940c9825e087c3f3814d001e03220a6c12f043e1dec0a688990db601b403482a7046604bc10f86ef02360edc410884f1d16061427f80fb034e0804452414d89f2213a064c12f043e201a037c7f909ee200202ac12f0ef61d7c0a5806f1efe03244ea800f00a903260a5877b0e9e01bc3af8f7f029a057c097803f1486032433b40a7814e15ba0afc38104663ecc429414d825e02643f4406f8ef61d7c01f88a900de3e448b688b280df04bc037806d221a3a4a0a5c82d0a0620ca05dc0bb03c50526001808a828f003c3fc40ef9f360a3c19a83a507ce02ca019c08503f206041478e87006603bc12f414589f221aa0a1c503047d04ce07d906e825f2214281885c824325b42f88ed6823f0c9c0e7411d98be31642ec8c62822f049405180fc80eb01d403b80ad015e3812049c0930671042672b87470c7a490c60c40338066169c2b5828d0211044e01a84bd22e5)))) (q (q (ReplayFast.packedGroup 6 0x16c0238fa5055624ca018c601009a049c092802f03460a640648c4a803330b400c805902e2307a00cc059183e00c4618801b0012309c1668057186e03443009149024a063400c8c3900aa30ec23a804308ba11a461a8c1d211e0ffc91981a309b2308406d80e922c634ca02acc370012309c02b801b059a30c40188059183e1804092801918720634619847100f63cdc60e8c2f034601546114043985a016460f80310036002461382cd186e0344180848d05321cb439880690d961b9c612830306a20fbc1aa8f1480330634239815f1846068c60e84690086006202cc60100621efc618801b0012309c1668057186e03440c0892500b6011c035847300b239640e1846702410166616800900b101ae01886010f7e0604492805b008e30b400490b900b309e406540479282042c5d540319862006c0048c27059a015c61b80d1004618c431486010bb230ec0188c3508de1174023814f00b2307c0358c23012e30e479b8c2f082a251404f817f021a289a035c04702e630b202cc965008f30dc6188031186a117420f846f0036176461d8009184e0b3402b80d1004618c43148601185a09e40238c2500b2307c0358c23012e30e479b8c2f082a25140da8adb15b22b84513918501c1016610b80570c02020451b8a3f003e291c520810100b601640a68a49079244da040c08109622402040c10b01fe05ba035cc37186230d422e841f08de006c0688601024a02240c68c1d0d1a13f40724031830201ac00d8c370bb230ec8698c291ef2309414d8023001209f42418c270be218a478a8355030e15fc22b85cd0ba200c4178821c80d73de46128023001209f400d8c370bb230ec8698c29090603442f5862907de0e1c1c986d30afe116422b85cd000600c40c4853109ad019e0d181248037008c6628c2b003619ec3438679001232a4033806b031a32f40b88081192e00ec01186011982330c53c841d1892050c06d92328103008c13c8cbc80d7019c3008125004605c465e40678046331461580091952467c03586310c5e180462c8067010206044608105003e275465e8279064102060118c49031a3d2c66040678046331461580091952467c0c0802318b201ac300843f00b6019c09888c90eea1a82033c02318b2006c33f86bd0cf21ab434f867d00ce31b48558cbf010204ec67e8c7b033e3212040c023031a10fc02d8cbd096a182426b85450d8e32148a0819f0802153c47f8c7b198e145c05a4067804632f4033818d004632f462c86ad18f644ac06f80d301e63cfc65f406b803619ec343867d0cf2014c0118631029e32f40358c5902ae054c6428c6d00ce020406980f3197e0b640b38cc70d6a3c9c2a7838721ed02060118c7b18b231240c9808080cf008c2f685cf00ce1c0465f8471025e331a035c14f00461804092818d00d63124040ca79198101ae0a78601024a008c91981a301d232140aa8c6c8037008c1b28cc0801300241398cd0801309cc136802301ae467c00d8e4b197a326465d8f610cf23b7c004401b84aa008c1328cbd19323d84341873300d6016c00d829b1976022c2a2892d19aa230c26d846d045e333a00dcf610d061ccc33d86c10cf21c5401d8023197a006c83c809d1d49006e02d803b004632f42f6862f0bb2335404a84db199e3334787801b011a158c121406b99323d8434187330cf21c3401d8023197a09942f6862f010205742bf835f00d602a42ec8cd509b6333c66d8cca815304a45d4406b8c020a6401f806b05f602a2035c60100d5020664c8023197a098c1328601027e051c04082fb00d701ac5874147804618c43148bb48103008c65e85d919aa32647b086810dce19ec343803b028e46540b0818f13ea052462585030101063e79b818f19a611cc0a54149804632f42f585f10c520de466481490ca60fc40ea819482c3326401d8023197a17ac31886290c5e0b1c15f90d3199e11bc0b081af031e33240a483f1032b102c643418f84ce3cdc63781c119a5051e0118cbd0bb233542f782cf0596332465d8f3721a610e209fcf610d061ccc01d86010f7e2ea4603823b025341e404e85030919041e603820f1995040e011806f1892310c14d8c4681af09cc61640cb986230cc6128129184d01ae11d8a32808f01ac61880471849031e1668eaf1fb101ae01e803b1939008e0c0802300d6031c2048116818f035c105827b032901ae01180d7020601ac13d827104ee065461680011932084c01d854f02b233346688ccb19a612ec065841d18de051c06d813e80d7040c0c74023833a040c13d827104ee321c0008c2d1932031c10b803b1ec219e475e8107087e01ac0114107985a321c0c6810305e618c4314862f00b627340d280fd020e06820d2cc87031a040c179863101f6069c54081a198de44740bd866e833b180409286310c5218bc0ce827b01f9067630080a2820f18c43008a8103b501ae6168c870c6218a43178601020e055c0e680fd01d201aa011cc870c6218a43178c2d020e055c01180fc832b045c0fa808a831f080426b418b81b219e20c0c4d50115041e0838c6e82fb18c4314862f02ae055407e82c118dd045e31886290c5e180408b415d8b9a283466a4159999a33440ae8cca820f30b40aa8c8681df020c042826b065a1f5c7cd828303020562067d09b0199030e3b087930fbd02ce06182a105fd) (q (ReplayFast.packedGroup 6 0x5c01c8279003e32cc6468ca102ae017c1aa80ed0146022c1f7818d0a8a07c200fc023233e00e403186810dce18a42ec801f190231fc648805f06aa01b479b85550115007e2ec860102ae10fc00f805b0c4e1dec3a78027126e412486b8e58804f10fc02d8601003e27543718e59123e24ec1a78910802f000413c80050002000c0118019233e006c0048601002e32040238c9318ae018c09286790cf6063435686871e463114919804901d231e463480b509ea1bfa00bc0170046467c0298601059a009c092811d18a631547b0805f0cf20d5406c806d1e6e3182013c2cd002e1764011919f0bd617c431886290c02009c63f8ca518aa00bc20a806d19360dfc1f880e924663b6c0188ad923062b82017cc7f00a618c40b18f3718ce328c0c58efe804f06341668053004618c43008f6100be239433c867f0d020d5435e86e701da01b41f7816305fe0a6c01389bf1922310464190d31e6e322c647900718a60124096402798ca31d406c8f3718e5005e01186310c0232cc6468c5f1942049401d805f031a0d54076806d07de058c88e8c70800b000400c801b001218040028cb3004e317c0928017031a068c65088e5189d009e00d8009000a32cc00080190c0209e4650805f06aa03b402180a2802f008c8cf8601024a01a40c681a30532013462740058036000c2ec8001004600648cf8053001209e401b80630cf23af40028cb7194a0b3402f835501da100466b8167218e336435a8c74800b008c8cf80630cf61a1c33c86ad0c020014649801700aa315c791818d0249005e64980230c6218bc30087a1005e06347918c4501a6067c63c80df007a329c15f8017053615fc013805b0b9900f617590d3012232c465a81bd024500be30088c1020a023435040058046467c03186810dce19e40298601059a0014017803d1886315402788c1020a460c350404f81a601c475e86ad031a067c63b80df009e325417590d30122327c65181bd200d013e3918f3f06aa326c20080ec807b0b34011919f00be0d5407683ef05fe0a6401e80438402022a01ec6010146021a017c2cd00c61a04373867b0d0e00bc02f80b306aa0fbc076402f98aa066403c807d017e00bc081400580c619ec34386791d7a008c3008125031a0014472807d00de02fc017d0d3193d001630081250346310c10b805f06aa03b420080568003000c0118019233e006c00485eb0be2180413e818119a200042ec82cd19aa010c02786790cf61a7c3438005007a334c79b8377022e063402c8fcf034600bc6258299223d016631886290c5e03f435a8058807b11cc01e4059800217ac2f88c6f06f603740a98f6b087e332402d81c91e05001602786810dce19e4004801b0032000c011827d19a2176466a8001059a467c02985eb0be218040028c8705fe036414c8cd3005e3cdc66483771ece429c637404f803233441b28cca8087008c31886290c5e0fbc2088d3b1e6e334c239803d0cf21b845f6806305fe312c01c82990eda03f201ec0530c6218a431782db01d631f40e080a518de03f45408039096a0562018c601092628bc33b8b08800b0bdc17d86810dce19e46688c870bb203643718cd519a63cdc6644003804600648cf801b001218043df8031000a09f41198001059a010c30080231a76334402982cd190e057c66987bf007a000c1f88cc903ae05f421f8ee711dd00f6300806b0f7d001601886010f7e008c00c919f00360024318862900b20b3403283ef070e1054181804f077e1b9418c867d0d963d840318005007200f48bd833f0c2a1bb437b835d1dfe3222032c01b0012006401880590c021efc0c08f1506aa017c0328067000601ae58c817f01aa23ea033c27918fd000e30087bf06aa017c166805302be1d741f8800300b61e3433b8c0880072ea421f81e717e6134427b8bc917d61254001860f1835019613c8ca080b3008c8cf8cb31902016402380630cf21a04341869f0dce1ccc3b786cf195a32d4032838b1e0e32dc1688475125a3a6c0ee814a80cb18043df8f1506aa0da463481b302aa1d9409e843f027218240738e9880b3320401186310c520fbc20a804700c61a0434186e70e663a6c3678cb71e6e32d2023c03d195d00c60118019233e006c00486010062011c1f783870726100402780590532019465682cf06061b9433e8bed00c600e402a40658c020b3418186e50cfa1b2c7b08bed00c6001401c805718aa317401783571dde314202cc023233e0c14372867d0d963d845f68063000a00e402a805704f2315202bc601024a3acc0d18c3f02f6313202ac601188a019c62b4047806207640118019233e006c0048055008e00dc031886d20f21a0c659809d0e663a9201bc039006e00ec62a80891885011e011919f0c020a6402b8059180e17a40234059859a18043df805b0c4e27543bd8785172e2c3460486ef0e160cec81a805f0c8248b202bc6010f7e008c8cf8cb319263d8411d8683172e1ccc27e85030921015613c8030809b00dc7e68bec808f18043df8c07008e01347ec80c70cf240c475e855d22f5013601c803d0fa1011e60386010f7e15647d990310eaa2b4437a838b124a0d02018c6010f7e008c00c919f0036002413e823300020b340188043829e019433c8ebd020e3b9c12d86271d2e0cea018c6010f7e18c4314862f006203f401c892510da) (ReplayFast.packedGroup 6 0x1c006c0fb0031001e313877b0dde00943af808b0056016c004833d062e13dc0018503076247048cc8fc1030a001c1f083df1e7a09fc0068b5524122d5a015c0090f5100960078009021d00363d18009801a002409b8025069a016c2d38075005500360068009043e016c0608a8516522cb43a485b1164900360048137004a0d3402d85a700ea010c01f40098012140c006805b004a169c03a8009005e00942d386270ef2395c3bd874f04d60a3c1df85e109ee000c02180a6805f003402d80250b4e01d40048505131600ae021800a801b003c00484f70006189c3bd874f00b60034017856d095a12c404580250ade08cc08d83bd085e10cc28187790ebe1bbc0cb802b0c0a1bac18b8025077a189c3c2870b0ef61d7c0c281ad074e0efc1ef827f05161e3412e8509088601442c48665228a2b72015c3bd05322d9c42f8a49065a06140d6833d074e0f7c18e828b00560972017c5030c4e1e14385877b0dde17942ad8add0a0a26148d187b9001e03ec07a400d804a003401782af11bd00be0128037011500260048b2900b62cb40bc8b24801304dc0048025077a016c31387850e1613e40019199030a06b40bf83bf005e2e9c3c6850907ea01440ec8664805f0cb401283bd030a0e9c13f86270ef61d7c3a7808f2071002601291bd00b6189c3bc8e570ef61d3c0048043149d0096012821f070e022c1e883ab016202e2012c08b026e00bc55a8024805f04dc02d8021003a01140038025801e189c019877a800f0cb41d88185035a001c26e88e300e60e9c1ef8405113a097433281a9004a139c2cd9001005e00f41b9824e808b04dc02d802107620074556804d030a001c47185271f520cd48068044809b188c3bd800f0065012600580458762061426e80730089001e0c288e3076243d40038293080900ce00184f703210046186820101363a34284830d02560efc100865b03de003c02480110f1a087c5648b9b126e29cc14884d117810046100865b076e0124007830d006604ac07c80831d1a075c008864d100a058c3d3854505320fbc21f86f11212148c91a9233017a13a409a82c922d2024c17f8d2f0dca1ba4506867d0e6603dc1b2848b08ba3492024c65b0221011e1d881850f75011633280348087061414781f92376251c15a84c2807f13e40014033877a00cc5c240018002202201ec00106d500ee0008f2c8073000450d4037800239ba019c001057100c60008634805f00042ff401b9ca60c641e2877b0ef21e143778e570dee1c2c066913f220e031458283f50b82170c73981c105f205a200cd06f0015005e02d80170ef21bdc3bd86ef005e006414c803100362a74413817e8063005c3c2870b0ef21bdc72b88eb0f6a21cc47b9107019e0d6c58282cd02d5006602d802f066e005c3bd86ef003206343c2870b0ef2395c01888eb0f6a21cc48a88d511ee441c1f98e591fae06dc17c82f508fe13f40b4403180b6005c3c2870b0ef21bdc3bd86ef003605fc54e8a5d206a0544745401b80b6006a017c05b159224dc3fd8b9a804f1e9448a40238306087c0a280170ef61bbc00c808b0402007c54e81332129007e0a2821f0037005c3bd86ef2496209200cc8c105463a2c41140179d2642fa008c00112d9002e27b800280130ec42d3828f04d603bc19182c480070024001800f14c1000e37880111416181400486270f0219c43bd875f0006003c533907f1475000e004800302810026378805b209a000c52f801700061bc400a86270efa002400583bd1416181400c922b05fa1fbc00586f1141648ac30286270ef2395c7d587810ce248448f081c308e60a643bd875f0cee08e483f8691108627e200ccafb15fe16bc19680c28017000c00c801b0016004400f8a0a802318dc008400b8de2005c31387810ce2275457d8bdd00162f6a00fc6f1002e005431387791cae1dec3af800914060ec41968ffd1401006e00c86f1002e000c31387810ce2003c5158a431382002c53140198032003c533401980ba1bc2001c6f1001e006405d8019113e002412380010b4e00241de86f1002e00645808bdf156e022c3058f2d0036460c119800280372f9400cc017175e1bc400c801f13aa004474987791cae1e14067801b139605e4500401b803600241de85a70436091c37880110036181431b801700073a1c1848002803f1bc40088e930ef2395c00780171456007c511909b14c5007e008801f001e200c1238008803f005c0078a2b0de23a4c3c086711382085453140198022226c37880091d261de43c28e57003e091c00c401f8de23a4c3c08671002e2bec4ff821517b5006e119800f0de2016c5058605003629845268b6d1475006e33b87ee803300241de8ab1002e2bec37880611416047c84d80cd14c1005e37881451416005c00c8e930ef61d3c3f7821f001a08cc80e8a5e802f005c00cc03f0031005e00786f1028a282c30280171d260c5c196877b0f021de410f86ef0ebe1d4c72b8897156229845ed851f17ba157c904816d233a44f47458ee70af6086425780e3084a011425b866d022900660c186f0802f1bc40a28a0b00120edc1ea881f1d26196c3bd877901321d7c72b821f17b63ff45ee400992fa2c7c283898e800b003c09b811b04663b9c4ae4003802a0a3c2d383af074a1604019811a8003060400080030032006c0048601000a))) (q (q (ReplayFast.packedGroup 5 0xa41d880730056069c3328515097a00d41d38007007a0d8c20180510b36131c01c402b8cba07cc1224029807e01340284025876200ec045400b8066002c00c804080230d640b2400d802e0014013801f00fe00ac3ab874d004a0a02005c019011600440108005076200a400581a9035607ec02283bf001a000c003800908863f3c2fe80370b0239c400b827f0ab616243b0874b0ada00bc012802d222d0036045801100420ec400581a9008a07d40ff8047001a1f5c0ad8050808b0ec41d283a3050e17f420280470011002e045801100420ec404280830092011c02980450015014e045801100420214024804701060ec40eb800d0fae014c2bc4049800e002401f8112801b110c0458011000a0b4c023801706c6156c02b800f001a007c81e84671f4d00a61d8832721aa09440148e7102260a1c01f8051001201240eb840513e2122202bc3bf002e01041d883a70bfa014422191cb004d01561d883a7074a075c1cd40038082000a029c03f00a1000e278800280a313cc001404f88a2000a026c453000501262268002808f148c00140458a4e000a021c521000501060c28002807f12a4001403d8956000a01bc4a30005006e1dd8858803313e427b801a802f005c2818018800b00141f64033800a03c2017c005093900ae0028108804f00142494025800a0962011c0051311007e0028a0c803700145954019800a2d9200bc005174900560028b1a801f001460d400d800a2daa005cbf1017900262778002800f279c001400583020024013805b00121e8c0128605000a4694119811b004a001427b80030216022c0068181000e016c0078009077a065c0218185002a417c1df878d0a12011c0ec870502ee2c32002c605000a3a4c0128009172e00340bf87790f0a395c0678a9d00160efc0d687ee800b0034004800f02fe06040038025118200144c98a9d03be189c7c58e990ef61e141df831b0d6e1bbc385905f06820fec0ba85070082066a006c08b000e002400887a88017016c0048b9b226e2e4a003c02500b6002400389ed173621c40058ae7001a2a74002818d0116151400d400d800e00243fe86270f0a1c2c003800900162b9c4f6800d23d62e5a006c0070c4e1dec00783bf035a0642005c08b000e002c00487fc801700240038025001e185c26a80231229001e01280090056022c003800b0402134426a8017001a007c475400d9d261dec377800d1d15005e012805b001224dc56482911781002e015808b0762001c00a800f032e002c0fd80b70091002e0128009002e001e012802b0116001c08580fb0c4e1e14385805b001e185c00c81fb065e1ee400540198056) (ReplayFast.packedGroup 3 0x1dc2c98035074a199410081fb080a0b8c0084005800a002c00e4001808200940038077014202ac05680af0042000c000853e800f0ec40188007001e00340398029002617f401e83a3074e00d4174825680271534004400d800e0ec4009800300a217f41d183a704fe0efc02180250019004e0038001076200c4012800b002600242a881a90cca440c5a280548027001c007803f08ad003e00083b1004a002c0238009000617f4221804f07460e9c00b9103077e06a4013801f03b2472c125800f07ee0052003c3b10062009400583d50056001c027800300a21214009402b8762403c1d383a50bf629da003c00b07aa)) (q (ReplayFast.packedGroup 1 0x1cc0038b1707460e9c17485930696000c028801b008e00f444e8405006a046491a40078762010403980290002002c2fe8327066a0024028804b008e) (ReplayFast.packedGroup 0 0x46022c002801900160ec402080010052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24872 : (runProg 6 (evenMask 217) (s24872,get4 s24872 0) p24872).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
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
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h84 h93 h100 h102 h106 h108 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s24872 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4283,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z800,(R Z5287 u115 115),Z800,Z800⟩,⟨Z1638,(R (R Z5857 u114 114) u120 120),Z1638,Z1638⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7420,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z270,(R (R Z4579 u106 106) u120 120),Z270,Z270⟩,⟨(R Z1044 u29 29),Z5439,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2018 71),Z6298,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3357⟩,⟨⟨Z444,(R (R Z4849 u102 102) u106 106),Z444,Z444⟩,⟨(R Z1205 u20 20),(R Z5629 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6780 u68 68),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3611⟩,⟨⟨(R u93 Z631 93),(R (R Z5006 u102 102) u114 114),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1421,(R (R Z5765 u106 106) u120 120),Z1421,Z1421⟩,⟨Z2735,Z7104,Z2735,Z2735⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4347 u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z827 1),(R Z5317 u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1668 1),(R Z5966 u68 68),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z7590 u28 28) u99 99),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4646,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1088,(R Z5469 u106 106),Z1088,Z1088⟩,⟨Z2105,(R Z6382 u104 104),Z2105,Z2105⟩,Z3425⟩,⟨⟨Z487,Z4868,Z487,Z487⟩,⟨(R u57 Z1251 57),(R (R Z5710 u102 102) u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2428,(R (R Z6862 u68 68) u98 98),Z2428,Z2428⟩,Z3661⟩,⟨⟨Z683,Z5029,Z683,Z683⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R (R Z5781 u106 106) u115 115) u124 124),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2769 u125 125),Z7188,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3976⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4518 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z885 u20 20),(R (R Z5368 u102 102) u115 115),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1791,Z6042,Z1791,Z1791⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7742 u28 28) u98 98),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4745 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1125,Z5493,Z1125,Z1125⟩,⟨(R Z2213 u44 44),(R Z6502 u98 98),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3489⟩,⟨⟨Z525,(R Z4902 u120 120),Z525,Z525⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5728 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2452,Z6898,Z2452,Z2452⟩,Z3750⟩,⟨⟨(R u7 Z723 7),Z5200,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1558,(R Z5806 u114 114),Z1558,Z1558⟩,⟨Z2842,(R Z7220 u99 99),Z2842,Z2842⟩,Z4058⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4550 u102 102),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z942 u20 20),(R Z5391 u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1928,Z6158,Z1928,Z1928⟩,Z3318⟩,⟨⟨(R u1 Z395 1),(R Z4794 u115 115),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1161 71),(R (R Z5606 u102 102) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u46 Z2304 46),(R Z6737 u68 68),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3545⟩,⟨⟨Z573,(R Z4949 u120 120),Z573,Z573⟩,⟨(R Z1366 u28 28),(R (R (R Z5745 u102 102) u115 115) u124 124),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u57 Z2521 57),(R Z6998 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3805⟩,⟨⟨Z771,(R (R Z5263 u102 102) u115 115),Z771,Z771⟩,⟨(R u93 Z1591 93),(R (R Z5826 u114 114) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u57 Z2939 57),(R (R Z7273 u99 99) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4214 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4294 u115 115),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z804,Z5291,Z804,Z804⟩,⟨Z1649,(R (R Z5861 u114 114) u120 120),Z1649,Z1649⟩,⟨(R u57 Z3021 57),(R Z7450 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4587 u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1053,(R Z5456 u102 102),Z1053,Z1053⟩,⟨Z2044,(R Z6318 u98 98),Z2044,Z2044⟩,Z3375⟩,⟨⟨Z455,(R (R Z4854 u102 102) u115 115),Z455,Z455⟩,⟨Z1210,(R (R Z5638 u114 114) u115 115),Z1210,Z1210⟩,⟨Z2401,(R (R Z6799 u68 68) u99 99),Z2401,Z2401⟩,Z3617⟩,⟨⟨(R u93 Z644 93),(R (R Z5010 u102 102) u124 124),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1426,(R (R Z5769 u106 106) u115 115),Z1426,Z1426⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7129 u28 28) u98 98),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4362 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R Z5342 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),(R Z5982 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z3200 126),(R Z7596 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4679 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1103,(R Z5475 u114 114),Z1103,Z1103⟩,⟨(R u121 Z2126 121),Z6406,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3437⟩,⟨⟨(R Z491 u106 106),(R Z4877 u114 114),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u121 Z1270 121),(R (R (R Z5714 u102 102) u106 106) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2433,Z6885,Z2433,Z2433⟩,Z3689⟩,⟨⟨(R Z702 u110 110),(R Z5037 u115 115),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5786 u106 106) u120 120) u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R (R Z2821 u102 102) u114 114) u120 120),(R Z7194 u98 98),(R (R (R Z2821 u102 102) u114 114) u120 120),(R (R (R Z2821 u102 102) u114 114) u120 120)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4527 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z892 84),(R Z5372 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1895,Z6058,Z1895,Z1895⟩,⟨Z3255,(R Z7822 u99 99),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z340 7),(R Z4749 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,(R Z5498 u114 114),Z1129,Z1129⟩,⟨(R u108 Z2222 108),(R Z6534 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3500⟩,⟨⟨Z543,(R Z4926 u102 102),Z543,Z543⟩,⟨Z1328,(R (R Z5732 u102 102) u114 114),Z1328,Z1328⟩,⟨Z2463,Z6905,Z2463,Z2463⟩,Z3757⟩,⟨⟨(R u71 Z739 71),(R Z5212 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1572,(R (R Z5814 u120 120) u124 124),Z1572,Z1572⟩,⟨Z2865,Z7237,Z2865,Z2865⟩,(R Z4079 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4558 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z997 84),Z5396,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1937,Z6182,Z1937,Z1937⟩,Z3325⟩,⟨⟨(R u65 Z415 65),(R Z4802 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),(R (R Z5612 u106 106) u115 115),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2336,(R (R Z6743 u68 68) u104 104),Z2336,Z2336⟩,Z3551⟩,⟨⟨(R u108 Z579 108),(R Z4956 u106 106),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1373,(R (R (R Z5750 u102 102) u120 120) u124 124),Z1373,Z1373⟩,⟨(R u121 Z2550 121),(R Z7043 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3826⟩,⟨⟨Z779,(R Z5269 u106 106),Z779,Z779⟩,⟨Z1597,(R Z5832 u120 120),Z1597,Z1597⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7304,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4239⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4326 u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z808,(R Z5299 u114 114),Z808,Z808⟩,⟨Z1654,(R (R (R Z5866 u115 115) u120 120) u124 124),Z1654,Z1654⟩,⟨(R u57 Z3031 57),(R Z7522 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4610 u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u93 Z1060 93),(R Z5460 u102 102),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z2056 u36 36),Z6346,(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z3384⟩,⟨⟨Z465,(R Z4858 u102 102),Z465,Z465⟩,⟨Z1222,(R Z5642 u114 114),Z1222,Z1222⟩,⟨Z2408,(R Z6812 u68 68),Z2408,Z2408⟩,Z3635⟩,⟨⟨Z654,(R Z5014 u106 106),Z654,Z654⟩,⟨(R u84 Z1434 84),(R Z5773 u106 106),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2752,(R Z7134 u28 28),Z2752,Z2752⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4430 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z859,Z5348,Z859,Z859⟩,⟨Z1729,(R (R Z5998 u68 68) u98 98),Z1729,Z1729⟩,⟨(R u126 Z3206 126),Z7620,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4690 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1110,(R Z5482 u114 114),Z1110,Z1110⟩,⟨(R u46 Z2154 46),Z6426,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3445⟩,⟨⟨Z499,(R Z4890 u114 114),Z499,Z499⟩,⟨(R u121 Z1277 121),(R (R Z5719 u102 102) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2439,Z6889,Z2439,Z2439⟩,Z3694⟩,⟨⟨(R u7 Z707 7),(R Z5043 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5791 u115 115),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2830,Z7199,Z2830,Z2830⟩,(R Z4012 u106 106)⟩⟩,⟨⟨⟨Z88,(R (R Z4534 u102 102) u115 115),Z88,Z88⟩,⟨Z907,(R (R Z5376 u106 106) u114 114),Z907,Z907⟩,⟨Z1911,Z6102,Z1911,Z1911⟩,(R Z3259 u125 125)⟩,⟨⟨(R u7 Z344 7),(R Z4773 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),(R (R Z5506 u120 120) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z6550 u28 28) u104 104),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3506⟩,⟨⟨Z547,(R Z4931 u114 114),Z547,Z547⟩,⟨Z1339,(R (R Z5736 u102 102) u124 124),Z1339,Z1339⟩,⟨Z2490,(R Z6912 u104 104),Z2490,Z2490⟩,Z3778⟩,⟨⟨(R u71 Z746 71),(R Z5237 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u93 Z1580 93),(R Z5818 u115 115),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2874 u115 115) u120 120),(R (R Z7250 u28 28) u99 99),(R (R Z2874 u115 115) u120 120),(R (R Z2874 u115 115) u120 120)⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4565 u106 106) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5402,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u7 Z1984 7),(R Z6214 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3335⟩,⟨⟨(R u65 Z424 65),(R Z4811 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),(R Z5616 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6751 u68 68),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3566⟩,⟨⟨(R u108 Z588 108),(R Z4980 u102 102),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1384,(R (R Z5755 u106 106) u114 114),Z1384,Z1384⟩,⟨(R (R Z2584 u52 52) u58 58),Z7069,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3833⟩,⟨⟨Z784,(R Z5273 u106 106),Z784,Z784⟩,⟨Z1614,(R Z5848 u124 124),Z1614,Z1614⟩,⟨(R u121 Z2953 121),Z7367,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4270 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4334,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R (R Z5310 u120 120) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1658,(R Z5871 u124 124),Z1658,Z1658⟩,⟨(R u121 Z3056 121),(R Z7568 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4627 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,(R Z5465 u106 106),Z1076,Z1076⟩,⟨(R u57 Z2091 57),(R Z6362 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3390⟩,⟨⟨Z477,(R Z4864 u106 106),Z477,Z477⟩,⟨(R u57 Z1239 57),(R (R Z5650 u120 120) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2415,(R (R (R Z6841 u28 28) u68 68) u99 99),Z2415,Z2415⟩,Z3645⟩,⟨⟨(R u46 Z670 46),(R (R Z5018 u106 106) u120 120),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u93 Z1484 93),(R (R (R Z5777 u106 106) u114 114) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2761,(R Z7181 u99 99),Z2761,Z2761⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4463 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z873,(R Z5364 u102 102),Z873,Z873⟩,⟨Z1782,(R Z6018 u68 68),Z1782,Z1782⟩,⟨Z3231,(R Z7696 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z331 71),(R Z4729 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1119,(R Z5486 u124 124),Z1119,Z1119⟩,⟨Z2204,Z6450,Z2204,Z2204⟩,Z3469⟩,⟨⟨Z514,(R (R Z4896 u115 115) u124 124),Z514,Z514⟩,⟨Z1296,(R (R Z5723 u102 102) u124 124),Z1296,Z1296⟩,⟨Z2448,(R Z6893 u98 98),Z2448,Z2448⟩,Z3708⟩,⟨⟨(R u7 Z716 7),(R Z5051 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1544 126),(R Z5800 u124 124),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2837,(R Z7208 u99 99),Z2837,Z2837⟩,(R Z4030 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4542 u102 102) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,(R (R Z5380 u106 106) u124 124),Z935,Z935⟩,⟨(R Z1921 u102 102),Z6126,(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u126 Z3294 126)⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4786,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u7 Z1146 7),(R (R Z5602 u102 102) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2295,Z6706,Z2295,Z2295⟩,Z3524⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4942 u106 106),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1362 u28 28),(R (R (R Z5741 u102 102) u114 114) u124 124),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2509 57),Z6968,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3787⟩,⟨⟨Z758,(R (R Z5258 u102 102) u106 106),Z758,Z758⟩,⟨Z1586,Z5822,Z1586,Z1586⟩,⟨Z2888,Z7262,Z2888,Z2888⟩,Z4194⟩⟩,⟨⟨⟨Z247,(R (R Z4571 u106 106) u115 115),Z247,Z247⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5416 u120 120),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u7 Z1992 7),Z6242,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3351⟩,⟨⟨Z436,Z4834,Z436,Z436⟩,⟨Z1196,(R Z5622 u120 120),Z1196,Z1196⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6755 u68 68),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3575⟩,⟨⟨Z621,Z4987,Z621,Z621⟩,⟨Z1390,(R Z5761 u106 106),Z1390,Z1390⟩,⟨Z2632,(R Z7077 u104 104),Z2632,Z2632⟩,Z3858⟩,⟨⟨Z796,Z5278,Z796,Z796⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5853 u114 114) u115 115),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2961 121),(R Z7415 u98 98),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4275 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4284,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z801,Z5288,Z801,Z801⟩,⟨Z1639,(R (R Z5858 u114 114) u124 124),Z1639,Z1639⟩,⟨Z3018,Z7422,Z3018,Z3018⟩⟩,⟨⟨Z287,(R (R Z4582 u106 106) u124 124),Z287,Z287⟩,⟨Z1046,(R Z5441 u124 124),Z1046,Z1046⟩,⟨(R u71 Z2019 71),Z6302,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3359⟩,⟨⟨Z452,(R Z4850 u102 102),Z452,Z452⟩,⟨(R Z1207 u20 20),(R Z5630 u124 124),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6782 u68 68),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3613⟩,⟨⟨Z632,(R (R Z5007 u102 102) u115 115),Z632,Z632⟩,⟨(R u84 Z1422 84),(R (R Z5766 u106 106) u124 124),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7108 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4350 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z828 1),Z5319,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u1 Z1672 1),(R Z5970 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7591 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4647,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5470 u106 106) u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2121 121),Z6390,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3427⟩,⟨⟨(R Z488 u106 106),Z4869,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R Z1256 u29 29),(R (R (R Z5711 u102 102) u106 106) u114 114),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2429,(R (R (R Z6864 u68 68) u99 99) u104 104),Z2429,Z2429⟩,Z3663⟩,⟨⟨Z689,(R Z5030 u114 114),Z689,Z689⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R Z5783 u106 106) u120 120),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2770 u125 125),Z7189,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3982⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4521 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z887 u20 20),(R Z5369 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1871,Z6046,Z1871,Z1871⟩,⟨Z3245,(R (R (R Z7743 u28 28) u98 98) u104 104),Z3245,Z3245⟩⟩,⟨⟨(R u7 Z337 7),(R Z4746 u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1126,(R (R Z5494 u114 114) u115 115),Z1126,Z1126⟩,⟨(R Z2214 u44 44),(R Z6506 u99 99),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3491⟩,⟨⟨Z529,(R Z4903 u124 124),Z529,Z529⟩,⟨Z1317,(R (R Z5729 u102 102) u120 120),Z1317,Z1317⟩,⟨Z2453,Z6900,Z2453,Z2453⟩,Z3753⟩,⟨⟨(R u7 Z725 7),(R Z5206 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1559,(R (R Z5809 u115 115) u124 124),Z1559,Z1559⟩,⟨Z2843,(R Z7222 u104 104),Z2843,Z2843⟩,Z4060⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4553 u106 106),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z945 84),(R Z5392 u115 115),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u46 Z1929 46),Z6166,(R u46 Z1929 46),(R u46 Z1929 46)⟩,Z3319⟩,⟨⟨(R u1 Z396 1),(R Z4796 u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1163 71),(R Z5608 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2306,(R (R Z6738 u28 28) u68 68),Z2306,Z2306⟩,Z3546⟩,⟨⟨Z575,(R Z4950 u124 124),Z575,Z575⟩,⟨Z1368,(R (R Z5747 u102 102) u120 120),Z1368,Z1368⟩,⟨(R u57 Z2522 57),Z7038,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3806⟩,⟨⟨Z774,(R (R Z5266 u102 102) u124 124),Z774,Z774⟩,⟨(R u93 Z1592 93),(R Z5827 u114 114),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u57 Z2941 57),(R Z7275 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4215 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4306 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z805,Z5294,Z805,Z805⟩,⟨Z1651,(R (R Z5862 u114 114) u124 124),Z1651,Z1651⟩,⟨(R u57 Z3022 57),(R Z7452 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4590,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 Z1054 93),(R Z5457 u102 102),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2052 u36 36),Z6326,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3376⟩,⟨⟨Z456,(R Z4855 u102 102),Z456,Z456⟩,⟨(R u84 Z1213 84),(R Z5639 u114 114),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2402,(R (R Z6808 u28 28) u68 68),Z2402,Z2402⟩,Z3619⟩,⟨⟨Z647,(R Z5011 u102 102),Z647,Z647⟩,⟨(R u84 Z1428 84),(R Z5770 u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2746,(R (R Z7130 u28 28) u99 99),Z2746,Z2746⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4426 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),Z5344,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1706 u98 98) u99 99),(R Z5986 u68 68),(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,⟨(R u126 Z3201 126),(R Z7612 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4682 u114 114) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1105,(R Z5476 u115 115),Z1105,Z1105⟩,⟨(R u121 Z2128 121),(R Z6410 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3439⟩,⟨⟨(R Z492 u106 106),Z4882,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u121 Z1271 121),(R (R (R Z5715 u102 102) u106 106) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2435,Z6886,Z2435,Z2435⟩,Z3690⟩,⟨⟨(R Z703 u110 110),Z5038,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5787 u106 106) u120 120),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2825,(R Z7195 u99 99),Z2825,Z2825⟩,(R Z4005 u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4529 u102 102) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z901 84),(R Z5373 u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1897,(R Z6062 u28 28),Z1897,Z1897⟩,Z3256⟩,⟨⟨(R u7 Z341 7),Z4750,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R (R Z5501 u115 115) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2225 108),(R (R Z6538 u28 28) u98 98),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3501⟩,⟨⟨Z544,(R Z4927 u106 106),Z544,Z544⟩,⟨Z1336,(R (R Z5733 u102 102) u115 115),Z1336,Z1336⟩,⟨(R u46 Z2469 46),(R Z6909 u98 98),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3763⟩,⟨⟨(R u71 Z740 71),Z5214,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1574 u29 29),(R Z5815 u120 120),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2866,(R Z7241 u99 99),Z2866,Z2866⟩,(R Z4081 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4559 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z998 84),Z5399,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u46 Z1939 46),Z6186,(R u46 Z1939 46),(R u46 Z1939 46)⟩,Z3326⟩,⟨⟨(R u65 Z418 65),(R Z4807 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),(R Z5613 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2339,(R Z6745 u68 68),Z2339,Z2339⟩,Z3555⟩,⟨⟨(R u108 Z582 108),(R Z4960 u114 114),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1374,(R (R Z5752 u102 102) u124 124),Z1374,Z1374⟩,⟨(R u121 Z2551 121),(R Z7046 u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3827⟩,⟨⟨Z780,(R Z5270 u106 106),Z780,Z780⟩,⟨Z1598,(R (R Z5835 u120 120) u124 124),Z1598,Z1598⟩,⟨(R u121 Z2949 121),(R Z7322 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4242 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4327 u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z809,(R (R Z5301 u114 114) u124 124),Z809,Z809⟩,⟨Z1655,(R (R Z5868 u115 115) u124 124),Z1655,Z1655⟩,⟨(R u57 Z3032 57),(R (R Z7526 u28 28) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4614 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u93 Z1064 93),(R (R Z5461 u102 102) u120 120),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2083,Z6350,Z2083,Z2083⟩,Z3385⟩,⟨⟨Z467,(R Z4859 u106 106),Z467,Z467⟩,⟨(R u84 Z1225 84),(R (R Z5645 u115 115) u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2411,(R (R Z6813 u68 68) u104 104),Z2411,Z2411⟩,Z3641⟩,⟨⟨Z657,(R (R Z5015 u106 106) u114 114),Z657,Z657⟩,⟨(R u84 Z1437 84),(R (R (R Z5774 u106 106) u114 114) u115 115),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2755,(R Z7136 u28 28),Z2755,Z2755⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4431 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,(R Z5350 u124 124),Z864,Z864⟩,⟨Z1732,(R (R Z6002 u68 68) u99 99),Z1732,Z1732⟩,⟨(R u126 Z3208 126),(R Z7624 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4691 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1112,(R Z5483 u115 115),Z1112,Z1112⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6430 u104 104),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3446⟩,⟨⟨Z500,(R (R Z4891 u114 114) u120 120),Z500,Z500⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5720 u102 102) u115 115),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2440,Z6890,Z2440,Z2440⟩,Z3696⟩,⟨⟨(R u7 Z710 7),(R (R Z5044 u114 114) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1539 126),(R Z5793 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2831,Z7201,Z2831,Z2831⟩,Z4014⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4535 u102 102) u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z915 u114 114),(R (R Z5377 u106 106) u115 115),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1914,Z6110,Z1914,Z1914⟩,(R Z3260 u125 125)⟩,⟨⟨(R u71 Z362 71),(R Z4774 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),(R Z5508 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2275 108),(R Z6558 u28 28),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3517⟩,⟨⟨Z548,Z4933,Z548,Z548⟩,⟨Z1340,(R Z5737 u102 102),Z1340,Z1340⟩,⟨(R u108 Z2499 108),Z6916,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3780⟩,⟨⟨(R u71 Z748 71),Z5239,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u93 Z1581 93),Z5819,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2875 u120 120),(R (R Z7252 u28 28) u104 104),(R Z2875 u120 120),(R Z2875 u120 120)⟩,Z4086⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4566 u106 106) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5407 u114 114),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u7 Z1986 7),Z6222,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3337⟩,⟨⟨(R u65 Z427 65),(R Z4827 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,Z5617,Z1182,Z1182⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6752 u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3568⟩,⟨⟨(R u108 Z591 108),(R Z4981 u106 106),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1385,(R (R Z5756 u106 106) u115 115),Z1385,Z1385⟩,⟨(R (R Z2585 u54 54) u58 58),Z7071,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3835⟩,⟨⟨Z787,(R (R Z5274 u106 106) u120 120),Z787,Z787⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5850 u120 120) u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2955 121),Z7398,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4271 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4338,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z819 1),(R Z5311 u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1659,(R (R Z5872 u120 120) u124 124),Z1659,Z1659⟩,⟨(R u121 Z3057 121),(R Z7578 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4628 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,(R Z5466 u106 106),Z1077,Z1077⟩,⟨(R u57 Z2095 57),Z6366,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3413⟩,⟨⟨Z478,(R (R Z4865 u106 106) u120 120),Z478,Z478⟩,⟨(R u57 Z1244 57),(R Z5652 u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2423,(R (R (R Z6843 u28 28) u68 68) u104 104),Z2423,Z2423⟩,Z3647⟩,⟨⟨(R Z673 u30 30),(R (R Z5019 u106 106) u124 124),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u93 Z1485 93),(R (R Z5778 u106 106) u114 114),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2764,Z7182,Z2764,Z2764⟩,(R Z3935 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4513 u102 102) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z882,(R Z5365 u102 102),Z882,Z882⟩,⟨(R Z1787 u36 36),(R Z6026 u68 68),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7736 u28 28) u104 104),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4731 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1121,Z5487,Z1121,Z1121⟩,⟨Z2207,(R Z6454 u28 28),Z2207,Z2207⟩,Z3471⟩,⟨⟨Z515,(R Z4897 u115 115),Z515,Z515⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5725 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2449,(R Z6894 u99 99),Z2449,Z2449⟩,Z3713⟩,⟨⟨(R u7 Z719 7),(R Z5052 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1545 126),Z5801,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2838,(R Z7210 u104 104),Z2838,Z2838⟩,(R Z4038 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4546 u102 102) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z938 u20 20),(R Z5381 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1923,(R Z6130 u28 28),Z1923,Z1923⟩,(R u126 Z3306 126)⟩,⟨⟨Z387,(R Z4788 u102 102),Z387,Z387⟩,⟨(R u7 Z1148 7),(R (R Z5603 u102 102) u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z2296 46),(R Z6713 u68 68),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3528⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4945,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1363 u28 28),(R (R Z5742 u102 102) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2512 57),(R (R Z6993 u28 28) u98 98),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3789⟩,⟨⟨Z764,(R Z5259 u102 102),Z764,Z764⟩,⟨Z1588,(R (R Z5823 u114 114) u115 115),Z1588,Z1588⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7266 u98 98),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4210 u102 102)⟩⟩,⟨⟨⟨Z267,(R Z4574 u106 106),Z267,Z267⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5432 u102 102),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u7 Z1995 7),Z6250,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3352⟩,⟨⟨Z440,(R Z4835 u120 120),Z440,Z440⟩,⟨Z1197,(R Z5626 u114 114),Z1197,Z1197⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z6757 u68 68) u99 99),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3579⟩,⟨⟨(R Z625 u29 29),(R (R Z5002 u102 102) u106 106),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1391,(R (R Z5762 u106 106) u114 114),Z1391,Z1391⟩,⟨(R Z2634 u52 52),(R Z7085 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3859⟩,⟨⟨Z797,Z5281,Z797,Z797⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5854 u114 114) u115 115) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2962 121),(R Z7416 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4276 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4290 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z802,(R Z5289 u120 120),Z802,Z802⟩,⟨Z1640,(R Z5859 u114 114),Z1640,Z1640⟩,⟨(R u57 Z3019 57),(R Z7444 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z290,(R (R Z4583 u106 106) u124 124),Z290,Z290⟩,⟨(R Z1049 u29 29),(R (R Z5454 u102 102) u106 106),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2023 71),Z6306,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3372⟩,⟨⟨Z453,(R Z4851 u102 102),Z453,Z453⟩,⟨(R Z1208 u20 20),Z5631,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z6783 u28 28) u68 68),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3615⟩,⟨⟨(R u93 Z635 93),(R Z5008 u102 102),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1423,(R Z5767 u106 106),Z1423,Z1423⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7118 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4354,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z5326,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1677 1),(R Z5974 u68 68),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7592 u28 28) u104 104),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4651 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5472 u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2123 121),Z6398,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3428⟩,⟨⟨(R Z489 u106 106),Z4875,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u121 Z1265 121),(R (R (R Z5712 u102 102) u106 106) u115 115),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2430,(R Z6873 u68 68),Z2430,Z2430⟩,Z3665⟩,⟨⟨Z692,(R Z5033 u120 120),Z692,Z692⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5784 u106 106) u124 124),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2771 u125 125),Z7191,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3986⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4523 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z888 u20 20),(R (R Z5370 u102 102) u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1893,Z6050,Z1893,Z1893⟩,⟨Z3246,(R (R Z7754 u28 28) u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u7 Z338 7),Z4747,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1127,(R (R Z5496 u114 114) u120 120),Z1127,Z1127⟩,⟨(R u108 Z2219 108),(R Z6514 u104 104),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3495⟩,⟨⟨Z540,Z4921,Z540,Z540⟩,⟨Z1322,(R (R Z5730 u102 102) u124 124),Z1322,Z1322⟩,⟨Z2454,Z6903,Z2454,Z2454⟩,Z3754⟩,⟨⟨(R u71 Z733 71),Z5207,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1560,(R Z5810 u115 115),Z1560,Z1560⟩,⟨Z2849,Z7224,Z2849,Z2849⟩,Z4062⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4554 u106 106),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z948 84),Z5393,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1931,Z6174,Z1931,Z1931⟩,Z3321⟩,⟨⟨(R u1 Z398 1),(R Z4797 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),(R Z5609 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2310,(R Z6739 u68 68),Z2310,Z2310⟩,Z3547⟩,⟨⟨(R u108 Z576 108),Z4951,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1370,(R (R Z5748 u102 102) u124 124),Z1370,Z1370⟩,⟨(R u57 Z2524 57),Z7040,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3823⟩,⟨⟨Z775,(R Z5267 u102 102),Z775,Z775⟩,⟨(R u93 Z1594 93),(R (R Z5829 u115 115) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u57 Z2946 57),(R Z7278 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4218⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4311,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z806,(R Z5296 u124 124),Z806,Z806⟩,⟨Z1652,(R (R Z5864 u115 115) u124 124),Z1652,Z1652⟩,⟨(R u57 Z3029 57),(R Z7467 u98 98),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4598 u114 114),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1056,(R (R Z5458 u102 102) u114 114),Z1056,Z1056⟩,⟨(R Z2053 u36 36),(R Z6330 u104 104),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3380⟩,⟨⟨Z459,(R (R Z4856 u102 102) u120 120),Z459,Z459⟩,⟨(R u84 Z1219 84),(R (R Z5640 u114 114) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2404,(R (R Z6810 u68 68) u98 98),Z2404,Z2404⟩,Z3620⟩,⟨⟨Z652,(R Z5012 u106 106),Z652,Z652⟩,⟨(R u84 Z1431 84),(R (R Z5771 u106 106) u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2748,(R Z7131 u28 28),Z2748,Z2748⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4427 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R Z5346 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1718,(R (R Z5990 u28 28) u68 68),Z1718,Z1718⟩,⟨(R u126 Z3203 126),(R (R Z7613 u99 99) u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4683 u114 114) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1108,Z5480,Z1108,Z1108⟩,⟨(R u46 Z2141 46),Z6414,(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3441⟩,⟨⟨Z493,Z4888,Z493,Z493⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5716 u102 102) u106 106),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2437,Z6887,Z2437,Z2437⟩,Z3691⟩,⟨⟨(R Z704 u110 110),(R Z5039 u120 120),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5788 u106 106) u124 124),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2826,Z7196,Z2826,Z2826⟩,(R Z4006 u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4530 u102 102) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z902 84),(R Z5374 u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1908,Z6066,Z1908,Z1908⟩,Z3257⟩,⟨⟨(R u7 Z342 7),Z4768,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R Z5502 u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2234,(R (R Z6542 u28 28) u99 99),Z2234,Z2234⟩,Z3503⟩,⟨⟨Z545,Z4929,Z545,Z545⟩,⟨Z1337,(R Z5734 u102 102),Z1337,Z1337⟩,⟨(R u108 Z2486 108),(R Z6910 u99 99),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3775⟩,⟨⟨(R u71 Z742 71),Z5215,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1577 u29 29),(R Z5816 u124 124),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R (R Z2872 u115 115) u120 120),(R Z7243 u104 104),(R (R Z2872 u115 115) u120 120),(R (R Z2872 u115 115) u120 120)⟩,(R Z4082 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4562 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5400 u120 120),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1977,Z6190,Z1977,Z1977⟩,Z3327⟩,⟨⟨(R u65 Z421 65),(R Z4808 u115 115),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),(R (R Z5614 u106 106) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6747 u68 68),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3563⟩,⟨⟨Z584,(R Z4963 u120 120),Z584,Z584⟩,⟨Z1375,(R Z5753 u106 106),Z1375,Z1375⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7048 u104 104),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3829⟩,⟨⟨Z782,(R (R Z5271 u106 106) u114 114),Z782,Z782⟩,⟨Z1604,(R Z5836 u120 120),Z1604,Z1604⟩,⟨(R u121 Z2951 121),(R Z7325 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4246 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4330 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z810,(R Z5307 u120 120),Z810,Z810⟩,⟨Z1656,(R (R Z5869 u120 120) u124 124),Z1656,Z1656⟩,⟨(R u57 Z3033 57),(R Z7528 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4618,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u93 Z1067 93),(R (R Z5462 u102 102) u124 124),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u57 Z2086 57),Z6354,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3386⟩,⟨⟨Z469,(R (R Z4862 u106 106) u114 114),Z469,Z469⟩,⟨(R Z1232 u120 120),(R Z5648 u124 124),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2412,(R Z6815 u68 68),Z2412,Z2412⟩,Z3642⟩,⟨⟨Z663,(R (R Z5016 u106 106) u115 115),Z663,Z663⟩,⟨(R Z1443 u124 124),(R (R Z5775 u106 106) u114 114),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2757,Z7175,Z2757,Z2757⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4434,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z869,Z5351,Z869,Z869⟩,⟨(R Z1734 u36 36),(R Z6006 u68 68),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R (R Z7692 u28 28) u104 104),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4706 u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,Z5484,Z1114,Z1114⟩,⟨Z2189,Z6438,Z2189,Z2189⟩,Z3449⟩,⟨⟨Z503,(R (R Z4892 u114 114) u124 124),Z503,Z503⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5721 u102 102),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2444,(R Z6891 u28 28),Z2444,Z2444⟩,Z3703⟩,⟨⟨(R u7 Z713 7),(R Z5047 u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1541 126),(R Z5794 u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2832,Z7202,Z2832,Z2832⟩,(R Z4025 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4538 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,(R Z5378 u106 106),Z917,Z917⟩,⟨(R Z1919 u102 102),Z6114,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u71 Z363 71),(R Z4778 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),(R (R Z5598 u102 102) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6566 u28 28),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3519⟩,⟨⟨Z551,(R Z4935 u124 124),Z551,Z551⟩,⟨Z1341,(R (R (R Z5738 u102 102) u114 114) u115 115),Z1341,Z1341⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6961 u28 28),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3783⟩,⟨⟨(R u71 Z749 71),Z5243,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u93 Z1582 93),(R Z5820 u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2876 u115 115) u120 120),(R Z7254 u28 28),(R (R Z2876 u115 115) u120 120),(R (R Z2876 u115 115) u120 120)⟩,Z4107⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4567 u106 106) u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1007 84),(R Z5412 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1987 7),Z6230,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3339⟩,⟨⟨(R u65 Z428 65),(R Z4828 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1184,(R Z5620 u115 115),Z1184,Z1184⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6753 u68 68),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3570⟩,⟨⟨Z599,Z4983,Z599,Z599⟩,⟨Z1388,(R Z5757 u106 106),Z1388,Z1388⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7072 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3841⟩,⟨⟨Z788,(R (R Z5275 u106 106) u124 124),Z788,Z788⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5851 u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2956 121),Z7412,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4272 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4339,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R Z5312 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),(R Z5954 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z3060 121),(R Z7588 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4630 u115 115),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,(R (R Z5467 u106 106) u114 114),Z1079,Z1079⟩,⟨(R u57 Z2097 57),(R Z6370 u98 98),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3417⟩,⟨⟨Z480,(R (R Z4866 u106 106) u124 124),Z480,Z480⟩,⟨(R u57 Z1245 57),(R (R Z5708 u102 102) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2425,(R (R Z6845 u28 28) u68 68),Z2425,Z2425⟩,Z3649⟩,⟨⟨Z679,(R Z5020 u106 106),Z679,Z679⟩,⟨(R u93 Z1487 93),(R (R Z5779 u106 106) u115 115),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2766 u125 125),(R Z7183 u104 104),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3939⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4514 u102 102) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z883,(R Z5366 u102 102),Z883,Z883⟩,⟨(R Z1788 u36 36),Z6030,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7738 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4734,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1123,Z5490,Z1123,Z1123⟩,⟨(R Z2210 u44 44),(R Z6494 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3472⟩,⟨⟨Z518,(R Z4899 u124 124),Z518,Z518⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5726 u102 102) u114 114),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2450,Z6895,Z2450,Z2450⟩,Z3716⟩,⟨⟨(R u7 Z720 7),(R (R Z5054 u120 120) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1546 126),(R (R Z5802 u114 114) u115 115),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2839,Z7216,Z2839,Z2839⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4547 u102 102) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z940 u20 20),Z5382,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1925,Z6134,Z1925,Z1925⟩,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨(R u1 Z389 1),(R Z4789 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),(R Z5604 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z2297 46),(R Z6733 u68 68),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3530⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4946 u114 114),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1364 u28 28),(R (R Z5743 u102 102) u115 115),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2516 57),(R Z6995 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3801⟩,⟨⟨Z768,(R Z5260 u102 102),Z768,Z768⟩,⟨Z1589,(R Z5824 u114 114),Z1589,Z1589⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7267 u98 98) u104 104),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4211 u102 102)⟩⟩,⟨⟨⟨Z268,(R Z4575 u106 106),Z268,Z268⟩,⟨(R u84 (R Z1017 u68 68) 84),(R Z5433 u106 106),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u7 Z1996 7),(R Z6254 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3353⟩,⟨⟨Z441,(R Z4836 u124 124),Z441,Z441⟩,⟨Z1202,(R Z5627 u115 115),Z1202,Z1202⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z6759 u68 68) u104 104),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3606⟩,⟨⟨(R u93 Z628 93),(R Z5004 u102 102),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1392,(R (R Z5763 u106 106) u115 115),Z1392,Z1392⟩,⟨(R Z2635 u52 52),(R Z7097 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3860⟩,⟨⟨Z798,Z5285,Z798,Z798⟩,⟨Z1633,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1633,Z1633⟩,⟨(R u121 Z2963 121),Z7417,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4278⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4291 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z803,(R Z5290 u124 124),Z803,Z803⟩,⟨Z1642,(R (R (R Z5860 u114 114) u120 120) u124 124),Z1642,Z1642⟩,⟨(R u57 Z3020 57),(R (R Z7446 u28 28) u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z294,(R Z4586 u106 106),Z294,Z294⟩,⟨(R u93 Z1051 93),(R Z5455 u102 102),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6310 u28 28),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,Z3373⟩,⟨⟨Z454,(R (R Z4853 u102 102) u114 114),Z454,Z454⟩,⟨(R u84 Z1209 84),Z5637,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z6788 u68 68) u104 104),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3616⟩,⟨⟨(R u93 Z641 93),(R (R Z5009 u102 102) u120 120),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1425 84),(R (R Z5768 u106 106) u114 114),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7128 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4358 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R Z5341 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),(R Z5978 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7594 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4674 u114 114) u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5474,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2125 121),Z6402,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3430⟩,⟨⟨(R Z490 u106 106),Z4876,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5713 u102 102) u106 106),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2431,Z6884,Z2431,Z2431⟩,Z3670⟩,⟨⟨(R Z701 u110 110),(R Z5036 u114 114),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5785 u106 106),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u126 Z2807 126),(R Z7192 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3988⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4526 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z891 84),(R (R Z5371 u102 102) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1894,Z6054,Z1894,Z1894⟩,⟨Z3254,(R (R Z7760 u28 28) u104 104),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z339 7),(R Z4748 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1128,(R (R Z5497 u114 114) u124 124),Z1128,Z1128⟩,⟨(R u108 Z2221 108),Z6522,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3498⟩,⟨⟨Z541,Z4922,Z541,Z541⟩,⟨Z1326,(R Z5731 u102 102),Z1326,Z1326⟩,⟨(R u46 Z2458 46),Z6904,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3756⟩,⟨⟨(R u71 Z736 71),(R Z5211 u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1571,Z5813,Z1571,Z1571⟩,⟨Z2851,(R Z7231 u99 99),Z2851,Z2851⟩,(R Z4078 u102 102)⟩⟩,⟨⟨⟨Z194,(R Z4555 u106 106),Z194,Z194⟩,⟨(R Z969 u115 115),(R Z5394 u120 120),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u46 Z1935 46),Z6178,(R u46 Z1935 46),(R u46 Z1935 46)⟩,Z3323⟩,⟨⟨(R u1 Z401 1),Z4798,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1167 71),(R (R Z5611 u106 106) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2332,(R (R Z6741 u68 68) u99 99),Z2332,Z2332⟩,Z3550⟩,⟨⟨Z578,(R Z4955 u102 102),Z578,Z578⟩,⟨Z1372,(R Z5749 u102 102),Z1372,Z1372⟩,⟨(R u57 Z2525 57),Z7042,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3824⟩,⟨⟨Z777,(R Z5268 u106 106),Z777,Z777⟩,⟨(R u93 Z1595 93),(R Z5831 u115 115),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u57 Z2947 57),(R Z7284 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4231 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4325 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z807,Z5297,Z807,Z807⟩,⟨Z1653,(R Z5865 u115 115),Z1653,Z1653⟩,⟨(R u57 Z3030 57),(R Z7491 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4602 u115 115),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u93 Z1058 93),(R (R Z5459 u102 102) u115 115),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2055 u36 36),Z6338,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3382⟩,⟨⟨Z462,(R (R Z4857 u102 102) u124 124),Z462,Z462⟩,⟨(R u84 Z1220 84),(R (R Z5641 u114 114) u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2407,(R (R Z6811 u68 68) u99 99),Z2407,Z2407⟩,Z3632⟩,⟨⟨Z653,(R Z5013 u106 106),Z653,Z653⟩,⟨Z1432,(R (R Z5772 u106 106) u124 124),Z1432,Z1432⟩,⟨Z2749,(R (R Z7132 u28 28) u104 104),Z2749,Z2749⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4429 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z5347 u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1720,(R Z5994 u68 68),Z1720,Z1720⟩,⟨(R u126 Z3204 126),(R Z7615 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4686 u114 114) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1109,Z5481,Z1109,Z1109⟩,⟨(R u46 Z2143 46),(R Z6418 u98 98),(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3443⟩,⟨⟨Z497,(R (R Z4889 u114 114) u115 115),Z497,Z497⟩,⟨(R u121 Z1276 121),(R Z5717 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2438,Z6888,Z2438,Z2438⟩,Z3692⟩,⟨⟨Z705,(R (R Z5042 u114 114) u115 115),Z705,Z705⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5789,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2827,(R Z7197 u104 104),Z2827,Z2827⟩,(R Z4010 u106 106)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R (R Z4531 u102 102) u114 114),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R u84 Z904 84),(R Z5375 u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1909,(R Z6082 u104 104),Z1909,Z1909⟩,(R Z3258 u125 125)⟩,⟨⟨(R u7 Z343 7),Z4771,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),Z5505,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2241 u99 99),(R Z6546 u28 28),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3505⟩,⟨⟨Z546,Z4930,Z546,Z546⟩,⟨Z1338,(R (R Z5735 u102 102) u120 120),Z1338,Z1338⟩,⟨(R u108 Z2487 108),Z6911,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3776⟩,⟨⟨(R u71 Z745 71),Z5221,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1579 u29 29),(R Z5817 u114 114),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R Z2873 u115 115) u120 120),(R Z7248 u28 28),(R (R Z2873 u115 115) u120 120),(R (R Z2873 u115 115) u120 120)⟩,(R Z4083 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4563 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5401 u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1981 7),(R Z6194 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3333⟩,⟨⟨(R u65 Z422 65),(R Z4810 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),(R (R Z5615 u106 106) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6749 u68 68),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3564⟩,⟨⟨(R u108 Z585 108),(R Z4964 u124 124),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1379,(R Z5754 u106 106),Z1379,Z1379⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7058 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3830⟩,⟨⟨Z783,(R (R Z5272 u106 106) u115 115),Z783,Z783⟩,⟨Z1606,(R Z5837 u124 124),Z1606,Z1606⟩,⟨(R u121 Z2952 121),Z7329,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4331 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z5309,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1657,(R Z5870 u120 120),Z1657,Z1657⟩,⟨(R u57 Z3034 57),(R Z7530 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4625 u114 114),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1072,(R Z5464 u106 106),Z1072,Z1072⟩,⟨(R u57 Z2089 57),Z6358,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3388⟩,⟨⟨Z472,(R (R Z4863 u106 106) u115 115),Z472,Z472⟩,⟨Z1235,Z5649,Z1235,Z1235⟩,⟨Z2413,(R (R Z6839 u28 28) u68 68),Z2413,Z2413⟩,Z3644⟩,⟨⟨(R u46 Z665 46),(R Z5017 u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u93 Z1475 93),(R (R (R Z5776 u106 106) u114 114) u120 120),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2758,Z7179,Z2758,Z2758⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4461 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z871,(R (R Z5363 u102 102) u106 106),Z871,Z871⟩,⟨Z1779,(R (R Z6010 u68 68) u104 104),Z1779,Z1779⟩,⟨Z3211,(R Z7694 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z330 71),(R Z4711 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1118,(R Z5485 u120 120),Z1118,Z1118⟩,⟨Z2200,Z6446,Z2200,Z2200⟩,Z3452⟩,⟨⟨Z512,(R Z4893 u114 114),Z512,Z512⟩,⟨Z1288,(R (R Z5722 u102 102) u120 120),Z1288,Z1288⟩,⟨Z2446,Z6892,Z2446,Z2446⟩,Z3706⟩,⟨⟨(R u7 Z714 7),(R (R Z5049 u115 115) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1542 126),(R Z5799 u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2836,(R Z7205 u28 28),Z2836,Z2836⟩,(R Z4026 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4539 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z932,(R (R Z5379 u106 106) u120 120),Z932,Z932⟩,⟨(R Z1920 u102 102),Z6118,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u71 Z368 71),(R Z4782 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),(R Z5600 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u124 124),Z6598,(R (R u108 (R Z2291 u106 106) 108) u124 124),(R (R u108 (R Z2291 u106 106) 108) u124 124)⟩,Z3521⟩,⟨⟨Z557,(R Z4941 u102 102),Z557,Z557⟩,⟨Z1358,(R (R Z5739 u102 102) u114 114),Z1358,Z1358⟩,⟨Z2507,(R Z6964 u99 99),Z2507,Z2507⟩,Z3784⟩,⟨⟨(R u71 Z751 71),Z5246,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1583 93),(R Z5821 u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2877 u115 115),(R Z7256 u28 28),(R Z2877 u115 115),(R Z2877 u115 115)⟩,(R Z4114 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4570 u106 106) u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5415 u120 120) u124 124),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1990 7),Z6238,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3341⟩,⟨⟨(R u65 Z430 65),(R Z4832 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1191,Z5621,Z1191,Z1191⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z6754 u28 28) u68 68),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3572⟩,⟨⟨(R Z620 u29 29),(R Z4985 u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1389,(R (R Z5758 u106 106) u120 120),Z1389,Z1389⟩,⟨Z2629,(R Z7075 u99 99),Z2629,Z2629⟩,Z3854⟩,⟨⟨Z794,(R Z5276 u106 106),Z794,Z794⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5852 u124 124),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2957 121),(R Z7413 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4274 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4346 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),(R Z5316 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1666 1),(R Z5958 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z3069 u115 115) u124 124),(R (R Z7589 u28 28) u98 98),(R (R Z3069 u115 115) u124 124),(R (R Z3069 u115 115) u124 124)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4640 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,(R (R Z5468 u106 106) u115 115),Z1082,Z1082⟩,⟨(R u57 Z2099 57),Z6378,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3422⟩,⟨⟨Z483,(R Z4867 u106 106),Z483,Z483⟩,⟨(R u57 Z1250 57),(R (R Z5709 u102 102) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2427,(R (R Z6847 u28 28) u68 68),Z2427,Z2427⟩,Z3651⟩,⟨⟨Z680,Z5025,Z680,Z680⟩,⟨(R u93 Z1490 93),(R (R (R Z5780 u106 106) u115 115) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2767 u125 125),Z7185,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3974⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4515 u102 102) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z884,(R (R Z5367 u102 102) u114 114),Z884,Z884⟩,⟨(R Z1790 u36 36),Z6034,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7740 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z334,(R Z4740 u102 102),Z334,Z334⟩,⟨Z1124,(R Z5492 u124 124),Z1124,Z1124⟩,⟨(R Z2212 u44 44),Z6498,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3488⟩,⟨⟨Z519,(R (R Z4901 u120 120) u124 124),Z519,Z519⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5727 u102 102) u115 115),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2451,(R Z6896 u104 104),Z2451,Z2451⟩,Z3722⟩,⟨⟨(R u7 Z722 7),(R Z5198 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,(R Z5803 u114 114),Z1553,Z1553⟩,⟨Z2840,(R Z7217 u28 28),Z2840,Z2840⟩,Z4046⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4549 u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z941 u20 20),Z5390,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u46 Z1926 46),(R Z6150 u104 104),(R u46 Z1926 46),(R u46 Z1926 46)⟩,Z3317⟩,⟨⟨(R u1 Z392 1),(R Z4793 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),(R (R Z5605 u102 102) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u46 Z2300 46),(R Z6735 u68 68),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3534⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4947 u115 115),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1365 u28 28),(R (R (R Z5744 u102 102) u115 115) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2518 57),(R (R Z6996 u28 28) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3803⟩,⟨⟨Z770,(R Z5261 u102 102),Z770,Z770⟩,⟨(R u93 Z1590 93),(R (R Z5825 u114 114) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7271 u98 98),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4213 u106 106)⟩⟩,⟨⟨⟨Z269,(R (R Z4578 u106 106) u120 120),Z269,Z269⟩,⟨Z1023,Z5434,Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z6294,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3355⟩,⟨⟨Z443,Z4837,Z443,Z443⟩,⟨(R Z1203 u20 20),Z5628,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6763 u68 68),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3610⟩,⟨⟨Z629,(R Z5005 u102 102),Z629,Z629⟩,⟨Z1393,(R Z5764 u106 106),Z1393,Z1393⟩,⟨Z2719,(R Z7100 u99 99),Z2719,Z2719⟩,Z3861⟩,⟨⟨Z799,(R Z5286 u114 114),Z799,Z799⟩,⟨Z1637,(R (R Z5856 u114 114) u115 115),Z1637,Z1637⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7418 u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4282⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24872 ok24872)
