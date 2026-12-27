import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s33497 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539285) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 136355549446256) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 972854492306014220) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1892455)) (node (node (lf 774704907479523460) (lf 3473791) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941055082509) (lf 1117015866581188684) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573325) (lf 8191210135125922136086) (lf 123709085573325) (lf 123709085573325)) (lf 132507192058031)) (node (node (lf 99516339626131) (lf 8265060165114212745244) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170901) (lf 1117024664687607914) (lf 12148170901) (lf 12148170901)) (node (lf 135804653068439) (lf 7969759141945038684196) (lf 135804653068439) (lf 135804653068439)) (lf 16577781943)) (node (node (lf 10478164982626875818004) (lf 136351522848812) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13356277955) (lf 7969849198544423469064) (lf 13356277955) (lf 13356277955)) (lf 140202833862875) (lf 3522845))) (node (node (node (lf 1597587) (lf 3375461) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 1080980471016194132) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535388921925) (lf 7674566191972782178324) (lf 44535388921925) (lf 44535388921925)) (lf 135805726941351)) (node (node (lf 1433745) (lf 139650057355275) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 1117024663211212884) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 7305631313796454940698) (lf 5839167571) (lf 5839167571)) (lf 1974385)) (node (node (lf 118209782145171) (lf 8412697168098940895260) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 999887086058979360) (lf 1531963) (lf 1531963)) (node (lf 15101272279) (lf 792726999885283370) (lf 15101272279) (lf 15101272279)) (lf 14093884496544902529086)) (node (node (lf 4228128799) (lf 1117021361991925804) (lf 4228128799) (lf 4228128799)) (node (lf 13758931139) (lf 6493920523659648335884) (lf 13758931139) (lf 13758931139)) (lf 9371954918371161194654) (lf 3457325))) (node (node (node (lf 11074117765) (lf 3457387) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 136355549462640) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713499443340) (lf 7969885233938512265236) (lf 112713499443340) (lf 112713499443340)) (lf 58830516477995)) (node (node (lf 5436088337) (lf 136354877718539) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 9372026971011221946454) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632852) (lf 7010501426313609642016) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 958563)) (node (node (lf 729111) (lf 1117024659453116444) (lf 729111) (lf 729111)) (node (lf 1532061) (lf 7969660047360073564168) (lf 1532061) (lf 1532061)) (node (lf 122610245066907) (lf 891817186803892286) (lf 122610245066907) (lf 122610245066907)) (lf 3318163)) (node (node (lf 14966579351) (lf 1008918478797406284) (lf 14966579351) (lf 14966579351)) (node (lf 12027664488512300269574) (lf 675616916899020812) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 123709622460577) (lf 3350935))) (node (node (node (lf 11342520453) (lf 3506547) (lf 11342520453) (lf 11342520453)) (node (lf 58827831877675) (lf 9371981919621785370682) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040730831) (lf 7674566193072293806102) (lf 16040730831) (lf 16040730831)) (lf 69826572574827)) (node (node (lf 1812127763) (lf 1035926880811532316) (lf 1812127763) (lf 1812127763)) (node (lf 8855234388183685070992) (lf 1117018066946654304) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48934106488855) (lf 8191210140623480274976) (lf 48934106488855) (lf 48934106488855)) (lf 1728691)) (node (node (lf 120407194837147) (lf 136353670299732) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200551833759) (lf 7453205256490795139080) (lf 140200551833759) (lf 140200551833759)) (node (lf 6241820701) (lf 8781650096957661364312) (lf 6241820701) (lf 6241820701)) (lf 3326223)) (node (node (lf 1008894837821505680) (lf 1008926175378800730) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14564335815) (lf 720652913172807692) (lf 14564335815) (lf 14564335815)) (lf 15504007331) (lf 3260747)))) (node (node (node (node (lf 286731) (lf 3391835) (lf 286731) (lf 286731)) (node (lf 1315106069256880132) (lf 963872587053187130) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 120410282221763) (lf 7969669061156398088212) (lf 120410282221763) (lf 120410282221763)) (lf 65427989127239)) (node (node (lf 918828892453707908) (lf 1035913683047514123) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1351106279510409228) (lf 1117021364139409484) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15101206733) (lf 7674755344256643710998) (lf 15101206733) (lf 15101206733)) (lf 131407411994831)) (node (node (lf 117110136348821) (lf 1117004868243521564) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642841255) (lf 666609718919331852) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061571222) (lf 8781442902787499622436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2040054)) (node (node (lf 88521223397525) (lf 1144014372453990444) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624729795) (lf 7674728314962298044424) (lf 13624729795) (lf 13624729795)) (lf 123710025162911) (lf 3211559))) (node (node (node (lf 872488965) (lf 3506533) (lf 872488965) (lf 872488965)) (node (lf 1324083581831888902) (lf 1144031965311123542) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 44535388872717) (lf 7010510426915794632724) (lf 44535388872717) (lf 44535388872717)) (lf 1108016365720846502)) (node (node (lf 1695879) (lf 16644489351) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 8855419057754612645974) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 8191075029336124031002) (lf 14698586323) (lf 14698586323)) (lf 62129454063665)) (node (node (lf 963870385950048390) (lf 8412724189696705167388) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 32439015923739) (lf 1071961172771455038) (lf 32439015923739) (lf 32439015923739)) (node (lf 136904298930389) (lf 8191327239711350259754) (lf 136904298930389) (lf 136904298930389)) (lf 140204310388927)) (node (node (lf 6375596059) (lf 116560447832148) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 7453151215494289850380) (lf 125907840311491) (lf 125907840311491)) (lf 1843297) (lf 3211569))) (node (node (node (lf 13221798021) (lf 3244399) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707362447494) (lf 9371864826031473524794) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5436465223) (lf 8191327227616722354196) (lf 5436465223) (lf 5436465223)) (lf 13355992207350703931434)) (node (node (lf 11879456909) (lf 1080956280015552540) (lf 11879456909) (lf 11879456909)) (node (lf 7583703087) (lf 8634085152666482901082) (lf 7583703087) (lf 7583703087)) (node (lf 119311307530437) (lf 7969741125347505913888) (lf 119311307530437) (lf 119311307530437)) (lf 974931)) (node (node (lf 729109) (lf 136350985945132) (lf 729109) (lf 729109)) (node (lf 102266662387868) (lf 6272568599774962565128) (lf 102266662387868) (lf 102266662387868)) (node (lf 122060489244826) (lf 936853183077679166) (lf 122060489244826) (lf 122060489244826)) (lf 3211529)) (node (node (lf 2214846493) (lf 136353133527116) (lf 2214846493) (lf 2214846493)) (node (lf 98531217821735768159698950) (lf 7969687071156861091852) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1013431976446263456) (lf 3178821))) (node (node (node (lf 221195) (lf 3219847) (lf 221195) (lf 221195)) (node (lf 129204361732267) (lf 9372026955618059157562) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972615) (lf 8781370837496880168982) (lf 14966972615) (lf 14966972615)) (lf 69826438324303)) (node (node (lf 14161191059) (lf 837769596718497820) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 9371981940512506298464) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 891800694129475616) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2023543)) (node (node (lf 120409073901723) (lf 136354072952922) (lf 120409073901723) (lf 120409073901723)) (node (lf 1144019321196232862) (lf 6272631650169745866760) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 53332690034767) (lf 3293463)) (node (node (lf 2617548835) (lf 1144034164200161370) (lf 2617548835) (lf 2617548835)) (node (lf 14027366537) (lf 7969759128750899150860) (lf 14027366537) (lf 14027366537)) (lf 1876069) (lf 3457357)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 136351925583930) (lf 125906229436579) (lf 125906229436579)) (node (lf 129207314800843) (lf 7305604288900155785236) (lf 129207314800843) (lf 129207314800843)) (lf 65427854647335)) (node (node (lf 385035) (lf 16644374539) (lf 385035) (lf 385035)) (node (lf 11611234445) (lf 8265123246295321624660) (lf 11611234445) (lf 11611234445)) (node (lf 123709085556881) (lf 936831192845123606) (lf 123709085556881) (lf 123709085556881)) (lf 140203773452495)) (node (node (lf 954862087519248530) (lf 8412670146501176623132) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802505322647) (lf 855760903269236748) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777753) (lf 8191210142822503530532) (lf 1777753) (lf 1777753)) (lf 1040507)) (node (node (lf 10537361549) (lf 1117004869317263404) (lf 10537361549) (lf 10537361549)) (node (lf 15235375299) (lf 7969930263337716285448) (lf 15235375299) (lf 15235375299)) (lf 140202699612375) (lf 3326247))) (node (node (node (lf 4630618117) (lf 3457383) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 136354475720800) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12249052440094493409292) (lf 7969786154746709934100) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 9076870067985174806694)) (node (node (lf 927837191354318982) (lf 1035944469373550603) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702699) (lf 8855446079352376918102) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 7969759136447480545306) (lf 14430134467) (lf 14430134467)) (lf 1657386792259289136)) (node (node (lf 1543675913) (lf 9371954881531346681884) (lf 1543675913) (lf 1543675913)) (node (lf 11585104749883086422042) (lf 5903588682303826657288) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1794139) (lf 7969930285327948841008) (lf 1794139) (lf 1794139)) (lf 140204243140798)) (node (node (lf 10805829787) (lf 125356540854372) (lf 10805829787) (lf 10805829787)) (node (lf 13758931077) (lf 666609717644263436) (lf 13758931077) (lf 13758931077)) (lf 53332287299617) (lf 3359035))) (node (node (node (lf 319495) (lf 3342703) (lf 319495) (lf 319495)) (node (lf 97318121824393) (lf 8634058113476532584506) (lf 97318121824393) (lf 97318121824393)) (node (lf 6375989323) (lf 7969687076654419230742) (lf 6375989323) (lf 6375989323)) (lf 129207851638955)) (node (node (lf 14026940553) (lf 8043555121041219354652) (lf 14026940553) (lf 14026940553)) (node (lf 132503030849709) (lf 1117018066544001114) (lf 132503030849709) (lf 132503030849709)) (node (lf 118761551708356) (lf 7674638256163890004000) (lf 118761551708356) (lf 118761551708356)) (lf 811091)) (node (node (lf 729097) (lf 117659959361622) (lf 729097) (lf 729097)) (node (lf 8523341855) (lf 7969669054559328321544) (lf 8523341855) (lf 8523341855)) (node (lf 6510321755) (lf 8191291226307494019142) (lf 6510321755) (lf 6510321755)) (lf 3178765)) (node (node (lf 6509830173) (lf 1026937275353432148) (lf 6509830173) (lf 6509830173)) (node (lf 15503843527) (lf 6272613637970259607564) (lf 15503843527) (lf 15503843527)) (lf 7181475939) (lf 3211591))) (node (node (node (lf 42334217805837) (lf 3441021) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053937981860438178) (lf 8412670172889455689804) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 62128917192781) (lf 6494019608349008805910) (lf 62128917192781) (lf 62128917192781)) (lf 110621361578709332299202606)) (node (node (lf 12013756563) (lf 1008906382558887964) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 1144050659827368032) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 8191291205416773091360) (lf 119311441748119) (lf 119311441748119)) (lf 17114800375)) (node (node (lf 981886983952629915) (lf 1144039660952993892) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 516129) (lf 8191102041038283653128) (lf 516129) (lf 516129)) (lf 53332690001951) (lf 3244315)) (node (node (lf 11476967587) (lf 1035953270701211748) (lf 11476967587) (lf 11476967587)) (node (lf 972891882010476680) (lf 8781442889593360089100) (lf 972891882010476680) (lf 972891882010476680)) (lf 13134604253569890156580) (lf 3244369)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 136353133543500) (lf 125906229469349) (lf 125906229469349)) (node (lf 1053962173398221003) (lf 6493974571253223391252) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 131407143526599)) (node (node (lf 647215) (lf 16644472839) (lf 647215) (lf 647215)) (node (lf 792728653582860428) (lf 9371972926716181774420) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16174948497) (lf 6125039693076896153626) (lf 16174948497) (lf 16174948497)) (lf 8855513644349823500462)) (node (node (lf 1237015) (lf 9371900838335818137628) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161174) (lf 855771897982861344) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288981) (lf 8191291208715307974694) (lf 6510288981) (lf 6510288981)) (lf 208915397509212)) (node (node (lf 720662262378037388) (lf 1117015864433705004) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042086981) (lf 5903624713299868942348) (lf 55531042086981) (lf 55531042086981)) (lf 140202699579599) (lf 3260715))) (node (node (node (lf 10000343173) (lf 3342697) (lf 10000343173) (lf 10000343173)) (node (lf 100617059377319) (lf 1080990366620844134) (lf 100617059377319) (lf 100617059377319)) (node (lf 114362968260804) (lf 7969849205141493235732) (lf 114362968260804) (lf 114362968260804)) (lf 197919610052710)) (node (node (lf 2214731785) (lf 136354475335776) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 1117019165787209814) (lf 11745452199) (lf 11745452199)) (node (lf 8043744303020015894674) (lf 7969885237237047148570) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 132507124760752)) (node (node (lf 270359) (lf 1117019161894895644) (lf 270359) (lf 270359)) (node (lf 105015911211163) (lf 7674476113383164837896) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608357357895706) (lf 8191237178713918963774) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3195139)) (node (node (lf 10671579287) (lf 954865387664212026) (lf 10671579287) (lf 10671579287)) (node (lf 125908377247941) (lf 6272568601973985820684) (lf 125908377247941) (lf 125908377247941)) (lf 12986944727638820388896) (lf 3522875))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (node (lf 92919873962120) (lf 8486529196882861523002) (lf 92919873962120) (lf 92919873962120)) (node (lf 7449862223) (lf 7010483406417541988374) (lf 7449862223) (lf 7449862223)) (lf 129207784521898)) (node (node (lf 7674638256168252833928) (lf 954862087518715932) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030833297) (lf 1117021365078933594) (lf 132503030833297) (lf 132503030833297)) (node (lf 118761551593620) (lf 7231979448788838760480) (lf 118761551593620) (lf 118761551593620)) (lf 2023635)) (node (node (lf 50031738724379) (lf 139650191917182) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200551866551) (lf 6051252706886319079432) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321749) (lf 8191327257303536304202) (lf 6510321749) (lf 6510321749)) (lf 3211535)) (node (node (lf 123705863938193) (lf 1144030865665278036) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486466157489704943750) (lf 7305631306099873546252) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15369789635) (lf 3342663))) (node (node (node (lf 112710479126669) (lf 3359103) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417261) (lf 9371900864724097204300) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461298487312) (lf 8781442895090918227990) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 132507192090831)) (node (node (lf 1946329107) (lf 8264979100320919928860) (lf 1946329107) (lf 1946329107)) (node (lf 12282388627) (lf 1144050660095803492) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 972865487422292000) (lf 119311441649815) (lf 119311441649815)) (lf 17114783975)) (node (node (lf 18143888236565) (lf 139654621102206) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 7010555456314998652936) (lf 1597507) (lf 1597507)) (lf 105785658228184424395685918) (lf 3375389)) (node (node (lf 12013854883) (lf 1144039661758300260) (lf 12013854883) (lf 12013854883)) (node (lf 118761216049288) (lf 7674755338759085572108) (lf 118761216049288) (lf 118761216049288)) (lf 15369781412) (lf 3391829))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 139654621200510) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 5903633724897170210836) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 57731273482311)) (node (node (lf 918820095555379332) (lf 3506559) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1351106279510458404) (lf 1117018065604477004) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 132505178595533) (lf 855766399552307222) (lf 132505178595533) (lf 132505178595533)) (lf 140203907735759)) (node (node (lf 117108525670547) (lf 8412634117704157593628) (lf 117108525670547) (lf 117108525670547)) (node (lf 99517816152213) (lf 1144050660498456682) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 765702103586127908) (lf 135804116066455) (lf 135804116066455)) (lf 16577650871)) (node (node (lf 10478164982626875817996) (lf 837769597792239660) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13624713411) (lf 8191210127429340741640) (lf 13624713411) (lf 13624713411)) (lf 123710025195679) (lf 3178789))) (node (node (node (lf 1597603) (lf 3391845) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 136353670414420) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535388921869) (lf 7969714097152671875092) (lf 44535388921869) (lf 44535388921869)) (lf 131407143297191)) (node (node (lf 1695889) (lf 117659959091286) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 1144050659022061652) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 7453205266386399789082) (lf 6107603027) (lf 6107603027)) (lf 62129856913489)) (node (node (lf 118209782210711) (lf 8486484144393913319452) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638576115755) (lf 87968782811168) (lf 34638576115755) (lf 34638576115755)) (node (lf 136904298930391) (lf 8781442906086034505770) (lf 136904298930391) (lf 136904298930391)) (lf 14093884496544902398014)) (node (node (lf 6375612447) (lf 1117024660526858284) (lf 6375612447) (lf 6375612447)) (node (lf 14295802051) (lf 7010429357724455305228) (lf 14295802051) (lf 14295802051)) (lf 9371954918371161129118) (lf 3506477))) (node (node (node (lf 13221601413) (lf 3506539) (lf 13221601413) (lf 13221601413)) (node (lf 6715398561535624495238) (lf 139654621216894) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114362968211596) (lf 7674755343157132083220) (lf 114362968211596) (lf 114362968211596)) (lf 13355992209000575549514)) (node (node (lf 5436219409) (lf 1144040757645852683) (lf 5436219409) (lf 5436219409)) (node (lf 16040583343) (lf 1144050659156279382) (lf 16040583343) (lf 16040583343)) (node (lf 102762974708232082422267924) (lf 7674584212968361459744) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 958547)) (node (node (lf 2214764553) (lf 1144050655263965212) (lf 2214764553) (lf 2214764553)) (node (lf 1482925) (lf 666607518621007880) (lf 1482925) (lf 1482925)) (node (lf 122610245001371) (lf 7969903271426765963326) (lf 122610245001371) (lf 122610245001371)) (lf 3350935)) (node (node (lf 14966841503) (lf 1026932877306921036) (lf 14966841503) (lf 14966841503)) (node (lf 12027736546106338197510) (lf 6125012663782550487052) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 123709958062288) (lf 3408193))) (node (node (node (lf 11342585993) (lf 3252619) (lf 11342585993) (lf 11342585993)) (node (lf 90067113590792198824411146) (lf 1117021362931449914) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 7969714098252183502870) (lf 13893198023) (lf 13893198023)) (lf 69826572574823)) (node (node (lf 10134659219) (lf 1053941279321047068) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328720) (lf 9371972933313251541088) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232641470535) (lf 855771897110446112) (lf 52232641470535) (lf 52232641470535)) (lf 135255098540210)) (node (node (lf 120407060603027) (lf 1035945573314510934) (lf 120407060603027) (lf 120407060603027)) (node (lf 860289795624386718) (lf 7969714090555602108424) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241755165) (lf 1071978764487688286) (lf 6241755165) (lf 6241755165)) (lf 3162391)) (node (node (lf 123156108132496) (lf 1026940573888315482) (lf 123156108132496) (lf 123156108132496)) (node (lf 14027382921) (lf 7969732107153134878732) (lf 14027382921) (lf 14027382921)) (lf 15772442819) (lf 3342667)))) (node (node (node (node (lf 548875) (lf 3473755) (lf 548875) (lf 548875)) (node (lf 99517145063587) (lf 1026922981836488762) (lf 99517145063587) (lf 99517145063587)) (node (lf 129206375243971) (lf 675621314945531924) (lf 129206375243971) (lf 129206375243971)) (lf 57731273252903)) (node (node (lf 253969) (lf 12215189639) (lf 253969) (lf 253969)) (node (lf 97318390292645) (lf 1117024662674341964) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174948557) (lf 8191264178321450680342) (lf 16174948557) (lf 16174948557)) (lf 131407411994799)) (node (node (lf 117110136283269) (lf 9371864809538799108124) (lf 117110136283269) (lf 117110136283269)) (node (lf 100617327796375) (lf 720652914045222924) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 7231979450987862016036) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16712122584)) (node (node (lf 88521223397517) (lf 1116994973712465964) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161600707) (lf 8781541966586139164680) (lf 14161600707) (lf 14161600707)) (lf 140202833862863) (lf 3227943))) (node (node (node (lf 2483101701) (lf 3539301) (lf 2483101701) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 1008926175513018458) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12249052440094493458500) (lf 7969759133148945661972) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 1071983720075411622)) (node (node (lf 1433759) (lf 139650191646846) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 1117012568717344854) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 720660609754202138) (lf 14295916739) (lf 14295916739)) (lf 1657386792662138960)) (node (node (lf 963870386419851398) (lf 8486511165991677591580) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11585104751532957909034) (lf 1071978764957499486) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16711885013) (lf 7969849220534656024624) (lf 16711885013) (lf 16711885013)) (lf 140203773386943)) (node (node (lf 4228112407) (lf 117659959459926) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 7674512144379207122956) (lf 125908377182403) (lf 125908377182403)) (lf 53332690018385) (lf 3244337))) (node (node (node (lf 7231862348606289805445) (lf 3260783) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486322024707295297670) (lf 1117009268303364154) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6376005711) (lf 972858890352525332) (lf 6376005711) (lf 6376005711)) (lf 131407411962059)) (node (node (lf 14026940557) (lf 136350717411356) (lf 14026940557) (lf 14026940557)) (node (lf 7583703085) (lf 8855446081551400173658) (lf 7583703085) (lf 7583703085)) (node (lf 119311307530389) (lf 7010528447911373914144) (lf 119311307530389) (lf 119311307530389)) (lf 974899)) (node (node (lf 270345) (lf 125356406538340) (lf 270345) (lf 270345)) (node (lf 1564735) (lf 7010438362724686807048) (lf 1564735) (lf 1564735)) (node (lf 122060489179290) (lf 8191327250706466537534) (lf 122060489179290) (lf 122060489179290)) (lf 3227913)) (node (node (lf 270365) (lf 1144026467618766924) (lf 270365) (lf 270365)) (node (lf 14430036163) (lf 8191048000041778364428) (lf 14430036163) (lf 14430036163)) (lf 123709555343520) (lf 3195205))) (node (node (node (lf 352267) (lf 3375485) (lf 352267) (lf 352267)) (node (lf 129204361715875) (lf 1144050657277231162) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040714439) (lf 6272631657866327261206) (lf 16040714439) (lf 16040714439)) (lf 110621361578709332567834702)) (node (node (lf 10403111059) (lf 918834390011314204) (lf 10403111059) (lf 10403111059)) (node (lf 3959840787) (lf 1117021365481586784) (lf 3959840787) (lf 3959840787)) (node (lf 103367511405016791359471638) (lf 7674755349754201849888) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 8523800679)) (node (node (lf 120409073868947) (lf 1026943871617892448) (lf 120409073868947) (lf 120409073868947)) (node (lf 1144019320927797406) (lf 6493992579054663139336) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 69825498701915) (lf 3326231)) (node (node (lf 2885984291) (lf 1026943872423198816) (lf 2885984291) (lf 2885984291)) (node (lf 14564237449) (lf 765688909446594572) (lf 14564237449) (lf 14564237449)) (lf 57731139018789) (lf 3490125)))) (node (node (node (node (lf 1106053) (lf 3293535) (lf 1106053) (lf 1106053)) (node (lf 95119098552453) (lf 1144016572148334650) (lf 95119098552453) (lf 95119098552453)) (node (lf 129207314768067) (lf 7969687075554907602964) (lf 129207314768067) (lf 129207314768067)) (lf 108203214782563847118798918)) (node (node (lf 385031) (lf 1035922479140667403) (lf 385031) (lf 385031)) (node (lf 97318390243469) (lf 1117012568583127124) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178579089) (lf 972859989864153110) (lf 132505178579089) (lf 132505178579089)) (lf 140203773452463)) (node (node (lf 954862087049461892) (lf 8486457122796149047324) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135801968320663) (lf 972858891627593748) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 8781505953182282924068) (lf 53332287348821) (lf 53332287348821)) (lf 1007723)) (node (node (lf 88521223348365) (lf 1117009267363840044) (lf 88521223348365) (lf 88521223348365)) (node (lf 8338874188302428700867) (lf 972852293282758664) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 122610245099679) (lf 3162411))) (node (node (node (lf 2483200005) (lf 3178857) (lf 2483200005) (lf 2483200005)) (node (lf 96218610196643) (lf 1080989267109216356) (lf 96218610196643) (lf 96218610196643)) (node (lf 114912724082885) (lf 7231979442191768993812) (lf 114912724082885) (lf 114912724082885)) (lf 62129454243941)) (node (node (lf 1187857) (lf 1035945568885194763) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 1117015867252277334) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 7969786158045244817434) (lf 14430134419) (lf 14430134419)) (lf 132507191877809)) (node (node (lf 188437) (lf 8486529180390187106332) (lf 188437) (lf 188437)) (node (lf 12819325099) (lf 6051162634893771505672) (lf 12819325099) (lf 12819325099)) (node (lf 52232909840411) (lf 8191327243009885143088) (lf 52232909840411) (lf 52232909840411)) (lf 140203706269886)) (node (node (lf 10805829783) (lf 128655075737706) (lf 10805829783) (lf 10805829783)) (node (lf 15369674949) (lf 8781316788803793485836) (lf 15369674949) (lf 15369674949)) (lf 12986944728738600517712) (lf 3391803))) (node (node (node (lf 581639) (lf 3375473) (lf 581639) (lf 581639)) (node (lf 97318121808009) (lf 1117012566838296634) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449731147) (lf 693636812966674454) (lf 7449731147) (lf 7449731147)) (lf 130857656139978)) (node (node (lf 11879587985) (lf 1116987276057215004) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849705) (lf 9371972930014716657754) (lf 132503030849705) (lf 132503030849705)) (node (lf 118761551708308) (lf 7969786161343779700768) (lf 118761551708308) (lf 118761551708308)) (lf 679987)) (node (node (lf 1269787) (lf 123157517500512) (lf 1269787) (lf 1269787)) (node (lf 11732696719070832476190) (lf 8191029983444245594120) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6241869909) (lf 999907975907491910) (lf 6241869909) (lf 6241869909)) (lf 3195149)) (node (node (lf 270353) (lf 1035944474608189524) (lf 270353) (lf 270353)) (node (lf 15503909063) (lf 6493974566855176880140) (lf 15503909063) (lf 15503909063)) (lf 7181492323) (lf 3227975))) (node (node (node (lf 81000833945388945089052676) (lf 3473789) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1053944579064430763) (lf 8486457149184428113996) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 62128917192721) (lf 765694407004733462) (lf 62128917192721) (lf 62128917192721)) (lf 110621361574202983892762670)) (node (node (lf 14161240211) (lf 1080963976596946972) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 1117019166726733924) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 936836690403262496) (lf 122610110881991) (lf 122610110881991)) (lf 16712130791)) (node (node (lf 981886983818403986) (lf 136354878259302) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4228259873) (lf 8781397851398063046664) (lf 4228259873) (lf 4228259873)) (lf 69825498701855) (lf 3277083)) (node (node (lf 12013838499) (lf 1053967669210726500) (lf 12013838499) (lf 12013838499)) (node (lf 114362498449544) (lf 7231979437793722482700) (lf 114362498449544) (lf 114362498449544)) (lf 13134604255219358924836) (lf 3293521)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 125905424130181) (lf 1144026467752984652) (lf 125905424130181) (lf 125905424130181)) (node (lf 1053962173263995074) (lf 7010483405318030360596) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 131407143526567)) (node (node (lf 81605370723245044590002182) (lf 16644472967) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 1117019165652992084) (lf 1433647) (lf 1433647)) (node (lf 132506252353681) (lf 6272613645666841002010) (lf 132506252353681) (lf 132506252353681)) (lf 9372026984762365821102)) (node (node (lf 10256777031044682629126) (lf 8265105201110486532124) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107986125593821334) (lf 855771898385514528) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709622509781) (lf 999890383721447462) (lf 123709622509781) (lf 123709622509781)) (lf 2089087)) (node (node (lf 1302559) (lf 1117018063456993324) (lf 1302559) (lf 1302559)) (node (lf 55531042021381) (lf 6051198665889813790732) (lf 55531042021381) (lf 55531042021381)) (lf 140202699579551) (lf 3309867))) (node (node (node (lf 11074084997) (lf 3359083) (lf 11074084997) (lf 11074084997)) (node (lf 127005338443943) (lf 136354878373990) (lf 127005338443943) (lf 127005338443943)) (node (lf 936861435992506508) (lf 8191210134026410508308) (lf 936861435992506508) (lf 936861435992506508)) (lf 197919610052708)) (node (node (lf 3288473609) (lf 1035953265466703883) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 9371981935014948159574) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 7969903251635556663322) (lf 1744981) (lf 1744981)) (lf 132507124760752)) (node (node (lf 5972959255) (lf 9371981903129110954012) (lf 5972959255) (lf 5972959255)) (node (lf 855786745484361882) (lf 5534689829625983565832) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 104576584816600607743361050) (lf 882809987549134910) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3227907)) (node (node (lf 12819095707) (lf 136351925567546) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289221) (lf 6493929530858903093260) (lf 117111747289221) (lf 117111747289221)) (lf 123710025179345) (lf 3244351))) (node (node (node (lf 1630343) (lf 3359091) (lf 1630343) (lf 1630343)) (node (lf 96768366002312) (lf 1117018064396517434) (lf 96768366002312) (lf 96768366002312)) (node (lf 14027448523) (lf 7231844335302459260950) (lf 14027448523) (lf 14027448523)) (lf 1071985919098699946)) (node (node (lf 1204243) (lf 981883685282988060) (lf 1204243) (lf 1204243)) (node (lf 132503030800529) (lf 1117024663613866074) (lf 132503030800529) (lf 132503030800529)) (node (lf 1761367) (lf 7305766425083811184672) (lf 1761367) (lf 1761367)) (lf 2023603)) (node (node (lf 50031738740763) (lf 136351925469242) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200551866543) (lf 6272613635771236352008) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510321741) (lf 8781623067663315697738) (lf 6510321741) (lf 6510321741)) (lf 3244303)) (node (node (lf 88521290514576) (lf 1026938374865059926) (lf 88521290514576) (lf 88521290514576)) (node (lf 14027382981) (lf 7674566187574735667212) (lf 14027382981) (lf 14027382981)) (lf 15369789603) (lf 3162443))) (node (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131685) (lf 8855401037858544992332) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716473473078771728) (lf 7231979443291280621590) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 132507192090799)) (node (node (lf 5704425491) (lf 1116994972638724124) (lf 5704425491) (lf 5704425491)) (node (lf 12550824099) (lf 1117021365884239974) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631495) (lf 8781650066171335786528) (lf 122609976631495) (lf 122609976631495)) (lf 17114783959)) (node (node (lf 18143888236557) (lf 954862088592457772) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 7969786148149640167432) (lf 4765294659) (lf 4765294659)) (lf 105785658223678075989245982) (lf 3391773)) (node (node (lf 15235080355) (lf 136354878357606) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 8781559983183671934988) (lf 1663051) (lf 1663051)) (lf 125909249589412) (lf 3424597))))) (node (node (node (node (node (lf 286725) (lf 3490135) (lf 286725) (lf 286725)) (node (lf 55528357404707) (lf 918836590779400250) (lf 55528357404707) (lf 55528357404707)) (node (lf 113813212455107) (lf 7010438369321756573716) (lf 113813212455107) (lf 113813212455107)) (lf 61029942616135)) (node (node (lf 918828891648401540) (lf 126452897726475) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1351106279510458380) (lf 1117019165116121164) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15101206735) (lf 8781505945485701529622) (lf 15101206735) (lf 15101206735)) (lf 140203907735727)) (node (node (lf 117110136283283) (lf 8486421093999130017820) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148056213) (lf 1144050660901109872) (lf 12148056213) (lf 12148056213)) (node (lf 9076798002144061571270) (lf 7969786163542802956324) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9372063017957162926262)) (node (node (lf 10478164980977407000588) (lf 918834391085056044) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14161584323) (lf 855758702970912776) (lf 14161584323) (lf 14161584323)) (lf 123710025162959) (lf 3195173))) (node (node (node (lf 873787397950718084) (lf 3424613) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 1144030865799495764) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 51132458688581) (lf 720657311219318804) (lf 51132458688581) (lf 51132458688581)) (lf 135805189808295)) (node (node (lf 1302663) (lf 123157517230176) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 8412697199984778100822) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 7674566195271317061658) (lf 6107619411) (lf 6107619411)) (lf 62129856913457)) (node (node (lf 819742003734659206) (lf 8634058096983858167836) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576115739) (lf 1071944680097038368) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885015) (lf 7231979454286396899370) (lf 16711885015) (lf 16711885015)) (lf 14093884496544365527102)) (node (node (lf 2080595991) (lf 1144050656337707052) (lf 2080595991) (lf 2080595991)) (node (lf 15369543875) (lf 7231790286609372577804) (lf 15369543875) (lf 15369543875)) (lf 9371954918370892693662) (lf 3522861))) (node (node (node (lf 11074183301) (lf 3539307) (lf 11074183301) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 8855355991966666555450) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 7969903248337021779988) (lf 1695823) (lf 1695823)) (lf 13355992209000575549482)) (node (node (lf 9731940489) (lf 100066833694748) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 8412724223781565628506) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 7969732118148251156512) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 958515)) (node (node (lf 270357) (lf 1026915284315570220) (lf 270357) (lf 270357)) (node (lf 1482909) (lf 5903633718300100444168) (lf 1482909) (lf 1482909)) (node (lf 120410684874907) (lf 7969930293024530235454) (lf 120410684874907) (lf 120410684874907)) (lf 3482023)) (node (node (lf 8191210140627843104918) (lf 1035940076561678412) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027736550504384708614) (lf 7010456379322219577356) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 123709958062240) (lf 3522881))) (node (node (node (lf 756683911430455428) (lf 3449251) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884478223274941366282) (lf 9371999934020294885434) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 8191075027137100775446) (lf 14966972619) (lf 14966972619)) (lf 62129856897071)) (node (node (lf 10403094675) (lf 136351522717724) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026295952) (lf 8855473106447699329120) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 65427317907527) (lf 8781505950983259668512) (lf 65427317907527) (lf 65427317907527)) (lf 958565)) (node (node (lf 120409073885339) (lf 136353804517462) (lf 120409073885339) (lf 120409073885339)) (node (lf 1144019321196298414) (lf 8191075019440519381000) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 1826911) (lf 3227927)) (node (node (lf 123156108116112) (lf 1053962171652587610) (lf 123156108116112) (lf 123156108116112)) (node (lf 14564253833) (lf 738667311682322444) (lf 14564253833) (lf 14564253833)) (lf 15772442787) (lf 3375437)))) (node (node (node (node (lf 286739) (lf 3490139) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 1035930181091246138) (lf 125905424130211) (lf 125905424130211)) (node (lf 129207314784459) (lf 6125012668180596998164) (lf 129207314784459) (lf 129207314784459)) (lf 56631493189671)) (node (node (lf 385041) (lf 131952670539787) (lf 385041) (lf 385041)) (node (lf 11611234469) (lf 1144050658485190732) (lf 11611234469) (lf 11611234469)) (node (lf 14027432081) (lf 909809595080851478) (lf 14027432081) (lf 14027432081)) (lf 140203773485263)) (node (node (lf 810733704834072708) (lf 8043735265026314502172) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015642742935) (lf 720652914447876108) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 7305766427282834440228) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16712122584)) (node (node (lf 10805813403) (lf 9371783753541599313964) (lf 10805813403) (lf 10805813403)) (node (lf 15235342531) (lf 7674755336560062316552) (lf 15235342531) (lf 15235342531)) (lf 140202833862815) (lf 3260711))) (node (node (node (lf 4630585349) (lf 3359079) (lf 4630585349) (lf 4630585349)) (node (lf 1324114368157466630) (lf 136354073067610) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 12249052440094493458444) (lf 7010555462912068419604) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1108012517094375590)) (node (node (lf 1695903) (lf 1035930175722176523) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 8412724221582542372950) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 7969732114849716273178) (lf 14295916691) (lf 14295916691)) (lf 1657386792662138928)) (node (node (lf 7896026205551422750854) (lf 8634085118581622439964) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11585104751532957909018) (lf 5460866824533992112136) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16711950553) (lf 7969885249331675054128) (lf 16711950553) (lf 16711950553)) (lf 140204243271902)) (node (node (lf 6375596055) (lf 119858982715482) (lf 6375596055) (lf 6375596055)) (node (lf 14295867589) (lf 7969660049559096819724) (lf 14295867589) (lf 14295867589)) (lf 53332690018337) (lf 3309873))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (node (lf 97318121824421) (lf 8855401027962940342330) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449747535) (lf 8781623037976501747732) (lf 7449747535) (lf 7449747535)) (lf 131407411962027)) (node (node (lf 10805715081) (lf 810742501396021276) (lf 10805715081) (lf 10805715081)) (node (lf 7583703057) (lf 1117015867520712794) (lf 7583703057) (lf 7583703057)) (node (lf 117112149942421) (lf 7969759139746015428640) (lf 117112149942421) (lf 117112149942421)) (lf 1007715)) (node (node (lf 5972959241) (lf 16644473000) (lf 5972959241) (lf 5972959241)) (node (lf 4228341791) (lf 7231799291609604079624) (lf 4228341791) (lf 4228341791)) (node (lf 120410617757850) (lf 972881980096708670) (lf 120410617757850) (lf 120410617757850)) (lf 3293449)) (node (node (lf 6509830173) (lf 981901279079645268) (lf 6509830173) (lf 6509830173)) (node (lf 15503777987) (lf 6051252709085342334988) (lf 15503777987) (lf 15503777987)) (lf 1859683) (lf 3227973))) (node (node (node (lf 614411) (lf 3391869) (lf 614411) (lf 614411)) (node (lf 129205167055019) (lf 8043735291414593568844) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040845519) (lf 6493992586751244533782) (lf 16040845519) (lf 16040845519)) (lf 110620845065368920025317422)) (node (node (lf 12013723795) (lf 954863187030343708) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 1117024664016519264) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038389123694614) (lf 7969903254934091546656) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8523800663)) (node (node (lf 837756402579759250) (lf 136354475606112) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9371806279240076607646) (lf 7674584199774221926408) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 53332690034719) (lf 3162395)) (node (node (lf 2886000675) (lf 1053965470187470944) (lf 2886000675) (lf 2886000675)) (node (lf 14564335753) (lf 7969786150348663422988) (lf 14564335753) (lf 14564335753)) (lf 13134604255219359170628) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 981896881167351884) (lf 125905692598437) (lf 125905692598437)) (node (lf 981897982156300482) (lf 6125039689778361270292) (lf 981897982156300482) (lf 981897982156300482)) (lf 108203214782563847118798886)) (node (node (lf 385055) (lf 116560313245780) (lf 385055) (lf 385055)) (node (lf 11879686285) (lf 1117015867118059604) (lf 11879686285) (lf 11879686285)) (node (lf 16175079633) (lf 999881587628425238) (lf 16175079633) (lf 16175079633)) (lf 9372026984762366017742)) (node (node (lf 7822230220957683957892) (lf 8855392004271011168284) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 855784546461073558) (lf 720660610626617370) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973401685) (lf 7231979452087373643814) (lf 5973401685) (lf 5973401685)) (lf 1007707)) (node (node (lf 10805813389) (lf 1117010366875484204) (lf 10805813389) (lf 10805813389)) (node (lf 1613893) (lf 5534689831825006821388) (lf 1613893) (lf 1613893)) (lf 140202699612367) (lf 3195179))) (node (node (node (lf 4630814725) (lf 3228009) (lf 4630814725) (lf 4630814725)) (node (lf 100616656707747) (lf 136354744156260) (lf 100616656707747) (lf 100616656707747)) (node (lf 114912724082829) (lf 7305766418486741418004) (lf 114912724082829) (lf 114912724082829)) (lf 1621357445551800420)) (node (node (lf 1140957193) (lf 1035947767908483083) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 1117018066275565654) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 8191147086930162090010) (lf 14698569923) (lf 14698569923)) (lf 16175186128)) (node (node (lf 5972877333) (lf 1117018062383251484) (lf 5972877333) (lf 5972877333)) (node (lf 12819325083) (lf 6272523563778688778248) (lf 12819325083) (lf 12819325083)) (node (lf 104576584825608357357961290) (lf 972874283515314224) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1148553160883421374)) (node (node (lf 12819112095) (lf 16644489396) (lf 12819112095) (lf 12819112095)) (node (lf 14295801989) (lf 5682272791614206427148) (lf 14295801989) (lf 14295801989)) (lf 12986944728738600517664) (lf 3473723))) (node (node (node (lf 1122439) (lf 3408241) (lf 1122439) (lf 1122439)) (node (lf 792726454291169416) (lf 9371927876426256826426) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6375989319) (lf 6125039690877872898070) (lf 6375989319) (lf 6375989319)) (lf 130857656139946)) (node (node (lf 14027071633) (lf 100067639001116) (lf 14027071633) (lf 14027071633)) (node (lf 97318390276241) (lf 1117019166055645274) (lf 97318390276241) (lf 97318390276241)) (node (lf 972894631594852500) (lf 792721502327144480) (lf 972894631594852500) (lf 972894631594852500)) (lf 111830139851395718072385586)) (node (node (lf 32437673631771) (lf 125356540756068) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911309487) (lf 675614717875765256) (lf 105015911309487) (lf 105015911309487)) (node (lf 6241869901) (lf 8781650087062056714310) (lf 6241869901) (lf 6241869901)) (lf 3326221)) (node (node (lf 794657) (lf 1053958873117704276) (lf 794657) (lf 794657)) (node (lf 127008023044291) (lf 7010483400919983849484) (lf 127008023044291) (lf 127008023044291)) (lf 15504023779) (lf 3260743))) (node (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053944578930204834) (lf 8855392030659290234956) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12396644407632502292496) (lf 7674638250666331865110) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 132507192090855)) (node (node (lf 7748434236364146507923) (lf 136351656935452) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 1117021365750022244) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881943) (lf 8781587015776552484896) (lf 122610110881943) (lf 122610110881943)) (lf 16712130775)) (node (node (lf 981886983952621714) (lf 136355146694762) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 401441) (lf 6494019600652427411464) (lf 401441) (lf 401441)) (lf 69825364451415) (lf 3293467)) (node (node (lf 15235063971) (lf 1080989266974998628) (lf 15235063971) (lf 15235063971)) (node (lf 118760544960648) (lf 7969849200743446724620) (lf 118760544960648) (lf 118760544960648)) (lf 125909316706469) (lf 3342673)))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 1008922876978135124) (lf 125906229502117) (lf 125906229502117)) (node (lf 1053962173398212802) (lf 7305631310497920057364) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 127008828350631)) (node (node (lf 1187975) (lf 16644472843) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 9371981933915436531796) (lf 3288719403) (lf 3288719403)) (node (lf 8855446076609906966672) (lf 6493974574551758274586) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 9372026984762097385646)) (node (node (lf 100615985488019) (lf 1117010365801742364) (lf 100615985488019) (lf 100615985488019)) (node (lf 1107989974220062870) (lf 972865488294707232) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564384981) (lf 8781650069469870669862) (lf 14564384981) (lf 14564384981)) (lf 69826438225983)) (node (node (lf 2214846491) (lf 1117019162968637484) (lf 2214846491) (lf 2214846491)) (node (lf 11953868503918561476612) (lf 6124985642184786214924) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 9371954918371161194702) (lf 3375405))) (node (node (node (lf 13221568645) (lf 3391851) (lf 13221568645) (lf 13221568645)) (node (lf 127005875314855) (lf 1144040761404145766) (lf 127005875314855) (lf 127005875314855)) (node (lf 936861435992506508) (lf 8781505944386189901844) (lf 936861435992506508) (lf 936861435992506508)) (lf 1925227)) (node (node (lf 5435957257) (lf 1053968763756265483) (lf 5435957257) (lf 5435957257)) (node (lf 16040452267) (lf 1117021364810498134) (lf 16040452267) (lf 16040452267)) (node (lf 46734814781461) (lf 7969930273233320935450) (lf 46734814781461) (lf 46734814781461)) (lf 16174940336)) (node (node (lf 188425) (lf 1117021360918183964) (lf 188425) (lf 188425)) (node (lf 1532085) (lf 5903624711100845686792) (lf 1532085) (lf 1532085)) (node (lf 104576584825607806998102042) (lf 8781532989073698357310) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3252619)) (node (node (lf 14966579355) (lf 1144016572014116922) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172895966150788) (lf 7453160222693544607756) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 123710025179297) (lf 3277119))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (node (lf 96768365985928) (lf 9371972912422530613306) (lf 96768365985928) (lf 96768365985928)) (node (lf 14027448519) (lf 7305631311597431685142) (lf 14027448519) (lf 14027448519)) (lf 1957999)) (node (node (lf 1543675923) (lf 1008905283047260188) (lf 1543675923) (lf 1543675923)) (node (lf 797232803100295312) (lf 9372026973210245202010) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232775721031) (lf 7674701306558673305632) (lf 52232775721031) (lf 52232775721031)) (lf 1859795)) (node (node (lf 85232590831888008332066826) (lf 1144016571208810554) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551866527) (lf 7010483398720960593928) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321693) (lf 8781623070961850581072) (lf 6510321693) (lf 6510321693)) (lf 3260687)) (node (node (lf 1008894837821505680) (lf 1053959972629332054) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14564253893) (lf 7969714092754625363980) (lf 14564253893) (lf 14564253893)) (lf 15772475619) (lf 3195211))) (node (node (node (lf 112710479093893) (lf 3408255) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131661) (lf 8265123241897275113548) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716473473078755344) (lf 7674701301061115166742) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 140203907735783)) (node (node (lf 5704491029) (lf 9371783744745506291740) (lf 5704491029) (lf 5704491029)) (node (lf 12550824083) (lf 1117024664419172454) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 1071944679627227168) (lf 118211661586583) (lf 118211661586583)) (lf 17114783927)) (node (node (lf 15944730714125) (lf 1026919682630516780) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 8781442887394336833544) (lf 5033730115) (lf 5033730115)) (lf 123710025195735) (lf 3440925)) (node (node (lf 12013887651) (lf 136355146793066) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 7969930265536739541004) (lf 58829979623499) (lf 58829979623499)) (lf 125909249589412) (lf 3473749))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 548869) (lf 548869)) (node (lf 10773348923200854310916) (lf 954865387798429754) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410416455883) (lf 7674521155976508391444) (lf 120410416455883) (lf 120410416455883)) (lf 61029942616103)) (node (node (lf 918828892453732493) (lf 98966516588572) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1351104630041640972) (lf 9371981929517390020684) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16174948559) (lf 891795196571336726) (lf 16174948559) (lf 16174948559)) (lf 140203773485287)) (node (node (lf 117108525670533) (lf 8855355975473992138780) (lf 117108525670533) (lf 117108525670533)) (node (lf 99517749035156) (lf 666609718516678668) (lf 99517749035156) (lf 99517749035156)) (node (lf 8191327264458147414166) (lf 792723701350400036) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16712122584)) (node (node (lf 10478164982626875768844) (lf 136351657066540) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15235326147) (lf 8781505937789120135176) (lf 15235326147) (lf 15235326147)) (lf 140202833862871) (lf 3162407))) (node (node (node (lf 1089541) (lf 3457381) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 136353804632150) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 7969732111551181389844) (lf 42336231399437) (lf 42336231399437)) (lf 1108016365720846534)) (node (node (lf 1433735) (lf 126456052113510) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 8486484176279750525014) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 7969714100451206758426) (lf 14430150867) (lf 14430150867)) (lf 62129856716849)) (node (node (lf 963857191810515078) (lf 1117012564825030684) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638576050203) (lf 972870985852846122) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272277) (lf 8191210146121038413866) (lf 15101272277) (lf 15101272277)) (lf 140204310388959)) (node (node (lf 4228112411) (lf 112162401321036) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 7305577262904345001996) (lf 117111747289283) (lf 117111747289283)) (lf 9371950412022486253726) (lf 3178801))) (node (node (node (lf 13221666949) (lf 3162479) (lf 13221666949) (lf 13221666949)) (node (lf 8486322021408760414342) (lf 1117004870256787514) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436465227) (lf 7969930269934786052116) (lf 5436465227) (lf 5436465227)) (lf 13355992209000575352874)) (node (node (lf 10805715085) (lf 1008898685977493532) (lf 10805715085) (lf 10805715085)) (node (lf 3288719405) (lf 8486511200076538052698) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400518164) (lf 7010510433512864399392) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1007735)) (node (node (lf 172041) (lf 1035922483570327596) (lf 172041) (lf 172041)) (node (lf 1417373) (lf 6051207670890045292552) (lf 1417373) (lf 1417373)) (node (lf 122060489244874) (lf 8191291221909447508030) (lf 122060489244874) (lf 122060489244874)) (lf 3178761)) (node (node (lf 1318945) (lf 1053954475071193164) (lf 1318945) (lf 1318945)) (node (lf 12027736550504854511622) (lf 7305604284502109274124) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 123709957996704) (lf 3547567))) (node (node (node (lf 106507) (lf 3187075) (lf 106507) (lf 106507)) (node (lf 90068884532267569981440010) (lf 1117024661466382394) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 720658410730946582) (lf 16040714443) (lf 16040714443)) (lf 69826438324327)) (node (node (lf 12013707411) (lf 1144013271868620828) (lf 12013707411) (lf 12013707411)) (node (lf 1080961228892078224) (lf 1117019166458298464) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232641372183) (lf 7969876233336327274528) (lf 52232641372183) (lf 52232641372183)) (lf 958549)) (node (node (lf 120407194820755) (lf 1144031964371599446) (lf 120407194820755) (lf 120407194820755)) (node (lf 1144019321196298398) (lf 720650714149552136) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 53332690034775) (lf 3277079)) (node (node (lf 1335331) (lf 136354073051226) (lf 1335331) (lf 1335331)) (node (lf 14564335813) (lf 7453250294686092181516) (lf 14564335813) (lf 14564335813)) (lf 8634112179769926238370) (lf 3440973)))) (node (node (node (node (lf 548899) (lf 3539291) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 1053944579600760890) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416439491) (lf 7010456383720266088468) (lf 120410416439491) (lf 120410416439491)) (lf 61029808136231)) (node (node (lf 647185) (lf 16644374535) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 1117010369559838804) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353741) (lf 7969930271034297679894) (lf 132506252353741) (lf 132506252353741)) (lf 140203773485231)) (node (node (lf 954848892909928580) (lf 8265096193911231774748) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505322663) (lf 765688910319009804) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 7969849213937586257956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2040024)) (node (node (lf 86322065875085) (lf 8043699245025388494892) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 7969903241739952013320) (lf 14161633475) (lf 14161633475)) (lf 122610245099727) (lf 3309863))) (node (node (node (lf 1409392645) (lf 3424615) (lf 1409392645) (lf 1409392645)) (node (lf 1324114368627269638) (lf 1144034164334379098) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12249052438445024641036) (lf 7674638249566820237332) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 1108016365720617126)) (node (node (lf 1695919) (lf 1035940071326973963) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 8486511197877514797142) (lf 7449600047) (lf 7449600047)) (node (lf 14698602707) (lf 6494019610548032061466) (lf 14698602707) (lf 14698602707)) (lf 1657386792661942320)) (node (node (lf 2214780949) (lf 1117015863359963164) (lf 2214780949) (lf 2214780949)) (node (lf 11585104751532957843482) (lf 5534653800828964536328) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1117015867454570708) (lf 7969903263730184568880) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 140204243271870)) (node (node (lf 6375858207) (lf 123157517598816) (lf 6375858207) (lf 6375858207)) (node (lf 15369609413) (lf 8191020978444014092300) (lf 15369609413) (lf 15369609413)) (lf 53332689952801) (lf 3326257))) (node (node (node (lf 188423) (lf 3309935) (lf 188423) (lf 188423)) (node (lf 92919941079177) (lf 1117010367815008314) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302214727) (lf 6493947550754970746902) (lf 5302214727) (lf 5302214727)) (lf 131407411765419)) (node (node (lf 11879456905) (lf 7527046286976412385308) (lf 11879456905) (lf 11879456905)) (node (lf 11216124826914795126800) (lf 8486529214475047567450) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311307415701) (lf 7010555469509138186272) (lf 119311307415701) (lf 119311307415701)) (lf 1007699)) (node (node (lf 729121) (lf 116560447733844) (lf 729121) (lf 729121)) (node (lf 8523341883) (lf 7453160220494521352200) (lf 8523341883) (lf 8523341883)) (node (lf 999919527894007962) (lf 8781623061066245931070) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326217)) (node (node (lf 53328528777233) (lf 1008922876843917396) (lf 53328528777233) (lf 53328528777233)) (node (lf 14430101703) (lf 6125039685380314759180) (lf 14430101703) (lf 14430101703)) (lf 6913040483) (lf 3162439))) (node (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 837765199746654370) (lf 8265096220299510841420) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1712209) (lf 8191102048734865047574) (lf 1712209) (lf 1712209)) (lf 110621361578709332567638062)) (node (node (lf 14161207443) (lf 981884784794615836) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 9372026976508780085344) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748167) (lf 7969930276531855818784) (lf 119311441748167) (lf 119311441748167)) (lf 7986798679)) (node (node (lf 981871590655615122) (lf 136354744041572) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 516145) (lf 7305658325498614562824) (lf 516145) (lf 516145)) (lf 69825498701911) (lf 3195163)) (node (node (lf 11208532131) (lf 136354475704416) (lf 11208532131) (lf 11208532131)) (node (lf 118761216065732) (lf 792710507210866700) (lf 118761216065732) (lf 118761216065732)) (lf 13134604255219359170596) (lf 3211601)))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 1335429) (lf 1335429)) (node (lf 99517145063557) (lf 1035940076695896140) (lf 99517145063557) (lf 99517145063557)) (node (lf 1053955576194228418) (lf 6272613642368306118676) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 108203214782563297027211302)) (node (node (lf 647199) (lf 126455917625355) (lf 647199) (lf 647199)) (node (lf 11611185293) (lf 1117018066141347924) (lf 11611185293) (lf 11611185293)) (node (lf 15101206673) (lf 1071939182069088278) (lf 15101206673) (lf 15101206673)) (lf 9372026984762366017710)) (node (node (lf 954862087519248516) (lf 1117009266290098204) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1107989974220161190) (lf 765696607303057434) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288983) (lf 8191246172719034187814) (lf 6510288983) (lf 6510288983)) (lf 1007675)) (node (node (lf 10537312397) (lf 1117012565898772524) (lf 10537312397) (lf 10537312397)) (node (lf 55531042021443) (lf 5682263784414951669772) (lf 55531042021443) (lf 55531042021443)) (lf 140202699612319) (lf 3244331))) (node (node (node (lf 9463472261) (lf 3309929) (lf 9463472261) (lf 9463472261)) (node (lf 127004935774371) (lf 1144039661892517988) (lf 127004935774371) (lf 127004935774371)) (node (lf 114912724033677) (lf 7674701299961603538964) (lf 114912724033677) (lf 114912724033677)) (lf 197919140266084)) (node (node (lf 3288473613) (lf 1035951066443415563) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 9371972927815693402198) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 7969849208440028119066) (lf 14698569875) (lf 14698569875)) (lf 16175186096)) (node (node (lf 2214780937) (lf 9371972895929856196636) (lf 2214780937) (lf 2214780937)) (node (lf 105015911276699) (lf 6493884492663606050824) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357961242) (lf 7305793463174249873470) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3187075)) (node (node (lf 14966595743) (lf 139650192015486) (lf 14966595743) (lf 14966595743)) (node (lf 15369543813) (lf 6051207673089068548108) (lf 15369543813) (lf 15369543813)) (lf 12986944728738600452128) (lf 3506491))) (node (node (node (lf 1237127) (lf 3457393) (lf 1237127) (lf 1237127)) (node (lf 96768366002340) (lf 1117015865373229114) (lf 96768366002340) (lf 96768366002340)) (node (lf 7449731143) (lf 6493974572352735019030) (lf 7449731143) (lf 7449731143)) (lf 130857655943338)) (node (node (lf 14027202705) (lf 918833290499686428) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833321) (lf 9371981937213971415130) (lf 132503030833321) (lf 132503030833321)) (node (lf 117112082825364) (lf 8781442900588476366880) (lf 117112082825364) (lf 117112082825364)) (lf 2023651)) (node (node (lf 32437539397651) (lf 16644489384) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015911309471) (lf 7969687068957837836296) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241869853) (lf 7969930299621600002122) (lf 6241869853) (lf 6241869853)) (lf 3162383)) (node (node (lf 123705863954589) (lf 136353670398036) (lf 123705863954589) (lf 123705863954589)) (node (lf 127008023109831) (lf 7231844329804901122060) (lf 127008023109831) (lf 127008023109831)) (lf 15772459235) (lf 3293511))) (node (node (node (lf 112709673787525) (lf 3539325) (lf 112709673787525) (lf 112709673787525)) (node (lf 1053944579064422562) (lf 1117009269511323724) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12396716465226540220432) (lf 792716004769005590) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 140203907735787)) (node (node (lf 1220629) (lf 1144014371380248604) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 1117024664284954724) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415303) (lf 8191327234213792120864) (lf 135804250415303) (lf 135804250415303)) (lf 16712130743)) (node (node (lf 1286173) (lf 136355549347952) (lf 1286173) (lf 1286173)) (node (lf 175926021586976) (lf 7674611221371986198536) (lf 175926021586976) (lf 175926021586976)) (lf 105785658228184424664121374) (lf 3326235)) (node (node (lf 11476983971) (lf 136354744139876) (lf 11476983971) (lf 11476983971)) (node (lf 118761216065672) (lf 855760901994168332) (lf 118761216065672) (lf 118761216065672)) (lf 15369781444) (lf 3375445)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 125906229436549) (lf 1035944474742407252) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679437) (lf 7453205263087864905748) (lf 1679437) (lf 1679437)) (lf 135805726941383)) (node (node (lf 1302673) (lf 139650057429118) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 1117021364676280404) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 7010483408616565243930) (lf 1728595) (lf 1728595)) (lf 9372022478413690945710)) (node (node (lf 118208171532435) (lf 8265123215508996046876) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653868811560468630) (lf 972865488697360416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043093) (lf 7969786166841337839658) (lf 136903762043093) (lf 136903762043093)) (lf 14093884496544902529118)) (node (node (lf 2214846487) (lf 9371981911925203976236) (lf 2214846487) (lf 2214846487)) (node (lf 11953940561512599404548) (lf 6272559594774731063308) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 8265145767599913156766) (lf 3391789))) (node (node (node (lf 10000375941) (lf 3441003) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298467) (lf 136355146809450) (lf 127005875298467) (lf 127005875298467)) (node (lf 114362968260748) (lf 7969876226739257507860) (lf 114362968260748) (lf 114362968260748)) (lf 61030076604459)) (node (node (lf 3288604689) (lf 1080990361923141643) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 1117024663345430614) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400632900) (lf 6272631663363885400096) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 974965)) (node (node (lf 5972877321) (lf 9371999917527620468764) (lf 5972877321) (lf 5972877321)) (node (lf 1532077) (lf 7010429355525432049672) (lf 1532077) (lf 1532077)) (node (lf 122610245066955) (lf 7969885257028256448574) (lf 122610245066955) (lf 122610245066955)) (lf 3293443)) (node (node (lf 12819095703) (lf 954875283268862028) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 7969669056758351577100) (lf 1630279) (lf 1630279)) (lf 123710025113761) (lf 3309887))) (node (node (node (lf 1188959098322862084) (lf 3473779) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1400875) (lf 1117019163908161594) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 7453205264187376533526) (lf 14966989007) (lf 14966989007)) (lf 62129856929895)) (node (node (lf 1812111379) (lf 1026919681556774940) (lf 1812111379) (lf 1812111379)) (node (lf 1080961229026328744) (lf 1144050659424714842) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 52232775720983) (lf 7969849211738563002400) (lf 52232775720983) (lf 52232775720983)) (lf 1859763)) (node (node (lf 85232590957989897410068490) (lf 136353133428812) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551833775) (lf 7231844327605877866504) (lf 140200551833775) (lf 140200551833775)) (node (lf 6241820749) (lf 999913473465630800) (lf 6241820749) (lf 6241820749)) (lf 3293455)) (node (node (lf 123156108132508) (lf 136353804615766) (lf 123156108132508) (lf 123156108132508)) (node (lf 13356277897) (lf 8191075021639542636556) (lf 13356277897) (lf 13356277897)) (lf 15504007363) (lf 3244363))) (node (node (node (lf 112711552966797) (lf 3441023) (lf 112711552966797) (lf 112711552966797)) (node (lf 24741897609229) (lf 1117012568046256204) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448525) (lf 7969849206241004863510) (lf 14027448525) (lf 14027448525)) (lf 132507192058063)) (node (node (lf 46731190509573) (lf 7822338307344378200092) (lf 46731190509573) (lf 46731190509573)) (node (lf 12148170917) (lf 1144050660230021222) (lf 12148170917) (lf 12148170917)) (node (lf 122609976533143) (lf 7010510435711887654948) (lf 122609976533143) (lf 122609976533143)) (lf 16577781975)) (node (node (lf 18143888187405) (lf 1053941280394788908) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 7231979435594699227144) (lf 5033746499) (lf 5033746499)) (lf 123710025195727) (lf 3490077)) (node (node (lf 15235113123) (lf 1144042960293183594) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 8781587004781436207116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15369535652) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p33497 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x218436a473b90be1b52008c73b002139fe0288e7e9d63031401b8e109c931c5472447238e221c8a032c05500c9147e37a851e84870164121424b80b2092a123c059048d091602c824484930164124412580ae0492095c057025504b602b812c8253015c094412780ae049a6b4c0591ad138261618e329bf7015c704478b80d20c9c15581ed0f151e862f180248f2f21643d0478b84ce1e5c431878b00a237ea757c05703660492756c5251d571bd43834d978b7e365a1ecc05b07b13aa6257854c8f7f19dc399478f902a1efa3bac7750f1d1eee15581a7064e37ec1a9878b10c61eea3f1c7c10fc536d601d8db49d4f122c21c476d90ce1db239fc0110e7e1e3a752c02107793a8e2d68a309d4306cc0584e9f83de088274ec3d30a151e5615982e48ebb1e54133423180a208c204dc75d01353a6e06b8e9988ba02c274bc0d71d2b117c05847518ea201d2749c46b01613a4624a85ca9d1f033c0584e8d8d4e11da745c4950d793a263e787469d0f1dbc3e84e858196021a741c0cb01013a061bf8e5a8fa71f4c04d4e7f854a37ea73ec56310b539ee06b8e788fbb21a43ee4e79856202c23abc04d01361d5c433874700be00141154e7785b202c273ac043010539ce38e857a9ce30c341b64e6f80b20acc0584e6d891e1af2735c041011139a624680b09ccf00a403a4e27888e013471347ed81361d5c43387ed08ed399615e82768ec31d8404d4e638e3a0d4a730ce5d087d397e02180809cbb0e0c20e4e5b8c7e100a72cc5af1b151cf6026873c9caf1d5c04d4dff81361d5c433874700bd08ae6ff822a90bb21bc42e86d49c1b16bc23d47d38fa608ba3dec84d0f791ce6008809b1c1a1ce23cdc8150f3539560df83169ca70adc34f4e5180ae070427a81268f9b218c3e647d98f821f623bac8150ee91d463a8809a8eb31d6404d4d8b813611ec6c587569c9f0adc35a4e4d81920b72725c09f05b9098e19382629c93154425285670a6d37ce02c8df29c8f06ec7054e4580d6098a721c1bb063d390615982dc9c7f21f43d9c86f0f651d563fa87c10ea938f606482931c351d063a087f49c7707dc15c82768e7f205439f4e21813e02947104df3856637ca404c86f101138e63b287968ebf1d7c04d4805900a207c44147f990de1fe271bc239062d1c8e376856f0e4537de0638df680cb03340324e35932e15d44ca4e3388c202c23a1c0c50e851e5604d8e0d0f291e4e43387929c6307b430782309c3b218c3c5474b90c61d2a6bfc04f0136387408d47b190f61ec22e0c0d50b82078a3d4c7950f520b3a3a9c8690ea51e9e3d382ce90b71b5438c8d7f10b538be39188798e3235fc43c4e299ade208270dc0410101386643487948fa7386c3c5478780a238a23a8c75710ce1d423a1c03701011d0604d87430ec11cde3c3878f0e6e1d043a387d71c311d6e3ad809a8e7b026c3ab875b0e6e1cf43a387d31c33386402f4e2d90c61f4a715c78f102a1f5a714c1ed0455389e1bf83c29c4b0dfc27383c88f5321a43d44e23836a0da2710c03900c9387e22d80b08ecb218c3b24e1d8eca386e431875a8f5b1d043d64e19800e0f0a6fbc1931bed1d8e43387628ee721343b94e1783760da270ac2bb06d1381e70387869c27219c3c34e1180aa01923b7c8690edd37b604f8dec8f9f219c3e74e0f81361dbc706c8690eb1382e15a83689c13038c09247678ece21343c64e0790ce1d1a702c7410f1d380e15f831a9c0321f441ec86f107937fe3c7809b0e821d7a6fec2bb04e537ee0f682289bf303ac0ba47a781361e9c43387569bef00fc0404df580b20afc6f9c1ef048537c602c82bf03de09126f7c88110af1ab43a2c74510ad37b605083689bd711bc21c436788d2169a1b2c36701560d926f4c4610d3d379e33e872e8e170eb4268451f8a3e1c2a6f2c1f903f61b8a6f1c52b0e0d37862ae81cd0b69377e03c84429bbb05640c04ddb83860da405785a49ba71c642db8dd310d937662928dd78dee1c326eac1f30049374e437881a9ba31c443914dcf88de1ad26e6c4930d751df63be87fb90ca1fea403c80710f61de26e5c6f30e113726406881f0f6d1fde3fb8dc790f6201a6e2c0d305b9370e3718dc1803e00842f34dbf83fe0af41384dbd857609ba6ddc2b904e136e62068438851b07c4146826e9b6f13fc27d80f49b6b0154067825300c914361c4850c9b67118c1c4841c9b63038c0864daf95062a2c3198a849b5b0b3c3c388670f4d077605180ad03b936ae3ea8da9909a1d9a6d3c0a9004917ce37285f31b4b1c64412886510e107ce0f981f50dc5368e232841c9b4303340d981da9b3f1ad435e82b71b3b11b40584d9b81d212e26ccc6d70dba14226cbc45f036e167a6cac6f30e190796071810e83bf079404f81de9b2714b43874d918de21c2a6c7c0d305c536363e78d8b90ce1fb2286c4630829141e28686d90a0d362610c85fe8b430f6c283459d8b4202b42ce45a3836e16fc22f85a29b0f116c20a4d85843e08440124d838aaa1c541fe85351b031c644038d7f90f621aa6bec2bd04e535ee0fb826e904721bc4114d798e321e8442c88729aef1b8436c81b903760c626bac7150aaa0ff429d4d738aa214da6b8c485092e02c26b7c87b10f135b625584ad004935ae16586b09ad307dc15c824a9acf154438a8567094a14d26b2c2cb0505) (ReplayFast.packedGroup 6 0x14f2323cf41117a22fc3db88b700d201b403587310e5a0d2c32e82c30c8e1a6442284610f8a1ee42e3832f038e22b41bb82cb067e224a5dec2c30d312c5e197834b1ebd2c3e3db88b700da019c0358f53116a160458788b10dce3d744578b170a96151c789849f0db21b7425b87310e5a0b0c0dd865d1e9222f434c864708c220fc2e385c30ff61444260812701fa04cc444818b17793d261a587b7116e196419988ad0e2e3d2258bcf5d115e2c3c45886e70f6e22dc2c08f611e821cc4396834b0c9e3d24034806b0e2e2c5a7a4c06900da019c43887190efe1fac3dc842d1e9211bc44485c7038e060a58bcf57162d3d867b184671ec13d763db88b70b023d747b1cf410e593d763db88b70b023d742a3840d080e3d8634c82c31ebf3d043984f5d8f6e22dc2c086d90e621cb41618f5d081a101c34c4f5d8f6e22dc2c086d90e621cb4161865d093e2c3c458888500da01ac2a58f5b117a1a643238461107e170c3fd8511097e0e5421c4f5b8db21cc40dd872d05861a34058833509223c440ec85c6961f3d045874f59908221827abc33511593d5629385c2961f1edc45b8581095215242a3806900ce01ac398872d069606ec16184670d32192c32786e3066e03c4456816d0e2e0cbc0c887b9161e1c627a9c7b7116e01a40368f350a7214ec4588565093e129445986fb0a3614142e18f5187b613423dbc7b70aba3d323dbc7b7115a0cf444b4f4f8bae17e23dbc06900d63d3c3628331112e1edc1a2877f1e8622227a7c7170e321e047a18f4d91123d2e1a288969e9301a40358341065e22b27a3cdcf08593d1633b86b49e8701a40338f3e9e831bc44604f3f83a2060a79ec45f093602c279cc06d00d6197433b8f389e7717443244f398c8e22f279bc4670d313cd6251853a9e671bec39a4f3180a21f5c7168e050eb600241184831818e02c239dc61510621cea797c32706a53cb620c841d0706110a790c37f1d130f0c5bece8900bd2de67908b79055e2df2795c1b701aa3a52794c04f09ce21646d5811a9e4f00b4792c0bb00bd3c8e2ee86529e430a8c1508b869e3f118434c4f1d81d63aba2c7c58f1e3712bc2a34f19837203ac0b64f1781e20bbc0b64f158dc607cc01285d904493c4e257857d0a8d062607281b1031205b2788c16d02e203cc2a347a984f607ac3d442098fa21e141044e2b9c5639fa787c1b303c53c3629085c29e17137c08d47a18bca1e82784c6190c3e1b8a783c5e70dc53226644844b19153c1615a82e29e071bf43964f018a42161c2e14eff81a6076a77ec43901093bee1c6838b0dc53be63ec83c08ebb01ac15383270eb93bde70382309deb1a0c3964ef38dae1c22778ce2b04593bbe23483d897f711345fd4eed80ae06fc0584eeb8df6161c3984ee983820492773c68d0e593b962eb85f69dc70d1c16e4ee18cee195a76fc34106d13a8602b8ea09dbb070c1b14edb856a070c74b4d9d8386367276cc69d0d36177432c4ed78a3a129c3854ed58cf202c2769c4db024d3b4601d80649d9f038c0964e09837e015c7044ecd8462003c1e14ec388da3b0a765c29f0c0e1a943364d9d85863672715ce2b078d3b0e3958ec29d9307cc1104dad853e181c3528dad04613b1e11886378f2220e431b4ec589ce046a761c2c30d393ade75b83629d830e041ec4ebf8e56169a75ec1f304493aee30588750f0d3ae61b283630df63ade161872c9d6b0dec1e14eb388ba0f6274dc6fb0e593a063e287189ce70b0c7494e6789161af23d4c29d0f52099272dce1d0fe106560ca80809caf36942f84e31870e0e143714e2f832a010406382970101389637d85870e5935ce06680391c2121ee3f58870863b049c3818316862b0c5436d831c90ef08bc43ace2b078521ce3a5805e8ea3019c3a8422b80a208aa3e9c0510fa521be3888e2e8e6f014c39b47bb80a21eea131c06b04c521b62258e0c90d301b472d486780da3a02432c4591ce5218e0298e3090b31144712485180b63a6a427c0671ccd017e026805e8c8f1c4c32346498e261922322c7130c89190e38986428a7b1c5429e45398e2a14e229ac7150a6917c637285f084530144114407580ce01d2132c06b04c90576034815c82bf01a40af43c580a60f121e1c0530785100603684008783014c1e043c980a60f221e3c053078d08b6028822c845f0144117411b809e046a1ffc06d07fd01ce033807289871b9c26144c78dce131a262c6e70989130637384c084cf01ac133440380da100a38fc7110e3d0cae38b832a8a771c5429d45378e2a14da426c7151ae50cc638b8330865f1c5c197432d8e2e0cb225fc6e7097d1c8638887208e4b1c4439245ed8dca17b22f7c6e50bdd20be432882e90072194401482590ca2092423c86f10d91e7e437879e8ef721bc3bd401190c6004241ac8631069207e4338e568fb7219c42347c790ce1f6a3e2c7c70f891ee63e387b88f4b1f1c3d247818f8e1e0240ec81f1039203640f880c8fff207c3ff47eb903e1faa3bfc81f0efd210642c88409063216441847e990b21fa2413c859104d20ee43d883a905b21ec41647c18f82214241cc7c11071205e3e088168feb1f043fa4815902a213a41bc815106d204642688108f9721a43e5478590d21e1238cc8770e3121c643a871890db21b438c486b90d61c62430c8730e31217e43887188dab)) (q (ReplayFast.packedGroup 6 0x2c2403c80703053fde0388ff6a02b19f4809c6f90e594046253900f8e061b8a759c3f51d660fe2806c52b0e15402e2e885eca01306d47c244bd8da212f42f848898ab22222803c40d088140162ea85f68fd31fac414443180e221843f48430a0071c0c2824f7d8ba23df43215001804a35b4269810303b53ffe2a8856b0a693ff632f85d30c853fee03c843e9ff30e941db80249fef061c3be84c49d4b00547524ff58086022277bcef700bd379e37c8de690b7173c372885a9fe70dfc39c4ff19f1216d2383c52d0e0d148e2918eaa9fdf12242e54fed9ade1c8236ac6d51fd71ffc25f4fe987fa359a74ec6ff1d393f9e28d8f5a9fcb114c33888150ebd3f8e2e885ee9fc3128c2604fdf894214542604fdd8ba209841fe86489fb721843a286aa9fb3215c4304fd790c2209c2f64fd590821912790c44f1e413f4e1308f599eb219127e2c8790e410cae38b832a978b3f145e24fd1987205f45fa4fc59f8a306c0be8bd4978b2f1464f4fcf8f720cb27e6c5870b893f2e2b585369f9332dc66f817b17e93f1e73b84be981f19dc35d46cd9046211c36685ee978b303c0bf8bc49f8b05e40bd8ba29f8705f45ee4fc1857207dc1224fbf856607bc12682449f7b1c44333884710fa3ea2195c26110d61ec419541fd83fa07fc3714fbb9012206c2da4fb980d60a743af4f7b9ef60d1c0414fb78b4a027c24e4fb58b7a16927d9c0d709393ec630783c69f5f0a1420e4fad855606bc3ad45798b5615e27d5c1bb067205b27d4c6eb0e413e9e0698fa5836a02c27d1c0d31f4306dc0584f9f85620a2c7cec1f104dd3e6e01088c11ada043a7ccc3cb00493e4602b8f90976b12bc5da4f978ba217c27cac42308422e927c9cbad027e2e527c8c05b0a0d2ffe235872c97f703540638baa96fb11245be83c697f32fec5ff845317f13e3e31f87a880e7108c0394bfb888e2fea7c6c62304953e2e15a83629f1320744384f878c7e19ba7c2c2bb01613da632a8db281bb03740708b969e97012401248c38b0e0d92460c5df117b1c0437148bb853a07ac13d8264916f115c30283c2916b06e4075812c85cf06ec19c82bb06c50b7e17380a105bd22c62e785ee915f128428984c09113128444448978b6a224e40e88829113144c39184c10ff621fa2a2c6f70e110a162578548822f03940b64111822e0054088421d8cc21c820c2c21d1086151410e8843108a1e0403480671e962224449818501ee1fac420828511861c447c288610dce22c22a2c8930a89087610e87eb0efe224c7a5888900d201b40338183038e22d444b88b70b9611bc244842d115d225e3bf8896916b224c10e85458efe019c7a5888900d2061445a8545116d22d67a58889118214a407e88b0912f3d2c7b447a3875a136210ec893050a230c38888710f4601b403586c1043a22f2449cf4b111223042b085630aba155c45888af116e22d42948f82843b019c03586e51176225c2eb85f90406087414388929f0b01b403384d9072a0eb421788ae9f0712a43854f81895213427bfc6d90e0d3df62f68825107d1ac643087450d613dee06580849ef31b5c2fc4f778aa216d27bac4a909a53dce2068f1290f721ec2174f718ade1c8c1b885b49edf0eb426b4f6d8a4e134a7b5c4a909ad3da62a288889ecf0ecc26b4f6584320c1a7b1c7030a1d3d8638183189ebf0ecc26ac4a709a93d7643088410c913d6e25384d29eaf0bb41834f53881a15327a1c52709a13d061dc85fc9e7b15942a44f39898239de3ff887097cf175c329432f869e0cba5e5c40d0a8d2ed60b28548962f0ecc2fb48bd8c9222f2587c3af088522fe3c08718915b1f2c3f74885872a17b23dbc10709ad191e2ed85d9004915162ae8f428a7b12a42a34285850a22fc29e880b0f2e019c0358f570686225a142c54505090b6624786b485a30b4473b42858c8e3d04397834b0f6e22dc2c5858d0a7a202c40787b90f2e2214034806700d60cbc456835b1e7a02c435d82d9058a0a1444946479ec6151629e880b10823ce229ec7b7116e2214034806d0a7a191c587849f0db21cb434286830cee22f42a288b50a7635d42ab88af1112123c459c7b50b8d151632387b7116e14f458786d90e5a19dc34186850e622214034806d00ce01ac25a84af096e0f6445985450a96105c24785c7036a20c45e58bc709ce049c5da4545896e1b6439686830d0a1cc42a281bb1e9a02c40b6849b0672171c4188be6961f01a40368b0f11623cd458b88b49e6b154c79a4b17962e222432387b7116e14f4442854902c23d8c7a6c6850d0602c43da849b0b8d2c5e32387b7116e125458b4f498d0a02c258bc7b7116e14f42e381c71ebe0d2c3db88b70a7a2c3c45885611ea622d42a4806900ce01ac0c183350ef222b43d8832e961f1edc45b853d162e2c3c2e14b17962e222432387b7116e14f47a0872d0d061a1439888850936123c05888af0376158c2a48f5311692c5e32387b7116e14f47a0872d0d061a1444287b50b8a2c3e29488c08f6b07640eb80b08c8f1edc45b853d110a01a40358b0f0c8e3d2445a8f4d115e157c2b188b1111212a42a48165115a2c5c58788850f6e22dc29e8647117e3d2445a8f4d115e158c44487b50f2e019c03583471eaf224c16582849e9b10342a58f5b0a8d3d262ab8f4c8a7b01a403685650b02161c45a88b3094a) (ReplayFast.packedGroup 6 0x43044f351098e261744883cda50bdd441616186baa03f1c4c2e8901ea2071bec37151018dda15d443750ff883a116c2215087804a04348434aa58ade2a923dbc3bb0f6d43f637289f6831306242e24dc99b9203947b74dc9875a043426b43319b920cc287dc0ad024943e64208f3a8153007405450f78962009287ac23d0c5502a6054841ca1e70e4420e508386b2420a878c6ff0a09420e37e87349ebb1314361c7ff10511b067ae86c10d861924405853a9ebb21ac7ae8dc7210543be1c883830bed3cd60ac8f34a1db120c875c4670d6943a637f8626a1cf1b7436b8504a1cb0ebc80250e3875e17fa870c2150bf1437e2b38ff0a1bb148428250dba05e107286cc8bf030d435e3ff84c4a1ab173c3198fd6a1a708542ff50d19cee13126c0cd811ffd433e2e98f5ca19b1bac331871e8de71bcc3134fff89463ffa865cd9b0dc5432625986e2a18f1bc477a47f789463cd43fb84be955f15d455750c581c60c6a861c4b302423d8a860c56b03a23fc285fc0c30fd942f62458442a177123c7964e819d020dda526c34f149942e61a78a5aa16f1c8c44987368a5b122429685c2a16b35bc85550b39082220439050b189160ebc1f950af8912171a856c6e713ad42ae3318fa8a15306c40ed50a7836202c2852c3af0bf93d763898f5ca14707446b150a18dca425284fc3e10c5542763788730a13707440c05099891a425e1d88442a12b1c4c2e88f5ca1270af434d50918e221c4c4ff4ff78ac23fda218c563086121ce01588728ebb069c3ae508f817a4182309c6eb0c250e761be839c9f5b01447d64fb788be3eda2bcc44b0af12df605e8b7c9e5306b47944f2f854e3cba787c0d31e1d411e1599046a06706a48194f0b835a3c2a7d8c4571f613e9e15a8fa69f6b06dc7da4263854e098a436c0c110d9219e227886690cb06bc43248638552218a42cc05310b1357e0de8d5ea11b06cc0934f518df63d42738c1bf1ce1422e31988b09f1b0b047c648af8ab222ba427c0b5109d15060de85409aab0aec6aa4dbf8c9a36fa6bdc2b91af5422620c84170952421e1c184d6a10b183c82150838da214ea0b2c1650a95420623682bd016141fe38c8781030541f60b2905ca0f70bd418b50798a3a134283bc2b3049106560638194848f07bc1234113822608b283ac6df0c5941ce162825aa0e31b8418d4df3849a37ca837c467057a193c34c50438226410a836c1e9045141ae2c882849fa30e647cb4fc39fa232da3a0c7411f86329a834c8a716a204cc5a050678dde1bb457f4b3b82922cea149c0c905260b8a832c7010baa189a831ca9b07322a121b3c4fb06cd15060798540a0c316c423d505f83d20aac11441e58072079282ec4a90a91416e0de81169bbb155c6ee50598dc638c482bc5e1004936ee0fb8dbaa0ab0aac3e95053806a17ac1cf4f0386d23c0c1b150518bc6102c3294ee381a63b8c0ed504d8c56189c18986ff02591a5e0f7824a8d2b1a540578696a0770a8406186a91b153f865a0813d18113ee628a851715293e26307903a9d1307a48224d639f1216e26afc54302dd3556199828c9aa739143cd8fb89aa312e4371474182fe05e45e444798e8211e2309c6630c25004e00d801306860d1c0864d1d83da08aa3c3c2a50f0d345e2a98fe098df17542fc4c558dba1b5c285462f8b9e17b2315c62f0dae18aa5ecc19f17292f1e5e38ca102fa2f625e3c17f02f22f1a5b8c40d0ca51bd637c9050813b345c29286f5027a0272445d04f20a91fe63fc881b0e6f15642da4113801e0014744409d91161bd405e80a5013a078c68b80a900b6016402b811318ca319c62e8c550b4a11243058737045e0ab41558c690e563162089c0a5013a078c08946f5814a02740f1805516e21bd45b24b71814a02740f18d170227006c00990530a5631bc0898b708deb1bd43844b7180ae01545b84d1b8aa221ba68cc4a1097d345e445846f00b601541fb4c6f8dee413237ac0a9014a1bd4637488b91161c3a637c6f10b492d160a08b4496e3229c5b88145180704e459d4b7180ae229c02a8b3d968a04cc59e48a78296051c09e8c02911731bc052904f015214942d28b7100b6016402a90551b96229c68c8d510d66096c4454c6f814a413c05485250b4a345c82a8dcb114d2dc602c805700aa2dc409e8c6e9a2f02a4053805b00b2180434e8d511a36345c3028d1c9aa335446a986071aa93546305860f1ac5346602d80591abe35443058d18a0ab029c052805900ae0c5437b831b05ea0da2829c1d51149414602d80590cfa18ba827c6f10e11413602c805705da0c6a825c05b00b241262ea862c91171c2437b888a841307a4104504784a2384400b8242a08b0a7c11550438e6e08c2820c6dd0dc2080281fc277067e09c281ec1e920770ab41184873816a1144299837d084e0ffc43987dea073134408947cd90e61fc21cec44708420ffc1ce87cd0fbd39c615f8e70a06f0e0c20a50358dfa1cba2a0c54102e940ce299815e9cc706bc1578e62a0630694070811a8317031c0c58080a05f12c4816c3910dc540ae04e8383008e0092814c5430a19409e1528230a04b03bc27e812ca047063c08b502188ce192c1c884169ea3161c28d85c3094e3d44282501f90c22104321480b9082202a80ec07b20373cb421f501991be03f44e84895910e03f444a501780ae))) (q (q (ReplayFast.packedGroup 6 0x27042b188dc90f7156c2ae88d68de712a4024842b808a135a1adc87b13aa10ac80c887b13660d0446c842b139a155c4e886e51b660fec83f841d07220d6c88686f286b721ec4f183410856273446c855720fe274437283fb13a6273c898835a939f1b941fd911f13b1243e33389cb1c023ea2486c90d0aa2155c487490d9522157448649c585ea0cea4d9c87b13ad24b64e58e01217521ee496887b222e26ca492c553124924b621588e1125920a68058feb1051270e25184a1155526fe2e381c706ed24b6496842b203124b643d842b125a0d04378872d0cba24fc80a86e707f626fa1adc41d070602a4399835b06ba02c424986bb0192110a49fc561225924b621589f713fe1b9c1fd892d221a10ac43d89e313fe02a41fd873306b60d740588493139d24b687689e2924b0e643fb487b885621ec470c9c3067e271243dc42b11c221ec1fd893f06821c444ee86e7125a3604492493f868224fa4eec5530ab22b22490c3991f8d238643d842b067e40644ee83fb06822384490512d8aa6156448f49218e261b9c4948937124215646c049c388b6270a877c2d71d1542ee33386eb0e3d3c362518fc694fb08f489649ff8aa615644f049e58aa6157c2ac8a7c90f710ac80c887a93bb41fc4e289c3891e106243dc9c308560cfc43d49c5a0fe271420c487b8ac21b9c1fd89e5212227fc43d84a310d6371c7ff853513da15d42478f0d13b9061e0388186938b171c83f841d138a42ea4f1c42b13c5271600c819493871584373842b07f6270c4e289e2a1bb1b6c36f862693c741fc20c49c38e261584373842b07f6270c42f886b0ff6371c4f19019a1de41fc20e49e38ac205dc4f189f909463ffc4f5848f0b86144480c84c093871c4c2b086e71b660fec20d838f21de21ac4f189f91386371c41d84a31b063ffc4e5857513d627c44ed86ff21b944862738baea18f125435c5047819e411a84ec6f1213a431c396841720420e3c2a483370dc521ee2b0909110f5239e41b87d68fcf4484414452d8ade1c7a216c6d90e6110ae21587e7085910ae215816b067e239c29648878ab223c2296c42b085a0d0429688e3227e19741a08407110e237c37383fb203e156446e848f0b8e239484e8fa70d7914b6216852d085544fe399872d0db20cd42a4452da22e26cc2b086e7202a0fec29686f10e5a44c632e89bfa03e26fa296c3fb0a59273e37389f70fd6407a296c5610dce27144fb442d8a5a10b4898452d885605ac19f88e7085a10ac4e7852d13ad273e21683fb13b244fc38889d513a2273c372855d03a2407c32e866713a6365435a851108de358a89fc9d7085b0cfc215842d02d6239a727ce4f0d79394e35a8e530d7944f60ea8d6291cf0d04473513985ea42de380831aa16315bc85b48e7875e122c22185f70e861b7c858805b11cd3c56257900291cf0ebc22185f70bfe1b7436b80411e2910b6216842b11ce0d0489c513b8156076a89cc52d11c93f1e3738fc691cf10b4473834111c5239e21683fb22720d041fd88e18dce239447388dd0ab2407c3338dcb11c144e61a087130dce24a449a89370ab2218442089cb1b9624ca216c42d085544d60378186a253123c2e3442d885a271e4d9854513f910b61fd842d138d426624785c2938f271c4d8509585b60b4c058442da12210b27a3c7010e1110b61fd842d138f158437389c5a03e19744bfc48b0d6910b62b086e707f627e44308841139627c438089c480ef01dc84c442b885a373c21587e7a22e26a2215c7e70dce0d041fd88d711c6237c2af842a8fcf10b419f87e68fd310bc3f485f08fd7197435a47e787f61fac2b089c712fe27cc1cc8071085e1f9c3fd89fd1b223ab42888d1913b91fae1fd85610dce40543f59129137f1c4c4f889f70ba6218437888410e5a197432147eb9392270c378910d0e5910b61a0842d0fd6236421687eb0ac626fa3f5c3410abe158446b442d868210b446c842d13aa373c216833f07f61c4c4bd89bf13a201c4372901f10e219743f58f46885b0d0419f842d0dce444c1fd909111ce2334471909521de105c22d8467226a44dc470509591c642441fd88d711be0e64373887110be42543f58825085e09fc7e8442d867e10b489c502d871e40b289cc3fb2122373c43d513790c221044e5513598de18ac35c90651be544a6373842b873210aa216c42d1b9f43bc89449cb8ba6199c321442b8e2621c480f87eb0cba10aa4e2c70913ed10b619f871307f610b438986e710e2407c3f5865d138a0e64215cdcf085527164e589c91b962712899c0d705b943ae24a86b492fb3804321442d8dce0fec4e1897d00e21c6443887810fd610b4237913302a615241c790eb082d44ce79f818313d6071c2e3513186822362897c8251fa144b6380907aa2571c640388781030d35e66bc828690f71b9c43d5129882e41fe22d90ea90f725fc4f989c7073201c443d490192fe271c038907e91ff240489488ff0ab6243a894c55d0ac629ba480c55f0ab215844805127922e158c53b512588b6170a891c2c506ed44863ff84c6938b270c4e2911f8cce407a88ec3910bcd446e0a98284a2333fe42fb416b896e05ac2a4511786b21bf439847f98ade1fe44574e779cee131a88ac56f1fe1444e1c48463082d44464fb90a113f9443e1f7803d07ed443632e901ea2171bac57950c191ca) (ReplayFast.packedGroup 6 0xd3c196520ba3a2403a8d4c163235148261588272a01f12bc80751ff815e47fa903c2b1056e1952902c2b104dd480e0dc81269c9702ac72552019bda0ad416e51ff81460b720f8c1f104e93f867f0814702662d428fec1b901d604928fdc3830049099631f8264a3f30e3c20a51f786360c5c0df8126a3eb47bc8a8d1d922a146668dd8dd0a317027c8c55067a0ce46628f9c2bf048941e683c854ca3e30b0c34f51dba3b626925f3c5d717ce19640f891d6a3df0bb4807431d863a0c528f6d0ed0a9905860b08548a3d70d3c52351e99dda0c6a8f3c70123a21b8a8f2c83b0c89478e1a78a4aa3c30c6c8efc0ef0dc547761a78fbc93fb26ec13089fca3b72c0c1308a6aa3b31c0c86451d78cb219ec13751d585e20bcc01251d185ee47428e9c0a101461a7a8e8c2f90049473e1608244a39b0b0412551cb8d9212fa8e4c56f1555471e531866714bd471638184b305f21b8a8e1cd6d004a040c26951c18e4a3ea456a856b15cd46fe8018703237b1b8418b4a09869e28228ddc6eb147546e61b7837119a546de38286e2a36b0d3c50851b382463d8a8d8c0e701d21b8a8d7c2f9062d46b60f6875ca3570d3c85551a9896e15228d3c4b5082d3cb6796843ea34b2a8428a8abe9e5b3cb42028da283273e0c0c951a38946154c8a051a18dfe18a28cfc9930a2a26528cec50b1dd2141221dc5751b05064e1d684890e16136425585cb0b86064c6d1843aa3371b6426851998dd62ae28cbc0a1013e0daa8cac3d30a420fd28c9c587202946462908feea31f15f45da5141a28221aa8c6c6ed144d462e05185a68e0f1bdc383487990f242aa8c4d1890aa6155453b51899526157c53f4f4d9e9a1cb28a3c4a3094a2a3a6bac6330cbe4422240c491090202c2405c80b1ae93c368a38f0ca30f190c4058538a30b1aa43d349ed8e2615544f651838dfe1b8c82bc5df20ad3a9e1d68ea6900b178411b862c89d3201427451818a3a3d6a8bfc20b042e00928bec701047a177c1e6862ca2f70f4c1f75179896223023aac75508e9457e8af8d64a2ef19f480a86b71db61ad28bac5990e594426372884710d6442442a883b0d5a09ec8b24d53853a354a8b9c0c30d4e0a8c3d351718cfa25fa897c6e50e2644ba7f6c2db09321ae2429cfed10a545be2e685f0a2db0f4c315516b904a422a7ddc56510dd225e44b8dd09acf154428b8fbb1acd45a60228e9ea2cf0f4c87a4aa98ad615bc55450b3a16645962e88644a2bf457c7f151638dd621ba8b0c7131b4a402a8afc7a5105545768ab83ee9fab21842e88fd49cd3119c816841c88ff11fc7344e9380b63a4a897d12f10bd456e6e38820a2b31af46da83f2a2af3bec1ec51558dca4422414c3991051454e05185a4a2a312c46c2513d8dce44f28a7c4b1220545361fd8deaa29712c41e58392a27b146489e51498a5e3aca8a3c4650831451610c85faa28712c43714fd985963f628a0cdc70a6d44fe2b790cca2630ff47fe512d85961ab288fc3951f8d44461db85faa21b0ebc21c50ff908e21f438f50fb8e221c4c58150ed88ca105a860c683090e1ad284ec3d307ed426e2ea85faa12315943984a6d8e020f4c31649e593ca29b2548c565202929be251884c8fef0ff43fb4a6d94de156c2a88a6c94df29bc2aa8a90917b175445e4fcb89463f2a843c21b0bfd41fe2ac8553159941f622f8407087141e623285a48fef154c3fb50598aa22a4a80cc493087d40362e9865f0c893fae316862704761a6a6a5c5171329351e051859e8b5b16b46a385b119c116b62d685ab19b90bf666f8d450b5e352a17dc2fb05fa0092786cdb3083243ec2874dcf8e2a1c4c56c4dc9a1fe11024f9c21b0bf527b64358dc71ae927461c184169203129c83c48e38e0208f42ea862890f70ecc80245258a4a36523fcc7151e190d6e28987f88307110c3a183f282d71be482c41698ade3782054c37110dd00761ad80a906b6060c254854902d205ac83e89d10039060e1ad8dc9067e12a47f5909d0a92054c83e81831b9e238c4f6887b13e642440e886e512013fae6e489ff06b537260c189fc9b03157484d4aa58ad62a92054c0a9068241fc20e8023004200641c7908683070d6c0c18ac98a561c3a4ffc4a92019238615986b68307060c47089fe955b2ab42aa855115012ab6566855b14fd27fe0c1871307f6279c4f7855113fe406487e89f710d6407c6e3865d1ace1cb437d89de93ff27bc0c187130682279c501856b0aa236cc1fd901921fa430443585111b8e359c29a89b513be127c80149e38bc21b8a4f0c021003204324eec03f019202024eac5750ad62aca4e7c9cf159a155c49749cf8aa2157449348dd939e23742ab89e0939f15442ae88da93670bd480848d78aea2ab2106c5db041a17e20c1c35b030612a483e89cf0a91060e6e78182841f176c10785f883070d6c83e833f095205ac2a4816902a61c4c1fd90fd1302235c4e889b30305274624789d10b8d060e47289f721fa1c4c4f7885f10e244440e888250efe06040c180f704fe135c1ca8f9691af23940a9801d11ae27244f7807110e21dfc79f49d38dfe1b8a4e8c1db01a61af24e7c3ad1b92122c26b89c1807e110a00ec9c1082e008c00e8019210d2706051845b03b6171a4d9c9ef0aba239246cc8d71212156c49748d78ac61574540483f907e20bc30a487b90f6)) (q (ReplayFast.packedGroup 6 0x18fc200c7ef0fba1002944c42125114c661568756a62f0c6498ac1bb01e93e1e1548f86a4eb19d493a48c783aa072c4634c0381e205b259ed2070cf61ada453c8a718062cf2539c5610ac629ca989c4a713a54c461d985fe982b1c4c6b145b988e216e23a0c74118294c3e2938e90a3cb0ecc480501f8cfa43aa7f9c6e5203d327613090ce98330d3c7e2479d850609848f2879c982308f412d4bd38a4e1c2a5e7c1cb178f30645e9817d19392e2e2278ff282af05540ab873896d7182c5c54b3782fa2f3a59acbc718212cce59a8b6b166609ec59b4b6b84fa09fc5b550a38aba428a83ac6db20e93a1e5cd85eb17492dd6253851b0a152da671683c290b321647439032966b2cd45b4828116e94b5637c85dd25a94c36257854ea617122c1d784430bfe38f473349e38df2278a984c021096a34362a68d0d0a8d4c1e48b8559125d101e203857f0a8d3a6e2c88e9aa60b157442353038732402a980c2c30ca94bfe290857d0b854bf60da8f609ceb0b5c73347c98f9e1f2221bc4371ce94bee1258254a5f3173c7eb52f78b323bd297ac125003e092a979c6850d6d4bc6169823904b54bbe91c86b4a5db126435e518787fa15548c352eb8a3a1422974c5dd25cf1a1c32a52e58386167a8afc26122bd4b8e1b08126a5c30e3c29f841ca5bf46c401252dd862e0c6c0df91e12022049a96dc35914f94b6625484d325af153482dd05b0a8d4b563438626a5a700fc0444f5b81ee3d6a1dcc3b909a148c69188024a47311b491c52d18df6166c39852cf88da119479152cd8df21a1c31452cb895e47e264ac52707791d760d281a9192913a60d2819d03523192042c6ed09d2374201bc0370109074e229863f03a61d72964cfe70a364b1e02384d0a55711b495552118bba4842962c0e501d215225e1c17f02f22f0a961ccf9028a312a960cab90a2a2a6a95fc2ab045d46f636c91bc90ef182c15588769a830dc46a052bd8dfe20149408024a577093c0f7830d057e090a95cc4572109261613f842713094ade05a805ea56b06840608760a5671a5434c846d0e614ac62e180d50b8930763738561108d29365268ac0982330445d34c0d981a2e7260acbad182605ec6114c11983a05ec6084c0d981a05ec60a52af974a2e745d3887588ae07a41bd8874a55b25bc4bb863312e54aae161869aa55304e40a5814f16a14a9e0fe826ea54b06ec19c8f109a2b07f46de49d188b62742686c1bd02d933fe0e0812a980705140e388a718051e2e5d18b97173a1e2c5cf45ad8b5a182c68685eb1a6d24ae0ea892a8b5b33fc2f58d1485fb16b417e4eaf9d5e005403242b983ee0ae412152a381c6388409252a1a4c600ec94fc0a11c211e560678794a40703ac901529d88c60e241ec529b8c0e40f43c888390c690826305820907854a6679883c3252f002c007822aa52b07540e58930a527116433952918b021522947c0e302514a361608248a51706fc09551258afe44942a34f778ace3dda944c44708ed08960248224a50b15747f84985a50a2612779c2191de617e2943c4951ea94a162a28990a507086463752818bbe0f54316527f87f213bc1f9527d8dba15242a6839121d949ee2328414a4f31b8436d8508a4ef264c28c8998a4eb177431452739ada1342938c6790ca949be20985469c5342ac714908aa4db01248fd4fd58dca3f52935c717214549a60d880d51c3d499e0d8816c9d1b030c7464dff809a37fa932c0c3059e11dc3fa87aea4c7093c0f78242a0a710848294e9581a201540e18e94a4c303342e5525f857202c292ec44f06fe0f020ffc27304de07fc3294d5f81d6357a762c1ad1d89424e3279092a4b7032c22d84350106006420a52598bae438292bc5d70ca9495633b86b6a12319dc32a4b678696424245cc0b51e4122ae3d9832c9147228c2b788aa826304c40978b66814f1b7c36b831a814b029c052805900ae0bb419e831506361bf41b448a59172222c452525388de0fca928c2bd03fa40fa927c623239d417e1118f2f8686088239fc1e90e7e417a49fc1a71e5d01fe03f8440921b24fc4864a558e222952532c71114c94236071908c9f37008c7cd4fe580da3f9243ac60f10ea3e22926c03b1ba9492e3728846a4931c5c2ac8e778dce39da366c6e50d99491e0e5877ca48b149c2e252438df21a4c39752418bee08347fc523f81aa38ca91ec2cb06ed3d263418f48a477101c2a3477d8aae128c07e84c10efa377291cc2b71f45412e2c085c693e70be417b8701209617548be8ff913e6474291bc0a101461a6a91ac12118a948ce090831aa46347448ec522f8e0626d2916c2d30d021ae2915c2d30cf61ae2062c7710eca40c2042c0c5010934ae8dc8d2b06ea337a914c34f06ed1fe62a987f8a44f0c5412685f9244b1b7c36b8318a44708d4100522184720da290fc6210dc548760e18368a437151c2a6858f037a02c28e4c7010c592b3625484ad02e927564ea91c9159948662ed85f8a2871c0c8a1521786562af290ac2ed11810cbe130832e8507098414152138afa0a12487c3fd121d299638b871314c9295638a871714a9484633a8654a41f1b2c6e850c98cba15943924d058e46277a680c6ff21912fa65f48a950ab629da5f4c5590abe2a025f1cbe31a3e2fb413f8d0497c72f8c13d828117d12f8e5f1827d1a01260e1a78982a41b) (q (ReplayFast.packedGroup 6 0x2e8c09b8b9503822962000c00100123bda23ec601036e11a402d8623173a0a7c23e8f2b01622eac0668b2d1532187c5d44a9980da111c3ab461f819a2cb43118b9d0c022a645d1861f174a4afc7038f2694b30f341e986190c02016c52c92bf1c261d1c02f8027024e2b3e07791e695330f4c06684690e563ed430f83f894bb04f45ca447d9762188c5ce829f0c020af4349868b173e01ac0f6878704561e443fa81b708d20f4c2d285a90b7e2eac354844708fa2ea420f9112948b06ac5ca84ff2405187e1c086230c32187c52290ed205218f43278a5d0f15291602d8bb124722e8430c861f083e10cc5d586a9148a29760db82c30e560dac1b482f50dc614fc1b34a4580b60f741c181b708ca29145cb85432052107452e868b1f2602c40668b2c948b2e8c1ee8383036e054c54c84ff14ba296487686750c9e2e7c4e2832714892a667c983df1659297630c805b07060ec41d683d314b2479c077853f09712966096902501da3c22528c5711761282e1b98ba28ae3181435384490ae227941e145718d4e18142248571078e279643f87d68ae3002c35382a3018618142248053160e27943f888490eb63a3423d86710ab615c4376835110dd27963538605106a18e2499cba10d4e030c5d88933126f1f5c3a688b7000e017a499c60510ff20dc31c487386ea2e62417c6710af2204442544ef8d461a945d58ba1056a2142213c1bf00ae0da46b88f00861302c47a48ef508be1aea175c2db0d7a034412e41f98e262942041c623058211ac04181f907b24a7417541f98106070c0da8ead03f2148424a85c885d7008c1c6824b0cb20d8434f41f98106070c0df8623058211ac1e581f9061e0d8434f8b4f05d61b7427784af09661964286882f00b2009411a8309084e0d144a6442780b2009411a8427129920be24580170762493c30bc06107f1109e02c8025021e07bc18342eb8c46020c0e181f9119a0f841758fbf0d790bae04181c3037607e414288cd07c21af404181f906c20d5c52a81c3119a188c23582c10d3e0f7477283e107ca0c3c0df83cb169e0c2426d81bb036a0d2c0cd865d077e089c1628b2f002e493c16b84f70b9a192c1758345215a229c01f844313ca282a175c5110d422ce47ab803f084e2d1c1759295126e2a6452e877d15a50bae439910b0f661c8443f882f0c2e2964567893302b20bac1964b47921a295437289850dca243452a92951d012ce608888a6965f020c184830f0dc6020c1b0862308d60b0434f81bb038606fc0da819b013e0164350864b03f6493c01282d7168e036c2134a0b94062616423887390fa4702213c43d1416109c5c68b8916da2ddc4c28b38884f109c0a58ceb194a330c678887317b5282e21e8a0b017a109c01687cd00be1d1c3a787630fea046c6448c8b1c1a317a505cb2f16be04e45a641f98106070c0df8a0b0df607e45a7c4a725d507e631182c11f1a07e400f80170d2e2dfc4da4a0d9496146452b4a0b81060d9419e89b493130d3c5054983869e283227bc4f709de1b8a1c5c983131109265a782488107188c1c5929d01063b5c28e84a70a1a3e042c9854907be06c40dc8b45a5522d145b1813d18c52d160a88b44976f05445ae4b5999be052c5c040838582188c1c5929d01062d6400b824b02460bb47b04b598582188c1c58389253a020c02c91d516b23e3434b801f16ff0d14087830696c346d45214b5987124754991408381062d625adc2631c7240c25acc05907160e24311929d05820924091924f002e0452598cb3104fe09ec5dd4b31976e09f463640838c460e2c94e8ead0712016404181c109e6164c286848b1cce09441fc83b1022a26d2041cb3101052d3e34b825c96631444311838b253a2cc40918b49a4f23d82598c38b0c464a744bdcead136902d628186e281070e2c1c4862305824a747568059010614342458e751cce094405a83dd09f226d47b082f523a2110c03e8348816b01641fc83b1016a092c0918115a3a23d8205ac2351369020e1c5846b0c460b0494e92d10d3e027c2578bcb02c202d416b86bd07c223347c68697002e020c14c40b58c460e2c94e84af02c211ac16092d10d3e2f2c31e809f0d42021c59886bd07c20f8c4668f8d0d2e005c00f81150169233609187a98e06142205acbe3119a30ac5a08c2718622eb405a87a8919b233407e897a9663188c1c5929d07123ab402c8fbf04a226d4257816102463d84381850923a20f74088804a8717188c235932507b20e3432c838a94a31c5438b8a508717027c992862308d60f6499080191d820e2c5988b478d660b5c77e4b31813e1af47338f7a87174c94311846b05821a7c1ec802304961bf439881b703824c84760838b00320084598824d049e0c6435e82ed07c240e44534b31a64a188c23582c10d3e0f64011824b0dfa1cc499093270c4611ac99281b703824c8476086a10d660b5c128843d16fe2cc4016814b027a31843e68c5e966306dc0e08b2f965e04e45b08b59166226145ad4b2f96922d3c5a38985165d2dfe2138b5f06e22dfa213c14b027a316a210c4211886109c5d54421885210845d453278d7a0f8c12e47cd817a1f3494453258c460b0423592d10d3e196436f81fb04964c8e0918f60a64311ac927862300460f6298fd06315e541862249060a63b162c77a531b80920ef23f7c4212512) (ReplayFast.packedGroup 6 0x35c5d5881f089211345d386231765207e0698b9901ae2eac059809f005618040358efd174e2df426d881f054e0aa45d18bb30c3618847a58f7b826e2e527a5c30d025a3c7607691de903f013409b881f172a06740d08b9717460c3445a4efd81a62e6406b8bab0056322c30082030e8e1d343a78e13106e1fd477e8b9d0c462ecc5d886a30c6a423c7438f0187ba2eb277ec1eb204d3bde3028bb092d7136c273896a9de306b40d481a3172a2e5c78e8b989d970c3452e4ebb858a11bc0e380d907ca053c5d64e5989fe2eba336c44b1cb105365d58bfb01a20f845cc8b2d029a2eb223ecd7108fa11345d5447d854616a46b88bab0d4e11ec23e866c9d2b15342d34e8f8c7a09da746c0551d1d3a261b88ba29abf357c2a183411bf139ee03582a70eb539d614f82a5174239ec5cf4e4186e22e6271cce311e9538ae02a80cd07d606dc5d283e507da2e9c5d5837b08922ec4636846d01620a6c15e82c1173e3aec5ce4e0d8336067c0ce8b95172e13d407581269c0f39445d64dd78382049a6d6c1e9053e119c5d484491b5a1f5c70282289b5b0dfc68ec3c319e3182c5d8497180563c823c1c1f703de0a645d5844900a62ec41048783173125ae0968b948f0707dc0f78299019e39bc5d582b3173e01ac02c87950d420cfc6cf90c1175e0da44368ba30fea0a9c95a426383de2e6c67581f7176207ec1ef85fb1d0e25147378ba5006a0f8c1f28b9f03ce33c413c82070f061e4c4b581b503622e8c1318b9692d72eac5d68023173216c44b585c90b1216340e183d912e20cfc5d1823f131133c60f781f7173633ac5d881fb07be17ec7438e41128b2e7c5cd8ba1053209ec4a24ceb83f607dc5cf8203019e2e8414c827b07be2ec42fd8e871289330e06680cf18b72e641ba8ba091cf07bc1278244915b0dbc5d147cb86f6112463682090bd62e8406186a911ce182c5ce82c10f960f0462d846717524a24456905298b7033402a8ea101622e540db91208f9717ac01a837b0fa21f2c8298ba90fb21d3c3eb883719162cb4636820908ce2e843548c5b0c69322e05e805e98b718145d9860b173a0b0402c87d90e9e38b4224805301863c9c62d8b2d019a02c40cd81b50eb6252e1508ba291cf239c1e1420998da002c5d683eb174a0dec06684491b6a2e6c743803504122e7412890471c223d5c00b91cf2136252a636c00b175a0fac5d2837b176615c43518ba11b6a2f6a005c00b077e144423783ee8017033401e8c8b0016003c1bf8ba9198631b42338ceb0c162e741608ea102822e52675c0cd00aa11241e384db09c213745ca8baf0366480c80b92391b3a2e5c1608ba11746069c5ce80c32089330e01e851108920efc5d985710c0a2e8466183c709b6138426e8b95175e06cc67f8065024e375c12880ef09a618ac9604cc38d4618144f24c8b99162ecc30288b70d462792652c1ef20bd322e066844918da0f0c1e0860b09c213745ce8b95175e0b040d9846d202d31b6066805508921f543eb8e2d1b5238143f88c8b194a2e846368c88994b033402a82b7247202c47508baf03622e5406e8ec4991738b43f880cd089211b45d784dd0b5632245d08db51c222e6c1288b9d0c1607a47784c8981861aa423d4c6d8b562ebc0db80b105360af41608b9f173a07b4305823098bf2eb41f58ba498b701b45d4806b173e15c43058bb3173a193c71d833f1b75310e13d82ce97b7181474388b711cf239c31a47df86fe219c3ef8e2d116d2e3623292e097130dfc1be8ba707be2e925bfc0510ec208ac3f1800f08052dde231862a96db01ac68e47ab97621a9430784570c7220cc3e78e1316d90a1e35380c304060ab43078457160e2c2494c8b770f561fc442482cf1d1a11ec33883510ae6156c38c886f0f4a1bb4715828696ef183c22b8e2d1c3a2db61e18b63801e3e225afc0c3055a4ae24e8c43313a12d3e05f81a3168d15062a08b9f0f0e1e443e0866d0c7a18fc5d485431b65150623481c300aa0aec7c28339019a15045cc819f172a13fc78c88b506220d1c953461f8116181c3c387910f8220e431e863f1752187c6d94b4d97560f8c5d340098d4a181c14f805103ce0024007800503da2e7c15d827104ee09e419c82cf172e1eac716874b116e017c5d38b2d169a2ebc22c81a916712d3602d82bb08d2070c74a8f85175603342269173033a2e6241ccecb08ae113422c8ba717562ebc02d883903da2e7c15d8f2b10e520e63528607053e08c43c888390c712d1e3528607053e2ce4035806900122e7c5cb8dad04620ce415d82790f2209cc3e0863d0cd92ce614f822b1d1207b45cd8b2f9aaa2e7a52cc60700024c6230fc19b012e0634237861f17f62e640ce81a314b1187e231805b0d4a181c14f8f85173e1e1c3c88e130f821d1c336863d222610cc5d28f2707c62cb20c6c097175615c45d3861f165e06345d14b2f835e069c52ccbaf0a862e5a30fc38908c61a94286841d083e18f423b8ecb08fb20543f9418d975615c45d3838900b61a94303809703360a7c0c68b97034a06a45ca8baf09fe14fc94e8127025600548f3822f0bba1e4493e87f5083e3a320c6c607012e150c5d781ad03462e545cc80eb031a3eac5cf87870f221fd43e0847b0ae619c202ecbab0c020a7c000805d058a1d5c224844d08962e9c5d98baf00b611f45cc80d91b3a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f1a3eac14b173206cc52e47cb88ae11347858ba68f8f139c1e347958f162e623c7c3db17491e2e1b98ba08c3f016c0588f85057e0ad45cf8b9d174201ac0f68e730176187c8224573855a1114234845d08c619c45d78bab175202f454c857308f51db6311876988d60f623b3c76717461da45cf808d0536035c737885108c2116c5d38bb3175218143048b2d1d9637cc4b88b9a8c13094415c86090c691d9e15082af0ecd1da614e82a90ecf2e845d980d708c239ba089c60b022519ae2328bae8c6b2e540058139173118260058b99061a3a22301c0d31d4110be224802b19161d3c3fa874d106e1d1c3ed87cf017a180c5d986a30c0a22dc23d84770c6a2df4713837b0ab62ea421784650fca2ebc41d856f0cd619c41548f3a8c0702b4224802b19161d1c3e3876d0f9e0acc233846d17522ebc1bf8e2724ba139c27186010c12180c26d8b95160e2c2409392f52406036c1868b9720662e8c0d38533064a057473e83fe8e1b2e54337c30d115918ee02c830b0dc638c40778d6d097118de3518bb089bf09445288ba084c7002c43940dd975200361bf83c280172ec400680dd174e002c1278b9b0f962eac131800d0016093c26f8141172a06cc092812b01da0c1c4bd44df903e0034005823901ba2e9c5d8824f17361f2c5d58251174201545d2837b09be2e540d98bda89bf0034005824f173603745d38bb10f961e52131c3ed1759002e06e8ba713ca2eb40058eaf172a13844ab82099d5a2542005cbb113ca2eb406e8ba700162eac1f4800d1da23a1c0a08b9500ca0c4c00b870d12de426c8e789730c0a2eca06ec00d01ba06cc1048ba104a20acc77142098412003206ec00d0c762e8c06680dd175e06dc2348e6f1f55082631d88ac81bb1d9c5ca82630c6e1804006863b17462ecc38e8565035627945d684df01ba19bc40982088cdf00347e08b9f04c62ecc22c863b17461c745d888150cde11742318bab17521a8c7c3466f902a1e3c0068fc1173e01ac1318bb308b218ec5d1871d055e06ac0278bb1019a39bc5d086a51cc619bc130917318d9098e006846b0ece098c9274767801a18ec3b38ba28c6f003431d8ba30c6e1d9e1288faa8c6f2ecc22c800d0c762e8c38e82af0aca2e540d58bb113ca2eb426f80dd0c6e11745d586a3105d18de22c800d0c762e8c38e82af176203347378ba10d4a19c44258811041315e463640dd93ca003431d80ab015a098c12282430c4a1cd45a48966801b03745d6800d07ca2e9a006c0dd175a38ac5d783eb174a18dc5ce8bb1019a0154305837b08aa0f0c3eb8e2d1c0a1fc43c38b9f057a00345ca81b31d4248fc2338bab175208245d080c30d524a22006cb9d1762182c06e8bad07d62e941bd8e2b175e11541e187d71c0a1f546d4822d001a3b1206ec637173a2ec40668055103e2e9406e8bab08c21e2c5d3837b0ece2e7c80482bd17463cac5d7845510ed1d9e31b80dd1756118406680550ece0adc3b48ba08f1703746364767973a07b4152825f08c248fc7958ea10ecd037631b8b9d1762033402a800b174e11ac06e8b9f054a07b441a80b11d4206dc3b3c1b503622e545d78ba3172e1e2c26f87670f7618f4300871b0d3d20d631b82c3056e3eac5d146378c6e207e1f58bad17620fa41ef8bab00162e9a31bcbb1173a2ecc30382ad106a18dc62f8253174218e44198e130fb64afc118881f1746002431e88388c6f2ec45ce8607106a1a945d0825317363a1c31b903c906b2e745d880cd106a2ecc5ad8ba11b6a38445cd803d1d0e4a6c35192af18db0f8c5d54b5b96b62e9c5d886a51da20f7c62fcb9b1d0e4a6a41acb9d106a2e845ad8ba708d61da606680550ed202c416188ac96b72ec44f28bad00162eac1f4860b053e3b445cd8e8703d23b1a4f2cbb107da3b445d583e517361f2c5d34835976220d41f68bab07ca08245d34835973a2eb402a8bb124722ebc15b80cd05ca37143598279175608245d3846b01ba3e9c7468ea1173e2e8c0d88b9503da2e5c26f8b5a8c7720d40668e11057e06d40668055049e09445cd8ba1176218ec0588ba713ca11845d587cb8f96002c62f49e580aa2ecc63686050d4a2eac79583ed08b62ebc5d68ba909ba279492e4835857e06d402a803b007a2e6c5d2883504a22e845d8863b174e0dec3e58bab17b748fc5d986a517b520d65d882bf002e090c1868b95007a2e9401d8b9b0c762e9c3e5879597560fb40a08bac8c77015406681b5057e02c422e8bab08d62ecc3518469175e11143ca8ba101863bf42d5847b0fe220d431d86390c02239c1ef8e868f2b015406681b5057e02c4235845d04a21ad43ca4f0b87c22eaa3b4c1b51159037623580cd00aa402415e8ba301623a8415581b703622e545d780dd1e161da4702906d17363d2c7d5c36f17413d2e129828b1b893c2e7858efd87ca2eb2739c60b0c0e2e9c7398bb2903f023411747af86e62e623c9c32702bd1d9e118876720611e1635390be8e93067c0d08433972a0b3e1868ba2840f01ac3118ba700a62ec405980a3013e02841038b2d01a203347468bab17322e8422486a9053a09ec3d382cf03461ebc5d787f51c1a41845d6420783d6080c3118ba71762180405980a30056017c79087470e921d345d48793103e1e143d68ba1053a09ec45d8207059e18f474386a907062eac2198416903f) (ReplayFast.packedGroup 6 0x4406d87991c321dcc3ac815f08ae114c2988ba71b662ea2138c1a706960144034825f064e1e1c19d8a0f0f1a38743de875b0cd224fa046c635011a0c345d18271047a0dbc1b88ba1055f3b8c5cc427184e22e9c046830d17460c4c0758b9701de006c31a82af016602f40588bab08b6118422f8ba90a9e2ecc5d787350a661c7477b8ad6855f007c1228271174e03ac5cb808d061a2e8c0d3806900220abc5d5844906de2e847df825117362cb40158dfe855f03ac5cb808d061a2e8c1388ba7003e09141578bb3003618d491f8e40855f014c0d380690022006c31a845701361dcc40882af17560bec0588bfb01ae316a17dcbab08ae069c06d8b071612116c22f8ba9175e14cc38e815d10ca15dc26e90a2855f115c26f8b2d1dee1cf2138c0eb172e02341868ba301da03bc18986e30242008430e8769253a0f645d98ba908d22ebc2a787350a661c742a28ade811b03bc076801f049602345d380918c3a1894371408d81de03b400f824b012a2ecc300824301d62e5c00883bf011a024459682af04e206a45d7846508be2ea45d582fb12650abe22b80db003e02f45d5845b08be2ea45d78bb106fe14cc1e187df0fa22e7c3b787dd20660a9620183211d1d09c604a8091165a2ecc22b860100d21cf2048c3bf001621dc62d408d81de03b400f824b012a2ecc121801b0c6a02c40468b2d09be03445d5408d803618d405880b301de03b400f824b012a2ecc22b860101d62e5c03480110e7a006c31a80b1035206745d78b9917f63e8c4994011803e0a6c008808d176609c41258091172a03b4077809481230a6c00d8635012202345d9801f002209c412586890162090c03187e484e302345d98271174e0244008809901b618d417c82a50c02186c3438689012a476407784b7172a169c5d7876b1d890a960468bb300220a6c00f8245054a2e841508ba3061a2e5409e82a784c62cb2152c6351f7e09445cd8b2d17622da43b38baa811b09c40488011011a0a6c00f865d055e0a8c5d18ba1054e2ea417d830d172a3c8c15242fb974e092c1218df30c0221dc5cd897116590a9e1578ba304e20244008829b003e18d4153824b25aa0daa153c09105522e7c32882a317420abc5d1865d04e2004414d801f061a0c3c5ca8627054b091412887e484e30244008827117520a945d982af054e2e8a152c021003e3e34311864b05f20a92153c29b003618d41388ba908c602c4008801f05520a8c5cf8ba1054e090c16a8b7d04dd0a9e1518ba104e22ea4231801b1f4e1f54008830d114d09c60088271054e2e8c1868812854f0be4048801100420abc1538bb3173e188c32682a5a3b21da2138c3fb0122004414d801f04963e347914091802202445d982a9173e38ec15783331745046e152811a8123036c048846b08da119c5d38baf175209c45ca84e71d8a0a966d5925c84e3007c008829b04e2092c0778313061a2e8c9288bda84e302442358ba708ce2ea41bf846d175e004404c80db0042005400d860107861f443b7827106420bec819809501e62e5a138c0910d2218042338ba908da2ebc2358ba700220a6c06d801f04ee2e7c1538ba31ce2081e7948b948123004414d801b003e18d4058809104ee2e7c14e82a717422e8c7468b2d04e2081c5cd8ecb1be509c634c82db0489024614d801b0c6a02c40088021002a007c17d8091012a092c34c82450d3e0b6c1ac894b1741025630d921e8123008400d801505f60c84008829b01b6007c31a80ef096e03cc2598b95083a2e5c5d480910c02188c5d3809310b23afc5d74093867e36ec19d409184961a7c1ac903f138900465ce82ab054a2e8c5cf8333173a0a7c5d08635053600447468b2d05562e8c00d8fa717320a945cf82ad1766007c13b83631c2a0be471980ef1ef500465ce82ab17460a6c31a801106d20ab45d98467175211ac5d3837f08da2ebc1528b9f05562e8c04c80db06420ce45cb90330ee238b468e4011855a2ecc2338ba908d62e9c1bf846d175e006c73a8bab054a2e7c14f8ba105562e8c04c80950126024414d80db003e1c6c346827104ee0a2c190833917362e5c0f4853320661dc43bb8011102e00ac2bb8b2d0b5e20da73ac2ad176618d42308e749c671ca432686e29c571cb436b86528f83119c3258fae88eb05445d64421872a0fe2200c44d08de2ea421084750c7e0df420045738c0e0ab411887910fea1f042b94dc5889a115c5d58851174d2da631a8bb116d236a67378c5f81a6052c5cc4bdb854e2e7a5bed197067a413c4da4b6988d610bc5d34637974e3bdc5d3837b08920f0c71687f10c6e21b25adcba5174e0dec2248053017a18d42328b5b17662df45cc925300aa033c7468e6f1cf20ad45ce8b9f1746183c0d08b691cf52df65d38449017a18d400580d3165a39bc5ce860f055a410a5adc46508de18d415b8e8d07e529666448bb088eb02f42378ba90842111c23a4a5188d618d44f2c2b71d1925ee05e8b9d174e07a47c487910fea002c5cc863720c1259e15b8e3290ef094431542658552099241cc06b04f61e9a3eac63505360a8c7468ba0817b02f406087d4906f002c5cc483599e2410a417c2ad14b1207e05f80bb0fab2e640058b2c8f8f002c62d46358f8e18d43ea8b2c90272e5431a87e5827a2cb23edc2e117411f1e0df81b31d122e623b5c76b0fb2)) (q (ReplayFast.packedGroup 6 0xdb45d783210352383c819417782ba2e9c0ad8bb308a60fec00d8635017602c4059808d173a03ac5cb80ef002200841ec860103ba3a545d7415d82b62ecc0468b9d0c1e08aa0adc01b0c6a02ec05880b3029a2e8c0468b9d00a203ac5cb806901de03b4008802102ee09c431e82a517520c440ae83330dc619341b58b9f024207b473f87891c3a38643ee875b04ce056c0e7415d8c6a05340ae8ba2862318d407680ef029a2e8c13882a517521804784822b174d0a96325815d0dc509c60bb801b0c6a02ec05880b3029a2e8c0468b9d01de03b4008802123e21a6c3008f090d422e9c1158ba9082e107c2498bab089211dc72d822e8457006c31a80bb016202cc0468b9d01d62e5c008844f253206745cc800b20862cb20eec06903521f4a0bbc01b0c6a02ec05880b3029a2e8c0468b9d00a203ac5cb806901de03b400880db0042007c38d87290e561b8c5d781a902ee2ea4228853301361d7c3b08773102238143f190330af60c8426d81cf04ee39fc5cf41cf8c7a1774201876906fe2e9a0bbc64b0ce50576394831106d502ee0468b9d017605dc5cf844500a203ac5cb8069002205745d3846908c611ac5d78ba9176606a4299863f0ec21f8c0ee415d811a2e7405d8177173e07b4222805101d62e5c034801101b62c1c58481cf176611b42338baf175206a4299837f01361d6c3b0822b0ee638b43f1860d0c2240cc0ae925d07fe0ca42718e7c839f07b422280eb172e00447c4860f0f222db43ec81a90a022ebc1bf8465175102ee04680eb01de02f41388bab08be116c2a781cf165a02ec05c8ba11732121478741cf972e02f45d5845b1752117c5d7853308ba2ecc00581990c56002c5cc8b9d017a2eac22e8ba70c1e248c0e78485158d05de222808d173a03ac5cb801102ee06a40ce8baf173211b4234800b17662e9c8428b2c82ef11140468b9d00a203ac5cb80690022026c3af875b0ec21dcc7028e2d0fc605dc5d982a508c62e9c3078b630a0311141e142a581d62e5c0348011088a02345ce805101361dcc3b087e302ee2ecc3ad8e2d01b6007c5d4850104ee0c8481982a48a032ea45d9844500d2004402887610fc61d6c716863d03ba14cc152cbaf08d22e9c307800c83bb1114201837f06fa2e9c5d283df07ba11d45964177888a036c00f846b08da119c5d38baf175214cc819837f054905360468b9d00a203ac5cb80690022036c00f81a702ee09c40a687730a021114235846d08ce1d845d38baf17521f8c299903306fe0c9c0ee84028a0305343b9817704e203ac5cb81a7011a2e7403480ef01da004400f86350af218047848ba70c4a2e7c81f85010c7a193c5d78ba908aa14cc5bf4625834e004406d802103da0c9c5b6878702be113c3c485311752386420e863d04cd140681f864d0c9e1b8c2a685008af3006c31a80b1029a1dcc0bb827101d62e5c0d3808d173a03bc07680db0042007c199876b0af22ea4312903f1b462e7c29887928af300840bb876b0aee2e9c13880eb172e01a400881a7011a2e7402880ed01de006c31a80b106661d843f1814d0f7a007c1bf8579207e1a7c5cf871b127d15e602886350c7a100c29885010dc619342bc45018e4e14042d3476b82ee09c40758b9700d200440d3808d173a014401080ed01de006c31a80b106661d843f1814d0ee6036c00f8baf0ed62ea42999033064e2e7c81f864d0c7a1b8c201837f174e140c3b4476b972e1894339c54908391896028863d0c9e15e68d68b9e86670ccc5d7845508a22e9c5d480b58ed21f0405a43338c6a15dc5d3844917560ccc2278ba886670ccc249849b21da408433b86e30a0216922bbc4ff0ed105360bb827101d62e5c0d3808d173a014403480ef01da004400d863501361114058814d175e15dc2248447174e2ea427f8f09253915de0bb80eb172e069c0348011011a2e7402882710136006c31a8445016205345d78bab17f63a5c3ca43338d321a7432587270dc505362258455029a2e9a138c01b0c6a02cc05e80b108c22eaa0bbc0eb172e069c0468b9d0022036c00d801f0c6a2ecc13880b3017a02c45d5845d08be116c5d38baf1752183c38e853302ee212c3f0929310ce077631e903f173d05de05e8bab08be2ebc22d8ba90a66023c3b9881102ba15dc0bb85a9039e07745cc4271976603ac5cb81a7011a2e740288069002209c417d875f01361d6c70288111c5a0ccc26d8579174e183c1e4800f046115e626d80eb172e069c00d863509fe13e45d78bad0e3a21942bc85310a662eac5d4847f0a190cce0758b9700d200440d3808d173a014417d875f102a38141998baf0c4a19463038bb08c4b1c740468b9d0022007c949863d207e137e3c38b9e866702345ce805101d62e5c0348011034e0bec3ad8e2d0ebe38140108eef174e183c76642fb81da03ac22c845708a62ebc5d38ba91b6e4a72138cbb3011a2e7402880eb003618d430082fb0dfe1be438082710666111422c844d175e2eac6b885a4866718f43008bb3172e069c03480110ebe026c40a87730ce61c745d792cf034e036c31a85a70a620d3c0af427181d62e5c0468b9d01da004400f903f04e22e7a17dc601176603ac5cb81a7011a2e7402880ef01da004400f86e30bba40fc5cf81ed064e0bec133863f17522db4187c021003618d4222844d082e11fc5d542fb80d2) (ReplayFast.packedGroup 6 0x3a22047cba704c62e841298b9b04a22e7431a8bb100aa014405e8bab02ba2ecc303903d0f221f64047845b01b901461318ba104a62e6c1288b9d03d2033c5d880550c6a0dac746844500a20ab41558bb3174629441678e73174e2ea41bf83c30fae38141164051976218d41318ba106d63a342228251173a002c5cc8051176629442368ba7175e182c0d1929880a32ec431a826317420dac746844504a22e7402882531736002c5cc8607207a38741b6875b03462ebc22f8e0d08d22eac4bd8bac86db2ec45ce86070cba01b40c28b7717510dae1318ba104a22e745d8800b17320a6c15b82b505622ecc5d18b9f0c0e06845b6844d08ae2d32199c46101620c461618a0a82b70a7c224860b1912056c3f842cf88ce2792153cb990c6a068c0ce8baf1abe2e5a143c00b173200242d785b11c0e2eba114c4491d6900165d38b9d000a2e6c6d68bb316be0a9a002c29f017a11141438bb308ce11b45d48baf000a33c494c4005834606b45cc8b95001608a4596925d0fae1f64702874f0009079e5d98467175211b45d7837f00da079c02980bd088a002431a8b071612089c0f781f717362e7c14e827b062220e43af875b1aa61aa43cd8e2d11760f041e1864112d6139427184e70e762e5419182ce86230c3c778402797421aa440f846b08c62ecc5d4802703de07dc5cd8f8f173d009e2318ba908d22ebc2358bb3103e0024125830f004e0a9a187c1ad035e10ca013c04d00da0a8c22287851bfe3e5401383811b4d0bee17d8baf089602f47df8b9b00560a94235846317662ea45d886a300be1f343a78ba50fea11ec2d58f0085f711a415282fb08d22e8418783d909fe3e4a187c381174a00b41c48ba90f9a1aa45d842fb88d20f742798ba5253a00b45d48bb1054a2e8435487cc854b18d46d44271853e1d2c70e808a80bb11bc40f805c8457175c2fe4229801218d476941dd965a207c5d080bd1756002431a82b705660ac45d98b9d173e181c3c387910fb207745d388b71f620dec26d8ba5024e0f9c7c941dd965a207c5d082b3173a0adc5d9860705622e7c3c3878d10221ef415a8ba314ba05de0048635024e136c27f8baf0e3a398c43287bb064214c40bb418d965a02e45cc80bd175618d40c641cf8c6a02cc05e8bab103e2e844b38bb310a202c45d3845b116e0dfc5d4418d82a217045d6417782ea2e5a0aec0d712cd056e7168e1d1d9902d605a8f92829b3cc494b83c881db16ec2cf40eb8e56462a004c009102502d62de81e2811b11745d54005800a017a045cf25000b0014114401b811a2eca008c0010fa5002600880db004203ac07680ef172e01a4004801b01162ecc15b82c3057a0b045d08ba3173e2e7440f832700a2056c0a68ba70aee2ebc05a8ba920661144707414d8012022c5d982c1173a0af45cf8e7f0012022c5d982c1173a01440758b9705862e8c15e8b9f064e07b415b8ba1103e006c05780690022036c01087891c3a38643b7875b04ce057c227863d0299056e004808b17660b045ce82bd173e07b415b8ba1103e0b0c5d180af01d62e5c07780ed002218047848ba70c4a1dd4118408b8012022c5d082b105662e7c5ce815b0f120574300878682bb056c3c4800901162e841598b9d05622e7c0ae8863174d0576004808b17420acc5ce80eb172e0ad45d182b1173e0c9c076833b0cba02bc01083d91b6e3ccc5d78bb10e3a181c530415b81d62e5c004808b17420ad45d182b1173e0c9c1598b9d03da006c057801101b6008470c876f04ce057c31e863f029b14c420e8ba8811700240458b9d01770afc456408b803600240758b9700d200440458baf08b2194440f8b6d173e0aec82a8ba2813720bc5d8408b8116113422b82fb17562e9c30083db07c62e945968bb10d4a3c9c43f874c8117207c00d808b1746026c596800b0f5d026e00d80eb172e01a40088009015e008404d8ba70c1e415204dc4ff07b218043ab408b903e2d1c5d8401b801202bc05080eb172e004400d808b012e06a40ce81a7175e2e645d18d9d00160afc5d98b2d173a026c95c8ba6813718d4046c61f1761002600d8635011a2e7405d80b10166056c5d980091752026c5cc80d50c062e840a6818d1761053600d8635017602c404d8b9917f6056c5d9860317421134059814d174602345ce80eb172e01a40bb8b388137026c5d380091752056c5d9801b0c6a02ec05880b3011a05dc0ae8459089a371417d830f175e2eac5d085dd0c7a13fc23e92cd08fe12647db417782b62ecc0468651173905760758b97033a02345ce815b176619440468b9d01d62e5c0348011003618d405d80b101661f4a04dc15b1766006c31a80bb016202cc0468b9d01d62e5c008860f08ae026a004c15b1766006c31a80bb016202cc0468b9d01d62e5c008845300122e9c307809b81362e640ce9298813702cc00592b9165900260ae871b02b62ecc229801b0c6a02ec05880b3029a2e8c0468b9d00a203ac5cb80ef01da0044010809b07b2180437c86e30bba2ec42778fe50ce206744248b991c3a180c11880091741026e0ae871b02b62ecc229801b0c6a02ec05880b3011a2e7402880eb172e01a4076801109b636dc5d781a90a66026c408857a82bb056c5d98453003618d405d80b1016605345d1808d173a01440758b9700d203b400880db02ba2e9c0bb81211b6e))) (q (q (ReplayFast.packedGroup 6 0x2e9c2b88bb303ce11b4233824b175e2ea4187870d09ce046c92e8003022500465d8801107a22e9a008c601088a0014596800b0d5218d42b88bb308da119c5d78ba91c4e38b43f88c8910da16a40f18b9880172e845d88005165a18d4005860100222e7402c82a51f7e2e6c0168ba70c0a2ecc0ae808e805b001459682fb0119004600586350c0e182c5d98ba7056e3a4a005c00b000a2cb402b8a5c8017002c5d98005165a18d402f802d173a18ac15680511cf202c45cf81dd056a1e1c5d1878d0f7a20440bb8b951f2606ac3e58010805b017c0058005165a002431a8e6f088a0f445d390dd005a2eac22d845f0ece2ea45d780b9024a297205cc005165a01b41598635047a0c3c39e80b9055d00b60028b2d001202f40678b9b1be607bc3808e39174a08a401681138fb21d3c645405f800a2cb431a805f173a0a941598fbf1736044c0678ba710a20bec5d54113800a063206ecde50489033e0028b2d00563c845d4845b011f10bc5d5405f80162ecc0028b2d0c6a0ab40288e7901622e7c0ee82b50f0e2e8c3c68e130f7a20443a3805f174e115c821405f800a2cb402f802d02ee2e941ee8f9280a30ab40028b2d0c6a02bc222805120862e9c428846908c62eac5d78ba90d462a642b981a9035e07b45cb8ba3173e0ce47cf81e9173501460e787d71c0a08ba005c005165a18d40ae82b7175602c405e844508d6119c2368ba717522ebc713806d0fae38b4702800b1e4200ac5cd8fbf173a3eb43c38b2f1745002e31a815d175600145968467175211ac5d38e270fb21d3c3eb8e0508da2ebc22280bd00162e74310805f000a2cb40048003005a00ac5d28b9b1be607bc71c830b040d002e00281131659001631a8055011e2ecc0028cc304c62e8415b80510cfe02c2002c0dd174e2ec40058b99045a2e7430580050166033c0688ba11756056c14f8449050e2f6494c400581ba2e9c5d8822d173a182c0478bb300162e6402a8635048e00145d0815d056e0b3c5d580b117521124236837f175e0f0c6c6886c800b03740478bb300aa18d413280b108c200145d54265811e2ecc00583111731091e5d8808f1766002c5cc80550c6a1a840288ba10d520ccc5d54051811e2ecc02882b705c908b606e8ba7011e2ecc0288bb100162e6402a863505824a347e091cf11ce1d245cf8b9b045a02c42308bab0f06091c35086a90fb5091e0058b99011e2ecc2308bab08da2ebc05e806b01ba2e9c02980510cda0a748ff8ba0845b01ac06e8ba700a62ec405980cf01a22e845d5829d04f611248c240dd811e2ecc5288ba101ba03445d5800b1d762e620bace59172903760478bb308d6015431a80b100162e640478bb305862e8c528878a811f01445d880550012023c30086070c0a2e745d38fc1173e0f8c5d580bd089a1a8c06e8b9b007607bc012837907020e245d287ef175103765d8808f0c0a2e9c3038b9d0c02014406e80a119d6091206ecbb100a2023c3008605174e0f8c5d586a3089a02f43038b9d1f822e7c154800b173218d41ef83e5174a2eb42d8847b08021fcc23187ad1cde310c5d0408f811e03745d583e902ea08b49578b9a845b03745d5808f174e115c02883e9174a0dec1e187d71c0a05d45ce80d100aa18d43d58ba109be39e4158828b090e0b820bac22d030a023c5d3845700a203745d583e9174a0dec1e187d901a2014c0058b990c6a3f045cf82a9048e1d243b0881f174239bc1598fbf090e09140ba820f05c1091e0288fc1173e41dc1238ba105322e6c13d8946845b023c5d3845700a203745d583e9174a0dec1e18e2d00a619740058b9900aa002431a862b045a00ec0f780250bbe189c8268701172a37cc15c8df5033e2e845cf8ba3103e39ea116c65d011e18ac5d384571762014406e8bab07d22e941bd83c31c5a0344029800b1732015431a909b02ea182415c925f1742121c40f86a5111a1d24151875a82eb2ec402880dd17560fa47438b9b011e2e9c22b8ba506f60f0c3e88e1901a218d45cf894503d639bc159845b090e2ea4170827904c903760ba8bad011e2e9c5d8857117421a8c05e800b17320fac5d282290c6e38b45d787f116b603720bac175030a023c5d38bb10d4602f422b805300162e6483087f10fea38b41e183c706fe13742708ba9175e2e5415384650faa1d820bac08f174e2ec42b88ba1019e1a8c05e84570cba002c5cc86350c5639bc0ba8ba507d62eb483087f11c5a0f0c1e3837f09ba19ac5d44175811e2e9c32e862b176218d42b88ba1019e39bc35180bd00162e6411486371c5a2ebc3f8846501bb4a245d4408f811e0f440478bb108ba2eac351800b173211a45d785af01ba2b941f285c881bb1974047845d0d69023e31a808f173a098c5d080cf1cdd023e0058b99011e2ebc06e8ba30f16023c5d7800b1732068c22c87d500aa18d40678e79173e2db405e8c6c81bb11645d8800b173218d45a78ba1056a3a32047cbb10faa002c5cc8635011e025c0d0819d17462e5c2778540811f1f1c3ea80550c6a033c73c8e8d173e0ad45d187870f1a1ef43c487dd001218d406e87bb011e0d4a06ec7870f1238640f68051069e391413382790c7a19a431f82df16da2ea405e911309162eaa047cb97064205d429885431752114c5c4886880a3014405e8bab07c6098c5d0863500162e640478e8d056a) (ReplayFast.packedGroup 6 0x19be37386d48cdb1c54360466b85f24782334c7132211199622691728ca31c4c6ba464f8dea45da320c5531f9518f60228dd48c6f043408880471f0118d636c90708c4b1224886436da02a0db46f34335866a391a2d9c7171d0114d62d9914d0a69187e1fd84388c230b2433286ac8b73156c2dc4227877e089c8df41918a9a064421f460f91263782306c5951de9182624c860387f23b041fb45fb877e0fba2ddc1d50a321cda2d7c23f040116ae3738f388af708e411e86988af3155c0ac91408aef0dbc42b4573842a438a103c6e7040d14161e986ff094e14122b8c4610015153e1cc84a101fa3fda2a1c4a90de63b222a0c305022114c62988afd0cce2c02298c6610cc62bea280caff160a197c58144f38dfe142a277c24f2541139e2cb854b0a8e06ec36c873489cb02c42ca868d0a96151c78886d90dba420c39a82e70cb5138e90d84110162137e2c9816089bb1a1c79144bf8dfa0c5c971831a85330a6419f8e6488fb1254297447b881a4b5c25b810f008e00fc80344778cb2194c15e869c88eb4bbc35e428185022cc45dc44698a16038c8ce40dd86320c6c15f80dc88c70afc125445fa16a208222ec3fd1016190a201c6630805116e17691f488b316442578bca88ab144c8584451812e1b747a944458a2602e2219c34f0e4510be3d08658880737bc3924401892e172a1ffc4f519fd0f2636f82f905ee44621e2c6f90b161a4439643c38f52400c0908f988783119472e438198122d0409b8c22850301bc5988c6b050231c21bcc017003e043a1b6c2bf1db90dae050913a86a71c5c423435184a2091219cc6f90e610cce75b8730864306fc15f8362862301b45c5430f84c2403217dc0e921ed0b9682d8ea885c322fc6ee42cf896e12d46c242afa3aa1b8a156c67705571bec39742a993aa2bc2153c58302c10a96011826f04ea0af4828429f881a3b82145c01f002a0882143c6470bf509f633b872e84e30b4c9794267a48208343238ff9210d099633d8ed484c70e642f642478baa4442118c6c90d8e158479c422f87a64122116c33d1bd9081e2b080fd1e7107b64e680fd11b507a64d1899908e226420f3c4651f41078e2b38d66801300245f78be504f62faa0eec24f1da106be7dc81af1565073e2448442835f3ee428c8a8e8353159c56041a3954e15bc563418d95962aa456e4185830a319409e8b64830b052c09c8b5282ef1b64370831882eb272c2e9883e82bb02ac122415b96162c3486c414d80b2000a089c747256d033e03885631af102f636b8b168177134c1f384d6817312841cc855f097d02d61f48db50d79026e0e185a4812f103432c408fa60e15842ae8a94811b41fc82c8a94811710e4741844080bf1c5402ec6e7234501464ea871e805b1b7c36b8316804f197c2e9879c80370854637400f9fc205040a88b3a80170b0c7d240098012348413f8d0680130a0413e8d02800f0adc35982e2800b1a5434e84670cb100060008812800707bc71c4001800200145968c5f0036001c5d384ff175e13e45d68005165a2e840018b9d04e21fc40048bab089616ac52c40099742000406a8872800f2e840018b9d053e006c26d80070e8e1f3c7098cf10462003c1e24007800a2cb45d08003173a006c26d8007175e13d423a4007853e0014596800108aa00240d18b9917f6322c04580071df21e42004c001016600b2001cba10c6a002433781248003002431a8027174e00040058469175e06b45ca81270002009c5d3800b08d22ebc0d680031729002e0008005165a18d40058b95035a067c5d780b51731002e005801b801218d4093400b80be2e8c000805d004e2e9c02d8005165a18d40018b95035a2ebc6ce801a800701445d5805d004e2e9c0018b9d0016001459684f909fe2eb45d785ab04e21fc452c405f8002009c5d381ab035e05d2000c08d173e01740138ba700b6002c0018b9d053e0014596881f009a18d402f875b00da2ea423180b1057a2ecc04786010001023e0018b9d0ca20612046c05d0016000c5ce829f000a2cb440f804d00d61d6c02fc005165a002c00182711739014602e8027174e016c0058003173a0a7c0028b2d103e013431a845d00be02c415e8b9f00d602343ad874b00a1023602f8027174e016c22e863501620b0c5d181af034e2ebc5228b9680bf2ecc0138ba708ba01740058003173a0a7c0028b2d103e18d4138809b1762212435286070c3e19c41a88ba280bb0014596805f1f26009c5d3805d175e112c785405d804e2e9c2798f0b000a2cb404b8027174e002c0018b9d088e2ea402e929c80bf009c5d3805b000a2cb40058003173a002431a812709fe2ebc225845908a22eac5d98ba91c3e0af45cf8e7f1c261d1c028cf270f1d009e004863500a2025c4098ed3004d01460018b9d19e2002c14f8005165a207c82140279026015c028844f004e2ea2028c00b00062e7414f881f005b33c40a64027804e2eac31a8e1f0016000c5ce829f000a2cb440f92b917662ec415e860b173e1e1c3c88e130fb21d1c1e280071e49009e0058003173a0a7c0028b2d103e112441a40119d3e0d0c1114003800602ec0054003800600445d3400380062eac02c86351d3100460018bab00b22ec4005881f000a2cb431a80b108c22ecc30286a510fe24da001c05900160b140028b2d0c6a2ec40588011004e)) (q (ReplayFast.packedGroup 6 0x230c75c40298e06380c08a401380b60d1c1a1833f04f214841a6871b00661b1c7f3879d021a004c4f0801f01c603940268c5100520fa405f8b57026e329a014c04f0f3a1b1c2e185cb197a16242c2836b200220c41b48fa3016603345e48cb719662d5c15081ab0052057c0638cba809b0d1c13c834300b614840198fe70026015c1b5834d0e361b1c08680e3017e170c2c2858910620cfc1b480e1003e278480080cd1f4601a4073879d094e16a423a8099018a0134063ced7206d031634e80df09e50266059871b09b60fec04c92371db21a74326931281330fec070806901322ff45df8c0117da2fd45fc804f20750266062809916f2031c2118755109d031e6a282a11a6101366978b8f1ab6355c0268664818b03840638447018903860d381a518fd03166478b911aba069422980c481bf3c2434e40c780d203145c88b5116f62e4c211804f0d5211e2062c069009a00a43ad815f0eca40c464740bf8b46168202bc79d0b960f6c7f386c7021a038c28f922f16e900ce1a6871b0f36148402d834706860cfc13c8111018a16242c28171018e015c27f803318263104034805301be172c3a08c2324b60a4414b8295086e06746228c2b184e30c461f844f06fe0a740f58035017e055c6a940df80a60cfc1a381711826015c13c836b0b7e076c6d0883106d2311c05980d316823f0c0008449186200a40d382a102be1d440bc8c4480670cfc1a381710686044438d87a903da056465c803306d620c40e983691f8500ce029833f06860d1c3d481ed02b205c408885cb0e82496c1488297052a032c058829b194e32ec6598cb1195a02fc01981eb039203e418840c7867e016c1a380c50b1205c41a18111069a1c6c3cd852109b6031c6f68369056a076c14d82c30b961d0492d80df0f520df40ac81ec81bf308c6098c09186231346228069033a038405f84531afd031e19f805b068e03142c481710b0a0d0c088834d0e361e6c29084db01be172c0ed80cd018e3f0c0e98c1318122d04000802920621d8c08941d3869e1ea20bcc41f085240dc61f415f884614e206fc33f00b60d1c0b883430222168c3a0925b05220a5c14a84370196057c05880df058205e46118c13187230246268c27188a30ac02781eb03a505e61be817919be333419387a881bf0e0406f837d994e04bc62840df80d205e406f8c6319be33b46628ce71992013c1be80330e7d0e066118c3906e630c20afc11100aa22541c040c586860d1c1a6879b0a42016c19f860f0b8a1e640d98111018a31440998c12818b17143cc81b30a0e06d40cd85c30222136c062815903da0d3c61c40c58f52302429980e1018a057a3d4c0fd137114ce6248533188a1224286479d894e134229cc4470ea10d363cd852100b6136c1a38343067e1e742b285890b0e16140b889e9137a228444f855703961df40ac89d9194e1b1c7f3836b0b7e076c08680f71b623e8c1b48cbd0166036c6ee8c51196632dc3bc82a1069a371c6bf84470a711e763cd852100b60d1c1a1833f0b8a1e640e381b3036a4b4493c8d9913d226f43be89d9202226da3cdc521068e0d0c3ca4799a562076c2e247959d5623922d0c4a70b421342307c347256242a42e2405b80b6148430746bf91ca03f44eb460f80b60d1c909857d1e26170c2e28f9106d649a2285c51b0e9e3f9a02dc05b0e061e5202dc05b1d5a0cfc1a387910686280a02dc4af00b615242b28ead067e0d1c1a187990c1e27bc2888f75095e18dc071850b11ca26ec2ae834f23ca0f4c87e916313f5183e25785490aca3ab419f8347068626ec1a7860f0f361e641a38ead1dae2362307c6bf1ba227bc30788e48f371c444f781d51fe11e66257854906863ab44eb8343068e3ab42b289ef215a1c440478847103616ea365c0f520ad016e1a3833f1d5a1e441a18a03067e016c2b281531d5a0d0c3cc89bb069e1b2c35f86c51ba238fc90646cb869e1c44435886f0f621b2c90647999d5a0d1c46c8ed7011d1dae1a583188713483c906405b868e0cfc78c84af0686151c284850f00b60e243ca851d07ba0f4c1f28111068e0cfc78c87911d5a12bc1a1894d0ed606ec08a821304ba0a5402547959d5a0d0c4da4793869e23da3c8c59120d61bec39883910edd1dce6f087731b011e3e612813118cd1e363c68cd10d4a33d23c6c6a90d46335a3c5cc031b8605b23c4c97d0e491e1e0e892848f0b1b7c17c91188f072bb428c8aa08ed73c64601876a8ebf0fb4221461995ce2bac85d8af087231c0c25785911d3641ac398875f06be0d842a384671e320e44810864b02da3d8c00f86190bce4c2c34c477783aa072c47c4775895e164483586fb1e3214223b9c56522351dc6048831a8edf06ec199476b86360c6491080dc8ecf2bb40e889408ec340842a3475f895e164483586fb0e62440c0dd8c0289eb13d478c82848eaf262451b474fa42615f40c4474d82a63cf23a5c6771d351d262cc8bfe8e8f1b7c36d86e103fa38ec732862881e303c40b9457193aa2b7a06ac0d50ae114b6376852c8e7b102498441938a4e064a327c64f1bcd1cee2ae8f3e86430c34190435185660d42003c0d7000d1cde39592aa8e53177496647238dfe4a0238ec46721251c3628e8f5e8deb1c6c83346d58df64bda363c4a7259106e60dc8df8886f032c21b46c185da4542338c0552499) (q (ReplayFast.packedGroup 6 0x186c30086211b6a090c1ef806700d60684224803b00aa0e941d780530f0a3fe48e28059016618ec6058c8d18ee314c00680c30fa21d4c0178bc1051e00da017c02f02fa01ca029c3a501820b0493181ef049e473c30d8db504860f7c03581a1007601543c28ff9159e3fe41d291cf0c361804160844900a6323463b8c73238a0164059806d001a030c14e8c531c5a1d6c0cd875d034e11b42d3872b19050306127803b03de13bc22380c08487093c0f7803b034a0ab415c8243015e00441c1829a855b0e0c12781ef0076111c7e08245015e417c14dc3af24ae105a0d2c383007601540f791fb049e0b0493191d1064e0ebc22941a1849e00ec64380652576350467440c1a53e0912035c06b00ce0fac0ee8c25026a33e2059c3a51ff203cc8f3406b87d6019c097844e80cf019c09c806b018202cc6da8c7681830dd403340b380aa038c1858313000501ae033824f07d60f7c1f481ef057237cc1218df525460a6c16080b3192e32446438c83055a31dc639844d01821a9c02981a100d6362a059c0b306e604ec69a40b382763532033c3df049e35cc67483e919e611241f58cf9007607bc02a8db509de38447588cd5014202cc5f088e700ce1c0422e80db05f2038c07280e918ce32ac04a84e1034a33f41518d7e88bb38e47fc83030445111e2238453849e07bc01d8010889f04ec6254447a0ca17541ef85f6836f172c0db85c2886f015c23b4425899a366a211c49507dd035639885c501aa170a1c4c713104620f4423900b084a3ff21c0c7110e2e29aa1bfcaed157e144c550437d9ad219521a9c13d02662cfa1a6cc05028e2d2a19bc06304b90cb66bd8dfd062d016602c8025048a090c25b88bc864f119c8e79037096e0252188c4b701e90b360dd833718050b2646b8ae2857f007429e42ad992616c464842a180aa00e496f429982ce164c142403d807a0ef214bc30d08c508562578508841f449c2b0855f121107b64cd89a3134a38a44ce41eb9446145451341e1895212dc08741d395fe2c143198af883a32a8c28c8af0839310442a5854d1b3a1b7432d41ab8afe152a0cec5310a0105e624786bd087e032407f41779b02157445f415f8abe0e643f3826282af1b6c36f862881ff10fc72f843881f312940ac845c81c3171c05bc0a3015a076a03ac6fd0b021cc2034c3b90dba3d0202ec2d7042a3d3c03a86b680b7073402d40139d5a004a02dc5190ef9006e37291608027004c02d8343068e0cfc47289ef13ce26ec0e8815900ba01a400d834313f6016c009834711ba0cfc4dd88e513de07444f3815900ba02dc50080e1138e174c44d881b10fa16dc85d846f14061bec36a80f906961cbc968865d1e92461c80e89c881f30d0c19f834700b6004c02e80b71402006c4fd88dd137623944f781d113ce056407089c710fa42ec50186d50df6206c2db846f0f86174c44d8377058a1aec32e8685230e272407c901b00f60c241b089b481f3077c0ab40e193ce27bc07081770f86206c43e83770b6e0b1423786bb0cba19dc8e08a0281c30d2c1a782ad140502de4dd88e513ce05644f781d111ba02dc40d85b708e2272476b815e816f26ec47289e702b227bc0e880698ef620240348a6f01ee46044eb405d86860cfc4dd834711ca016c4f38159002627bc0e8801b13f6227444c88dd04f215942b4856d0ad6280c37d87310e5a0d2c32e82c300ba1f0c42a8377016e28044a682cd05921d6c71680e10d3203e4355863324b227da07cc1590e2a074444c847113923b5c85689d710e20b8407f877f0ea21cea070c6fb09b6028c056874908ce07840b88ca124ba328a05bc3430026159402d89e713de15ac50186fb0e620d2c1a388e503a2237400d89fb00ba1f0c1bb82c50e5a19742b68569067e26ec0ac8715113a226413c86a10cee271c2e9894d00ea43f44388f590efe0a7439d80b70f4d01d61a3821521a61af410780e080bb0d0c19f89bb068e23940ac87b3065a1b141a9401b8026016c1a38343067e1bfc07c8ead139e27bc4f389bb03a2056402e85650ad215b42b58a030e624054396834b0cba1a1c4e3801b0b660ddc36288ab0f85006e1a18a01067e26ec0ac871503a2227444c8279129a0b34164801b0eb243f44fb875310e20b847f9877f07fa1cec017807480bb0d0c756833f137603e402d89e702b21c5400989ef03a20d1c4e7805d02ee206c6f0894d0292006c03490fd117d05de3d98809065a1b4c426415f80be275a0abcc9f19c206f40b8405d9376279c0ac871513de07444e7834b069e280c968817100ba275c0ef8b151fe20b842888f5a81f303e42a2834302270d1c47240f9868614944da40e7a3a200942f2901081c310dc14c40138686004c29189b481bf1bec2c387311f9a03360da8332818f203c40687b911060e22062c589119902fe1b482b5220901a64f38ddd11c9004e0098511068e0d0c2918069018e161c501406986860d1c02d801300d2148c05f86bf00d20d0c1a3805b0026148c28880c50aca031e2e28799024606d45a440c593ce23940e580c4817f1c0c28884a70d8e3f9c07b810d01c614242b280bf0a221e540e589e7018b0d3c0ac8ddd0ef235bc3d88388817f3d4450140998dbe1b7409080f480d3004c2888343067e3aac4dd40578d163c8a027c177057e18d2014d1d1005101363c988e88067) (ReplayFast.packedGroup 6 0x15f478a47c9820a00923e3c63b23911f062508206810b15d4252831706360d2c08c80848c6f149c7c18f750c6e03948d885dd24f91ef62e2858d08f11a46349869101611bce3798ebc8f77159496247b9824214323dac3d122fa08f4380806100c6148c18b831b06be3bb21e8c3d10d2243d23d9c23d0f561ebe33591f68f5b0d3c2b788968f5708f453647a9846a082c12c47298e5235ec97447a785f6274a3d0c4b10c4d1e76072810e886311c4218479b8a361e7210ac57d04291e5613090b28d1715ac68d46898d121a2c058479383fa09d23c2c07102b51dee3728fd68ef3132c7bf40b98cee02e413e453b8b3e0cca13cc159094a09e2198c3fd094a0564198853a8ecb183c18341e387fa078a3b1c8070a7509e64058fdc817309e405c475da5661cba3adc821107645923acc4a70c4d1d567ab82170416117426940d581aa1cb20c4c4a91eea4a442c081888ea71be431d86e28ea3173402c4749a112343239fc6e31cd2132421c47338e6606d4781473b8b3202c2395c58d0e6114a62948d908e370d7c92146cb837e143a360c23500491a9e12b8e8d04b119be0648086813b01c45ee406b813a01aa332c09d2101196e04e90a680b3027402c4055813a0152006c09d0019035604e80d480cf027403340e7813a039a31ec09d0c79072604e81c88053027401444e3813a138a23ac09d08e9193604e9094885f02742174287813a0a1a1e4c09d07910b3e04e82ce83cf02740f342fb813a0bea323c09d116518ee04e90568c4f02748c143c3813a0f0a157c09d055d099604e82648c43027470f460f813a38e22f7c09d24d9002e04e800a822b027408a4309813a0c222dfc09d23cd16de04e86468b63027493945a9813a4af22d1c09d1e91168604e923884cf02741334593813a47ea2c2c09d0d8114fe04e920a88b7027422d4539813a470a299c09d1e99149604e91d4890302742404523813a474223fc09d08fd143604e917e82d702740b54501813a3fe2279c09d1f3513be04e883089d302743da44e5813a3672270c09d1b3d137604e8d84816302740584479813a35c2012c09d0049117604e8d6c88af1b5c39644538bc6453a168d20306310a7e2c08bca8503160494891a70a9509a604e8677081a0a7c14081ff09ce09a41688dcd09c907fe33b840d053e2dc40ff86d7057609f2140c09d015e028c056828085cf19dc3df872d0db21b5c37e854905ce4242227c09d0dfa1cc41b08f4c889b3c442a5444984c24282223c0f71ead09de13b8e6505761cba075c0eb1fc5097e3cb88271aca17bc12f85cd0ca901be03783fb0879107e1018306865308f439440eb81d620aa13cc2bb03fe0dec68a40b99dc209e484840b58ba20ff425183990aaa02d405c866f0ffa0ca487c43c78cba3fca1cfc3fd1ef90e3e04e86770d6a495471586531db61b5c13e437fa5aa143426e437b8db247e406d8ee686e7103404b86570bba3b0a193c40d012e4a942a54313813a015493780248617160436e86d70a8e192c14d42b985461b8a156c0710396056a151c09d0f410a7604e858101aa0a6e2c0872c851f0274105917f0bc60162140c41109c909e62f1927a849f16042e242438b221422114c3a709a1088e071812683bb3c7409341ad894216aa0d3c4a3040d069628a8d18827f2ccc5f1813f0501068634c872c833f156489e419b8dc2135a052c2191e9d027604e88a9014a226a0ccd07306ed0276445904f1b263ab445288a3013905f65b886dd179505ee2e786330bd904ee2548f6e826b1b9486a412f8ca6196415e92a682370d849684101923e246c2ba893081d71e941414031885200c41bd82290f920e7a06dc53f08ca47e2060c457078d02d61fe892481671b943738a9680e7149c26c406b9ada135a033d143246101960b880f480b31b8c02ac4b7096a0092029cbc506de2f141b88bc680230e3c90a400d8dba1b2a001c03b049e384405088e7000640146524003849e00ec0f7805507d20f7c1f5800d03ba36d42778e111d620284473870100e6000c008805301c646c407285d50c363a7c11186b904f204040828d951d4a107c03380590f1a315c62e8c6908920a8c932405986ea31e45dd8c4f0d4605ec4a04053802213bc01d824f1c2202844738701001a01540f7807307be000c71881dd07d6014c0328d95194a0c642fa9065016601648e280eb07d20fac2e483b31d6236d405a8199118e315c0358c62802300ec1278e110142239c00885d51949004601d824f1c22028447383df001a01540f784ef00e61c0400880530232000c06d81dd0c4e1b8c8e281a5095a03cc25b831901d6030408c819f09d206b465440c187d20fac01d8e1101d617246ca8eb10c0236d41ef80c1023606bc6968d2f1e5234ca060c74101822cd208dc3e90d523ac40cc8db50d7a2322060c13501810046277803b049e384405088e70e0207bc02a80032362175400840c189c204ec08d8c1e80e70be41768ff9044501b639785a680d71aa41bf405387d60fa40ee8db500a60194033812f026a33ba033cc7506ea3182032c03b049e13bc38081ef00aa0c2c00180ef117a0042029c1dd1b6a0fa46108c2f00a6301c95d8373186d014e09d8c46805f25dc1658948801b0fa4035800d1922093c1f4803b00ca33cc95d83711a91003622980c10582498c0f7824f239e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bfa468c6fd0539108e2688495250e108c0db8366919f233c2b1855511a1233e4678557131d0a6e39586fd1612160414d844d08ce105c140802102d92c261ac8074960f1bf414d4ab7875a2ada56ec4a915ba0e0c2a646ad918218ec2df436f86de1ab2495c92b11d6155447744919bee020424885ca94570b04397432f82b20cba478c8f10aae28aa4f6c9ed1ec9066e0cd8306848712bc37d824295cb1d0c1f8474d9bc21d346c04ae38c9a1aea304c0a30c112b7625491ed20b92b4e2b29098959f17549894acb8532107250fca21143e281c8d58a24958f3704881486390c6043a39dc6db12160f2c292459b8b361cea562c21921c50ace159824a958304ac67f81b30b8d00de7428036956f12247a18439171a3d52557c3b31b111f3637d87cc8c3b1b5c30e49378db624da212c48f08850e161c28424954f1c4c4e343a98bb20ea229ac5510a692a663898f5885c31c5c1704a798aba49aa0bac66702e9161636e858489c712bc2714a758e263f52172c4af05c920a62af882894e7157c8974929839607544944a71807e3722232c817082e02b408b8464926f1b8449b929094df38c4536c0470779205637c881494c34a546714a5d8dc212b4255850d060d26fe50e8f428d8f0b144df4627894e3f9c36381050c4d29661d083b1055d0db633e836d22d9205631d88148bbf177c8a74a5185da1c0411e831b024245e42864a458a22172c0d740cd8b02412c0668730946f149c24483ad1f060fbc1fc8db30e8610f250ec3b507461f2450ac45d1ed9283e31d8236856312ac3e44237846e095c12c82010562018c1714a0b89561372349c581078a404c349864693db1b7c17882f30a0245124f4c0d707e5246e2e383e70b891f3629087cc892f14842c38507092e246a4f2c129251e12b426949158a4e3e047c184a9224a4b641d184168af312942ba85788a0b147428249138042105a123c21f048d241e3898e76892f121424b8506909f244c539884e9173241c48a45079dd62ef47124497892e0f4c77585871c4a14847048506805734fc5c08d4f1a1e2fd46a1802b0c0a22e248aca750ac6245234dc4610d35276624384991313129c4c444d58a3a13524e9c3ad088507161b281df03892736315909f0c520f6c8cd45a987a616a24dec3e3000618aa4dcc5a30d6d260e4c18a3c9313147415586fb13110926124825a931302c4776859b0a1125f616d92ec922330345e18b3719310aae96885a30555240e7338e3d0885207e481881e86bb0d7496841a3834615ac557489f892a227c875481f903e2442489ca73122525ee8e98fec92e3122c76b83ad03063a9a4b5c3b5074614924b3c6ff07a6147425384692301252e11b904092330084258919c92171b84179919c88eb12547aa8475261d23b647689190abe242a476c5610ac629e2443c887143a157447649038ac2157c48147f782b21fda4a3c67d0c5125166d28f96845f1bfc117493f8dba4b5a3b0c6d70ec11bce2b286f2926f160416687309267159415f493195a6159c55b492b8ac6155c50a49078ac2157c48348878ac2221a1ebc67f07ae18aa492c1ef0489248e0e0859e923f160414d80551e6e151a48dc0b70b911d8636e85810ec20a6a482c0211d6523e632692ec91d31ff435e48e7823a0c62470c0a305c5237615b825a91b7203435e43a9875217da46bc68d082923368d8810e919314441fa48c381de0c6245fc64d25da02c22dbc5b70bf122ee37e875d0e5e0b0418f48b785d602c2455c35f0d0a40d210dc3b31e8617fc25584ad0435085638188ab04ce048410a47cb9e26444c3e548b38e06175c7a78ee511264384106821b0bde183c1c282f5025d22b62ea87aa8437083410d802491570ebc24486251dca36cc1f748a988f20fca2edc6d70dbe1b7406e80e3024e02ac0df85da914b0c6c451c12110cd22862978602913f394c236c46d01c1226e290909c912b1da41f948938bae4712446ce090d6d1ece1e487010baa1eca445cfc1239e195243fc12101b921ce12291cf11c1176e2ed8245005921b63808681048218a2434c1cb1255219e26e85d908b5169683e85a490cb124c24180b086131bf498e872b0611218e6e091b08e571bf41b0872a90b3193474548578cf209942c18646806f3fd401b808701120fcc7f680190ed1213e2af8904909b0e6473b484b87fa44da424c00307e9060e94e8182907f1bf408d86d50613193435e827109320c2241ccdc1238920de37e867704fa203435a4835874614e2361c6c30be120c638b8ff116ce3a02417c02300320882415d2030629207e2b18a7085930b245624465a0ba119440b44df895e137a40bc4a925ad205622e86e29027048c0e24811813e454a407c6dd1ed920361b0835f0ff9202e33a86b4901312a4371480782b227b23fec487093202c23fac0791cc2377a048c3cd097202423f9c35f01611fc6887863a8fdf0a2c25c47e79c12382c35b47e586aa0d5c05847e3896a12dc20b92670a9513ce00c84f28f93042c3e442d185ea41ec16880928c3b1b7430e850e8fc306d418c47dfa58e134a3eec6dd09fa47223edc4e91d211f667f680b08de70fec29e44ed89521bca118c0fd04610efe74f87ae81cb03940b94119877e046427647d7a53a0fca3eac7170ba23f4a3e9c23d0f6a09623e8ce0b04b51f362c380d48f97) (ReplayFast.packedGroup 6 0xd3c5024bf994b609844cd494594ca251451a4bf7a40e2cc25fac36503be4a3c66f813918fd2cc64ee82e301ae110a27bc5e709ed07de05780a316620b8c0fb825497e704cc63d4bef892a2fac1f98e31192a0fda5f5cefb1b4e455a1a9ca9f15463ef454d434d86a60d3209ecc85027a2e1a5f2cd251a1609fc5f94b8b856e473412b42c1970a0adc5c582c104a92f6e5b08a65146a2a745eccff316052f26126862b246e0ada5e3c3651a5529ae8e38a6a95632a7c5588a4a943f2994423887d143d2d7e5038a090a2a130a58bc6e1162d2d4669e85eb1a25260e6168c37167e30a461a8b5f18791b0e50381ad141110a65fb8d49085234ea25ec8611cee3f1c41384bc854b0a945a844c38eae281c4c18a090942173c36184c2978711dc0578b6c97831a6c1f94b858142028c34e4a298bc62e5215bc2b705c511861f78461178123865c2814b19c5237647082c111b9238634e88e1049128265048a289783127403183f4977f1c4487f4a95952a2a842388a76977b19d48754aa995522a4c2ab89169777296c57b8af923562bca546ca650dca06745b0885f10d620946b78a3b1f522c0c55181d326062a3251cc6e510be20945dd82c91b5e2a841cc85f10b9e28e25ddc6e510be20942f988b120c5289617882b2940f28941a78a0685670974159825896231b5c5ca48b9a31a22e2578caf115862a342228aa294930aa42ce8d2723b646346e84a3d870202cc51a88ff10be209451e82c90be6422c831498d8042104c02a8d0c91fb1c4438b8b1111fa2924038898c857b196415e86529773293c90b899486570cac4c946c78a222aec423918d10de2a743e185650cba1b1c35c4bb3a1f62aec55f918d043a2af449e87c1153d2afe55f8aa10f82250255dcac315461f044a14a9da31a3f12543c7c3247929a634a819d1a9e0504642499f86d6363c12e48f7a52a23da49dc1df14d1153e55d893b133e2a1c2a78a9c9763077c695418d8b3a0632526c04d0eae260c50985cf172e18cc5264baf81022c623c6c78d148121e60e588f483a3023c55281d110f21e0a390c08f03a6492c43e91990aca143c37487210d4629025d6c1af1a552eae0558b8f04912c665e288f494d31b944948b1894271c4438b8a12949b293451087110e2e29a2510c7c11441071694780e50b3a071258dc1df0e224a5458d4571908e217c43e87fb215615c25d4c3d321d22e9e00383f2974b02ac04f8b8a937f11744df4ba386ca2e043ab89830b9e2e5a5d0c2a30cea46da5ccd28f06ca077c2ce8b6105522e625cfc36503be2d845a54b9d8b3a077c1b28b6105522e0469c8d110bd628d25cdc1df12522b8457c8ab51632445257fcaff15ce15bc55c432b953e0cac5254a339f3e096a28fc5a70b8d0e2e1b281df125228cc3ab8b8919c50bf61b281df02523ba428f838b05fa28c24eacc7d027233720c6cb81031a2e621c5c8d903be0e2c8da89d49733320409c8ce096eb02841254b4b96ea052c09c8b4a96eb316409e8b5c85df0bbc29282a516e92e5e3729106972b475c3294b9180422da25c7c0ab013e0b8a5c5c2e325f52e2666786a919b92e06641813919c52dfe7f1908b15f52df64e185aa96f7104c40b4b6796ce268a5bcc6fb0d1a45d25bbc5252205294e38a871714a5103e4308ff1081e209c8458ae096eb1b7c5a885249173211c43e821d11722bac2b78abc96e72c048aa8af696e31cf401241a3879a43720c6c1a303192dbe344862a96db09bc5984b6b934224f457a8abd153e153c5444b69882634323becaa112822b6c3be8a6696cf2a2c550894115ee153c55f4b65a58215c2476d1bb10dd22e68c6886e909f2b0c5468af91546153c4a1481f903e22e44278e2911d92d8e52a8e77151e2a8c48b8a930af2292a5adc5210e752d5e2978afd00d5180e129860296ab1b6c37081c30d952d46205865895db2d445764b538a3a0e8c1e583f496a32a545408ae102be2b9a57ec3eb04b52ba683c854890930f3471888490c592b5e4ea89a4954b2a6c28c8ae68b1f10442c74a2f81661c4451781a792722a6c0d38ad4947b2bf456d8b0515da1bac3454a2fa15638a45708935260a21f24eac943039a1e14546493187322a822b8cad51a2e2a6a2b3c3a108fe0fca164c6331475068e16481a30c662a9449841a383462b5c2b38aba859315c431982c88ae3068c574441b834628f202dc94115422b6c533805b15d90aa64ea82a90ae2159c561440f9fe22b9a202c405081e106a278c4f1063523de50988f7145e1df4512441b9e1a008420d4b0d92d2256c4b088cb00b625b23c7cb0d12e904de3c78143026e302a5a7c6bd0d6e124c24182c31c124c540584b4d926a2b4452d877d152d141e71284610a0d2d262ee87a19a021e840124b47a06e11da5a0c5dd26252cee2ea85da8c7f35646b0863f1a5104c60988b54967349c420a4b379c6a2692599c25120e9181e3038b6f0c0a2dca598c0050ca90af615e826e965f0a8c32a4b2d808e2332303c60716d506a60108019021d06360d4818c962f1b7c1c94b15a51633fc3984b0d92be0ff44b44aef84c22a620e6caf1039a250a559cab3039a2472558c26113252aa62b08553124d06365588aef0aea06320d4caa90352063239cc2b70d3111ce2398738961703f40afc6330b9e057a3e5c5210f95263e24a8e91036e)) (q (ReplayFast.packedGroup 6 0x21f452183cd131a14445d943cd8a420f4c3d084050c5506ce0968217067a0d0c31680f1068a46540d1cb6106ca20448fe812b013e06cc5d7412d8c5a0cf41a1850301e20c1c36d86df05e604b40308525079a068c58b84671fd504b65b08365232a096412e823b171e363c0968b4a8c5b0cf42818b610686362453280f1068a0c04182862d01661c843a1806103ca073c087820f01d2211c43e876703d62eca3b3c5211d391c865b08365232a096412e823b171e363c7678b4a8c5b149c3b3450381e2362419e836506860d143908bfb0a061d0c03081cf121a082c17f8b4916c218b44c6c1eb10ef30e409988f518fe47f47e1462d867a0d1403082ff04162d2400185dd00c614441f2862d16de18ac36c865d10ee082c1a2833d131a160c28681670a9124361a18d8901e20d142818743039e177403180610e422fec19e830705c60bc42928b5b0cba26340f5887794aa2d84059820f153a2aea281c0f10e420d0c19e91950a06015c5b0881119fe04ac3c181b30b8920461b2834c8f0747f409483ff025600840778549015a06cc85784148e4317741a18345067a0c041828237055e140c0308063021e301c17180e9012a095a281c5dd04b2097411d8d7b171e11e432a862307e50abe08589be81e30cf41b2834501e20abc34a819d16c22ca41be890117f60cf45b08365068a041409481df190a04e4672437d96c229940478847147621f47d48a42827b240409e42af81e20cf41a18345055e1c841be874316c21d1c0ef836504a6140c78c8bb10283053c0a08c588a07077c58c437d8e420abc5fd833d06ca0d145b0837d03be06bc5ac437d868a1c840ef8b45068603c41578bfb067a0d946c4872106fa080c1a28b6103be2d648fe85030dba17343c18f531cd62c623c1c3651636243451a8b9705921e0a281c33d068603c4157837d05fe082c3908b6d0156049425986e30a060fd2390c2af17f61c842974143987633840a18b828e43362407882af17f602cc19e836506860d140ef8b61163611843a1806107ca0fb422188ff108e21f45dd87470406082c51e84f500aa2e8c39089d48e8f2ffc1834461867a0d145b0851106ca0df4101834d09ea016c5178a4286fb0d0c19e837c855f0cf41b28343068a0abc2308b6110221d1c3a180610f3a077c0d788519f9223d2408c33d068a0d0c6c480f108c22d8405982af06ca1d1c3a181e503be2c6c4088c551b320f8c2b2844311fe211c43e919903a62982408c3450e8e11841bc8063067a0d0c078830517160b8a3b6c01705651d1e230830501e20d14287c379056511861578305060203c419e8343068a240408584d103be4a3c36e84ab08ba2d143a18063180e0b8c12b876d000a110423042af860a03c46c4833d06860d14157850f0a5d0b0615182c08a1f0de428786a3821e0184159450f86ca2d8458d83790166038c07482b30e86018c1f283ed08862e2c47f884710fa0b8c36b850f0aca466452142e3980e19546bd8256855f0c0428e810b020a132c38282b881e336241a2833d05c603c45328b6117f62904059808f108e21f452188b90dfe0f4c157917b07ea20144858061060e1e844de8405a192439a157c34505c60cf41a180f117f636240478a4101662d845328a431172077c1e98861104e28d41b282af0406082c10b82ff0f4210145e485cd0e860fb45cb85f108862e2450c81cb0732245a202cb6106ca0f4c1f981df1d062ff41a642af85c603c45fd83070dc21b6c36f82af00c20f94292852f1fd6101458b42af867a03c417183070e8e1b7c3708d8906862fec0598a65068a023c423887d16c20d9412e8b8f17523c5c5748a4881e30b8c19e836506860d1407884d9055e082c10b82ff16921a8c129878d83be2eb2351c343067a0b8c07882af04160bfc10b8b4909b20d141b281df035e2d845ac42af8bba0c1c42886e10db6018415782ef079a11840d140f185c603c4105821705fe01ac5a4852e81e30b8c19e836506860d14183819b05e22e643a180610a4a077c4c680f116c22c62171cd8906860d1419e8301060a2dec5328b610d461d9c059808f108e21f4171806103ca043c0748e9d035e2eca3b3c10b020a283c60146a3867a2dec5b083431b1229941828365068a1a8c059808f146a211c43e82e30e860fb40f281df06f2110c4ea8275143207a454a839917c90b8e5b0836504ba09649048b8f04762cc417180a318020f4c8898a4910221132351c33d16f62d841a18d89060a0c041b283450a3a042c08284cb03be4a3c49d863b046e1f241e6839307f62e7c3a183ed08862e0446c89d517b6197435188770ece1e325bdc30506020d0c1a2833d0bba08dc5bd8c0310a2018c0ef8c0700c21e9c0d78bc6980f481c171485187f209741fa8b8f240e2142601c10b0b612dee1a183050602177411b8b7b173201843d3852e9733177412e8ba90a5d2dee1a183050602177411b8345067a259c3e48b7b173130061f98fb304b904f65c3813d028e4a3c61e437d860e1b7c17882c196da481c160837d04a92fde32a8d7b17ee095238ec64b0582001638e800504660802285c6e303ee1c142858b4697ff0d0c19e86df05e22db4050920717160df412b4bfda3fa2c624e8d1fd07fe41721e0c38313a20f04070841c97f7297426b451f81560dac28f40578bba015c7ce8658940b) (ReplayFast.packedGroup 6 0x1b8417482f3065604a477483d321e24374288865d1f8a08c447a413d86860cf433a921102921adc7cf82f1060d03060328dcb000a36241a18345067a0c141bc8149146a03043a1806103ca043c85e80e914ca023c51a81a901ee286409e8b9d1d3a14440d9c84d144503065b081df0c021a841b2825d04b22d2c47089dd251e18e426d83d3175220cc30d90bd0f9e2d4450c80c114460e6469b41498cea484490286b680cb372c002833d06ca0d0c1a2887b12ce01945328b6102a224ec0a483a3075a23644238a4310fa2a748c68dd10cba0aa435a846507ce3dd20a8ce8b0a4e263a0a4cbfb067a0d0c002896700ca21ec6e58345060a042c94782eb173e020485e80f1a51e0d945b0893b173a236440b8f8107f60fb43f58bda80cb177433a9211101635ec4e6400580ca0cf41b28345000a364c09680f102a2052434a819d16c22e1c0d9821d83460bc41bc8306834704b4159414982a203c41a28065000a04b46c98343067a02940d183050416085c17f8b61079a074475284890b86052467f8810829312240fb8b850b8606dc5b0836523223dcc717836b1dfe05c46db86971306052443b41d18bde0a8c5e141a3814a0544078834500ca001409683430e8e011c0d48379077a06344cf8fee82a303c41a28065000a04b46c9833d06ca149c0d18695033a2d846a78151170d068e03283b5000a068c182820b1429068e03283b5075a03c41a28005025a364c1a1833d0e8e0c0408284cd0546142c16040f1868a0194002812d1b260d0c19e80f103a20c141058219042e0bfc0d186ff1136183c2448ea483a3364c5b0836504b2097411d8b8f1b1e11e42e3889b19fe2d2a096c06307d60fa40fb40f180ca0d0c1d1896b143a178410580f0800b01941a18345000a3ab46e5870f07d613ec092c70f0a56372c1a2830506f20632002c33d06ca0d140928005025a1a540ce8b6116520df2096c005024a0cf41b28343068a02945b0812d043a2c6c0ef81d110ee1d0c5ac41d18166074210ec12d014a0014092806507d61184297418d87d60aca096c345000a0cf405281a900ca011c1de847b021e038c1828301068604945b081df06ca2d2c03183eb07be04b462a818c800b04941a281df067a0d945b080050d2a067443c8ce4800b0cf41a2834300ca04945b081df06ca001409c812fa30204ac4b58a5d01562e3c18384d30d2e2bf2002c33d068a019409283ad16c20ed40ef8105025e0414182830100ca0ed41d1833d06ca0d0c5a580630f920a8c60382e304ae00146b48658825f47f46fd8ee920ba0a8c0568b46824b4a0c11b8345024a023c19e8a4106ca01941ca838b1636077c0598a3510e2217c4238a430ffe209443e88b90dfe0f4c402812f043a242c48c83070a1a080c8b78d00843b023c2888a3f1446472c10e412f808e043c17d846901c60fac5a5412580ca08dc1c5834503be0cf41b28477024a082c10b82ff169214bc0d78c39028a337a092c065046e0e2c05284770bba0d140ef833d06ca0d0c18386e10db60bcc0978a59070600f412e8b8f024a04e223bc5dd067a0d14180804706f21e9c29781af17e90e2e19e8b60846f019419e8365068a0eb41d98967046e29945b088d91276290c45c8a40846f0d0c03283ad12ce0e8c1a281df067a17744b580f1060a015c52e84d307d6229c4e8812b015a40da078c307046e1f22032c33d06ca0d0c1a28d8900ca364c7568dcb0e1e144429580f114ca11dc1018305090a24ec27d874307da094c221838b11fe287c43084bd0732285c413908b14f6288447944fb83be2eac09588a6890b013450387c1141111de1a18d8901e20cf453280650e1e14ac28887090db61b641a28d9303be372c7568365060e03dc0d48379251e0acc3a1806107da110c08788ff0d86063409ed2c521da4b5a078c0650e1e14ac28887090dae1b6c1a28d930686077c6e58ead1b120cf41b280f10e86018c1f6844311fe04b4101830504162db4055812b149a04e609e81450272301209ecc1b02663162096c2e3060e0de45c540f191ba19546bd8a3304b101966c4833d06860d14078812d00ca04f43a181cf08ee083c5468a3488ef2d841b2852712022794534413d825a019434a833d06ca2d840ce8b87027a06ce18281b2827b04b4032819d067a2d841b28695170e04f40d9c147187904f619e806516c204b40ce869506ca0d0c1a2813d06f22e944cf8dfb1695019609680f11b120cf41b28343068a06cc101830517f62d840328743039e23f440f8a39146910168458a3a80cb0cf41a2834303660c1410b81a3067a0d141a180f1025a06cc1828b61079a0bfc5d583f50f320f2c27f84fb0afa019428643cd8a4220445d5812a836704b43a3812d01e2362419e836506860d140d9874300c2018c0e783cd01660de40f2810f08ee07dc23783e317160b8c62a8b6111fa083c43088470e8a21f45dd8405233e4b048d286331ad51016059840488ef043c059874306ca14442908b6111fa101610780f7157e2aec2b887bb11d90f3629384d11f021b7425581f7090a361c23b41f7836e076c2e541b3825a0d142878301025a03c41a18345067a149c085810509a23e0416086dd095607dc23b871d17ee1052096c0f11b120cf41b28343068a140c5328b610c5a2fec059812d0416085c17f81b30e86000c0e7820f108e))) (q (q (ReplayFast.packedGroup 6 0x177440482f10f9225ac7b5438b8cee495435a92050046361a1bec51d0ee906262938188817319dc37d874b01710d9633b80b981721cb21a6c58106160a7c193842c8303072c0c0432b881a3fec27142fd8396075449742e395ea2a0c5798af9121e2b42169c7110e2a2b7a160cd17098e0e6453f4299892a149c0fb424991b22b5a11dc2a3101108de24589d28467157451842319536158449c41c787323d7413141c5954a069a0a8c047007e073a0a7cac31546145455d414b808e0fca09eca97156a24d409cc5150f8104de07e899282631d0c1f581ce82570ec430b411f87461f22078c943134a072c42740c18bba35ec04a865480cb2a5c5688a5b248e24d2026c11720b900f63308abc806304dc0988b428057001c07883f2800b001419e836506860d14032802b00620e544f6803d0916399c1d883a1075a1ad416d80ff08ce1494326830704061434129811f1b263ab438781df0a2201340608b3f0296306a026c04d140e03f4261411f89161ad4233833d06ca0d145b0811f131e14843c1834c823f0eb445081df023e229a060c147028a2d7201ec345006200ac0608ea5007a364c756870f03be04a4092c3eb114d00f601880c11d4a00140158065068a00f40968e8b131e0404290820b042e0bfc3828bee807b030405980311d4a00140328343068a0cf409283e9007a1ad40118383145219741be4125868a00c40158065000a0cf41a18101041614342f78a2902790406512830681830014564802b068a05441c581df00620d0c7fa833d06ca0492018c02b00ca00141a18345067a05040608ead0e1e1c2436d8307010e0fb401840878d6a03c48ac4031868a0cf41b2802b000a0d0c0328141010e03046c98ead006223fc38785110e12362436d83070406053c0e288fd12761b640ef813923fa0ffc094812b178a050c2a48021015602b4080841b07b2092434b83f30d6611bc303814b1ac507160ef88e0829f0134503875701fa2d7c1cc8a05143505062458e6708860b6c3a18e3d0eda0202060c00500560d0c1a2833d010e03040a08149931e3a2a0a0c36516c2077c092cbfd027103061a2833d06ca0d0c032802b000a36240188b61010e14440608e8b21d612542908ac101e20fcc8ac8061208e0c1c0928525162e119c729841302822fcc619414186ca04e40e3931f0b5a2d32092c429143103c694e876908d6008c1c68b951ca503065b0836503be03040788138810f39ac175808681e30d940ef91fd178a28d4511839912110306619814519b100c65fd802b868a00c40238343000a0c141758081024a019419e836500560de43ce810f031a0acc071812d03be2d840a0885080570d1401880470686001418282eb0102049407b833d06ca041426783ad02a2077c5b0802b07d20bf447a81410396337a015c33d068a0d0c0328031024a0eb4002815116c2077c1d184cd099e011c18282eb01020d9412c82b304ba35a46f281fb04661c1447080f1090e0f6c3598655082e030401540f187ee1ad41e7808304ca1a7a060c14f176d00c61828065000a0cf41a183450bfe03041bc80311b263a2c87584950566263c4ee80610a421094087870501d2233481092d716c210941078a5501661b1a018c34501820de40d48305000a17fc032833d06ca0d0c0ef82b30e8601840f2879d021e03c42f391b10dd204f4756870f0a220f941f68030827b02cc521837d1476199c51f40f185661d0c17581df0bfe0d940788ead0e1e1c2428883e507da1ba4018c6b51c9e110c32e824b027a2e0449d8b1b11fe077c4ea80310b5a3f1494a854e8063077c4948cd917aa331c66d860b006104f6509848481e31d0c0ef836516c203c40d7852f10a103c63a180f1027a121c24583e318aa2cf45ca87fd0532105209ec36516c22c6c05986b50886197413288ff053221ac6b791c1148503c61b28b61163602cc3a1851107da1ad4221865d04ca23fc14c898511ed0306002834502a2041418280050bfe01941a18345067a0304480897102522b240788b9e81830d140858343000a0c14082830100ca0cf448080c1027a2b240a4413d8d6a1adc1f683e305a604f20a4c9010e0a19e433d9157027a132c5d0413d92023e041f781c50ff9030612e8259054635a432c8b2f253a2e9a032c005067a0d941a28dcb01823a2c24a898f0a422d845608065027a04b41a6413d80ca00140608495068a3a2c4c785211582372c19e8b6121d60d9409e8253069904f618382f1027a0f945994065800a03041a28e8b131e43ac19e8343177a01946e58301060a27749418149025a011c12c810f01d202520a4c0b316c2148453284950886083c363413d84b23e341f940c180ca372c0028345067a03041ca8149027a29940478231040608640598a35128a2bac54f8519097908c61a2833d06ca05246e58b610182077c1a183070dc21b6c36f813923fa29647fa8b18829303046e58065000a0d0c1a2833d06020c1402381a906f24a0c175810f077a052405980e9091603fc4bf922d07f6197433f8095011e1a9c5658bda81830d140ef8dcb00ca001419e83650686362405980c1027a29945b08a35011e04e442f91fd104a08c41838203042e08dc2458902846f022450c8bc5127a3f4448b4231868a077c19e83651b960014060813d16c236241a18065027202cc521808f14ca) (ReplayFast.packedGroup 6 0xdec28881af04e6035439581db1b2e3bbc2f9437b94a6462405988710efe24245be8a93122e072c6ee436581ea0abc05280f7209e294c8c480b30862288c50c887113860e6486b42af81ea0414085842501ea042c08282af1b221bc426582b8855f03d41a18365041603dc4c392d3055e23721b2c0f5020a042c151834306ca19dc848838b0ca50d9607a80f70686261c96988dd020a042c1518343071e12f43718023070a132c1bd836501aa194c135858d1dde199423c85f380c60fc21c7c10502160a8c15780230e4e0d946b4826b04ae363c9224365965e235c32c40f586860c1c1018219071e1bf41b280f5209e17165299189016621ec42f88250862422c96081a688632ad40328515152d03d6827838f0dfa14241a18365060e085c1058a53137e2ab4029c343060e082c10c82171cd626fc37e820317f603d42e28395086217cc02989408be721e4029c1df0be6093414b80528be7077c1ee8b350a222bf448882c50c16297c5798ae710d21b944184431909e17cc541899b15c22bdc2188934871f0c1c10c82030686413c1c78913121e0d0c183904f12261ef42848b1501e9244e73588a191ea228451140f5860e085c105834314ba03d425e490f94a62ab4486c463072a2fea485cad1152e16f425185aa9213297c5238a4b14b623ec5858a66896712cc56349059b9e46245be886b15262a7c53b8a9b107644c20d9cbe903662862481ca11146a261c5168fdd147d23f63738a2291ef3694428c5f11f2e173c57d4463946a21442f9424b8496118c51548f385fa247449789270a2e437a476c995132e26646a590de91c3077c47a82fd130e01c45f08bd70bd62f3246eca1911b2077c47a88cd85fa1e1209bca1911ea0bf45ee8c2300e204da3f1c581016e1f8c14085471226499a45cc38f0ec622e448b4763841e072c4508b6b1526264c53b8a4b228e0ff40ac80710ec50e3e1c7836507161b5c84848b991ea228607e8001130e01c450c489b8532149c304488591a624f449c8651126921ee4a081cb16cd21e649c8633126921de1ca8f4290a32904164c2c91469213e0ef86e512522c8a3dec6d91ed916f654b851915c109ce28887bd1489078e5418ad1156a2bd40f18ae0827f0dac39982730b7a04fa426c7170e26298a0f4c9a103d230544cc48339afa37f43974809825220220afc991133a264c0af899a903f2644469899324ee2c2c4cd47359fb63f640f4406d84de36f405580af0d1e01b439a40178032005c347868d04de105432c481183be20260d7852f20d114260b881bb037a1cc217dc02505f6038c284480580720aca0b0c59702c11fae860864c8f9f38c46a847278e4e49ec32947c18e0208f493a40bf8e060bb40128235062e02fc18d47bb9eae20e428647b98e060bb436a879121b603fe2458e6705b603fa3d3c10b020a10b23c1c72b0b4502fe09180be8edb173444246c7847209343638de90d7913de1e584f68e1f1c3c1f947678dfa12fc6e087ae8eaf403c88e82e48e97015430b47478bce432a390c3050e3b122c10b820b05da1af435a82db049a0a94132811d0c6a0c5419a80f484a7117403583eb09a5021e10b820b05da1c0c033831b0bc61ee2015cf9f04a6021c015847d120a2cba387c47d07e91c163b4929d14510ef675283bd0bde28a2363c24d0d6d192e17683451eae25fc24583790e061b1c3258067165a2702363c43f13ba399a041c0bf243a020c8d946c38cae361c35a4697a3de2e5432a86792595131e176834506363954263467b9eae041408582a305da0d1419e84a917221f2411a820104d619ea344c65324f610540568f03063919ee30b831d062a070478c905c8cb71b7430b92251e3218e66eb85488c5b0fcc1a886bc854b0a8c15280248c57001c12e44c39af636f490284c30629185e70b921d0a91185617380048c0f19dc30383650d761b5c902909085cf0b9c2cb85950c9a4952241c677091e120c30a90910dae09f4972872c8c2b3e746de80ab0b3e1efa303c3651b0e2c4222bc6770d6a3fb492a838f04e218847cf859708ae4242243c10502160bb42434601894e134c082810b05da0cf480884d105460e1c2f3854f846a153c12b45c585da109422e810509a5131e17683171eae0cf470584c68b871cf42f3900e8b5b48747b045718f32171409192fc8a9f2e3c9048e0b005a0802295c6fd06be38da287c5e700b1142e00183f88a0708e412c44fb802a03a409083c31ec200a490e44db841601545b4850c85770b0c15d8654899f1cac2c38798853b1bf4288829d072206ba263c31b0987079412a44bd8546009481686530cb21a3c137448785464042216c42d004912167ab834505da0a943e48235040209ac1d68b3104ad11de52e806b0dc637043b2446189522024230846ba23a4b5a230c8091ed63704307444d9eae041408586fd068a0bb421687c9046a3b5c25f442d874e40b4045442986c20c62212c6fd0546106e37192dd046a11721b9c2ed08f61034183820b057a1b7436b8f5317963c641b9922487ff173c30a43ef8d1218a21f2c3e507cf01d43958581160e0d7c79b844c86e734541b943e58dfa0bb43958581160e0c2c226805920de082c91143db800a1604127829d25620dac05b86d90cb64a421e7c8ff108d0f361d68bfa821312a408492d6871b12a45c880050df2)) (q (ReplayFast.packedGroup 6 0x264a131c2190df6098c1bc82b300c62e2c397824b1e0a095a131c219060e04042ff86e105e60fac1ef919c84a31bec1258ba504aa0ccc2cc87391f161cba127c1e3109a06cc46c80170df6129c1be8aaf0a3a03d437288470f86460408582fd049e0bb4295825100460f0c2cd806316a509461769181020a1f242868235062e0d2c8918256849f213446c80f50dca21ac41d89031431078e0f180a5209e06cc127825101ee005c1c8815f81662364529805b121607141e7887110c2207c31985cf10aa1ffc4138d6b02be2a5428c82631501094600b82ed08a614ac37d8f570416085c146879116f2142420a865901320092127c1e3002e0bb42299011230217943e4415f8582057c54a8d6a83c7005c0f180a5209e06cc0f4c79111fe294c02d81c5146a04d451183991431078e00b86fb094e14748c08105021611a415183cb16ed06ce3e6801683372ae454d8a85088a2b9a0c0d31f1b5e18cc49840cf909a2a0c49a899b01aa033a09bc0b3109a21ac430883b104e04dc09fc851263e422c5808a8b1fa22a8209bcaf515ee2bcc06a900c81eb2a0c57a8a5b126a2b4406a815907fa19b206acbf915e90276233872c80a71cd48968717131500de1a183070db61b7c178824b01ea00c66038254802f413c0298017006200dc17686fd011206a41bc829b03be14bc04e860d082e03543b38863002a00e40c382971689035610c893f0bf102760188017006e0a6c17686fd00a6022429781af06864b4c46c81df065a06cc10c82fd163a33345ee8cc504fe07a2044c465205a205a029c031002e00dc14d81df0dfa0bb47ab820b0432085c2308767049a413c14e852f1a5601641b0927d1b8205b201bd04f011204dc01b852f035e0d0c0ef92d3130e23d450c82fd013900de044813703be236407b80d5068600dc02940d5802e04dc557834311b2213406a8a18826f022401880170b024b1448a81a90a1a0dea044d04f068600c400b813f03be23640c081af0a5e04dc3a18089002a20220c0c84d09523dac097839515ba080c1058219042e118c05d83a3004a1af40b387ea827f00c400b89370fc60c1c127904b0416085c02a929107da22d44534031a09e060407b813f0dfa005c1a182ed065a14ac018819b06f206a46cd86e30bce08640d182eb04ce430407184290161068e29781af155a07e402d8b7d120a2ac4593419b802e04fc1a1818125a603dc37e82ed0062041408584bf046a2fac3e4845d205a38c41c985d902b6061c1b0880d07e6018c12889b8830f1bf418c8dd70e61056e55681df03f20bf40f186e510d623cc476883b02b601c45458a85148e0c3c5444181827e0bb429586fd0062077c00b8f5704321d9c00188a7061a40d4398875d0d06248a09fc13f0062413c1a180f725a60aba09fc181209e0d0c4f6813f144603f447a41818062005c827834303be261c47a82fd143201c40978e6b03e22f4451f8261142104be18386e105e2134c0c6819a81ab28d4372898714820b2416586b108e228c2018d04f01aa00c400b812f05da1bf43b38235030206a43a34181825e0bb400b80310ece0d0c06a8f570406093474585c4825f0354018812f01ee0d0c09fc4312312261c50c8a230732270c26288010f0223d40e58186825f00c406a8017068604bc5208037117104be5119189016607e444288710ec6072c07e877f2269035606a81299136018c14c40d58686005c018812902160c1418080d50ece08d44df40d58a5203dc969928f130e2864293812f00c604b40fb8f430db2035447a8d9712560ab2097cb4506d602dc6c78699027d04a6018801702520bb47ab86fd0416085c23b412980e6149c097812d001d01b6183819b05e2068a018c219068600c42ff921905d63a2c4c790eb0f060632018c0171de62abc10c89ed01ee00c4176852b1b120e54096825d1b1e09cc0368a8b14ce2a845808adb0fee2502036d18903f224145be86c5153e2a4c5478a771496245c5588330806303dc779918903f223f443887ff1446270c26283951b11005e01882ed002e0c0c17882f303021a8a00bc18100620bcc176812905e21b8400b89371a1a104c012904f00c2204200bc03105e20bb436d834300da060436f8655002e022482788a0830300c417f830112d6066a07ac09f014614ea018d04f006203d4052818105ce06ce18280f7068621ec059820f035229b40d986fd0a560a74484815f05960e2c57682fd10610e2e1f2872b160e00e423c8894836703dc1bd81af146a242438b81b286f70de42c092c50d45060682780f5060e115c1a1830700620294059820f042e082c10180f510f606041f2829d03be14bc48482fd0e2e0154611840f026615946318f190a9106061a183071cd600c405280b3041e085c10580f506f6144429789090e2e015443892910efe054c47a818101fa288a1bdc3db03be06bc09b4365842e3a9426d403181ea0d0c01880f725a60414085823b084a1bc40c482af83be2364029c98711ea233450c4031814a03d42548307209e02ec0188f4509521bf437185cd1ed63dd45c88307042e0fac8278c9511b2077c1ca82030686229c78c854d00a60fec38b8a471316296c47d80710fd100c67b58f7509522e4410b83eb192a077c30a89d114820b2401840f5868603d407b82af06f206a430380a514da0d94827852b0dfa) (q (ReplayFast.packedGroup 6 0x60600b802b02be00147ab82170432082c1b28181033608e40018055030a3c640028f57042e0bb4371854909b6178c0e08eef1152050a0cdc017005606040c28f19000a3d5c10c815f0166083c1a1821704160bb402a83170a920d2c2b280f1031b1bd44374185800a3d5c10b820b05da0c6c18c82390e95060600b80051eae0864015815f0166083c1a1821704160e0417686d90dae1ba426d8181030a3c642a480f10aca21bc4388101069e478c8f587ff149e0e640d241858622059c18a823901b2093447441818e963554980415f800a3d5c254875509ae3db41f583a303be143445381439e320474574413f80aa11ac02c412d9e3249f208fc00509522e44082850d0cf5035617683790ead031600282ed201e12bc7ab820b0432021c41c911d1a19021e0028f57042e082c38182ed010e0a3c11c81210e963d8205fcaf515e603548674083821604140158219014a11941d582868057005c002802b1bb2047c1828017000a00ac38180bf023e033c11c8379010604b40d485e714da0d0c05992d301ee083c52a82ed23de0a8424f80c503be211c12482fd0f8609cc12e85ab058a48a450640c58a4215c42c4836708f20fc2041c11f060a005c002834300561c0c05f811f019e35ec0d4837905da04b453780f7018a1a5c36186dd010618ac0f283ed07c63152041c2390e0618b435e808306a20c6427c83f8818b35ec11c80d90dba057c29081b1018a11e2096c11f017e005c002802b0e060bb410c84c70bf208346c4823904ce176409084fb1ec20f7490e90c2823f02fc1078017000a00ac3818a5505da3d5c101820b0432085c08f813f10721eec3078067079617340a18b97030225ec363915906360c5c09187e6823f005c0028f57042e082c01582ed010e019c00182a3024202640c688a6819f001418284c6817f005c01589010a3a2abc00284a709a6042c0828343023e0e8c1058601017e0fa43d440bb94be24e41708ad48057005c002854500560c1405d402b819e083c015801714aa04b409f80b3030a227c154884710e221f43ff8af103361bd485d81e91ba1061600b8343017603dc06781d1025b005c00280cf00560d0c05d80f705da099c6c4801f01c63de42618319098e37b411c8e23243a0da4056869f025a227c35a82a907d20612096c1a31e0a04b412e40cf8056005c1a180bb25a603dc52a810b019e082c10c813f0dca26fc10040cf8176042c082802b002e0d0c96980f714aa033c2db813f0dca227c100c2a911b216740ef82fd11e62f7c12488ed00e21bd48f5886e83d32c0c1a78a62819f005c00280bb021600ac1a192d301ee0bb4067815b0a9e26fa067c10504cd02ee00b80050a8a00ac00b800506863d5c10c820314aa02ec10080b3041e227c15481e9019e211c438931f10fa1ffc30c8af10dea2efc85d8a6b08662af2100c017000a00ac7ab80bb0432085c105820300d60e5444f81e991b2050e52a813f0dca23da09fc10105c502ee0158017000a3d5c10c820314aa02ec059820f026f211c430887d104e04fc5dd40bb802e00147ab802b033a1a5410b820b137e0aa42ce81df05fa33ea015c017000a1514015830503d2005c00280bb041e0d0c05280b300560de40d480f1098629b409b86f50dae131c361865d0e0a18b424a814283d3005c1a180a5017600ac07b81d194aa083c059884710fa2eec43887ff10aa03c443d8b652356198c319912d131506c60d88657082a49ec07041b188da1a7209bcb39172900ae05d8017000a0d0c0528f570416085c2a28137077a00aa0c6c1b102e100ae01580f10d6e1bd432e820f016600ac0788e8b02870aa45df41378176005c0028343014a3d5c2a282030b8902ee00b80050686295417680bb01ee4b4c082810b0546106c37486f7026e04a40a14137802e00141a182ed0176042c08282a308361bdc37492d301ee295409b820b137e050e15488d90b3a077c12482fd16422f7c476886f11e60d3c0388a46826f0414002834305da036409b8b6d240e095a09bc023040209ac344869d015a0da418e40bb802e00141a180a505da3d5c10582170a8a2fec22e825307463db405d82a911b216740ef813725e21ad435e8679049a0b6c20a8b950dae47a40164137872a080c52a81d1026e1734453811d031a0c340a1810103671b9472b418d8fa200b209bcb6d015e2d1a080d0b915f1036611a823916d9005e1a180170f22005c09b86d5031a040406c8017026e02e40d986fb03c7218c1bc82171009040600b81370daa04040c6c2ed0a56046c45f4101802e04dc05c81b30daa106437d8101042e063439d84b30a1a3bec48c418d85fe082c37d84b30eca13dc2869159096209c424c87fd0b361b2c1554101860e040436f82f105e60184012873b031a452a06cc017026e1b547a881e325a6077c0f482ed0a56046c32680b113b2018c06c41e983c604dc00b8105094e1bec28e919d0796143436a82eb04e226220f1d181002d06ce36a86fb043227b46c485f9008e0e1c1758271041a166c15580b105f60d840c64137a09e078c0d9801711b2093c1318137040607a47ab80f70f22057a0f4c1b3049e098c0f4801684c7093c0f1884d0366236400b86fb0432077c13182ed0a563d5c3c880f725a636243ae805b072a0d2c17e82730dce39dc4238a8724ed09ce53b89170f0a) (ReplayFast.packedGroup 6 0x22e0338025054a44741c3808a81e31c5c88f40eb81e208c40758561126a2504469887922be24f2075c993152e2a8454f82cb0c6603aa078c8fb0ac2292a041ca5f14b6422c533406d9496293c4578a568063005c018806d023e020c07884590e7a03543dd40f18106047c03680310dfa0bb400b80f10406082c10b8077092e142415283050132019a078c0831552294c08f80b300da00c4176852b0dfa005c7ab80e5035203c402d81c500ca43541ca8b31025e29c4431412f83be14ac5bc83370162166c1b0881281e3161c290857081070134036c0310dfa0bb400b806d0406082c10c8217010602ec1b980df8e7a143a05dc0b314a610c455480c902be36944588a5f027e24e2041c06d00620bb437e8017075a2fec08291f70006085c1058beb0a56061c1b08567004901b601882ed0a561bf400b8f5701ee047c0368379035209bc05d8373053a020c1f3884d0bce218c24f852f011e2cb401f85ab16622f8c4c940bb835202cc07b86fd14a610c45548d9b0dc61734064815f1b4a17b41ca8b310176077c29781af2372029205dc6fd0e561204111876b017503264a091a503961df205dcaa90862294c05980f702be36942f68395088637dc52280a595521c645be87c5122e264c16581cb06ed01b6018844d002d00de2ab82e08063005c08f803700da00c4101820b042e02ec03b873d0a4a029203bc0b314a62aa402d8065038a45ac42f4031806e1e44036811f006e02ec04780b314a6261c02d81c510be2184412874500ca18cc317839500620de409b80171ad611bc2214031823e01b400b80370176023c52981c500b6261c37d83070dbe0bc412580c90e76018403b803104a101962de806481931b7c00b851100ca194405f82ef00c201dc01840bb8a42037a036c037009b3b5c00b4037823e005c0268a41130e28d4164806d0a5e06bc04780370176012c101808f0d9a21540d7852f0dca077c896865d019221846d2825f16fd032638b8777163d02ee07b847b01e2288a025c0170e7a0c1c37082f30a4a343403083b100964a7421a83f0806f013408f806d035e28d4520808f130e294c0d381750ca2080c05f803701ee2df45114037802e0c1c01b82f105e60184152406d809a047c00b806d0406082c05d873d0f9204ea05dca350dca29041648a53139e2e5c48685cf01ee21a405d406d802e013408f8a41146a261c09780f700da12a4084840d1f06144442680c9046623d2064c6e5249621c4442881b0efe1d34573865115d501b6026812f0216005c08f8a350dca2904164898714a6273c9258855075a294c4e780171fb235ac32e846f0872110c3a189dd026e020412a802303f6028c5fb841c809b047c00b806d0192080c24481750b020d3402641758166294c2188aa914823694202415f886221e43198a5f027f2a6c56a92c1248d032600b806d043a03241bc8137039d038620e8da301c104de3a189dd007e09545ba80808193005c18386db05e2073c125874304aa032415b8f050e5d01b600b806d042e04b6293812d0f4501b600b806d021604b61d685270922073a08fcac5002d03c642686e710d620ec0d68ab9149e0c3c55e40c58dc20bcc68640bf927a298c56c9247153d029622c873d095e179c881409b9c4a3bac2c3868506c606d4894404da09600ae05b836b0d321cca00cd1e306a5005e1a2833d002e0014015804d0032031417684af0e060b948178137014a047c53680cf0472185c7b08f1909ea079414284ff07e901362a280048033026c00b802b000a0bb405f8019009a082c10c8217027d013601580bf002e0014176809b003202241a184c7046a01345378083096a03dc0f0803901e2227c8a440f181e21bd4059820f070206744388fc50ffe0d3c8f18fdf149d020e96b911d0dc501366c485f9074a1b7409b4019817e026c01586d9026e06a404182030dae026c01586d925ae02fc09b8383228a0064011929d07f61ba400b834325a603dc1c089bf1f02236402681df0a22092417e812d12762e6c66d8fc510de218457f88270c0a22c2041c02b01361b6405f8137010606a209bd2d7082e43b405681170a91020e00b809b00561b6496b929d07f61ba41a180bf25a603dc1c08083122a11940ef88d900460e8c12482751f020bf4288812d009a24ec5cd8cd91982332c66d8bd51f8a21bc2f5827f10ea2bfc0ba89a0809b185c6ed80ab009904b608081e9069e29ac7f940bf81360c1404d8017000a0bb41a180a50056047c05f8a6f098e08e46bd81370632057c36e8659253a04b20afc0e305da196c3714137868635ec11c82351bda185c70b874b0dba12d40e4803901b20f6438740bf81360c1404d80170056047c0028343014a1b6496b841314da4a7436b80bf025a0c540f28258825b08d46bd80d90caa18b424a862b0d660fb43c640bf8dae1b6415d8616813700ac00b800505da3d5c101820b0432085c0af820f030202fc363809b063604b402c409b802e00147ab818104060864015815f041e02fc363889f0db2026c18a8f190a92070457440bf81660e0409b409b8dd21b640c08017000a3d5c10c802b02be02cc1078343042e082c101838106961d2c05580af017e008420b85470aca026c44f81ed033a211c437885503a644b458240bf8dd21b64686816d07f615245748565113e067405f886f17b1))))) (q (q (q (ReplayFast.packedGroup 6 0x5c37c809b0f262abc0268a35020a042c084805505e20c0c29285930e7a286496988e0814b077c7ba8f6b13a2049204dc087071a005a045c729002d021e0268017010e00142ce82a905da1c0411e90b7062e47dc0dc81bf1c16007c00a8021068a038c07781dd06d238542ee80af058619cc5ab8755035e18fc05f408794a6013400b86f9011614bc046808706860bb411e90b7097e4a0c3d7834501c6047403280b30b9a3d5c1018da50be20f443da83950b3e30441fc80072025021e1a2804d0116288c373808d14a6021a045c0170df2294c026808b06860bb411e84bf068a4a0c3d7801f002a04144e785cd0bba01ac7ab839504060eb40d980f481170d140268aaf14a6273c51a86e5010f21ac6e38a11145a04bc5188e49144d013604d8087002e013438082ed047a0c5c85b81bf06960d0c3d791f72406088c36e85cd0bba49f400a8345252215342a4884d1bda382c1fd85650102076c5a7814f01161e2433091a5157d026e0438017009a1c04176823d062e42dc0df928306861ebc11183451eae080c04d8369015e0b0c2d3851f213e1e6204dc43115521c0411e85cd216e0c5c0df8a5301660d2c295864f019236942f883950f6a11e460883f9058a144438c80a50f8a05141bb408b93422c0449e82cb179d021e02680170e020bb411e8317216e06fc3d780518446203a026c345009a005c00280870df201445118a11145a23d40f59246810f005c002804d06861ca451b4055802e18ec37c88150dc6082c4a5404d8686005c0028729009a0d1402a404d878a1be40264083a506005a02ac017000a1be402a82190baa426c5578b2d13d901563948a11145a23d44c38a19146a28fc13c8a2680a31224066404d8b020a043b78338802f005c2a28017209e001200bc33d002d012e240843e802f0d1400b401990be2dcc4128b7f003100c61a787948033296c579899b15ea0b2c0134017802e00c4002834305da013400c804b023e0144105808680a3001438182ed002e3d5c26382350eae218c0d4809a809700c40028019009a012c1a180170e42192a00cc05101ee020c026804b00620d0c08f889f035e0e04059808f10be1fec0368abb00320d3c2d581ad0da62ee2028c083009a005c0258031000a0bb47ab89ed0416085c44f81af070202cc44f808f10d635bc3638abb00a22dc402a814306220c5419a8e6680a31bd405f81c50cce0142041c083060a01340258f4f016600c40418343002e11ec554808b03be14bc0d7859d055233dc0e683710319022e55480b301ee123c73389dd131e110c288839516c5020e00b804b006200141a1871d1ead01361a1813f0097022c0268031000a020c381804b002e06a408f886301aa026e0238a708117020c018804b000a0bb41a180171eae082c10c8087842e022a026c04d0107021c041803100960d0c00b811f017602cc0ce8381027a053c37a80cf011e08c40a8810f01364b144c98aa123c6159416586330805033e1c0814f0dea067405980f710be00647e287fb01360d3c023803f039e01b205dc087023e00c404180f7009606741a1838101662aa44358d6f10be1fec0648b65029e057c7ec91ab1315026e08781e1258a4b5c2b283fb177e08c42b0892d1279021e0418305002e020c0258031000a0bb41a180870e7a153c3e440878062012c0ce8695002e2adc0ef89cf0b3a0aa45958cfb039a1bd45df4083809600c400283431eae080c10c809b016603ac0ce838110be21ac4128d6f01062eec04381d30dea3062043cb7f16e5012e018800505da0d0c00b80bb0e06012c24380cf0472036436e80df042e021a06fc031000a0d0c00b80bb00961c0c24380cf01b21b7411c82ed010e011c01c8b3104b9021e1bc81a90e06043c27d80e3063237b41b481c3010246cc1ee83e10885012e002870305da3d5c043820b042e019c36e82a30132012c0b840bb802e00c41a180bb01be047c05980f7070211ec55480c910be21ac0af814f0ff635bc5b290cd0cc63f6459b40df802e00141a1810502160a8c152820b090902ee01880050686005c04d8373013600c40028f570432080c05d409b879a005a025c11d262d00c61a180170062012c176852b0136046c36a87b90cee2194571409b8136012c176852b0dfa005c01880df01fe047c37e8863002a011c01f8187088611041b084930c4104de0d483790e8d03fe1768017020a47dc11a87a681bf0bb429586fd04fa0d8406f40b784460c6a04dc04b05da14ac37e801700623d5c4f6820b042e02dc04d811b01be022e41c808a81bf19dc43286b4816f07fc06f409b80963d5c10580310dfa0bb400b809b12fe39a407f409b8cee02da025c03100961e4404d813702ea1bec08f81e2826f005c095c67712fd026e01889ed02ea012c00b809b0daa261c733897f09160b6c32e867702820194059808f0a2202fc3ea8a10816f120c35a404b802e00c405b898702ea14bc0d7818103fe012c1bc8305026e09d45f182db12fe122c2d1812b0b2e1e740f08548809702dc0ba852f030200c400b8e6712fe122c02586830c05060605b81750a5e00c400b8e6712fe122c16d86770d0605060958081203502de0188017091e0504066904b0db202dc73392910c9a059c9334141828225fc07f8677078105d6018813f92e2005a018c343006104be516815911e9) (ReplayFast.packedGroup 6 0x13600c87a3002f0d0c02d801700321b7400686fd01b601346f3836103ba037c07081df035e251c06c800320d1013606d8019001a1bf4176800501be01340ef81af01b239ac417828b2636232c3a08f1902da027c0568361093a142c18f40e18032016c006800511a2025a06fc00d00b6036c00c86dd0dfa3d5c17680050f5e3a7c02484d881b7016c06c82cf002e013406d8005001a0364735805b035e077c00c86dd0dfa0bb442484b901e61d0446540db80b612b4255800d09ba3d5a026c017203e035400b92e9000a003400c88d10dfa142404d40178686006402d86dd001a1bf41768005002e013406d80df035e077c95692c281bf22ac027c04f01b1036e02d84ab009a003400c86dd0dfa0bb400280d901b601241df40db9d6600ec06f404f924a1eba026c05b0dba003437e82ed000a036410887af009e37c40778186802f006402d86dd001a1bf417688d1009a4c748ab80db027a03b424a801681b7003402d86fd009a0bb44558005095a03d406c404d80320034468805b000a04f4026809781b220bc3f7404d801a1bf402d86dd0e56077400c80d505da0014256879901b6196445d814101b100ae01585c88033016c00c852f001a12b40ef80d90dba1bf417687af0006061c19088a680330d0c00c83c5001a1c6c06c805b0dba0354002804d105e0a2c08f85270972025c39586fd05da1ebc0a680e0823f0364002804d051620bc00c805b01aa003429384b925d20a6a026c01921ca006480f80d5009a003414d86fd0a120476002809a809b1a1c92b40198686016c09f852f095a132425484ab01b21b7406a800d0dfa0bb4002804d0286006408f812f1b92123470d401984061bf408e81f9255a213c46c80188287003406a805b0dba036409f852f095a1bf417680050caa1a3c07a413f868604f406c800d0dfa0bb4002828b027e01d40a0cdf123ed04fe06c813d000a0a2c417805b0a4e12e209ec05b01b2003437e86dd0e560774098c211009f1b7417680050f5e013c122412f88720fcc39f8f68823f3ac43af40ed9d4a1f3a02dc343001a016c076812f05da278c06c80050442012408f412f81da016c00686fd000a03640f98343105e088401d80491d6504960d781df118e25246628ccd04f6334a032c26900c9047e17689e3000a088401d828b097e047c1908186823f0bb437e877107e9047645580f5924a47da076c00d05da1bf4371800501ea14bc395811d024a1d8408f8de5012a0364396872f0006162c076830d23e61dc41f94125823a003407a852f0e560bb437e86e3024a177438d88c1078a03862448439039e0384277904a824b12241a1843902621f5a08fc0d900b60d0c00686fd05da001414591f6812b001404a411d80b6003437e8005023a0d0c1d88ec901b1047607a800d0dfa0bb4718805b26363d5a084c09f1a8d03d607a84d681ff1bf418f8e510e6103d600686fd01b207cc02d8005076a3cba04ac095239d016e00682ed0dfa1b8c02d85d9117a03642fa821f01d73acc06fc0051c22028c068915c80b7016c7b3852e80b7003417686fd0dc6176445e80d90bea135c02d847d21d61da48ac405b801a0bb41a1800501b21bf437182030bae22f402d40d99eae003206ac343067a003437e82ed1af6036406a86dd0f5d036600686fd1065035637e8d15254e1a3c81a40cf92ca145c4b640cd8eb63f8a064c26d016102960f98f0680d70b7c4ba806b1292256c01780a4818b1a3c34680b0817f2ab4529895f12c225b44b4896f0a32128c49040bb840629ca059caad12e6256c4b789490f1e25d43728c9c815f07f413b40a584c2347a04dc2df129225d44ad88cb005e25a41308159195d02361308a74811711e42e5408787324be2041c5ef1dc901b66b984011c21016e02d897680d725b44b2851312c1019633b848b0d7647fc725859f0f7e0ad4781405b92ea25cc4a4895b005e009a02ac6bb1c7a3e7c2218049165d0136108821f076601aa00bc3f124c207da006c957000b0cf400b8dcb000a0034026801705da1bfc11e90b70242294401987d3098d00ce0858758801b005c026800514a23d5a002c005009a00341a28790801b0d0c1a2803300aa023400680f714a6261c1bc80e503be016c13a80830166288c43588711b8e1ffc5088a3f04c228b40978c9b094614dc7518d1680b7005c3948004806700143e6804c801b0d1402a800d011a0d0c4f68017009a00141b68a53016621843cb898700b6019450883d30e5228fc1308a750cba026c86e841e801b0d0c002804d002e464c7128eeb006606fc5c781bb001a0bcc5aa83d50c46143412b400d802e0c1c1058217001901560268967002d003600687a0809b005c6e58017009a021c02a8005047a0bb485b8701062e06fc0939203096e2ba202ac05505da005c11e90b70df20c5c0df92830a56021c02681dd2406088c1a285dd109a49f409d80b30a5e04f4047885f104a01b43da847f084101561a2834300a901b618382030416085c3a885f080ab005c327804d00aa288c373898703be06bc297808f0116213451f885f0ff6029407b837900da06b413a826115663332052c04d00aa288c373808f130e2904045884d10c221043cb8a3f010e27b451a85d11422098454c864907f6026c10180c5060d026e8aa86a5050501561a28343010e013405280870952)) (q (ReplayFast.packedGroup 6 0x5cc04d402b801a002400b82ed117a161406c40198686005c004802b002e002400c879100a60014027828b02e607c404d4055802e003429084ce80a7005c1178008805719f48b64019802e00341c8802b01b2001400b80090032013c00682ed0bbe42dc090810f007e011c6e480bf002e003400482ed216e1bf418b835f084d013e2ee8687234100ae006801700120bb480885e10bbe1f2406c4019802e00341768009159e175437e808101b100260068005001200640f78df1239e40d200cc00d0032002437e800501b20de48f991cf0e5d00660028009002e003437e82ed2022129c0fd809523e61cba004c019060a00640158379035201540068009002e1bf402788630bce00e402391ef237a203493f404f8056006400680170dfa0bb418d8121021e011c2ff402b86864c4400680550012005c1be86d505da40448798f511156001401582dd1c9a4064059402b801a1bf417688db062d00261a18019060a013c00b805500561dd401180171dae001400c800d009e015400b802b0eea016c37e84a7015e4ab442781f905be4b4c00488cf108e21544d189a1133a197c029405b80aa006402d837904ea0014072809a8057161c283802a80b7479400b4055801a005c1c8800d002e013c00c82ed08a60154267802280ab041408580e6809f003400b851d0a420e44011c005161900661a1800d002e1bf417680050032046c45580d9009e008c4178055014a1ff418d86bd09fa36d41fb4055801a005c002828b023622ac05c867710ca0152027c00d0032036400b86fd05da0014011882f009e005c09580b8809f13c4052402381b2005c0068391001a008c00b404d84c2033200cc00d0032005c06c8203009a013c1c884cf00ed013e02680d9001a005c01188a30485013606c82030032003400b82ed009a013c2908077201e11640fa85c2809f001406c804d0516080c00c800d002e0bb4027900f0b2203fc74d8361204205b4986404f8a4201da026c0d9001a013400b402385da219c011845a809b1bf417688a480330d0c00c40238dfa0264090817106c20c7a00cc017001a0bb4808800501b207d400c82210092135200cc70d002f0cf400b8305001a00644558017000a008c1bc804d0c9e0912026c017001a006437e82ed009a379c1b080b6809b0d0c02d80170046003400c86fd000a013424590e300ca218c02389c0809b003417686fd002e008c1bc804d00b60064002804f00d209f484883610dba088c06e4069802e06a4536852f001a22ac37e82ed000a218c09b80390c1a04948ab82dd01ae0fc2027c017001a1bf4176800516761eba011c017001a0bb401184f3009e08fc3e44023802e003417686fd0032042c4558005009e09140118de5099601a2027c00d05da1bf400b810523ed006600b83050686003437e80170032013c044806d05da025c71d809f000a14bc035409f80da02240278017003200343958117013e1cac120837903521bf4583929103c2186c31182a10902052a04fc017001a1cac08b808905da1bf400c804f012e01b471d811c812f06a42ee847b2195016e006805b002d02261a1806d0032005c00282df25a635ec044852f035e2f8c4a44089801a013c0368d7b25d2005c002872b0536045c04d406d868601b2040cb2d0bf901b6006804f002e00641bc86fd05da001416f804d00da14bc092406d8e56088c85b404d84de36f4026405b8dfa0bb439580b6809b013418f404f801a005c00c83790dfa0bb4002804f048a47cc05582230631013e00b8005001a1bf4176804f01d2038c06e404f801a1bf417691f6809b02ac1114019868600341768017003213cc37e804d0dba1f2411f87ae809b0064006801702160414176875280330064006805b009a005c085810505da01b4385804e80db042c00686fd05da12ac034c4cd01d50066006804d002e04141768069003213cc26e8017020a0034176804d00d2006445e84cd213501a61dc8a0b00d1006600b810b020a003437e82ed003208ec0444019802e041400686fd05da006437184ab09ba005c00682ed0dfa006437183850bf900660068019002d016e00b810b025a0034176801700b613cc02688d10dfa01b436e837f10660c142d787c880db042c082816b09a1016e002801702160134036800d0e561e642c58105024e234437e82ed22ae016c1c283f480b7003437e82ed000a0372026c00d002e042c08282ed099601344f18814809b149c00682ed002e132c0858105009a013c37e810b020a0bb425f8de50859013e96980f70dfa013c044815a809f1bf415c404d801a0bb437e801709961b8c00cc0050bb5005e19e8343002e00648b8800d00b61b7400c88ab0dfa0bb4002804e8033005c00c805b0dba03540028097009a4b9c3d1806a809b025c0ef8005003201340d78081255a231c67c4081802e016c36e90a5059e016c36e8017214a087c04b804d001a006437e809f01b6008406f80810142028c08481a081bf0ebc6e440db8dba429410f8211001a1bf417684b90f9e2fac81680db03ba22ec1af847f15ca10f206dc6fd01560d843ae409f80b6001436e8017214a084400686fd05da222c3d74097802e006402d86dd01aa003439587990b16025c973871b171a120402584ef0b95025e00c800d11a2005c02d8005009a025c00686fd0dba1cac0ee81312149) (ReplayFast.packedGroup 6 0x1b94081810793ce1a2c1a580e78a3a129c48087df0746045409080e6820714742538f811eea1f7c1d185230a7e039c2f284fa80ab1bcc4f3404f806a0014003810313f603d40278ea7025625fc1fd83c7138d013e002800702061bf401a88ab13be27ec07a89ef0dca17a44e48837138e21344358dc7009e3fa44f3404f800a12a40838055009e2b7409b81670f15041e30684a9000a0d1c0b084ed116d040e002800713f600d407a800501330e04372809881eb00144f7855b13923b5c06540ed8cce1bac4dd834f216609841a38980819700144f7855113ce12a42ae88e50ab6272409d810301da1bf445580cb02c20384432819701620644815844281db00144f7855b139215444f3813b095215744728a031d4e08dc05f83fb031e271c0628548806b001400389fb13de1b945008151006a03b417a80d11dae27242388143140624041ac80e507460ed47b0823502420092076c035000a001c0a88a0113de03b407a8ed7139211c438180050dca26ec38b8fdb0d6219741ba8dd30aca1cb207ac6e50702038c50140ed800a03d44f74035800a001c0a88a010dca00d417a80d101da280c37e8359067e0c6490189c5222e40d40e08dbf03b903b638880e390d6211c6b78855027a27ea068c9ef0aba01861a088e4806b00140038151140212ec4f780610dca26ec38b885f10d6211c412883b103627ec4ef81351162145c0ea8395006a358c2dc8f77073a11bc4e489e71ffa03b204cc86b1ade04c2030c00513de17a42ad855d0aa2272447289e7075a04ec2548f83020e040c03086fd02c20384012840900fe15342769023087a0fb4281847e80c327bc2ad89c90aa2279c2ae88e502a2280450180bf068e1bd429889bb069e052c4c0403d813214e41dd810709b1001e380823d000e01841eb8723007a29f489c835506ae04843ee86a70c9a19c4608403d807a08f43d59167014e00b4340812306d10186003823d01a24b6c53e913906aa04843d5916707a616a42ee869b00c20fcc024825881a3001c11e87ab22ce0f4c36e86df0bba00b41618737218646cc356836900c21f4c348825b009227a201ec23d07ae046c80a867d115619342cd86b901a2304200ec23d0f56459c28285dd0e6e00b2003c0050dca001c3e089c7007a1c4c96d8a7d14060d2c0a3823d007a44e49018a7d06ae0d2c00292db1406001c3e089c70dca04bc071859d055200744378ea70d921bb44e48d83155500f60038125000a057c3e0884d0dca21ac4238d6f103627bc4eb8131152216ea003c23d0e0200143728a01000e0bd496d8a7d227247dc501834b06ae480c07780150e2200f40a3c15f10d635bc68289ee807b1c448be80e3025e029443582a91ade21bc39286ed0079001e8be800514021c04070823d0dca04940d7852f02be001c01291af069627bc4dd89d713be075438b8455035a358c2d98a03028e1aa43da8b92800f08f4380801500c247dc12d825902ae084c024800707f104968be80050e02038411e86e501c6058c22e8025014a46bc426834b10d61c646b787c513de04c40ea87b50331038e8be870101c2058c22e80250a460294071812509ae480c1d68add1559058e11e8701002a01841da91f704b21b84215415f93de15644eb40e385f2038c092415b9042208c6b7885502790546500863313f5053e1a786630297214c89641438e22198c7ed4141903621f47b8413f8dd6198c43085771f8904f6331813c81531bb42b787110152445209ec36f2155039637e80e4826f12a430687488263280c4f789df086626ea097c4a915d104b636c80e0824b08f485b411f8e0208f41f7411d8dfa0d641684117893601e4796410d880e1bf4395893716120d3458392910f163c6433e857b216d042685b80e323ed03fe38085dd01c20af207ac55b01e73b5c4e440ed9b72271a075c8ab13b21af2074c1210b5a430a056c0ab015a1a7a072c35920f5038600f82f7046a47da06fc8350b610376058836111cd036e7a180730db21b7437084ad0956041c36092dc81b301f484b40d7881a15fc2c1843f00f202c421b86dd0546058c7a940d5a3520c4a066c40b0742178c8a540cb8952165491d409d83ce0272064c1590c8103162b2892c817f3e0c29380be80f710346dc900708de032c355865d02fa139c32b85950191010e247840d1b7210fc021807b052a0a4435d8451085e059c1324089875a022205ec8f10aba02f205fc40d09523b5c1d6853d1ea606f42d240bd8aa223ba05cc40d02f102262938088816f004c1a440b58e561bf4062872d206a162c3f940b38f361db480840af86b2379c1ae883902dd02962ee85be813f17743d5409b800a3d0c26c86d90dc212b48ab810d00c20fc2029c5e100a502662558228812f02f46f1409187a6024204ac7131095022e38980b481133e042114081892a4bfa03bc4a9160e01d42c0806d0a8e0d7c23384e880db2c1c03a904b06be3c7a035c5810a6501a62bf84110a7901961be8591057d016e293808a80ab013c7b5405385ee16ba027c9e108c900ae38b895c80473c6472181168033145c0b440178cea177435b8b3d2266202a004c34500110036240869280130cf4004864f002e00341c8801900aa008a00cc00d003200ac004823f002e0bb42ef87c880570d0c00b800d072200ac00480191af64ba400280d90516))) (q (q (ReplayFast.packedGroup 6 0x40d418c920303ba36fc19d4019800e11d4003800d000a00644ef803d138e007c01a403d800a28044fd8a030dda1c440038099007a01942ba89e680330bd4380823d14fa44e496e835700a10036003800d0032013c37e805b11564c7409485270fb5016e003800d0032013c00289df13f6173c4dd8a0102a206244f3805b138e197c0348ab7139101a6002839f01f20e5406d88e480b700144ef8007001a0064027818913ce280439589fb137602d402d80a30142129400288e502b2149c23c8799013615941ca853722b605ea02dc0a103b2016a027c00513be27ec0278005138e00d4501866713760234052404f800a280c4ef89fb0dde013c4f3857508ea019650186e51402198c5df404f800a26ec38b84a900d200f4745800505ae19341538348807b12a44fd8a0110ee04d200cc00d000a26ec4ef8007047a006419489c70ba200f40038ab7008700144f384a5138e26ec37289c90086201c472404393ce0ff44dd83470892260201ec4a9160e160403a85490cba14f41a5815324060fec85b864305d23f3c4224019801a00144ef80070dca280c00c89c7006a01fc4f38575094a360c044403594061bb43728a010cc23fcc5df83fb0aca15d429e89e6803300144ef8a030dda08f4380800d13761c5c00386e50bba00644f3885f0aea12948808803177e0d2c32e8315023218c2006c005000e17a401a86fd0e560384006803d008622ac98e80b1009e279c2ab855511ca272408b844e809f1cac37e84a900d6043414d4043810a01dc1f3403d800a010c4f385570aaa23944e485270079010e00284a9053e01944e4400d8652003439583c50e3602c400289e70aae155447289c909021fd2006c71b047a1cac00284a900ea4a44901804f216e272400682cc806b00144ef8007140600d44fd8043003e00144e386670dda26ec01880a5a1de260200fc005138e280c0038085000a054450089fb000e12a400f8bd31391007e2548007000a1b942b1838900ca239443e801f05ee08d415390ab06960c72021c0050132280402189e70aaa022604489c8808700142548069014a123c206804303220d22052c4a9000a27242b188e5054e216204cc0050132279c2ab855511ca27241d680da8133001450184a9017e27242b1806511ca007c17b8235054e3d0c18e83950696117c0bd40658ac6239429387df01bd00d6002803500ca01fc042c9e70aae15544728193139101fe11e87010952015430b82b50d02431a032c005006a271c2e8870101c208f44ef8a030dda26ec38b86e51402198402789c900ca279c2ba8557094a1c7c472887d007a217428882e9010901960028a03138e28043308701047a277c37689bb095201541a590b304c226041a3863680ab46bc18a92030c71013e38080e1000a158c472852702c6037a01ac70101c208f400285dd25ba19ac370801913ce155c2aa88e513921edc05282a5074e102c03f4019847a1c042ee92dd0dc2006405585830c2e20ac2a440198bba08f438081dd062a37b408f4007800a001c00c8035009e1c0c17a815f13de01941ac8319024601544e380930daa23e4155405586b21c0c00289d713f6173c13e8a0102a2015438a86cf13ce0d0422c86bf00f7071c4e4405593ae1b944238135010e21541ca89c900f60152032c00502be27ec4f786e514061bac03289c70cce3fcc5df83fb0aca15ac78d89e680cb00140af89ef00ca0014501871113ae1b944358dc701320e541cc89c9091636e44f3861f1ffd02663728847103600144eb85190b7639dc3fc85650d7e2ed44f3406594061c443728a0102a2038a027c52f035e00144ef89d702be0d0408886bf162606b201ac00500ca271c02780350032275c0af8007012622ac08d86d50c9a02c47338063139202ec12e409393f628043288013130101960278035000a26ec00c815f000e27bc41b871713ae27ec3728a0102a2021c4e4845900ab279c28c89d709461b944238855103621ac6e3885f0ff6021c4e4813507360e5c1ca85cf172e130435f889d11320d1c29a861103aa03ec4c0856d0ad2358c1028472809f00144dd87170032057c00389fb13de06bc297800513ae277c25086ef0dca217c0d68fc71006051409983951ac613ac23785fa806b00144dd87170032057c00389fb0dca280c3758035138e199c60c4035800e006401a800513f6280c4dd89d702be27bc0278055091648ac03289e700bf128c2b586eb0e2e1b94345805f064a216a032c0cd095e0cac6dc8f530c2e0ec478c811480ab0014003801902be275c4dd804f13f600d438b85cf13de27241cc81b30406015403289e70a321fe2032c4df0b1e193412e825700c608e42714055800a02da027c9fb14061bac38b86e51402198c60c4035800a057c04c4019800a17a401a804f05ea006437e835901ca0d0413e8093023a01940574019800a00640798005000e013c00c80d113f6280c3758711006a27bc372886b1ade01544e38095217624cc4f340559366001437285e50bc6041c28e84a70e063dd43ef80e705f60d2c7dd4019800a280c0278035000e27ec4f780cb13be1c4400286e5108e206c00c8060809f00d4027805502361b5432680ea80ab013c002800713f600d407a86e50702280c76b89c910d635bc41d8103138e025485d80551395040e002804f000e27ec50186eb13de) (ReplayFast.packedGroup 6 0x11c034808712d211ec4af40638a8a0184004833d1eae010438182ed000e015e3728105094e042c15c804792f2018c4b9895b23ba25d2020c061068a15140308009000e006e46386e512da25e403180cf0036259201dc8c712da25e4031804f019e25943d6895a807301841a280610686001c2a2806100120104035802f007603dc2f492ad07a6232c38182ed0dca0cf41c08033011e2584032871904821e94074810f008e00e41f983f508de144473b85ab0bd6127c0608078807717a495683d311960bb400486e5067a0c1c8c0895b0702080c145808f12c221ac38c8dc70f4a01b4024803b07e60fd4237851100f2177402b900f07f63cd44b4407992b61b944ba828314f22662036cca50f8d01962a286e500c2002419e8381011e1c643e2800705da0c5c1a588c712ee48f44a44033820a00ca020c061068a01841a1800705be15140178079119617a4956806105da077c020807522d2001c2a285e900f24ab403082ed119600bc16f81df008201d4120823f00120cf40368369061a13cc71087c90a5e2d12020c5e9255a1c041768009067a0c1c14591f7029a3a7c02080650a5e06bc6188cd302fe2fb2032c5e912b64ab4380854309ae01944b4859d0552056465a407980c20d14035c061068601aa03bcb970b9e25ca03ac701021101b60308f570a8a0bb43808319211a0c5c11f84f30f9214bc5d6406b800e0b7c2a2802f03be231c66a4069869e15ac0648159018d01966bb8acc80c725b42ae88ca80c31514003894c80870d0c021405b91120dc41ad40558e2244540a281ac80a33f1c368877a809f1bac37689628097056c458404385da0d140168307007b0a2c8fb8df1124a0c640558126806b0cf427a402b8e2200aa016c379003b00748f990c523ed007618c831702ba088a00dc71122290066472813913bd003617c92328017215443e813c800f1514003800b0f9a002c002800d13ae001c3728a030032006c4e3801d13f602044f385530a42199c3758095177e2b4c4e4401d800a001c00689d70016006424a85210f560f4c91a87f08037001c002800d13ae002c00c8703092a14848758e8b0cf219342c481230b9249e43f04019800a280c00c89c7003627ec04985530ac2279c472918f01d9006e11e85210f56459c1e986dd005a1cdc8014019800a280438886e5013e27ec0a8801913923dcc4f38553027d0066372855f010d002e002800d13ae001c4ef800b003227ec377801b0dfa1cac455931d0c9a02c424d8c0f138e04744dd801d13ce399c03189c90c121444045401d8e561bf40358e670535006e00280190016277c00689d7000e006c4e390ef12f600744c089d713be27ec50189c7092a199c37780350dca29d47f98bbf04c20fec2b289bb02ca171c854854a806b12542af85611392239416c80d91c9e394c05684670afe06ac025818b0b8d006e0028a030016277c00689d7000e1b9401a89e7003643aa01ac007000a00344eb800b003200d401e8a030e22277c25086e5092a43ac74586790c9a217c0db83410ff6144435f84c0807b00144dd8a030e22277c4fd86ef0dca43ac32e8c18806b00142af856113922394247840d087e01e48758e4f10ad0066005800700321cac1e2871b0cfa1f6200cc00500161f044e3800d13ae277c0038019003b279c0028a030aea12843728d8313920b6400dc65d003d00663e0823d0e02007400c867f0d02006c3f282f522720b6c8fb92031cda49f4335401b9bda3bb431a861680331c0416c8629014e480c93e400b800a00344eb8007140200644fd8151006a271c01e800b13ce154c32f87130dca006c7f980871fb60e541fd8deb1391002e37e80e1023a1cac00289c702a2275c4ef84a111a22c1c03a806d07ce14441af81d90b82002c414891f013a27241d8807d087900f600289fb1402271c32f815113ae00f40218669067e2602021c0050ac2018201ec0050dca275c4ef89fb138e197c50187130dde173c25089bb007a2a647e2832310b500f650189fb13ae158407688e4806b00144ef801913f6173c0a88a01001a275c2508007006a1cac05a80a108f200f44f385530e2a1b9409a8087072a27240e7813900f2239201ec0b50146028400289d70b0201d4185864711ca1afc193856100f500d6002801902a227ec50089df001a275c00386e514061c44331801f13ce00d409a8143010e0e542378db9139100d6002855f0ac22724472848901b2035c5e5812d01a9006600289df001a275c00385e90e02038400c917d006a1cac96d83c50e361ed43e984790162304414980d305aa412c11289e7083a154c21e8042806b00144e38713047a1c0450089df13ae1b9450186ed0cc2007c4f3801d006a0d2c1aa83571f8a158476f88e4803f1bb400f4035800a26ec4ef8a030dda271c38989d70dca00741a590b304c226047e2856102250066002803500320ca450140358bba1c0411e82f50f5d006600289df0dda177411e8701001a275c37286290cba00644f3801f8aea154c5df40198bba1c0411e86290cba1c4400c8fc5069600768de8054803300142af856113922394206834701fd00360038475000e00343cd8395000a3d44501851b140200644fd81510b9e1bac331817b104235bc41690ab219a184c1ff834b0aca089a00cc01d001b001c00682f500321bf43958359067e)) (q (ReplayFast.packedGroup 6 0x12843b480010036272400f85c709c213940e09226803f280c0eb85a104ca46a44e3843b13cd006e87183af22b1000600d8000803300c43d98035002a00c438390ad13be28044c089fb13ae128428a80191406011c4e480010abe0d0402089bb01e23b9200cc01500621c1c4ef89fb0dde00d44eb90ad0e22198c00c801f13ce012c7e2855f00722722025c34f068226ea000c9c91302239408886bf0001011e2448625075e006c1d48b0f01b23b940ca904b1b46171a01cc62500360fec2068267138e03148d440358062086c00a4031802a009e0038d9313ed006e872801a800301c400087430cde39ac12e401b891218941d78182802b005400bc5451299005600a854513dd005600d8027107e009c00d8545004622b400b8267002a00840908115069600c48f290ac8063280c4fd89c700623ef2013c01b0a8a001c4fb83c904ce009c37e88ab218225f406e40278a8a260450189df0ade001c4fb851703aa009c80285f71dca27ec2e689c70cce42ec43e8883107a207432285b501a227f2013c517075e0ecc5f490ad00aa275a00dc0270072151400389f7115a27ec45989c71402260400d89fd201a21143d28035215a3594101931080731514013800713ee22b44fd88b30d2a280c50089c70cbe2a9c4c0800713ee0b2c0ea8047068203440ef8b2510c21e5c42087450071011e4e389fd1376403470091aa806b1514500898113f6271c4dd865f0ba6098454c8031a3ca057a013c0310dfa008c01a85450062008c500898113f60b2c4ef86fd008e145c0ea89c7023a27f44dd900d004e210c101881d21c616e44e4401b8dfa006a023c0e11dca175c1ca83b707660f2402c81af13ae1fe44f34041938e047432f85d315de26ea018c545004626045008a0313be00c4165887d11021e7c41e874500721ecc4fd40398cc61abc237847113920ebc8718ee50406271c144806f1ff900d64f9823d0baa1eba018c52d227e197447189fa802f08342eb8017041a3d3c449808317cd008e2a2800713ed006e17a83590a561d7200bc2f50bee17e402480668023157446f400b967617f2003c061068a01841a1801100161c0400b806105da151400386e50bd200c419e8949004615041458035065a232c4ba896112b6006c0e580fd04c2484c9338c16806b001c01c80608047001c2a28061002e002c0088031067a1b947ab801b05da0cf4380874f0afa403c90980350c3a008a01cc54505da0cf437285dd201e006a018c2ed0c4d0046030834500c20d0c2a280610012004487d8007006200de01c88ca8063005c003801100161c0403082ed0bd20cf41968031060a0a2c8fb814d00e500c61768f5700a613cc3e4401180c20d1403083430bd2001c2a2806105da005c00587010bba1ebc11f80310dc6127c004833d070235ec32a86590c46004401b828b0006183c46488cb040e258201bc00907020bb4371849f1eae03dc5968d9b054211ec464820f0b562582018c5dd0dc61174256810b0eca01ca005c061068a002a00dc8cb12d2256c4b081cb01fa00da005c0070a8a005c00d85e900164ab429081488017001c2a289731196018400b801b001625dc040833d12d2256c2ab80070a8a018400489790e22072c37280770406111c01b400b800e1514030800912f21c44176800b02b630740598960803701841a2801b00c20d0c003854500c200244a4833d12f225cc027897512b6199c018401b802e15140308009000e006c4bc87110081006e0308343000e15144a4801b01ee005c03080090dca0cf4023838112f2232c4b2895b039615e44b480b912be158c8954047929225dc4bc8973009e053c4ad401b802e018417685450012001c19e830706860e0410189490082006c4bc897312ea256c333804c808317a495688cb08ea00e64b2813912c1006e003854500c20d0c176830704060cf400b800907021b944bc88cb12e625944ad804b0af201dc4bb89690ac602e44af401780c20d0c03083450072006c0208703000e15144a48061008e014419e8541002e07c40ef88c7119625844ad897501fa098460b40518a8a010438180071292018417680090bd22d042a1833d21f61b944e7886b0f6225e4465895b12ea0cbc4b4404780121b942f4897911961c44023808f24961c6419e881b0f0225b44b0805101fa14643b94047905e0a2c253863d230100ce28b80a88037001c2a28949008e00e4030800905da0cf47ab834501ee006c381805f1af6015c00b803300c6077c463895b12ea098465f40638bd625b44b0895b0a32492202bc00700c215140048039067a0d1400d870300be3d5c02b837910e5017e19e82ed062e0c6c1169201111a1af202bc0070a8a1c0c030800905da015a028c96d12f225844b9896900be256a023c061068a00e402087030d421514030800905da001c023806300ca0cf4465896101fa0142032c2030bd22d042a189cf22aa25d2031c2030a8a0184004800700c6023c19e838100ed018e10185450e06018400482ed000e17a42a182d3139e2e5c2e69010808f151401c80410d42018400482ed000e0cf47ab80f7008e00cc028c08f07021b94463888f112225b44bc88cb129225844ad834f033e146402885b302ee1e1c22580c307320b1c0aa87ec808f01847ab854500120cf40038063011e0e04372896d12f2232c4b0897312b6) (q (ReplayFast.packedGroup 5 0xc827800f002300044db800512b1003e00886e7001e000c0008345012e26a2008c00300020044009cead135600144a84011801600ca007c003209e00040078011135223544db80fd00b63ab44d54011a09e0004002894f118a256407e805b0411003e04b80028017156c2ae800700160004001800f11d627fc05e400f868a001c005855b0aa2000c00089ad13fe269a006c0011361001e6c98003800e000a005c00b00020d144d785591351002e0008886801300044aa4007800a00044ab4003936a000600480030002001c2ea845b0bf1002600080070686000c3818005001600342a28009243221cc02f400b80160014022800e801b000400180070686001416f800b067a0d142a28009129200bc8f28379001a08ac2fe8275033a1a540088d091a4600fc13f8bf0801f0844008845a80170bb400283070422087c0088066800f000c0008005000e3ab44b7400380161c0400b85d500020bb40078c6f200a0124108805910da3d1c00488bd0c1e0e14077866b002a0cf40018e23114d003e000800f209e0022007c00f0002005c00585d505da01d42fc80030e021754176823f048e016412088bd23620ac41c280910025003e005870100021c24004800105da005c1838211067a002c2ea87010f5e090400790050a020054711921d1235003e00082ed060e002c00b85d50e021ebc00187090dc6087c108845d0a5e401428080ef001d005e0038001000a25bc7a3800a802741947728bc0801700041a2801700020c1400b80010026002c17680051ef200b2005c0050766002a00bc0010a8a005c19e8009000a00ac01b4017802e00041768013060e087c10889be802f000419e85450012001401d401380020014003896f05da001437b80430026007408291f703f61de4371401385da00141838343007900361db83a5001a1402000c001002d004636e85d90e06148c43f8024801b0484006802904890006008801300010036381800c80230004008805d0045004600080111b26006410d857321a649641ca89df13ae12841a389c913ae157c4e38713215a1afc8684019804e004200ac8c30dc5004600083470002005400890d324b20e541d988ff0a8a271c0d789d70d7e241a00ac0010ae6004600389eb13b624a40088517002a413c4fb4015800e276c4fc86ed13d615bc4fa88970b6a0d2c40c8d6f227e27c453e85450201000600080150e0e2532000c031000222b400080150f9a000400a80310e0e086c45990ad13ae271c4fd8a03003227243e5855f012a279a00cc52104290006018801500320c243d980310032005401a8707215a099c745849512fa43ac4ef89d70042) (ReplayFast.packedGroup 1 0x1c0008003135e00144a94003801e000c00680050011000e00180010026004428b86e50e22002c42381408023000c8278010801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33497 : (runProg 6 (evenMask 217) (s33497,get4 s33497 0) p33497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h54 h64 h69 h76 h94 h96 h100 h116
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u27 := (R u32 (R u28 (R u12 Z1400 12) 28) 32)
  have u26 := (R u32 (R u28 (R u12 Z1406 12) 28) 32)
  have u20 := (R u32 (R u28 (R u12 Z1411 12) 28) 32)
  have u60 := (R u32 (R u28 (R u12 Z1413 12) 28) 32)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s33497 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3715,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R (R Z5415 u26 26) u60 60),Z859,Z859⟩,⟨Z1894,(R Z7032 u116 116),Z1894,Z1894⟩,Z2613⟩,⟨⟨(R Z294 u69 69),Z3884,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1088,(R Z5736 u60 60),Z1088,Z1088⟩,⟨Z2058,Z7262,Z2058,Z2058⟩,Z2858⟩,⟨⟨Z472,Z5005,Z472,Z472⟩,⟨(R u94 Z1320 94),(R Z5869 u60 60),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2234,Z7508,Z2234,Z2234⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z675 u30 30),(R (R Z5206 u26 26) u60 60),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1689 65),Z6852,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2430,Z3458⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3775,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z913,(R Z5470 u27 27),Z913,Z913⟩,⟨Z1925,Z7077,Z1925,Z1925⟩,Z2657⟩,⟨⟨(R u71 Z321 71),(R Z4311 u26 26),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R Z5786 u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),Z7300,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2878⟩,⟨⟨Z535,Z5030,Z535,Z535⟩,⟨Z1447,Z6337,Z1447,Z1447⟩,⟨(R u100 Z2273 100),(R Z7641 u116 116),(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u7 Z713 7),(R Z5308 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1739 100),Z6890,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2450,Z3531⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3806,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z961,(R (R Z5506 u27 27) u60 60),Z961,Z961⟩,⟨(R (R Z1975 u110 110) u118 118),Z7154,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2738⟩,⟨⟨(R u7 Z343 7),(R Z4703 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),Z5815,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2159,Z7402,Z2159,Z2159⟩,(R u57 Z2935 57)⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R Z5054 u60 60),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6744,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2334,(R Z7780 u116 116),Z2334,Z2334⟩,Z3326⟩,⟨⟨(R u71 Z749 71),(R Z5366 u26 26),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1787 u36 36),(R Z6915 u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2498,Z3613⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3840,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1032,Z5580,Z1032,Z1032⟩,⟨(R u71 Z2013 71),Z7197,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2827⟩,⟨⟨(R u1 Z398 1),(R Z4947 u26 26),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1231,(R Z5841 u60 60),Z1231,Z1231⟩,⟨Z2198,Z7458,Z2198,Z2198⟩,(R u121 Z2963 121)⟩,⟨⟨Z629,(R (R Z5155 u20 20) u60 60),Z629,Z629⟩,⟨Z1598,Z6787,Z1598,Z1598⟩,⟨(R u62 Z2367 62),Z7850,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3390⟩,⟨⟨(R Z808 u96 96),(R Z5390 u26 26),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1849 100),(R Z6944 u116 116),(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u121 Z2548 121),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3735,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5422 u27 27),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1902,Z7049,Z1902,Z1902⟩,Z2621⟩,⟨⟨(R Z298 u69 69),Z4103,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5748 u60 60),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u100 Z2067 100),Z7278,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2863⟩,⟨⟨Z485,(R Z5010 u60 60),Z485,Z485⟩,⟨Z1378,Z6031,Z1378,Z1378⟩,⟨Z2238,Z7521,Z2238,Z2238⟩,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨Z679,(R Z5221 u27 27),Z679,Z679⟩,⟨(R u65 Z1698 65),Z6858,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2434,Z3500⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3782,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5480 u27 27),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1937,Z7098,Z1937,Z1937⟩,(R Z2661 u116 116)⟩,⟨⟨(R u71 Z329 71),(R (R Z4362 u27 27) u60 60),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z5793,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),Z7304,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2897⟩,⟨⟨(R Z543 u76 76),Z5036,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1464,Z6597,Z1464,Z1464⟩,⟨Z2280,Z7682,Z2280,Z2280⟩,Z3255⟩,⟨⟨(R u7 Z720 7),(R (R Z5317 u26 26) u27 27),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,Z6895,Z1744,Z1744⟩,Z2454,Z3546⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z968,Z5541,Z968,Z968⟩,⟨(R u7 Z1984 7),Z7167,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2744 u54 54)⟩,⟨⟨(R u71 Z363 71),(R Z4918 u20 20),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u32 Z1191 32),Z5819,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2164,Z7419,Z2164,Z2164⟩,(R u57 Z2940 57)⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R (R Z5071 u20 20) u60 60),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R (R u94 Z1547 94) u96 96),Z6752,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7789 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3352⟩,⟨⟨(R u12 Z759 12),(R (R Z5371 u26 26) u60 60),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1791,Z6928,Z1791,Z1791⟩,(R Z2505 u128 128),Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1053,Z5585,Z1053,Z1053⟩,⟨(R u71 Z2021 71),Z7201,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2839⟩,⟨⟨(R u65 Z422 65),(R Z4952 u27 27),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,Z5846,Z1235,Z1235⟩,⟨Z2212,(R Z7472 u116 116),Z2212,Z2212⟩,Z3018⟩,⟨⟨Z641,(R (R Z5170 u20 20) u60 60),Z641,Z641⟩,⟨(R Z1603 u96 96),Z6794,(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2403,Z3428⟩,⟨⟨(R u1 Z814 1),(R Z5396 u26 26),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1857 100),Z6978,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2560,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z899,(R (R Z5429 u27 27) u60 60),Z899,Z899⟩,⟨Z1911,Z7061,Z1911,Z1911⟩,Z2633⟩,⟨⟨(R u7 Z309 7),(R (R Z4183 u20 20) u60 60),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u94 Z1110 94),Z5761,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2071,(R Z7285 u116 116),Z2071,Z2071⟩,Z2868⟩,⟨⟨(R Z489 u76 76),Z5015,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1386,Z6067,Z1386,Z1386⟩,⟨Z2242,Z7536,Z2242,Z2242⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u94 Z686 94),(R Z5266 u60 60),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u65 Z1704 65),Z6874,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2439,Z3506⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3789,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z943 u27 27),(R (R Z5492 u27 27) u60 60),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1950 u54 54),Z7124,(R Z1950 u54 54),(R Z1950 u54 54)⟩,Z2665⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4571,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1158 71),Z5799,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),Z7339,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u12 Z548 12),Z5041,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1472 u30 30),Z6716,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2295,Z7723,Z2295,Z2295⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z733 71),(R (R Z5321 u26 26) u27 27),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1751 100),(R Z6899 u116 116),(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2472,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3825,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1002,Z5562,Z1002,Z1002⟩,⟨(R u7 Z1992 7),Z7184,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2764⟩,⟨⟨(R u71 Z367 71),Z4929,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1212,(R Z5826 u60 60),Z1212,Z1212⟩,⟨(R (R Z2183 u110 110) u122 122),Z7439,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R (R Z5093 u20 20) u27 27),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u32 Z1563 32),Z6760,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u62 Z2351 62),Z7824,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3372⟩,⟨⟨(R u32 Z774 32),(R Z5376 u26 26),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u100 Z1797 100),Z6934,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u57 Z2512 57),Z3644⟩⟩,⟨⟨⟨Z267,Z3876,Z267,Z267⟩,⟨(R Z1072 u69 69),Z5711,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2044,Z7227,Z2044,Z2044⟩,Z2850⟩,⟨⟨(R u65 Z430 65),(R Z4959 u27 27),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R Z5852 u60 60),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,Z7480,Z2219,Z2219⟩,(R u121 Z3045 121)⟩,⟨⟨(R Z649 u69 69),(R Z5182 u20 20),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6815,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2408,Z3445⟩,⟨⟨(R u65 Z843 65),(R Z5403 u26 26),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1866 100),Z6991,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R Z2585 u54 54),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,(R (R Z5462 u27 27) u60 60),Z905,Z905⟩,⟨(R Z1921 u69 69),Z7071,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2651⟩,⟨⟨(R u7 Z316 7),(R (R Z4305 u26 26) u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1125 u118 118),Z5778,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u100 Z2075 100),Z7294,(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z2874⟩,⟨⟨Z493,Z5020,Z493,Z493⟩,⟨(R Z1390 u92 92),Z6313,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u12 Z2255 12),Z7624,(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩,⟨⟨(R Z700 u110 110),(R Z5296 u60 60),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1729,Z6886,Z1729,Z1729⟩,Z2444,Z3522⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z948,(R Z5500 u27 27),Z948,Z948⟩,⟨(R (R Z1971 u110 110) u118 118),Z7141,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R (R Z2691 u20 20) u36 36) u60 60)⟩,⟨⟨(R u7 Z339 7),(R Z4666 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R Z5809 u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2131,Z7379,Z2131,Z2131⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R Z5049 u60 60),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨Z1487,Z6726,Z1487,Z1487⟩,⟨Z2319,Z7773,Z2319,Z2319⟩,Z3319⟩,⟨⟨(R u71 Z742 71),(R Z5330 u26 26),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1755,Z6905,Z1755,Z1755⟩,(R Z2480 u64 64),Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3830,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5572,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u7 Z1997 7),Z7193,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z386,(R Z4942 u26 26),Z386,Z386⟩,⟨Z1224,(R Z5833 u60 60),Z1224,Z1224⟩,⟨(R (R Z2188 u110 110) u122 122),Z7453,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u121 Z2956 121)⟩,⟨⟨Z609,(R (R Z5101 u20 20) u27 27),Z609,Z609⟩,⟨Z1592,Z6779,Z1592,Z1592⟩,⟨(R u62 Z2360 62),Z7837,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3384⟩,⟨⟨Z799,(R Z5381 u26 26),Z799,Z799⟩,⟨Z1817,Z6939,Z1817,Z1817⟩,(R u121 Z2541 121),Z3651⟩⟩,⟨⟨⟨Z288,Z3880,Z288,Z288⟩,⟨Z1076,Z5716,Z1076,Z1076⟩,⟨Z2054,Z7247,Z2054,Z2054⟩,Z2854⟩,⟨⟨(R u12 Z441 12),Z4972,(R u12 Z441 12),(R u12 Z441 12)⟩,⟨(R u121 Z1277 121),(R Z5862 u60 60),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2224,(R Z7484 u116 116),Z2224,Z2224⟩,(R u121 Z3055 121)⟩,⟨⟨Z653,(R (R Z5192 u20 20) u60 60),Z653,Z653⟩,⟨Z1659,Z6830,Z1659,Z1659⟩,Z2426,Z3451⟩,⟨⟨(R u65 Z851 65),(R Z5407 u26 26),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u100 Z1870 100) u116 116),Z7022,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R (R Z5417 u26 26) u60 60),Z864,Z864⟩,⟨Z1897,Z7038,Z1897,Z1897⟩,Z2616⟩,⟨⟨(R Z295 u69 69),Z3885,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5741 u60 60),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2059,(R Z7263 u116 116),Z2059,Z2059⟩,Z2859⟩,⟨⟨Z473,Z5006,Z473,Z473⟩,⟨Z1322,(R Z5871 u60 60),Z1322,Z1322⟩,⟨Z2235,(R Z7510 u116 116),Z2235,Z2235⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z676 u30 30),(R Z5208 u27 27),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1692 65),Z6853,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2431,Z3488⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z914,(R (R Z5471 u27 27) u60 60),Z914,Z914⟩,⟨Z1928,Z7078,Z1928,Z1928⟩,Z2658⟩,⟨⟨(R u71 Z322 71),(R Z4334 u27 27),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R Z5788 u60 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),Z7301,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2884⟩,⟨⟨Z538,Z5031,Z538,Z538⟩,⟨Z1458,(R Z6341 u116 116),Z1458,Z1458⟩,⟨Z2274,Z7642,Z2274,Z2274⟩,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z714 7),(R Z5310 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1740 100),Z6892,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2451,Z3533⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3808,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z964,(R (R Z5508 u27 27) u60 60),Z964,Z964⟩,⟨(R (R Z1976 u110 110) u118 118),Z7158,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R Z2740 u54 54)⟩,⟨⟨(R u7 Z344 7),Z4707,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R Z5816 u60 60),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2160,Z7406,Z2160,Z2160⟩,(R u57 Z2936 57)⟩,⟨⟨(R u12 Z557 12),(R Z5056 u60 60),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z6746 u116 116),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2336,Z7783,Z2336,Z2336⟩,Z3328⟩,⟨⟨(R u71 Z751 71),(R Z5367 u26 26),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1788 u36 36),Z6919,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2501 u110 110) u128 128),Z3615⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3854,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1044,(R Z5582 u60 60),Z1044,Z1044⟩,⟨(R u71 Z2016 71),Z7198,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2830⟩,⟨⟨(R u65 Z415 65),(R Z4948 u26 26),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1232 u96 96),Z5842,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2200,(R Z7459 u116 116),Z2200,Z2200⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z632,(R Z5160 u20 20),Z632,Z632⟩,⟨(R Z1600 u96 96),Z6789,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u62 Z2368 62),(R Z7852 u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3422⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5391 u26 26),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u100 Z1851 100),Z6955,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u121 Z2550 121),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z892,(R Z5425 u27 27),Z892,Z892⟩,⟨Z1903,(R Z7051 u116 116),Z1903,Z1903⟩,Z2623⟩,⟨⟨(R u7 Z304 7),(R (R Z4130 u20 20) u27 27),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1103,(R Z5750 u60 60),Z1103,Z1103⟩,⟨(R u100 Z2068 100),Z7280,(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2864⟩,⟨⟨Z486,Z5011,Z486,Z486⟩,⟨Z1381,Z6041,Z1381,Z1381⟩,⟨Z2239,Z7531,Z2239,Z2239⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z680,(R Z5233 u60 60),Z680,Z680⟩,⟨(R u65 Z1700 65),Z6868,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2435,Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3783,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z940 u20 20),(R Z5481 u27 27),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1945 u54 54),Z7114,(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R Z2662 u116 116)⟩,⟨⟨(R u71 Z330 71),(R Z4366 u27 27),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R Z5794 u60 60),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R Z7305 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R Z544 u76 76),Z5037,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1469 u30 30),Z6705,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u100 Z2282 100),Z7701,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3257⟩,⟨⟨(R u7 Z722 7),(R (R Z5318 u26 26) u27 27),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,Z6896,Z1746,Z1746⟩,Z2459,Z3547⟩⟩,⟨⟨⟨Z87,Z3822,Z87,Z87⟩,⟨Z969,(R Z5549 u60 60),Z969,Z969⟩,⟨(R u7 Z1986 7),(R Z7168 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2757⟩,⟨⟨(R u71 Z364 71),(R (R Z4919 u20 20) u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u32 Z1197 32),Z5820,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2166,Z7425,Z2166,Z2166⟩,(R u57 Z2941 57)⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R (R Z5082 u20 20) u26 26),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨Z1553,Z6755,Z1553,Z1553⟩,⟨(R (R Z2345 u110 110) u125 125),Z7791,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3353⟩,⟨⟨(R u32 (R u12 Z770 12) 32),(R Z5372 u26 26),(R u32 (R u12 Z770 12) 32),(R u32 (R u12 Z770 12) 32)⟩,⟨(R u100 Z1793 100),Z6929,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R (R Z2506 u110 110) u128 128),Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3873,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1062,(R Z5586 u60 60),Z1062,Z1062⟩,⟨(R u71 Z2022 71),Z7203,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2846⟩,⟨⟨(R u65 Z424 65),(R Z4955 u27 27),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1254 57),(R Z5848 u60 60),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2213,Z7474,Z2213,Z2213⟩,(R u57 Z3029 57)⟩,⟨⟨Z644,(R Z5172 u20 20),Z644,Z644⟩,⟨(R Z1604 u96 96),Z6795,(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2404,Z3430⟩,⟨⟨(R u1 Z817 1),(R Z5397 u26 26),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1859 100),(R Z6980 u116 116),(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2576,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3755,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z902,(R Z5430 u27 27),Z902,Z902⟩,⟨Z1914,Z7064,Z1914,Z1914⟩,Z2634⟩,⟨⟨(R u7 Z312 7),Z4235,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1114,(R Z5766 u60 60),Z1114,Z1114⟩,⟨Z2072,(R Z7288 u116 116),Z2072,Z2072⟩,Z2869⟩,⟨⟨(R Z490 u76 76),Z5016,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1387,Z6155,Z1387,Z1387⟩,⟨Z2243,Z7538,Z2243,Z2243⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z689,(R Z5275 u60 60),Z689,Z689⟩,⟨Z1706,(R Z6879 u116 116),Z1706,Z1706⟩,Z2440,Z3517⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z944,(R Z5496 u27 27),Z944,Z944⟩,⟨Z1951,Z7137,Z1951,Z1951⟩,Z2667⟩,⟨⟨Z334,Z4603,Z334,Z334⟩,⟨(R u71 Z1161 71),(R Z5800 u60 60),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),Z7349,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2914⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z5042,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u94 Z1475 94),Z6717,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2310,Z7727,Z2310,Z2310⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z736 71),(R (R Z5323 u26 26) u27 27),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1752 100),Z6900,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R Z2475 u64 64),Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3826,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1008,(R Z5564 u60 60),Z1008,Z1008⟩,⟨(R u7 Z1993 7),(R Z7186 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u71 Z368 71),(R Z4935 u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1215,Z5827,Z1215,Z1215⟩,⟨(R (R Z2185 u110 110) u122 122),Z7440,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u57 Z2947 57)⟩,⟨⟨Z599,(R (R Z5095 u20 20) u27 27),Z599,Z599⟩,⟨(R Z1579 u27 27),Z6761,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u62 Z2354 62),(R Z7830 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3373⟩,⟨⟨(R u32 (R u12 Z775 12) 32),(R Z5377 u26 26),(R u32 (R u12 Z775 12) 32),(R u32 (R u12 Z775 12) 32)⟩,⟨(R u100 Z1799 100),Z6935,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u57 Z2518 57),Z3645⟩⟩,⟨⟨⟨Z269,Z3877,Z269,Z269⟩,⟨(R Z1073 u69 69),Z5712,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2050,(R Z7236 u116 116),Z2050,Z2050⟩,Z2851⟩,⟨⟨(R u65 Z431 65),(R Z4963 u27 27),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R Z5855 u60 60),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2220,(R Z7481 u116 116),Z2220,Z2220⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z650 u69 69),(R (R Z5185 u20 20) u60 60),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u32 Z1614 32),Z6817,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2411,Z3446⟩,⟨⟨(R u65 Z845 65),(R Z5404 u26 26),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u100 Z1867 100) u116 116),Z7001,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R Z2586 u54 54),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z906,(R Z5463 u27 27),Z906,Z906⟩,⟨(R Z1922 u69 69),Z7073,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2652⟩,⟨⟨(R u7 Z317 7),(R (R Z4306 u26 26) u60 60),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,(R Z5781 u60 60),Z1129,Z1129⟩,⟨Z2076,Z7295,Z2076,Z2076⟩,Z2875⟩,⟨⟨(R Z519 u27 27),Z5022,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1391 u92 92),Z6315,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2269,(R Z7630 u116 116),Z2269,Z2269⟩,Z3211⟩,⟨⟨Z705,(R Z5301 u60 60),Z705,Z705⟩,⟨Z1732,Z6887,Z1732,Z1732⟩,Z2446,Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3801,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z950,(R (R Z5501 u27 27) u60 60),Z950,Z950⟩,⟨(R Z1972 u110 110),Z7142,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R (R (R Z2692 u20 20) u36 36) u60 60)⟩,⟨⟨(R u7 Z340 7),Z4675,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),Z5810,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,Z7384,Z2136,Z2136⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u12 Z553 12),Z5050,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1499 u125 125),Z6731,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2320,(R Z7774 u116 116),Z2320,Z2320⟩,Z3321⟩,⟨⟨(R u71 Z745 71),(R (R Z5338 u26 26) u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1756,Z6906,Z1756,Z1756⟩,Z2485,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5575 u60 60),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u71 Z2007 71),Z7194,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z2771 u125 125)⟩,⟨⟨Z387,(R Z4944 u26 26),Z387,Z387⟩,⟨Z1227,(R Z5835 u60 60),Z1227,Z1227⟩,⟨Z2189,Z7454,Z2189,Z2189⟩,(R u121 Z2957 121)⟩,⟨⟨Z615,(R (R Z5113 u20 20) u60 60),Z615,Z615⟩,⟨Z1594,Z6781,Z1594,Z1594⟩,⟨(R u62 Z2362 62),Z7839,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3385⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5384 u26 26),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u100 Z1845 100),Z6941,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u121 Z2542 121),Z3661⟩⟩,⟨⟨⟨Z289,Z3881,Z289,Z289⟩,⟨Z1077,Z5722,Z1077,Z1077⟩,⟨(R Z2055 u36 36),Z7257,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2855⟩,⟨⟨(R u12 Z444 12),(R Z4977 u60 60),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u121 Z1279 121),(R Z5864 u60 60),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2226,Z7487,Z2226,Z2226⟩,(R u121 Z3056 121)⟩,⟨⟨Z654,(R Z5198 u26 26),Z654,Z654⟩,⟨(R u1 Z1663 1),Z6835,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2427,Z3452⟩,⟨⟨(R u65 Z853 65),(R (R Z5410 u26 26) u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z7026,Z1871,Z1871⟩,(R (R Z2610 u116 116) u122 122),Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z871,(R Z5420 u27 27),Z871,Z871⟩,⟨Z1898,Z7044,Z1898,Z1898⟩,Z2619⟩,⟨⟨(R Z296 u69 69),Z3955,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5745 u60 60),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u100 Z2061 100),Z7264,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z2860⟩,⟨⟨Z476,Z5007,Z476,Z476⟩,⟨(R u94 Z1331 94),(R Z5872 u60 60),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2236,Z7518,Z2236,Z2236⟩,Z3069⟩,⟨⟨(R Z677 u30 30),(R Z5211 u27 27),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1694 65),(R Z6854 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2432,Z3489⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3778,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z915,(R Z5472 u27 27),Z915,Z915⟩,⟨Z1929,(R Z7080 u116 116),Z1929,Z1929⟩,Z2659⟩,⟨⟨(R u71 Z327 71),(R Z4342 u27 27),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),Z5790,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z7302,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2885⟩,⟨⟨(R Z540 u76 76),Z5032,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1459,Z6345,Z1459,Z1459⟩,⟨(R u100 Z2276 100),Z7652,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u7 Z716 7),(R Z5312 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1741 100),Z6893,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2452,Z3534⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3809,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z966,Z5539,Z966,Z966⟩,⟨Z1977,Z7159,Z1977,Z1977⟩,(R Z2741 u54 54)⟩,⟨⟨(R u71 Z361 71),(R (R Z4906 u20 20) u27 27),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,Z5817,Z1182,Z1182⟩,⟨Z2161,Z7407,Z2161,Z2161⟩,(R u57 Z2937 57)⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R Z5067 u20 20),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6749,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2339,Z7787,Z2339,Z2339⟩,Z3335⟩,⟨⟨Z754,(R Z5368 u26 26),Z754,Z754⟩,⟨(R Z1789 u36 36),Z6923,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R Z2503 u110 110) u128 128),Z3619⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3861,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1046,Z5583,Z1046,Z1046⟩,⟨(R u71 Z2018 71),Z7199,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2832⟩,⟨⟨(R u65 Z418 65),(R (R Z4950 u26 26) u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1233 u96 96),Z5844,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2206,Z7460,Z2206,Z2206⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z635,(R (R Z5163 u20 20) u60 60),Z635,Z635⟩,⟨(R Z1601 u96 96),Z6790,(R Z1601 u96 96),(R Z1601 u96 96)⟩,Z2401,Z3425⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5393 u26 26),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u100 Z1853 100),(R Z6957 u116 116),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u121 Z2551 121),Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z894,(R Z5426 u27 27),Z894,Z894⟩,⟨Z1905,Z7055,Z1905,Z1905⟩,Z2629⟩,⟨⟨(R u7 Z305 7),(R Z4179 u20 20),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u94 Z1107 94),(R Z5752 u60 60),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u100 Z2069 100),(R Z7281 u116 116),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z2865⟩,⟨⟨(R Z487 u76 76),Z5013,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1384,Z6043,Z1384,Z1384⟩,⟨Z2240,Z7532,Z2240,Z2240⟩,(R (R (R Z3121 u92 92) u116 116) u122 122)⟩,⟨⟨(R u94 Z681 94),Z5234,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u65 Z1701 65),Z6869,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2437,Z3503⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3784,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z941 u20 20) u27 27),(R (R Z5486 u27 27) u60 60),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R Z1948 u54 54),Z7119,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R Z2663 u116 116)⟩,⟨⟨(R u71 Z331 71),Z4403,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),Z5796,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z7316,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z545,Z5038,Z545,Z545⟩,⟨(R Z1470 u30 30),Z6713,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u100 Z2285 100),Z7714,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u7 Z723 7),(R (R Z5319 u26 26) u27 27),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1749 100),Z6897,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2461,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z997,Z5556,Z997,Z997⟩,⟨(R u7 Z1987 7),Z7169,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2758⟩,⟨⟨(R u71 Z365 71),(R Z4921 u26 26),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u32 Z1202 32),(R Z5821 u60 60),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2171,Z7430,Z2171,Z2171⟩,(R u57 Z2942 57)⟩,⟨⟨(R u12 Z564 12),(R (R (R Z5086 u20 20) u26 26) u60 60),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u32 Z1556 32),Z6756,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7792 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3357⟩,⟨⟨(R u12 Z771 12),(R Z5374 u26 26),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u100 Z1794 100),Z6932,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2507,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3874,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1064,Z5709,Z1064,Z1064⟩,⟨(R u71 Z2023 71),Z7204,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2848⟩,⟨⟨(R u65 Z427 65),(R Z4956 u27 27),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),(R Z5850 u60 60),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2215,Z7475,Z2215,Z2215⟩,(R u57 Z3030 57)⟩,⟨⟨(R Z646 u69 69),(R (R Z5176 u20 20) u60 60),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1605,Z6801,Z1605,Z1605⟩,Z2405,Z3441⟩,⟨⟨(R u1 Z823 1),(R Z5399 u26 26),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1862 100),Z6988,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R Z2581 u54 54),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z903,(R Z5456 u27 27),Z903,Z903⟩,⟨(R Z1919 u69 69),Z7069,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2635⟩,⟨⟨(R u7 Z314 7),(R Z4274 u26 26),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u94 Z1116 94),(R Z5772 u60 60),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u100 Z2073 100),(R Z7290 u116 116),(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z2872⟩,⟨⟨Z491,Z5018,Z491,Z491⟩,⟨(R Z1388 u92 92),Z6233,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u12 Z2246 12),Z7597,(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u94 Z692 94),(R Z5283 u60 60),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1712,Z6884,Z1712,Z1712⟩,Z2441,Z3519⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3795,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z945,(R (R Z5497 u27 27) u60 60),Z945,Z945⟩,⟨Z1954,Z7138,Z1954,Z1954⟩,(R (R Z2689 u20 20) u36 36)⟩,⟨⟨(R u7 Z335 7),Z4631,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R Z5805 u60 60),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z7350,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨(R u12 Z550 12),(R Z5045 u60 60),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u94 Z1476 94),Z6719,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2316,(R Z7728 u116 116),Z2316,Z2316⟩,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5325 u26 26) u27 27) u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1753 100),Z6901,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R Z2477 u64 64),Z3594⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3827,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1017 u92 92),Z5565,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1995 7),Z7189,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u71 Z369 71),(R (R Z4937 u26 26) u27 27),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1220,(R Z5830 u60 60),Z1220,Z1220⟩,⟨(R Z2186 u122 122),(R Z7442 u116 116),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z2948 57)⟩,⟨⟨Z602,(R (R Z5096 u20 20) u27 27),Z602,Z602⟩,⟨Z1590,(R Z6762 u116 116),Z1590,Z1590⟩,⟨(R u62 Z2356 62),Z7831,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3380⟩,⟨⟨(R u32 (R u12 Z777 12) 32),(R Z5378 u26 26),(R u32 (R u12 Z777 12) 32),(R u32 (R u12 Z777 12) 32)⟩,⟨Z1805,Z6937,Z1805,Z1805⟩,(R u121 Z2535 121),Z3647⟩⟩,⟨⟨⟨Z270,Z3878,Z270,Z270⟩,⟨(R Z1074 u69 69),Z5714,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z2052 u36 36),Z7243,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2852⟩,⟨⟨Z436,(R (R Z4964 u27 27) u60 60),Z436,Z436⟩,⟨(R u121 Z1274 121),(R Z5858 u60 60),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2222,Z7482,Z2222,Z2222⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z651 u69 69),(R (R Z5188 u20 20) u60 60),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6818,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2413,Z3447⟩,⟨⟨(R u65 Z847 65),(R Z5405 u26 26),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u100 Z1868 100) u116 116),Z7005,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z2596,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z908,(R Z5466 u27 27),Z908,Z908⟩,⟨(R Z1923 u69 69),Z7075,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2655⟩,⟨⟨(R u71 Z319 71),(R (R Z4307 u26 26) u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),Z5782,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2080,Z7296,Z2080,Z2080⟩,Z2876⟩,⟨⟨Z531,(R Z5027 u60 60),Z531,Z531⟩,⟨(R Z1392 u92 92),Z6333,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u100 Z2270 100),Z7631,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3231⟩,⟨⟨(R u7 Z707 7),(R Z5305 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1734 u36 36),Z6888,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2448,Z3527⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3803,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z952,(R Z5502 u27 27),Z952,Z952⟩,⟨(R Z1973 u118 118),Z7144,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2719⟩,⟨⟨(R u7 Z341 7),Z4695,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),(R Z5812 u60 60),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2145,Z7388,Z2145,Z2145⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z5052 u60 60),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6733,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2321,Z7775,Z2321,Z2321⟩,Z3322⟩,⟨⟨(R u71 Z746 71),(R Z5339 u26 26),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1763,Z6911,Z1763,Z1763⟩,Z2487,Z3610⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,⟨(R (R Z1022 u92 92) u116 116),Z5576,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u71 Z2010 71),Z7195,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2825⟩,⟨⟨(R u1 Z389 1),(R Z4945 u26 26),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u96 96),Z5836,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2194,Z7456,Z2194,Z2194⟩,(R u121 Z2961 121)⟩,⟨⟨Z621,(R Z5114 u20 20),Z621,Z621⟩,⟨Z1595,Z6784,Z1595,Z1595⟩,⟨(R u62 Z2364 62),Z7845,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3386⟩,⟨⟨(R Z806 u76 76),(R Z5386 u26 26),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1846 100),Z6942,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u121 Z2544 121),Z3663⟩⟩,⟨⟨⟨Z291,Z3882,Z291,Z291⟩,⟨Z1079,Z5725,Z1079,Z1079⟩,⟨(R Z2056 u36 36),Z7260,(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z2856⟩,⟨⟨(R u12 Z453 12),Z4978,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 Z1280 121),(R Z5866 u60 60),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2230,(R Z7488 u116 116),Z2230,Z2230⟩,(R u121 Z3057 121)⟩,⟨⟨Z657,(R Z5202 u26 26),Z657,Z657⟩,⟨(R u1 Z1666 1),Z6838,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2428,Z3454⟩,⟨⟨(R u65 Z854 65),(R (R Z5413 u26 26) u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,Z7027,Z1879,Z1879⟩,(R (R Z2611 u118 118) u122 122),Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z887 u20 20),(R Z5421 u27 27),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1899,Z7048,Z1899,Z1899⟩,Z2620⟩,⟨⟨(R Z297 u69 69),(R Z4058 u26 26),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5746,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u100 Z2062 100),(R Z7276 u116 116),(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z2862⟩,⟨⟨Z484,Z5009,Z484,Z484⟩,⟨(R (R Z1338 u92 92) u122 122),Z6029,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2237,(R Z7520 u116 116),Z2237,Z2237⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R Z678 u30 30),(R (R Z5220 u27 27) u60 60),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1695 65),Z6855,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2433,Z3498⟩⟩,⟨⟨⟨Z35,Z3780,Z35,Z35⟩,⟨Z917,(R (R Z5479 u27 27) u60 60),Z917,Z917⟩,⟨Z1931,Z7091,Z1931,Z1931⟩,(R Z2660 u116 116)⟩,⟨⟨(R u71 Z328 71),(R Z4350 u27 27),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),Z5791,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),Z7303,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2888⟩,⟨⟨(R Z541 u76 76),(R Z5034 u60 60),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1461,Z6477,Z1461,Z1461⟩,⟨(R u100 Z2279 100),Z7657,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3254⟩,⟨⟨(R u7 Z719 7),(R (R Z5316 u26 26) u27 27),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,Z6894,Z1743,Z1743⟩,Z2453,Z3545⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z967,(R Z5540 u60 60),Z967,Z967⟩,⟨(R u7 Z1981 7),Z7163,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2743 u54 54)⟩,⟨⟨(R u71 Z362 71),(R Z4914 u20 20),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 Z1184 32),Z5818,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2162,Z7414,Z2162,Z2162⟩,(R u57 Z2938 57)⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R Z5068 u20 20),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6750,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7788,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3351⟩,⟨⟨Z758,(R Z5369 u26 26),Z758,Z758⟩,⟨(R Z1790 u36 36),Z6925,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R Z2504 u110 110) u128 128),Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R Z5584 u60 60),Z1049,Z1049⟩,⟨(R u71 Z2019 71),(R Z7200 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2836⟩,⟨⟨(R u65 Z421 65),(R Z4951 u26 26),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1234 u96 96),(R Z5845 u60 60),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2207,Z7464,Z2207,Z2207⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z638,(R Z5164 u20 20),Z638,Z638⟩,⟨(R Z1602 u96 96),(R Z6791 u116 116),(R Z1602 u96 96),(R Z1602 u96 96)⟩,Z2402,Z3427⟩,⟨⟨Z811,(R (R Z5395 u26 26) u60 60),Z811,Z811⟩,⟨(R u100 Z1855 100),Z6976,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2556,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3741,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,(R Z5427 u27 27),Z897,Z897⟩,⟨Z1908,Z7059,Z1908,Z1908⟩,Z2632⟩,⟨⟨(R u7 Z306 7),(R (R Z4181 u20 20) u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,(R Z5759 u60 60),Z1108,Z1108⟩,⟨Z2070,Z7283,Z2070,Z2070⟩,Z2866⟩,⟨⟨(R Z488 u76 76),Z5014,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1385,Z6053,Z1385,Z1385⟩,⟨Z2241,Z7535,Z2241,Z2241⟩,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨Z683,Z5260,Z683,Z683⟩,⟨(R u65 Z1703 65),Z6870,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2438,Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3787,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5487 u27 27),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R Z1949 u54 54),Z7123,(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R Z2664 u116 116)⟩,⟨⟨(R u71 Z332 71),Z4535,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z5797,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2121 121),Z7332,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u12 Z547 12),(R Z5040 u60 60),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1471 u30 30),Z6714,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2291 u76 76),Z7719,(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 Z725 7),(R (R Z5320 u26 26) u27 27),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1750 100),Z6898,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2463,Z3551⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3824,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z999,(R Z5557 u60 60),Z999,Z999⟩,⟨(R u7 Z1990 7),Z7177,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2761⟩,⟨⟨(R u71 Z366 71),Z4926,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1205 u20 20),Z5823,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2177,Z7435,Z2177,Z2177⟩,(R u57 Z2943 57)⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R (R Z5092 u20 20) u27 27),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u32 Z1557 32),Z6758,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2347 u125 125),Z7793,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3359⟩,⟨⟨Z773,(R Z5375 u26 26),Z773,Z773⟩,⟨(R u100 Z1796 100),Z6933,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u57 Z2509 57),Z3642⟩⟩,⟨⟨⟨Z247,Z3875,Z247,Z247⟩,⟨(R Z1070 u69 69),Z5710,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2030,Z7224,Z2030,Z2030⟩,Z2849⟩,⟨⟨(R u65 Z428 65),(R Z4958 u27 27),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),Z5851,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2217,Z7479,Z2217,Z2217⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z647 u69 69),(R (R Z5181 u20 20) u60 60),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6811,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2407,Z3443⟩,⟨⟨(R u65 Z840 65),(R (R Z5401 u26 26) u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z6990 u116 116),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,(R Z2582 u54 54),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z904,(R Z5459 u27 27),Z904,Z904⟩,⟨(R Z1920 u69 69),Z7070,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2639⟩,⟨⟨(R u7 Z315 7),(R Z4295 u26 26),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u94 Z1119 94),(R Z5777 u60 60),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u100 Z2074 100),(R Z7292 u116 116),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z2873⟩,⟨⟨(R Z492 u76 76),(R Z5019 u60 60),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1389 u92 92),Z6247,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u12 Z2249 12),Z7615,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u94 Z695 94),(R Z5290 u60 60),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1720,Z6885,Z1720,Z1720⟩,Z2443,Z3521⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z947,(R Z5498 u27 27),Z947,Z947⟩,⟨Z1963,Z7140,Z1963,Z1963⟩,(R (R (R Z2690 u20 20) u36 36) u60 60)⟩,⟨⟨(R u7 Z337 7),Z4655,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z5806,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z7366,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨(R u12 Z551 12),Z5046,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1485,Z6720,Z1485,Z1485⟩,⟨Z2318,Z7769,Z2318,Z2318⟩,Z3318⟩,⟨⟨(R u71 Z740 71),(R (R Z5326 u26 26) u27 27),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1754 100),Z6903,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R Z2478 u64 64),Z3595⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3829,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5570 u60 60),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u7 Z1996 7),Z7191,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u71 Z370 71),(R Z4941 u26 26),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1221,Z5831,Z1221,Z1221⟩,⟨(R (R Z2187 u110 110) u122 122),Z7443,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u121 Z2955 121)⟩,⟨⟨Z605,(R (R (R Z5100 u20 20) u27 27) u60 60),Z605,Z605⟩,⟨Z1591,Z6775,Z1591,Z1591⟩,⟨(R u62 Z2358 62),Z7833,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3382⟩,⟨⟨Z788,(R (R Z5380 u26 26) u60 60),Z788,Z788⟩,⟨Z1808,Z6938,Z1808,Z1808⟩,(R u121 Z2538 121),Z3649⟩⟩,⟨⟨⟨Z286,Z3879,Z286,Z286⟩,⟨(R Z1075 u69 69),(R Z5715 u60 60),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z2053 u36 36),(R Z7246 u116 116),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2853⟩,⟨⟨Z440,(R Z4965 u27 27),Z440,Z440⟩,⟨(R u121 Z1276 121),(R Z5860 u60 60),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2223,Z7483,Z2223,Z2223⟩,(R u121 Z3048 121)⟩,⟨⟨Z652,(R (R Z5190 u20 20) u60 60),Z652,Z652⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6824,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2425,Z3449⟩,⟨⟨(R u65 Z849 65),(R (R Z5406 u26 26) u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z7007 u116 116),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z910,(R Z5468 u27 27),Z910,Z910⟩,⟨Z1924,Z7076,Z1924,Z1924⟩,Z2656⟩,⟨⟨(R u71 Z320 71),(R Z4310 u26 26),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R Z5784 u60 60),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z7298,Z2083,Z2083⟩,Z2877⟩,⟨⟨Z532,Z5029,Z532,Z532⟩,⟨Z1393,Z6335,Z1393,Z1393⟩,⟨Z2271,Z7639,Z2271,Z2271⟩,(R Z3232 u64 64)⟩,⟨⟨(R u7 Z710 7),Z5306,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1735 u36 36),Z6889,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2449,Z3528⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3805,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z958,(R (R Z5504 u27 27) u60 60),Z958,Z958⟩,⟨(R (R Z1974 u110 110) u118 118),Z7148,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2735⟩,⟨⟨(R u7 Z342 7),Z4699,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R Z5814 u60 60),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2157,Z7399,Z2157,Z2157⟩,(R u57 Z2933 57)⟩,⟨⟨(R u12 Z555 12),Z5053,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6739,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2332,Z7778,Z2332,Z2332⟩,Z3325⟩,⟨⟨(R u71 Z748 71),(R Z5363 u26 26),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,Z6913,Z1765,Z1765⟩,Z2489,Z3611⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3839,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1023,(R Z5579 u60 60),Z1023,Z1023⟩,⟨(R u71 Z2012 71),Z7196,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2826⟩,⟨⟨(R u1 Z392 1),(R Z4946 u26 26),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1230 u96 96),(R Z5837 u60 60),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2196,Z7457,Z2196,Z2196⟩,(R u121 Z2962 121)⟩,⟨⟨Z625,(R (R Z5146 u20 20) u60 60),Z625,Z625⟩,⟨Z1597,Z6785,Z1597,Z1597⟩,⟨(R u62 Z2365 62),(R Z7846 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3388⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z5388 u26 26) u60 60),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u100 Z1848 100),Z6943,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u121 Z2547 121),Z3665⟩⟩,⟨⟨⟨Z293,Z3883,Z293,Z293⟩,⟨Z1082,(R Z5730 u60 60),Z1082,Z1082⟩,⟨(R u100 Z2057 100),Z7261,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z2857⟩,⟨⟨Z458,Z5002,Z458,Z458⟩,⟨(R u94 Z1319 94),(R Z5868 u60 60),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2233,Z7492,Z2233,Z2233⟩,(R u121 Z3058 121)⟩,⟨⟨Z663,(R Z5204 u26 26),Z663,Z663⟩,⟨(R u1 Z1672 1),Z6848,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2429,Z3456⟩,⟨⟨(R u65 Z856 65),(R Z5414 u26 26),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,Z7030,Z1893,Z1893⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33497 ok33497)
