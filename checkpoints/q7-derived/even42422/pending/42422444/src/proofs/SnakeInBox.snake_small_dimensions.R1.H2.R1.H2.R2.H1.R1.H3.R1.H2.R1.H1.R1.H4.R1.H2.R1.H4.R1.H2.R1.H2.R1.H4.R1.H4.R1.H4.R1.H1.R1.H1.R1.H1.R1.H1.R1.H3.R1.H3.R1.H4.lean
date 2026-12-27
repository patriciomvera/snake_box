import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s25723 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 900825487650652224) (lf 155653) (lf 155653)) (node (lf 10920940892388331913224) (lf 900814489246040108) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1513254010252492816) (lf 1035951066443448416) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 14093884496544902529118) (lf 7969741125347505913888) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 109960827576454) (lf 1053968763756265483) (lf 109960827576454) (lf 109960827576454)) (node (lf 12953460909) (lf 109959216431156) (lf 12953460909) (lf 12953460909)) (node (lf 1835225) (lf 87970996813846) (lf 1835225) (lf 1835225)) (lf 3457325)) (node (node (lf 5570224147) (lf 128649974677528) (lf 5570224147) (lf 5570224147)) (node (lf 175926223028272) (lf 1008906380142968886) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709555343520) (lf 118759067680816) (lf 123709555343520) (lf 123709555343520)) (lf 3408231)) (node (node (lf 14966595743) (lf 109956934729768) (lf 14966595743) (lf 14966595743)) (node (lf 110514274869385) (lf 1035937873511891016) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 7969732104954111623176) (lf 1957999) (lf 1957999)) (lf 100059182333963))) (node (node (node (lf 1597575) (lf 981894679258415176) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 1008900880974135340) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206729) (lf 1144042956669255786) (lf 15101206729) (lf 15101206729)) (node (lf 3326211) (lf 7969786164642314584102) (lf 3326211) (lf 3326211))) (node (node (lf 11611021453) (lf 6711214104) (lf 11611021453) (lf 11611021453)) (node (lf 11437260579116744491030) (lf 1008926169741606964) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122060489179290) (lf 111061009776666) (lf 122060489179290) (lf 122060489179290)) (lf 3350935)) (node (node (lf 84023517438318590189256710) (lf 1144037459110920216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5570617411) (lf 1035933474257272896) (lf 5570617411) (lf 5570617411)) (node (lf 61029942616135) (lf 130854635290686) (lf 61029942616135) (lf 61029942616135)) (lf 3391859)) (node (node (lf 123708011454623) (lf 123151745466408) (lf 123708011454623) (lf 123708011454623)) (node (lf 8560262142083443769540) (lf 119854821228628) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 131407411994831) (lf 8191327221019652587528) (lf 131407411994831) (lf 131407411994831)) (lf 9329115176))) (node (node (node (lf 4630814725) (lf 139647037456468) (lf 4630814725) (lf 4630814725)) (node (lf 3288719403) (lf 1035922479141126188) (lf 3288719403) (lf 3288719403)) (node (lf 12544182333624451366932) (lf 108860778528776) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3162383) (lf 7305793455477668479024) (lf 3162383) (lf 3162383))) (node (node (lf 1433735) (lf 109955995041816) (lf 1433735) (lf 1433735)) (node (lf 1573049) (lf 1144040757645852724) (lf 1573049) (lf 1573049)) (node (lf 123710025195679) (lf 108862657576996) (lf 123710025195679) (lf 123710025195679)) (lf 3342667)) (node (node (lf 48930482233353) (lf 94564711235624) (lf 48930482233353) (lf 48930482233353)) (node (lf 98530627489893313900199942) (lf 105561170149440) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071984270166769830) (lf 118761215164496) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3473789)) (node (node (lf 55528088969251) (lf 1144037459110920232) (lf 55528088969251) (lf 55528088969251)) (node (lf 8634058124478159274122) (lf 139646433427540) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974947) (lf 936849887495585812) (lf 974947) (lf 974947)) (lf 9060384820))) (node (node (node (lf 1122439) (lf 1035951068658057312) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 1053942375476805684) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769431) (lf 108861046964236) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293467) (lf 7305793463174249873470) (lf 3293467) (lf 3293467))) (node (node (lf 9731940489) (lf 100063611633688) (lf 9731940489) (lf 9731940489)) (node (lf 12953575583) (lf 1053942375477051446) (lf 12953575583) (lf 12953575583)) (node (lf 53332689952801) (lf 127554489745446) (lf 53332689952801) (lf 53332689952801)) (lf 3440987)) (node (node (lf 10335977612) (lf 864791188308672552) (lf 10335977612) (lf 10335977612)) (node (lf 57729796874311) (lf 1053952271081717832) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925227) (lf 7674512142180183867400) (lf 1925227) (lf 1925227)) (lf 100064618266648)) (node (node (lf 88859811084653856798556166) (lf 1008900880973856812) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731147) (lf 126451891093590) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 7969786155846221561878) (lf 7986798647) (lf 7986798647)) (lf 9060679732)))) (node (node (node (node (lf 286731) (lf 1008911876090232843) (lf 286731) (lf 286731)) (node (lf 129204361732267) (lf 8633977040986658373676) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448521) (lf 1035951067651424352) (lf 14027448521) (lf 14027448521)) (node (lf 140203773386943) (lf 828753601907441700) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 221195) (lf 128650914381835) (lf 221195) (lf 221195)) (node (lf 3691421747) (lf 123151745450036) (lf 3691421747) (lf 3691421747)) (node (lf 1794139) (lf 12349259798) (lf 1794139) (lf 1794139)) (lf 3244337)) (node (node (lf 84672462880915) (lf 123151745466392) (lf 84672462880915) (lf 84672462880915)) (node (lf 106115691389089) (lf 1144014369366769718) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181459523) (lf 13154844740) (lf 7181459523) (lf 7181459523)) (lf 3391851)) (node (node (lf 12819095703) (lf 1035937872303685672) (lf 12819095703) (lf 12819095703)) (node (lf 128107668906183) (lf 1144024264971583560) (lf 128107668906183) (lf 128107668906183)) (node (lf 13503516619794991923246) (lf 828759097586614280) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 109960491499560))) (node (node (node (lf 1335443) (lf 109960491892808) (lf 1335443) (lf 1335443)) (node (lf 11068532859376786292772) (lf 1144008871808516140) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5839167571) (lf 666607519896076296) (lf 5839167571) (lf 5839167571)) (node (lf 3383707) (lf 999900283486847014) (lf 3383707) (lf 3383707))) (node (node (lf 385035) (lf 139646432772120) (lf 385035) (lf 385035)) (node (lf 105015777091751) (lf 1144034160575987764) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 12349341728) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 86871553228934) (lf 126451891093528) (lf 86871553228934) (lf 86871553228934)) (node (lf 13624729795) (lf 1008911876090413120) (lf 13624729795) (lf 13624729795)) (node (lf 56631493189671) (lf 118760409858116) (lf 56631493189671) (lf 56631493189671)) (lf 3408249)) (node (node (lf 123708011454609) (lf 8053768232) (lf 123708011454609) (lf 123708011454609)) (node (lf 1663051) (lf 1053965465221333076) (lf 1663051) (lf 1663051)) (node (lf 140203773452463) (lf 7969885229540465754124) (lf 140203773452463) (lf 140203773452463)) (lf 94563637493771))) (node (node (node (lf 13221568645) (lf 126450683002891) (lf 13221568645) (lf 13221568645)) (node (lf 3154468903) (lf 1035922480349102124) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 122054918258696) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293455) (lf 7969903263730184568880) (lf 3293455) (lf 3293455))) (node (node (lf 1695919) (lf 123151745187864) (lf 1695919) (lf 1695919)) (node (lf 12752076954) (lf 864791189650931766) (lf 12752076954) (lf 12752076954)) (node (lf 140202699612319) (lf 122056797306916) (lf 140202699612319) (lf 140202699612319)) (lf 3293521)) (node (node (lf 1270031589404983306) (lf 100059182432296) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 127007486189767) (lf 1144019866925072448) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273498697) (lf 127557845188696) (lf 57731273498697) (lf 57731273498697)) (lf 3383707)) (node (node (lf 55528894308389) (lf 139646433263656) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027366541) (lf 1053962166686400598) (lf 14027366541) (lf 14027366541)) (node (lf 811091) (lf 7674737328758622568468) (lf 811091) (lf 811091)) (lf 119852807651339))) (node (node (node (lf 22541666230281) (lf 123153356161035) (lf 22541666230281) (lf 22541666230281)) (node (lf 8781505959783715651750) (lf 1008911876090232884) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426882073) (lf 122055186694156) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195173) (lf 8560262135479863541828) (lf 3195173) (lf 3195173))) (node (node (lf 11879456905) (lf 105561169854488) (lf 11879456905) (lf 11879456905)) (node (lf 140200686117039) (lf 1008906378532274230) (lf 140200686117039) (lf 140200686117039)) (node (lf 12986944728738600517664) (lf 107763548586026) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3318163)) (node (node (lf 2214846487) (lf 100062269456424) (lf 2214846487) (lf 2214846487)) (node (lf 57729259986953) (lf 981894676641169480) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288176133265261609002) (lf 8781316786604770230280) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 9328820248)) (node (node (lf 1035927981531652230) (lf 1144008871808237612) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027448523) (lf 139646433427542) (lf 14027448523) (lf 14027448523)) (node (lf 206716307161176) (lf 7969876227838769135638) (lf 206716307161176) (lf 206716307161176)) (lf 864791193073483830)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053947873035026443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 981879282807242796) (lf 15772016811) (lf 15772016811)) (node (lf 14027448521) (lf 1144037459111116896) (lf 14027448521) (lf 14027448521)) (node (lf 140203706269886) (lf 7969786163542802956324) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1269899) (lf 94560953106456) (lf 1269899) (lf 1269899)) (node (lf 169328347856916) (lf 8053751860) (lf 169328347856916) (lf 169328347856916)) (node (lf 104576584825608357357895706) (lf 111060741341206) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3391797)) (node (node (lf 46732801155093) (lf 8053768216) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115624272032) (lf 900825484362317888) (lf 106115624272032) (lf 106115624272032)) (node (lf 59930430971941) (lf 14899675230) (lf 59930430971941) (lf 59930430971941)) (lf 3162479)) (node (node (lf 53330676293663) (lf 5772050472) (lf 53330676293663) (lf 53330676293663)) (node (lf 114912455598217) (lf 126450683002964) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943823) (lf 972878683709308936) (lf 16040943823) (lf 16040943823)) (lf 123154362794024))) (node (node (node (lf 1089541) (lf 6711574539) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 8634058105779951190060) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972369429) (lf 90169080578056) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260681) (lf 7674737338654227218470) (lf 3260681) (lf 3260681))) (node (node (lf 81605370723245044590002182) (lf 94563771711512) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 104465954168998) (lf 123153356161076) (lf 104465954168998) (lf 104465954168998)) (node (lf 53332690034719) (lf 118757993938976) (lf 53332690034719) (lf 53332690034719)) (lf 3211591)) (node (node (lf 13745439023113) (lf 94561490010152) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042021381) (lf 8634058116775067467840) (lf 55531042021381) (lf 55531042021381)) (node (lf 108203214782563847118798886) (lf 114362497499206) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506553)) (node (node (lf 2886000675) (lf 1035947767908483112) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 128649974808660) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040730801) (lf 7305586274501646270484) (lf 16040730801) (lf 16040730801)) (lf 94567060504620))) (node (node (node (lf 11074183301) (lf 119853479051275) (lf 11074183301) (lf 11074183301)) (node (lf 7449468967) (lf 864791188308672564) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151174) (lf 87970325725196) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162391) (lf 936857586492899398) (lf 3162391) (lf 3162391))) (node (node (lf 3288473613) (lf 8053489688) (lf 3288473613) (lf 3288473613)) (node (lf 35738356211759) (lf 900819986804178998) (lf 35738356211759) (lf 35738356211759)) (node (lf 9371954918371161129118) (lf 12349390886) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3424597)) (node (node (lf 1794203) (lf 5771788328) (lf 1794203) (lf 1794203)) (node (lf 1035941177416278150) (lf 109957874352200) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 57731273269289) (lf 5903624711100845686792) (lf 57731273269289) (lf 57731273269289)) (lf 3539327)) (node (node (lf 11544076450) (lf 1144042956669141032) (lf 11544076450) (lf 11544076450)) (node (lf 13557596300) (lf 1035951066443415638) (lf 13557596300) (lf 13557596300)) (node (lf 8523817079) (lf 7969930269934786052116) (lf 8523817079) (lf 8523817079)) (lf 123154631229492))) (node (node (node (lf 79791760533807327459983364) (lf 128649974808583) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 91880723694654925561987088) (lf 1144019866924613684) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426865737) (lf 87970862596116) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260711) (lf 8191327260602071187536) (lf 3260711) (lf 3260711))) (node (node (lf 14027202705) (lf 1053952271081603096) (lf 14027202705) (lf 14027202705)) (node (lf 17114325175) (lf 100063611895862) (lf 17114325175) (lf 17114325175)) (node (lf 123710025179345) (lf 127554758180906) (lf 123710025179345) (lf 123710025179345)) (lf 3514795)) (node (node (lf 4228112411) (lf 900825483422728232) (lf 4228112411) (lf 4228112411)) (node (lf 57730333745221) (lf 1008916274405441608) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407411765419) (lf 7969669054559328321544) (lf 131407411765419) (lf 131407411765419)) (lf 9060679704)) (node (node (lf 26940786663433) (lf 8264961094718503436332) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893198023) (lf 9371954915616207143002) (lf 13893198023) (lf 13893198023)) (node (lf 1007707) (lf 7969930271034297679894) (lf 1007707) (lf 1007707)) (lf 1008906381149601846)))) (node (node (node (node (lf 1335429) (lf 1144019866924613643) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 1053936877918912556) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399313) (lf 1144042956669141092) (lf 14027399313) (lf 14027399313)) (node (lf 3195139) (lf 7674737337554715590692) (lf 3195139) (lf 3195139))) (node (node (lf 9887652990688889487364) (lf 109955994943512) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34638307680279) (lf 6711590964) (lf 34638307680279) (lf 34638307680279)) (node (lf 14899962058) (lf 130851950936086) (lf 14899962058) (lf 14899962058)) (lf 3522869)) (node (node (lf 1237015) (lf 1144034160575987736) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 900825486644019264) (lf 4765294659) (lf 4765294659)) (node (lf 13134550210374361710628) (lf 108864402407486) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3309935)) (node (node (lf 10625756950164884619280) (lf 126450682986536) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 128107668971721) (lf 1008926169741606996) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911023) (lf 7674737322161552801800) (lf 16040911023) (lf 16040911023)) (lf 126452897726504))) (node (node (node (lf 4630585349) (lf 128649974677515) (lf 4630585349) (lf 4630585349)) (node (lf 96768634470564) (lf 8486511174787770613804) (lf 96768634470564) (lf 96768634470564)) (node (lf 48933972254741) (lf 12349145096) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195149) (lf 8191327237512327004198) (lf 3195149) (lf 3195149))) (node (node (lf 1695889) (lf 94566053412888) (lf 1695889) (lf 1695889)) (node (lf 12886417590) (lf 8053882932) (lf 12886417590) (lf 12886417590)) (node (lf 69825364451407) (lf 96768029491236) (lf 69825364451407) (lf 69825364451407)) (lf 3342663)) (node (node (lf 48929945346057) (lf 94563637493800) (lf 48929945346057) (lf 48929945346057)) (node (lf 109964384813188) (lf 1008911877701107776) (lf 109964384813188) (lf 109964384813188)) (node (lf 131407143297191) (lf 130855172161606) (lf 131407143297191) (lf 131407143297191)) (lf 3375485)) (node (node (lf 11476967587) (lf 123152013983784) (lf 11476967587) (lf 11476967587)) (node (lf 14698504387) (lf 126451891093588) (lf 14698504387) (lf 14698504387)) (node (lf 15973613744) (lf 7969714097152671875092) (lf 15973613744) (lf 15973613744)) (lf 100064618266676))) (node (node (node (lf 73735) (lf 119855828107354) (lf 73735) (lf 73735)) (node (lf 12819243183) (lf 981884780365135924) (lf 12819243183) (lf 12819243183)) (node (lf 48934106603593) (lf 96766418878476) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293463) (lf 972891881070067792) (lf 3293463) (lf 3293463))) (node (node (lf 5435957257) (lf 100061329932312) (lf 5435957257) (lf 5435957257)) (node (lf 69823350956063) (lf 981884780365381686) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690051161) (lf 111061815083046) (lf 53332690051161) (lf 53332690051161)) (lf 3359063)) (node (node (lf 10805797005) (lf 126450682724392) (lf 10805797005) (lf 10805797005)) (node (lf 48933166964805) (lf 981894675970048072) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500509225) (lf 7010429355525432049672) (lf 66527500509225) (lf 66527500509225)) (lf 123154362793995)) (node (node (lf 56627600613411) (lf 900814488306352172) (lf 56627600613411) (lf 56627600613411)) (node (lf 5436465223) (lf 126450683117654) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 828753600967917590) (lf 8523800679) (lf 8523800679)) (lf 128651921014836))) (node (node (node (lf 79174032212100) (lf 9060679780) (lf 79174032212100) (lf 79174032212100)) (node (lf 106114751783085) (lf 1008916274136809524) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287234073) (lf 108861583835156) (lf 53332287234073) (lf 53332287234073)) (lf 3195179)) (node (node (lf 1812111379) (lf 119852807913496) (lf 1812111379) (lf 1812111379)) (node (lf 140200551833759) (lf 8634058111277509328950) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709958062288) (lf 107763951239216) (lf 123709958062288) (lf 123709958062288)) (lf 3457381)) (node (node (lf 6375858207) (lf 105559827677224) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874249) (lf 1035937872303915080) (lf 57729796874249) (lf 57729796874249)) (node (lf 15772237994) (lf 6493974564656153624584) (lf 15772237994) (lf 15772237994)) (lf 94560953106443)) (node (node (lf 57727112224777) (lf 864785692092792876) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714439) (lf 1035947769116541018) (lf 16040714439) (lf 16040714439)) (node (lf 208915397443676) (lf 6125057710773940551712) (lf 208915397443676) (lf 208915397443676)) (lf 1053942377691824182))))) (node (node (node (node (node (lf 286725) (lf 105558753935371) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 8043681230626878980140) (lf 1400875) (lf 1400875)) (node (lf 1513262256791076880) (lf 1053965465221365856) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 14093884496544902529086) (lf 972878685319921696) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 109960827576452) (lf 126451891093515) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879686289) (lf 1144024264971190324) (lf 11879686289) (lf 11879686289)) (node (lf 1777864) (lf 90170020102166) (lf 1777864) (lf 1777864)) (lf 3522861)) (node (node (lf 10134659219) (lf 8053751832) (lf 10134659219) (lf 10134659219)) (node (lf 175926223028256) (lf 9371954895824997842998) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913040483) (lf 122057602613296) (lf 6913040483) (lf 6913040483)) (lf 3457383)) (node (node (lf 10671579287) (lf 981894675969933352) (lf 10671579287) (lf 10671579287)) (node (lf 119311039013063) (lf 9371981927318366765128) (lf 119311039013063) (lf 119311039013063)) (node (lf 69826438324327) (lf 828753600028393480) (lf 69826438324327) (lf 69826438324327)) (lf 105562176487464))) (node (node (node (lf 1204363) (lf 1008916276754251848) (lf 1204363) (lf 1204363)) (node (lf 59926672416805) (lf 94564711579692) (lf 59926672416805) (lf 59926672416805)) (node (lf 123709085524113) (lf 14496522328) (lf 123709085524113) (lf 123709085524113)) (node (lf 3416479) (lf 891813892429758502) (lf 3416479) (lf 3416479))) (node (node (lf 1155205) (lf 126450682626072) (lf 1155205) (lf 1155205)) (node (lf 11437512784544503578662) (lf 119853479051316) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321755) (lf 118757591285786) (lf 6510321755) (lf 6510321755)) (lf 3408193)) (node (node (lf 84023517546408279781031942) (lf 126450683117592) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6644359235) (lf 1053947873035190336) (lf 6644359235) (lf 6644359235)) (node (lf 61029942616103) (lf 108864805060676) (lf 61029942616103) (lf 61029942616103)) (lf 3424627)) (node (node (lf 12953329809) (lf 6711590952) (lf 12953329809) (lf 12953329809)) (node (lf 7969930299079227113608) (lf 1144034160575987796) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203773485263) (lf 6272586616372495335436) (lf 140203773485263) (lf 140203773485263)) (lf 139646432772107))) (node (node (node (lf 9463472261) (lf 119855827861590) (lf 9463472261) (lf 9463472261)) (node (lf 3288719399) (lf 1053936877919043628) (lf 3288719399) (lf 3288719399)) (node (lf 12544200348022960848916) (lf 111059801817096) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3211535) (lf 7969876242132420296752) (lf 3211535) (lf 3211535))) (node (node (lf 1695879) (lf 5637570584) (lf 1695879) (lf 1695879)) (node (lf 12819194011) (lf 128650914381876) (lf 12819194011) (lf 12819194011)) (node (lf 140202833862863) (lf 111061680865316) (lf 140202833862863) (lf 140202833862863)) (lf 3178833)) (node (node (lf 10330573015638421454868) (lf 1035922479140667432) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 98531217785703672605851654) (lf 1035933475465379904) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857387475110) (lf 122059750096976) (lf 130857387475110) (lf 130857387475110)) (lf 3506557)) (node (node (lf 29140078338083) (lf 126450683117608) (lf 29140078338083) (lf 29140078338083)) (node (lf 14027415749) (lf 1008926169741606998) (lf 14027415749) (lf 14027415749)) (node (lf 974931) (lf 972878684514615316) (lf 974931) (lf 974931)) (lf 9060401204))) (node (node (node (lf 1237127) (lf 1035951066443415563) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 100063611633716) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348761) (lf 111060070252556) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178785) (lf 7674737351848366751806) (lf 3178785) (lf 3178785))) (node (node (lf 10805715085) (lf 105558753935384) (lf 10805715085) (lf 10805715085)) (node (lf 17114341567) (lf 100063611879478) (lf 17114341567) (lf 17114341567)) (node (lf 53332555800609) (lf 130853024677926) (lf 53332555800609) (lf 53332555800609)) (lf 3473755)) (node (node (lf 10738630796) (lf 900819985864507432) (lf 10738630796) (lf 10738630796)) (node (lf 44535120453641) (lf 109959216545864) (lf 44535120453641) (lf 44535120453641)) (node (lf 59930565173323) (lf 7969660047360073564168) (lf 59930565173323) (lf 59930565173323)) (lf 109960223064088)) (node (node (lf 88859811120685952352403462) (lf 94564711301164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 1144040757645852758) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 891813891356016662) (lf 7986667575) (lf 7986667575)) (lf 8053489675)))) (node (node (node (node (lf 286739) (lf 105562176782400) (lf 286739) (lf 286739)) (node (lf 11611234467) (lf 900814491527741484) (lf 11611234467) (lf 11611234467)) (node (lf 15101206735) (lf 9371981940512506298464) (lf 15101206735) (lf 15101206735)) (node (lf 17114710238) (lf 7969741127546529169444) (lf 17114710238) (lf 17114710238))) (node (node (lf 352267) (lf 1144042956669141003) (lf 352267) (lf 352267)) (node (lf 3691405347) (lf 6711574580) (lf 3691405347) (lf 3691405347)) (node (lf 52232909840411) (lf 104463671476246) (lf 52232909840411) (lf 52232909840411)) (lf 3309873)) (node (node (lf 1220629) (lf 6711590936) (lf 1220629) (lf 1220629)) (node (lf 106115691323553) (lf 1035927977907241014) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181459491) (lf 13289062470) (lf 7181459491) (lf 7181459491)) (lf 3441003)) (node (node (lf 14966579351) (lf 1053952271081603112) (lf 14966579351) (lf 14966579351)) (node (lf 128106595147913) (lf 119852807929940) (lf 128106595147913) (lf 128106595147913)) (node (lf 13503584176538181550126) (lf 7969786148149640167432) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 9060384808))) (node (node (node (lf 1597587) (lf 9060401236) (lf 1597587) (lf 1597587)) (node (lf 11068532859376786292748) (lf 8265123224305089069100) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6107603027) (lf 82472499068936) (lf 6107603027) (lf 6107603027)) (node (lf 3178761) (lf 1044936279760633894) (lf 3178761) (lf 3178761))) (node (node (lf 647179) (lf 94561490010136) (lf 647179) (lf 647179)) (node (lf 105015777091735) (lf 123152013983796) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690034775) (lf 107762877497376) (lf 53332690034775) (lf 53332690034775)) (lf 3195205)) (node (node (lf 100066162565254) (lf 128650914381848) (lf 100066162565254) (lf 100066162565254)) (node (lf 1613893) (lf 105559827857472) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 127556503011396) (lf 61029808136231) (lf 61029808136231)) (lf 3424633)) (node (node (lf 1008911880453079184) (lf 139646433148968) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 58829979639883) (lf 123153356161108) (lf 58829979639883) (lf 58829979639883)) (node (lf 9372022478413690945710) (lf 7969930265536739541004) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 94563771711499))) (node (node (node (lf 10000375941) (lf 9060679766) (lf 10000375941) (lf 10000375941)) (node (lf 4228243499) (lf 1053936878858616876) (lf 4228243499) (lf 4228243499)) (node (lf 47834326425623) (lf 127552476479496) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326223) (lf 7969930285327948841008) (lf 3326223) (lf 3326223))) (node (node (lf 7600842271574581133446) (lf 6711312408) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1392794) (lf 864791190724673590) (lf 1392794) (lf 1392794)) (node (lf 1144037465621479630) (lf 127554355527716) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3342673)) (node (node (lf 10671579283) (lf 105557411659816) (lf 10671579283) (lf 10671579283)) (node (lf 927851487757353094) (lf 109956934828104) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 57731273498665) (lf 130857453863016) (lf 57731273498665) (lf 57731273498665)) (lf 3408255)) (node (node (lf 55528894341157) (lf 126451891093544) (lf 55528894341157) (lf 55528894341157)) (node (lf 13960298692) (lf 119854821228630) (lf 13960298692) (lf 13960298692)) (node (lf 811059) (lf 7969885233938512265236) (lf 811059) (lf 811059)) (lf 123151745187847))) (node (node (node (lf 40134926016521) (lf 123154631426144) (lf 40134926016521) (lf 40134926016521)) (node (lf 1450033) (lf 105559827677236) (lf 1450033) (lf 1450033)) (node (lf 53332287332425) (lf 127552744914956) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162407) (lf 7969930297422576746566) (lf 3162407) (lf 3162407))) (node (node (lf 14026940553) (lf 109956800512024) (lf 14026940553) (lf 14026940553)) (node (lf 140200686117023) (lf 100062269718582) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944728738600452128) (lf 108863060230186) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3408225)) (node (node (lf 4228128799) (lf 1035927976698888232) (lf 4228128799) (lf 4228128799)) (node (lf 48933703852101) (lf 8634058121173113978952) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288176133265261412394) (lf 6493929528659879837704) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 9060401176)) (node (node (lf 26940786663461) (lf 819749695819005996) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448519) (lf 1008926170010091610) (lf 14027448519) (lf 14027448519)) (node (lf 206716307046488) (lf 7674737329858134196246) (lf 206716307046488) (lf 206716307046488)) (lf 900819990092513334)))) (node (node (node (node (lf 1106053) (lf 105562176946240) (lf 1106053) (lf 1106053)) (node (lf 15771984035) (lf 1008900880974118956) (lf 15771984035) (lf 15771984035)) (node (lf 15101206735) (lf 126451891093604) (lf 15101206735) (lf 15101206735)) (node (lf 140203706269886) (lf 891813892295540772) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1400971) (lf 3489988632) (lf 1400971) (lf 1400971)) (node (lf 1387137825643986964) (lf 139646433132596) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 104576584816600607743361050) (lf 114359276273686) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3424565)) (node (node (lf 46732801122309) (lf 139646433148952) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115624206496) (lf 8043681241621995257920) (lf 106115624206496) (lf 106115624206496)) (node (lf 57731139018789) (lf 15570763880) (lf 57731139018789) (lf 57731139018789)) (lf 3211631)) (node (node (lf 53330676293657) (lf 119852807913512) (lf 53330676293657) (lf 53330676293657)) (node (lf 128107668906181) (lf 128649974693972) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943791) (lf 1044936277747367944) (lf 16040943791) (lf 16040943791)) (lf 9060515880))) (node (node (node (lf 872488965) (lf 126450682986507) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 981879284820557868) (lf 97318390292621) (lf 97318390292621)) (node (lf 46734814781461) (lf 91268592222216) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293449) (lf 7969885243834116915238) (lf 3293449) (lf 3293449))) (node (node (lf 1187975) (lf 1008900880973791256) (lf 1187975) (lf 1187975)) (node (lf 104465954168982) (lf 1144037459110920244) (lf 104465954168982) (lf 104465954168982)) (node (lf 53332690001999) (lf 127554087092256) (lf 53332690001999) (lf 53332690001999)) (lf 3227975)) (node (node (lf 48929945346069) (lf 819749693805658152) (lf 48929945346069) (lf 48929945346069)) (node (lf 11953868501719538221060) (lf 981890279936835648) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407277777095) (lf 118760544075846) (lf 131407277777095) (lf 131407277777095)) (lf 3539321)) (node (node (lf 3422871587) (lf 1053962166686400552) (lf 3422871587) (lf 3422871587)) (node (lf 13893198019) (lf 8053882964) (lf 13893198019) (lf 13893198019)) (node (lf 15638077617) (lf 7969669061156398088212) (lf 15638077617) (lf 15638077617)) (lf 94564711235595))) (node (node (node (lf 13221666949) (lf 1035947767908483083) (lf 13221666949) (lf 13221666949)) (node (lf 7449600047) (lf 900819985864507444) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151126) (lf 90169349013516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211543) (lf 972886383511928902) (lf 3211543) (lf 3211543))) (node (node (lf 5435957261) (lf 139646432870424) (lf 5435957261) (lf 5435957261)) (node (lf 35738356211743) (lf 900819987743703094) (lf 35738356211743) (lf 35738356211743)) (node (lf 1144037465621381278) (lf 104464745218086) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3473749)) (node (node (lf 14698143899) (lf 119852807651368) (lf 14698143899) (lf 14698143899)) (node (lf 1035941177349128326) (lf 1053952271081701448) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500738633) (lf 6124985639985762959368) (lf 66527500738633) (lf 66527500738633)) (lf 9059893259)) (node (node (lf 11074289796) (lf 139646433427496) (lf 11074289796) (lf 11074289796)) (node (lf 13960249484) (lf 1053965465221333078) (lf 13960249484) (lf 13960249484)) (node (lf 8121147495) (lf 8191327227616722354196) (lf 8121147495) (lf 8121147495)) (lf 9060515892))) (node (node (node (lf 79791760605864921497911300) (lf 128651921014884) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11215841098488869093392) (lf 109956800512052) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972287513) (lf 90169885884436) (lf 48933972287513) (lf 48933972287513)) (node (lf 3309863) (lf 8781623070961850581072) (lf 3309863) (lf 3309863))) (node (node (lf 7674638256168252833928) (lf 109959216431128) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 17114325167) (lf 1144014369366655030) (lf 17114325167) (lf 17114325167)) (node (lf 123710025179297) (lf 130853293113386) (lf 123710025179297) (lf 123710025179297)) (lf 3375461)) (node (node (lf 6375596059) (lf 105558753935400) (lf 6375596059) (lf 6375596059)) (node (lf 48933166948361) (lf 8634085142770878251080) (lf 48933166948361) (lf 48933166948361)) (node (lf 15973834954) (lf 8191029983444245594120) (lf 15973834954) (lf 15973834954)) (lf 8053260299)) (node (node (lf 57727649128487) (lf 819749696892747820) (lf 57727649128487) (lf 57727649128487)) (node (lf 14966972619) (lf 1053962166686482522) (lf 14966972619) (lf 14966972619)) (node (lf 1007725) (lf 8191327228716233981974) (lf 1007725) (lf 1007725)) (lf 1008906378532012043)))) (node (node (node (node (lf 1597573) (lf 109960223162440) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 94566053740588) (lf 26941055131661) (lf 26941055131661)) (node (lf 1843409) (lf 139646433427556) (lf 1843409) (lf 1843409)) (node (lf 3227907) (lf 7969885242734605287460) (lf 3227907) (lf 3227907))) (node (node (lf 1206973497100812292) (lf 5637472280) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 30239992635415) (lf 128649974693940) (lf 30239992635415) (lf 30239992635415)) (node (lf 14899962010) (lf 90170288537626) (lf 14899962010) (lf 14899962010)) (lf 3359031)) (node (node (lf 47832447000599) (lf 123152013983768) (lf 47832447000599) (lf 47832447000599)) (node (lf 5033730115) (lf 105558888316992) (lf 5033730115) (lf 5033730115)) (node (lf 13134568224772871192612) (lf 114361960628286) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3342703)) (node (node (lf 87046201075363972919787536) (lf 128649974677544) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 119311039013001) (lf 119853479051348) (lf 119311039013001) (lf 119311039013001)) (node (lf 17114718415) (lf 7969885227341442498568) (lf 17114718415) (lf 17114718415)) (lf 126450682626059))) (node (node (node (lf 2483134469) (lf 9060679764) (lf 2483134469) (lf 2483134469)) (node (lf 96768634470540) (lf 8634085127377715462188) (lf 96768634470540) (lf 96768634470540)) (node (lf 51132995510293) (lf 101164197568520) (lf 51132995510293) (lf 51132995510293)) (node (lf 3244301) (lf 8781623047872106397734) (lf 3244301) (lf 3244301))) (node (node (lf 1302667) (lf 1144008871808172056) (lf 1302667) (lf 1302667)) (node (lf 12886417590) (lf 139646433263668) (lf 12886417590) (lf 12886417590)) (node (lf 69825364451359) (lf 12349374500) (lf 69825364451359) (lf 69825364451359)) (lf 3162443)) (node (node (lf 18143619751945) (lf 94563771711528) (lf 18143619751945) (lf 18143619751945)) (node (lf 56630687899719) (lf 9371954901322555981888) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857454854342) (lf 114362765934666) (lf 130857454854342) (lf 130857454854342)) (lf 3391869)) (node (node (lf 11476983971) (lf 1035951066443415592) (lf 11476983971) (lf 11476983971)) (node (lf 15772246211) (lf 1144040757645852756) (lf 15772246211) (lf 15772246211)) (node (lf 130857454665904) (lf 7305658332095684329492) (lf 130857454665904) (lf 130857454665904)) (lf 105562176487476))) (node (node (node (lf 188423) (lf 119854821228555) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 1008906378532012084) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882133) (lf 12349177868) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522841) (lf 999917876880851032) (lf 3522841) (lf 3522841))) (node (node (lf 3288604689) (lf 1008906378532012056) (lf 3288604689) (lf 3288604689)) (node (lf 69823216672815) (lf 1008906378532257846) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690051105) (lf 114360350015526) (lf 53332690051105) (lf 53332690051105)) (lf 3424599)) (node (node (lf 10805747853) (lf 128649974415400) (lf 10805747853) (lf 10805747853)) (node (lf 57729259987013) (lf 1008916274136924232) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757367775272) (lf 7231790284410349322248) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 9060024344)) (node (node (lf 56628003282983) (lf 94563637559340) (lf 56628003282983) (lf 56628003282983)) (node (lf 6376005711) (lf 128649974808662) (lf 6376005711) (lf 6376005711)) (node (lf 8523800663) (lf 7305658333195195957270) (lf 8523800663) (lf 8523800663)) (lf 128649974415371))) (node (node (node (lf 900799099506311300) (lf 8053882891) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702701) (lf 109957874253876) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769369) (lf 114359142055956) (lf 66526963769369) (lf 66526963769369)) (lf 3375405)) (node (node (lf 3422724115) (lf 123151745450008) (lf 3422724115) (lf 3422724115)) (node (lf 9371810785588483047582) (lf 981884782378696758) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123709958062240) (lf 108863462883376) (lf 123709958062240) (lf 123709958062240)) (lf 3506533)) (node (node (lf 10805829787) (lf 1035933474257109032) (lf 10805829787) (lf 10805829787)) (node (lf 57730333745161) (lf 1053952271081832520) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742821) (lf 828750301493461000) (lf 7315742821) (lf 7315742821)) (lf 3489988615)) (node (node (lf 57727649128457) (lf 864785693166534700) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040845519) (lf 1053962167626055770) (lf 16040845519) (lf 16040845519)) (node (lf 2089087) (lf 6493992592248802672672) (lf 2089087) (lf 2089087)) (lf 100064618807350))))) (node (node (node (node (node (lf 548869) (lf 981890277923356683) (lf 548869) (lf 548869)) (node (lf 10994466657705893576714) (lf 8265042159511796252716) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12396644407632502259728) (lf 123153356193888) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 14093884496544902398014) (lf 7969885240535582031904) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1138699) (lf 126453166309478) (lf 1138699) (lf 1138699)) (node (lf 12953460881) (lf 5772050484) (lf 12953460881) (lf 12953460881)) (node (lf 15034163400) (lf 91269531746326) (lf 15034163400) (lf 15034163400)) (lf 3178801)) (node (node (lf 10403094675) (lf 139646433132568) (lf 10403094675) (lf 10403094675)) (node (lf 175926222913568) (lf 1053942375477182518) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181475939) (lf 127555160834096) (lf 7181475939) (lf 7181475939)) (lf 3211625)) (node (node (lf 12819095707) (lf 1008916274136809512) (lf 12819095707) (lf 12819095707)) (node (lf 128107132035271) (lf 1053952272021405768) (lf 128107132035271) (lf 128107132035271)) (node (lf 61030076833871) (lf 7305658325498614562824) (lf 61030076833871) (lf 61030076833871)) (lf 105557411561483))) (node (node (node (lf 1335435) (lf 109960491728968) (lf 1335435) (lf 1335435)) (node (lf 59926403915789) (lf 1053936877918928940) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399313) (lf 76974940848136) (lf 14027399313) (lf 14027399313)) (node (lf 3449251) (lf 936849888703545382) (lf 3449251) (lf 3449251))) (node (node (lf 1417357) (lf 128649974317080) (lf 1417357) (lf 1417357)) (node (lf 11437512784544503578646) (lf 1053962166686400564) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241869909) (lf 90170691190816) (lf 6241869909) (lf 6241869909)) (lf 3440961)) (node (node (lf 100615985488019) (lf 8053882904) (lf 100615985488019) (lf 100615985488019)) (node (lf 13356277955) (lf 105561170018368) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 111063828348996) (lf 57731273252903) (lf 57731273252903)) (lf 3252619)) (node (node (lf 15100813457) (lf 126450683002920) (lf 15100813457) (lf 15100813457)) (node (lf 8560226109437932765320) (lf 123152013983828) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140203773485231) (lf 7453178237092054122508) (lf 140203773485231) (lf 140203773485231)) (lf 94567060111404))) (node (node (node (lf 10000343173) (lf 123154362794070) (lf 10000343173) (lf 10000343173)) (node (lf 4228259887) (lf 94566053871660) (lf 4228259887) (lf 4228259887)) (node (lf 12544200349672429617172) (lf 114358336749576) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3244303) (lf 7674737344151785357360) (lf 3244303) (lf 3244303))) (node (node (lf 1433759) (lf 5771788312) (lf 1433759) (lf 1433759)) (node (lf 1556650) (lf 1144042956669141044) (lf 1556650) (lf 1556650)) (node (lf 140202833862815) (lf 114360215797796) (lf 140202833862815) (lf 140202833862815)) (lf 3211601)) (node (node (lf 10330573015638421438472) (lf 94566053412904) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 98531217821735768226848774) (lf 1053947873974894656) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1908841) (lf 127557308317776) (lf 1908841) (lf 1908841)) (lf 3539325)) (node (node (lf 29140078370853) (lf 128649974808616) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027415693) (lf 119853479051350) (lf 14027415693) (lf 14027415693)) (node (lf 974899) (lf 999900282278887444) (lf 974899) (lf 974899)) (lf 5771788299))) (node (node (node (lf 1368199) (lf 1053965467167572064) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 900825483422728244) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882121) (lf 114358605185036) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244321) (lf 7969930293024530235454) (lf 3244321) (lf 3244321))) (node (node (lf 11879456909) (lf 105558888153112) (lf 11879456909) (lf 11879456909)) (node (lf 106115691372703) (lf 1144014369366638646) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332287299617) (lf 96768432144426) (lf 53332287299617) (lf 53332287299617)) (lf 3490139)) (node (node (lf 1302559) (lf 100061195714600) (lf 1302559) (lf 1302559)) (node (lf 57730333745223) (lf 1144024264971305032) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030076604459) (lf 8191020976244990836744) (lf 61030076604459) (lf 61030076604459)) (lf 109960491499544)) (node (node (lf 819750800901554310) (lf 1053936877918650412) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731143) (lf 128650914381910) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264484952) (lf 936849887629803542) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 139647037456436)))) (node (node (node (node (lf 548883) (lf 105559827677195) (lf 548883) (lf 548883)) (node (lf 15772000427) (lf 9371846803936382615596) (lf 15772000427) (lf 15772000427)) (node (lf 1712335) (lf 1053965466160939104) (lf 1712335) (lf 1712335)) (node (lf 17114710206) (lf 828759099465662500) (lf 17114710206) (lf 17114710206))) (node (node (lf 614411) (lf 139647037456504) (lf 614411) (lf 614411)) (node (lf 29140480991253) (lf 126450682986548) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357961290) (lf 107762206408726) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3326257)) (node (node (lf 46732801122323) (lf 126450683002904) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115288670369) (lf 1053942376416755766) (lf 106115288670369) (lf 106115288670369)) (node (lf 59930162520101) (lf 13960151120) (lf 59930162520101) (lf 59930162520101)) (lf 3457387)) (node (node (lf 14966841503) (lf 109959216431144) (lf 14966841503) (lf 14966841503)) (node (lf 119311039013061) (lf 123151745466452) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040943847) (lf 891813890416492552) (lf 16040943847) (lf 16040943847)) (lf 5637472267))) (node (node (node (lf 1597603) (lf 123154362794068) (lf 1597603) (lf 1597603)) (node (lf 11068532857727317475340) (lf 981879283478380588) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107619411) (lf 84671522357256) (lf 6107619411) (lf 6107619411)) (node (lf 3211529) (lf 7305793449980110340134) (lf 3211529) (lf 3211529))) (node (node (lf 385055) (lf 900814488306286616) (lf 385055) (lf 385055)) (node (lf 101717107859607) (lf 1035951066443415604) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034767) (lf 108862389141536) (lf 53332690034767) (lf 53332690034767)) (lf 3227973)) (node (node (lf 819742003734659206) (lf 1144042956669141016) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 55531042021443) (lf 105561170034752) (lf 55531042021443) (lf 55531042021443)) (node (lf 65427854647335) (lf 130855037943876) (lf 65427854647335) (lf 65427854647335)) (lf 3449251)) (node (node (lf 2617548835) (lf 1008926169741606952) (lf 2617548835) (lf 2617548835)) (node (lf 12175256455500754599946) (lf 1144037459110920276) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040927441) (lf 6493929535256949604372) (lf 16040927441) (lf 16040927441)) (lf 981879282806915083))) (node (node (node (lf 11074117765) (lf 8053768203) (lf 11074117765) (lf 11074117765)) (node (lf 7449468971) (lf 9371999926323713490988) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 130851011411976) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227925) (lf 8781623053369664536624) (lf 3227925) (lf 3227925))) (node (node (lf 1187857) (lf 126450682724376) (lf 1187857) (lf 1187857)) (node (lf 12752076954) (lf 8633941017687197483062) (lf 12752076954) (lf 12752076954)) (node (lf 1008928926708908190) (lf 130852890460196) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375445)) (node (node (lf 1302683) (lf 109955995041832) (lf 1302683) (lf 1302683)) (node (lf 8486430125394151096454) (lf 981894675970031688) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755017) (lf 5460866824533992112136) (lf 66527500755017) (lf 66527500755017)) (lf 3441023)) (node (node (lf 88255274414891845003001860) (lf 1144040757645852712) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114362766885004) (lf 1144034160575987798) (lf 114362766885004) (lf 114362766885004)) (node (lf 679987) (lf 8191246162823429537812) (lf 679987) (lf 679987)) (lf 123154362794036))) (node (node (node (lf 40134926082057) (lf 1144037459715145824) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416605737) (lf 1035933474257109044) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769429) (lf 130851279847436) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211559) (lf 8191327255104513048646) (lf 3211559) (lf 3211559))) (node (node (lf 11879587985) (lf 109956934729752) (lf 11879587985) (lf 11879587985)) (node (lf 12819292335) (lf 1035927976699150390) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738332016672) (lf 114360618450986) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3440993)) (node (node (lf 6375612447) (lf 1053942375476805672) (lf 6375612447) (lf 6375612447)) (node (lf 57729796874309) (lf 981894677983346760) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288167125515646877738) (lf 828744803935240200) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 9328836632)) (node (node (lf 22542605918217) (lf 819749695953223724) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966989007) (lf 8634085152666482901082) (lf 14966989007) (lf 14966989007)) (node (lf 1040507) (lf 7969885235038023893014) (lf 1040507) (lf 1040507)) (lf 100064618512438)))) (node (node (node (node (lf 1138821) (lf 105561169854475) (lf 1138821) (lf 1138821)) (node (lf 8633859947400709554314) (lf 94564711563308) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15101206729) (lf 1144040757645852772) (lf 15101206729) (lf 15101206729)) (node (lf 3162371) (lf 1044936279626416164) (lf 3162371) (lf 3162371))) (node (node (lf 1663115) (lf 100059182333976) (lf 1663115) (lf 1663115)) (node (lf 169328347742228) (lf 119852807929908) (lf 169328347742228) (lf 169328347742228)) (node (lf 104576584825607806998102042) (lf 118757322850326) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3473717)) (node (node (lf 10182836929063844724740) (lf 1053962166686400536) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106115221553312) (lf 900825485301841984) (lf 106115221553312) (lf 106115221553312)) (node (lf 13134568226422340206660) (lf 15973417070) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3244399)) (node (node (lf 53330676293649) (lf 123151745450024) (lf 53330676293649) (lf 53330676293649)) (node (lf 119310502109321) (lf 8053768276) (lf 119310502109321) (lf 119310502109321)) (node (lf 17114718439) (lf 7969849198544423469064) (lf 17114718439) (lf 17114718439)) (lf 6711214091))) (node (node (node (lf 1409359877) (lf 128649974677511) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 9371927868729675431980) (lf 95119232770189) (lf 95119232770189)) (node (lf 51133264076869) (lf 93467615510536) (lf 51133264076869) (lf 51133264076869)) (node (lf 3326217) (lf 7969903258232626429990) (lf 3326217) (lf 3326217))) (node (node (lf 1302673) (lf 94564711235608) (lf 1302673) (lf 1302673)) (node (lf 101167352037526) (lf 126450683117620) (lf 101167352037526) (lf 101167352037526)) (node (lf 69825498701911) (lf 91270471270436) (lf 69825498701911) (lf 69825498701911)) (lf 3260743)) (node (node (lf 18143619768329) (lf 864785690750451752) (lf 18143619768329) (lf 18143619768329)) (node (lf 13490495683) (lf 1008911876358930496) (lf 13490495683) (lf 13490495683)) (node (lf 131407277777063) (lf 122059079008326) (lf 131407277777063) (lf 131407277777063)) (lf 3187075)) (node (node (lf 6644097059) (lf 119854821228584) (lf 6644097059) (lf 6644097059)) (node (lf 14698537163) (lf 139646433263700) (lf 14698537163) (lf 14698537163)) (node (lf 15973810384) (lf 8191029990041315360788) (lf 15973810384) (lf 15973810384)) (lf 1035922479140667403))) (node (node (node (lf 13221798021) (lf 1053962168632688730) (lf 13221798021) (lf 13221798021)) (node (lf 11879702699) (lf 100061195714612) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 91268860657676) (lf 1777753) (lf 1777753)) (node (lf 3227927) (lf 999907981276201030) (lf 3227927) (lf 3227927))) (node (node (lf 2214731785) (lf 900819985864507416) (lf 2214731785) (lf 2214731785)) (node (lf 69823350956087) (lf 900819989085880374) (lf 69823350956087) (lf 69823350956087)) (node (lf 1144036915530023070) (lf 107763280150566) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3490133)) (node (node (lf 14698111123) (lf 123151745187880) (lf 14698111123) (lf 14698111123)) (node (lf 1646665) (lf 109959216529480) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 6493920521460625080328) (lf 66527500738601) (lf 66527500738601)) (lf 9060384779)) (node (node (lf 11544076420) (lf 819749693805723692) (lf 11544076420) (lf 11544076420)) (node (lf 1695823) (lf 123153356161110) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 828750302432985110) (lf 8121147479) (lf 8121147479)) (lf 9328951348))) (node (node (node (lf 79791760605869319544422404) (lf 128649974808587) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11215908654132681342992) (lf 109956934729780) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426865689) (lf 12349243412) (lf 66526426865689) (lf 66526426865689)) (lf 3457321)) (node (node (lf 1204243) (lf 1144024264971190296) (lf 1204243) (lf 1204243)) (node (lf 17114325151) (lf 8265123229802647207990) (lf 17114325151) (lf 17114325151)) (node (lf 123710025113761) (lf 12349472816) (lf 123710025113761) (lf 123710025113761)) (lf 3391845)) (node (node (lf 4228112407) (lf 981890277923356712) (lf 4228112407) (lf 4228112407)) (node (lf 57729259970569) (lf 1008916275747618888) (lf 57729259970569) (lf 57729259970569)) (node (lf 15973834922) (lf 6051252706886319079432) (lf 15973834922) (lf 15973834922)) (lf 9329115160)) (node (node (lf 57727112241161) (lf 8633895976193365557292) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040714443) (lf 119854821310554) (lf 16040714443) (lf 16040714443)) (node (lf 1007709) (lf 8781623039076013375510) (lf 1007709) (lf 1007709)) (lf 100062269456395)))) (node (node (node (node (lf 1204359) (lf 109960491597896) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 1144008871808499756) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206673) (lf 1053968764695822438) (lf 15101206673) (lf 15101206673)) (node (lf 3260675) (lf 7969930278730879074340) (lf 3260675) (lf 3260675))) (node (node (lf 11611021453) (lf 5771690008) (lf 11611021453) (lf 11611021453)) (node (lf 34638307581975) (lf 8053768244) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489179290) (lf 12349292570) (lf 122060489179290) (lf 122060489179290)) (lf 3408183)) (node (node (lf 47832446984211) (lf 1035951066443415576) (lf 47832446984211) (lf 47832446984211)) (node (lf 6644342851) (lf 1008911876090396736) (lf 6644342851) (lf 6644342851)) (node (lf 13134568226422339960868) (lf 118760007204926) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3482023)) (node (node (lf 12953329823) (lf 8053751848) (lf 12953329823) (lf 12953329823)) (node (lf 128107132035209) (lf 1035947767908483156) (lf 128107132035209) (lf 128107132035209)) (node (lf 17114718383) (lf 8191246156226359771144) (lf 17114718383) (lf 17114718383)) (lf 9060679720))) (node (node (node (lf 4630618117) (lf 8053751819) (lf 4630618117) (lf 4630618117)) (node (lf 95119165653132) (lf 1008900882584829996) (lf 95119165653132) (lf 95119165653132)) (node (lf 12544200349672429731908) (lf 104462731952136) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3293453) (lf 1044936280029069354) (lf 3293453) (lf 3293453))) (node (node (lf 1695883) (lf 100059182432280) (lf 1695883) (lf 1695883)) (node (lf 1515702) (lf 1053968763756265524) (lf 1515702) (lf 1515702)) (node (lf 123710025195727) (lf 104464611000356) (lf 123710025195727) (lf 123710025195727)) (lf 3195211)) (node (node (lf 48930482233365) (lf 981879282806915112) (lf 48930482233365) (lf 48930482233365)) (node (lf 56630687883331) (lf 1035933474257403968) (lf 56630687883331) (lf 56630687883331)) (node (lf 130857454854310) (lf 118760812511306) (lf 130857454854310) (lf 130857454854310)) (lf 3416479)) (node (node (lf 93469629776035) (lf 1053965465221333032) (lf 93469629776035) (lf 93469629776035)) (node (lf 15772377291) (lf 128650914381908) (lf 15772377291) (lf 15772377291)) (node (lf 15570960560) (lf 7305703368091958116372) (lf 15570960560) (lf 15570960560)) (lf 105557411659787))) (node (node (node (lf 319495) (lf 1144034161180262490) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 100062269456436) (lf 11745452199) (lf 11745452199)) (node (lf 48934106603545) (lf 104463000387596) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162395) (lf 1044953873154637912) (lf 3162395) (lf 3162395))) (node (node (lf 5436088337) (lf 100062269456408) (lf 5436088337) (lf 5436088337)) (node (lf 12953575607) (lf 100062269702198) (lf 12953575607) (lf 12953575607)) (node (lf 53332690018385) (lf 118758396592166) (lf 53332690018385) (lf 53332690018385)) (lf 3359067)) (node (node (lf 10738679956) (lf 8053489704) (lf 10738679956) (lf 10738679956)) (node (lf 40136939708425) (lf 109957874368584) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257865) (lf 7305577260705321746440) (lf 15638257865) (lf 15638257865)) (lf 9060122648)) (node (node (lf 56628540153895) (lf 94563771777068) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449747535) (lf 8053882966) (lf 7449747535) (lf 7449747535)) (node (lf 8523800631) (lf 7969741119849947774998) (lf 8523800631) (lf 8523800631)) (lf 128652189450292))) (node (node (node (lf 900799099506311300) (lf 139646433263627) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12953460911) (lf 1035937872303685684) (lf 12953460911) (lf 12953460911)) (node (lf 66526426767385) (lf 118757188632596) (lf 66526426767385) (lf 66526426767385)) (lf 3391789)) (node (node (lf 1812127763) (lf 6711574552) (lf 1812127763) (lf 1812127763)) (node (lf 1581121) (lf 1008906378800791606) (lf 1581121) (lf 1581121)) (node (lf 123709957996704) (lf 111062486171696) (lf 123709957996704) (lf 123709957996704)) (lf 3539301)) (node (node (lf 10805829783) (lf 1053947873035026472) (lf 10805829783) (lf 10805829783)) (node (lf 114912455614661) (lf 109959216660552) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742765) (lf 7969714090555602108424) (lf 7315742765) (lf 7315742765)) (lf 9060122664)) (node (node (lf 10920940892388331929636) (lf 8633941012189639344172) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1712209) (lf 9371999951612480929882) (lf 1712209) (lf 1712209)) (node (lf 69826975227999) (lf 6494001599448057430048) (lf 69826975227999) (lf 69826975227999)) (lf 100063611633675))))) (node (node (node (node (node (lf 155659) (lf 1008911878707740736) (lf 155659) (lf 155659)) (node (lf 11745468587) (lf 900814490185564204) (lf 11745468587) (lf 11745468587)) (node (lf 1513262256791027728) (lf 1144037459110953056) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 14093884496544365527102) (lf 7969930276531855818784) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 106507) (lf 1144040757645852683) (lf 106507) (lf 106507)) (node (lf 864788446912544912) (lf 119852807913524) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15034163400) (lf 96767089967126) (lf 15034163400) (lf 15034163400)) (lf 3211569)) (node (node (lf 10403111059) (lf 119852807929880) (lf 10403111059) (lf 10403111059)) (node (lf 106115691389105) (lf 100063612010550) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 12752191550) (lf 7181492323) (lf 7181492323)) (lf 3359083)) (node (node (lf 14966579355) (lf 109957874253864) (lf 14966579355) (lf 14966579355)) (node (lf 114912455614601) (lf 9371999941716876279880) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438324303) (lf 7969741112153366380552) (lf 69826438324303) (lf 69826438324303)) (lf 109960223064104))) (node (node (node (lf 1597579) (lf 109960223457352) (lf 1597579) (lf 1597579)) (node (lf 11068262641749675245580) (lf 94566053756972) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15101206673) (lf 81372987424776) (lf 15101206673) (lf 15101206673)) (node (lf 3514795) (lf 972878685722574886) (lf 3514795) (lf 3514795))) (node (node (lf 253963) (lf 8053391384) (lf 253963) (lf 253963)) (node (lf 11437512784544503480342) (lf 119854821228596) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510321749) (lf 91270202834976) (lf 6510321749) (lf 6510321749)) (lf 3522881)) (node (node (lf 819742003734659206) (lf 139646433263640) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13624713411) (lf 1144019866924777536) (lf 13624713411) (lf 13624713411)) (node (lf 61029808365639) (lf 114362363281476) (lf 61029808365639) (lf 61029808365639)) (lf 3375481)) (node (node (lf 15101075617) (lf 128649974693928) (lf 15101075617) (lf 15101075617)) (node (lf 8560262142083443769480) (lf 1035951066443415636) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 140203773452495) (lf 8191120057635816423436) (lf 140203773452495) (lf 140203773452495)) (lf 864785690750451723))) (node (node (node (lf 11074084997) (lf 6711590923) (lf 11074084997) (lf 11074084997)) (node (lf 7449485359) (lf 1144008871808630828) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 118756383326216) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260687) (lf 7969885249331675054128) (lf 3260687) (lf 3260687))) (node (node (lf 1695903) (lf 119852807651352) (lf 1695903) (lf 1695903)) (node (lf 1556634) (lf 139646433427508) (lf 1556634) (lf 1556634)) (node (lf 140202699612367) (lf 118758262374436) (lf 140202699612367) (lf 140202699612367)) (lf 3244369)) (node (node (lf 1269787) (lf 1144008871808172072) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768159698950) (lf 9371999937318829768768) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755045) (lf 122060286967896) (lf 66527500755045) (lf 66527500755045)) (lf 3359103)) (node (node (lf 55528357437477) (lf 8053882920) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624713357) (lf 1035947767908483158) (lf 13624713357) (lf 13624713357)) (node (lf 1007667) (lf 7305793440084505690132) (lf 1007667) (lf 1007667)) (lf 119852807651335))) (node (node (node (lf 1630343) (lf 123154362990688) (lf 1630343) (lf 1630343)) (node (lf 16040583343) (lf 105558753935412) (lf 16040583343) (lf 16040583343)) (node (lf 48934106505241) (lf 118756651761676) (lf 48934106505241) (lf 48934106505241)) (node (lf 3277089) (lf 7969930296323065118788) (lf 3277089) (lf 3277089))) (node (node (lf 10805715081) (lf 105559827677208) (lf 10805715081) (lf 10805715081)) (node (lf 140200686117047) (lf 981884780365398070) (lf 140200686117047) (lf 140200686117047)) (node (lf 12986944728738600517712) (lf 12349423658) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3539291)) (node (node (lf 2214846491) (lf 1008906378532012072) (lf 2214846491) (lf 2214846491)) (node (lf 48933166964745) (lf 8265123239698251857992) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176133265261609034) (lf 8559955857719852957704) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 9060384792)) (node (node (lf 1035923583015338118) (lf 94566053478444) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 1144042956669141078) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161192) (lf 972878684648833046) (lf 206716307161192) (lf 206716307161192)) (lf 139646432870411)))) (node (node (node (node (lf 548899) (lf 1035933476472012864) (lf 548899) (lf 548899)) (node (lf 11745452195) (lf 94563772039212) (lf 11745452195) (lf 11745452195)) (node (lf 123709085573321) (lf 9371999954911015813216) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114579134) (lf 7674638258362913259556) (lf 17114579134) (lf 17114579134))) (node (node (lf 1155211) (lf 139646433427467) (lf 1155211) (lf 1155211)) (node (lf 169328347856932) (lf 128649974677556) (lf 169328347856932) (lf 169328347856932)) (node (lf 104576584825608357357961242) (lf 108861718052886) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3375413)) (node (node (lf 29138736029701) (lf 128649974693912) (lf 29138736029701) (lf 29138736029701)) (node (lf 106115624272048) (lf 9371999931821271629878) (lf 106115624272048) (lf 106115624272048)) (node (lf 55531981545509) (lf 14497022040) (lf 55531981545509) (lf 55531981545509)) (lf 3506539)) (node (node (lf 1318945) (lf 1144024264971190312) (lf 1318945) (lf 1318945)) (node (lf 128107132035269) (lf 6711590996) (lf 128107132035269) (lf 128107132035269)) (node (lf 17114718443) (lf 936849886690279432) (lf 17114718443) (lf 17114718443)) (lf 9060401192))) (node (node (node (lf 7158066364012550996100) (lf 123154631229524) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786243596) (lf 8486484153190006341676) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5839151123) (lf 87970057289736) (lf 5839151123) (lf 5839151123)) (node (lf 3227913) (lf 7969876236634862157862) (lf 3227913) (lf 3227913))) (node (node (lf 647199) (lf 94563637493784) (lf 647199) (lf 647199)) (node (lf 855785096552431766) (lf 1053965465221333044) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 69825498701915) (lf 114359947362336) (lf 69825498701915) (lf 69825498701915)) (lf 3162439)) (node (node (lf 18143619768341) (lf 139646433427480) (lf 18143619768341) (lf 18143619768341)) (node (lf 55531042054213) (lf 981890278594658368) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 111063962566726) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473785)) (node (node (lf 3422855203) (lf 119853479051304) (lf 3422855203) (lf 3422855203)) (node (lf 12175328513094792527882) (lf 126450683117652) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040927409) (lf 828744804740546580) (lf 16040927409) (lf 16040927409)) (lf 1008900883591462956))) (node (node (node (lf 13221601413) (lf 139647037456470) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 1144008871808794668) (lf 4228243495) (lf 4228243495)) (node (lf 65426780905495) (lf 84671790792716) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277077) (lf 972881985465417790) (lf 3277077) (lf 3277077))) (node (node (lf 1140957193) (lf 128649974415384) (lf 1140957193) (lf 1140957193)) (node (lf 1564735) (lf 900819986669961270) (lf 1564735) (lf 1564735)) (node (lf 1144037465621479582) (lf 96768163708966) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3391829)) (node (node (lf 1269907) (lf 5637570600) (lf 1269907) (lf 1269907)) (node (lf 1035937878814244998) (lf 1008916274136907848) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500754985) (lf 5534689829625983565832) (lf 66527500754985) (lf 66527500754985)) (lf 3506559)) (node (node (lf 94569074278532) (lf 128650914381864) (lf 94569074278532) (lf 94569074278532)) (node (lf 13960298636) (lf 123152013983830) (lf 13960298636) (lf 13960298636)) (node (lf 13651140118577370775602) (lf 8560181044298291658772) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 123151745187851))) (node (node (node (lf 79790579942186610048679940) (lf 126450683117579) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 35737416605713) (lf 1053947873035026484) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287332377) (lf 82473304375316) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227943) (lf 8560262136579375169606) (lf 3227943) (lf 3227943))) (node (node (lf 14027071633) (lf 109957874253848) (lf 14027071633) (lf 14027071633)) (node (lf 12819292319) (lf 1053942375477067830) (lf 12819292319) (lf 12819292319)) (node (lf 12986944727638820388896) (lf 118758665027626) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3490145)) (node (node (lf 2080595991) (lf 100063611633704) (lf 2080595991) (lf 2080595991)) (node (lf 44535120437257) (lf 9371927884122838220872) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176132714901618730) (lf 7305586267904576503816) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 123154362794008)) (node (node (lf 57727112241189) (lf 8043600165833586163756) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040730831) (lf 1008926171352268890) (lf 16040730831) (lf 16040730831)) (node (lf 1007723) (lf 7969903249436533407766) (lf 1007723) (lf 1007723)) (lf 100061329932299)))) (node (node (node (node (lf 1204357) (lf 1144019867529101376) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 1035922479140995116) (lf 1417261) (lf 1417261)) (node (lf 1712329) (lf 128650914381924) (lf 1712329) (lf 1712329)) (node (lf 3187075) (lf 1071957877390688292) (lf 3187075) (lf 3187075))) (node (node (lf 1155085) (lf 105557411561496) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 123151745466420) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 122055857782806) (lf 122610245001371) (lf 122610245001371)) (lf 3506485)) (node (node (lf 10000416900) (lf 119854821228568) (lf 10000416900) (lf 10000416900)) (node (lf 1597507) (lf 8633977051981774651456) (lf 1597507) (lf 1597507)) (node (lf 13134568226422340206628) (lf 107764890763326) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3285391)) (node (node (lf 10625612834976808763408) (lf 6711574568) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 128106595131529) (lf 139646433149012) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911055) (lf 7969876220142187741192) (lf 16040911055) (lf 16040911055)) (lf 9328951336))) (node (node (node (lf 2483101701) (lf 128651921014868) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 1008900881242652716) (lf 97318390243469) (lf 97318390243469)) (node (lf 51133264076821) (lf 96766150443016) (lf 51133264076821) (lf 51133264076821)) (node (lf 3178765) (lf 7969930279830390702118) (lf 3178765) (lf 3178765))) (node (node (lf 1433745) (lf 1053936877918584856) (lf 1433745) (lf 1433745)) (node (lf 104465886920854) (lf 128649974808628) (lf 104465886920854) (lf 104465886920854)) (node (lf 69825364451415) (lf 93469494558756) (lf 69825364451415) (lf 69825364451415)) (lf 3293511)) (node (node (lf 48930482233367) (lf 900814488306286632) (lf 48930482233367) (lf 48930482233367)) (node (lf 13490495621) (lf 8634085138372831739968) (lf 13490495621) (lf 13490495621)) (node (lf 128108608413863) (lf 127556637229126) (lf 128108608413863) (lf 128108608413863)) (lf 3219847)) (node (node (lf 11208532131) (lf 1144034160575987752) (lf 11208532131) (lf 11208532131)) (node (lf 15772278987) (lf 1053968763756265556) (lf 15772278987) (lf 15772278987)) (node (lf 15973810352) (lf 828750302298767380) (lf 15973810352) (lf 15973810352)) (lf 94566053412875))) (node (node (node (lf 1105927) (lf 1053962166686400523) (lf 1105927) (lf 1105927)) (node (lf 11879702695) (lf 100061329932340) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348821) (lf 93467883945996) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277079) (lf 1044946176573243466) (lf 3277079) (lf 3277079))) (node (node (lf 3288473609) (lf 100061195714584) (lf 3288473609) (lf 3288473609)) (node (lf 69823350956079) (lf 100061330178102) (lf 69823350956079) (lf 69823350956079)) (node (lf 1843297) (lf 108862791794726) (lf 1843297) (lf 1843297)) (lf 3539285)) (node (node (lf 10805797013) (lf 6711312424) (lf 10805797013) (lf 10805797013)) (node (lf 44535120453701) (lf 1144024264971288648) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731139051561) (lf 828743704423596040) (lf 57731139051561) (lf 57731139051561)) (lf 9060401163)) (node (node (lf 1368103) (lf 864785690750517292) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 1144037459110920278) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 7969714098252183502870) (lf 8121147447) (lf 8121147447)) (lf 128649974415367))) (node (node (node (lf 79791760605869320014209030) (lf 8053882887) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11215908654132681310224) (lf 981894675969933364) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526963769417) (lf 107762072190996) (lf 66526963769417) (lf 66526963769417)) (lf 3522857)) (node (node (lf 1543675923) (lf 5772050456) (lf 1543675923) (lf 1543675923)) (node (lf 140200551833775) (lf 981884781036519478) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709622460577) (lf 104465416306736) (lf 123709622460577) (lf 123709622460577)) (lf 3424613)) (node (node (lf 6375596055) (lf 1008911876090232872) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852041) (lf 9371954905720602493000) (lf 48933703852041) (lf 48933703852041)) (node (lf 130857655943338) (lf 6125039683181291503624) (lf 130857655943338) (lf 130857655943338)) (lf 139647037456408)) (node (node (lf 26940786647049) (lf 819749698234925100) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 1144034160576069722) (lf 14966972615) (lf 14966972615)) (node (lf 893021) (lf 1044936278955327514) (lf 893021) (lf 893021)) (lf 1053942377423388726)))) (node (node (node (node (lf 1335431) (lf 109960223178824) (lf 1335431) (lf 1335431)) (node (lf 59926403964965) (lf 981879282807259180) (lf 59926403964965) (lf 59926403964965)) (node (lf 1712273) (lf 1144040757646000230) (lf 1712273) (lf 1712273)) (node (lf 3318163) (lf 828759099599880230) (lf 3318163) (lf 3318163))) (node (node (lf 1187981) (lf 119852807553048) (lf 1187981) (lf 1187981)) (node (lf 65424633159703) (lf 139646433148980) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698496154) (lf 107762474844186) (lf 14698496154) (lf 14698496154)) (lf 3424567)) (node (node (lf 84022336846697872777953286) (lf 123153356161048) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033746499) (lf 105559827841088) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 127556100358206) (lf 1892455) (lf 1892455)) (lf 3359091)) (node (node (lf 15100813471) (lf 139646433132584) (lf 15100813471) (lf 15100813471)) (node (lf 128107668906121) (lf 1053962166686400596) (lf 128107668906121) (lf 128107668906121)) (node (lf 140203773485287) (lf 7969930263337716285448) (lf 140203773485287) (lf 140203773485287)) (lf 8053391371))) (node (node (node (lf 4630683653) (lf 9329115220) (lf 4630683653) (lf 4630683653)) (node (lf 96768634421388) (lf 9371954890327439704108) (lf 96768634421388) (lf 96768634421388)) (node (lf 12544200349672429731860) (lf 107761266884616) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3326221) (lf 972878686393663536) (lf 3326221) (lf 3326221))) (node (node (lf 1302663) (lf 105557411659800) (lf 1302663) (lf 1302663)) (node (lf 12886417590) (lf 126451891093556) (lf 12886417590) (lf 12886417590)) (node (lf 140202833862875) (lf 107763145932836) (lf 140202833862875) (lf 140202833862875)) (lf 3293515)) (node (node (lf 48929945329673) (lf 1008900880973791272) (lf 48929945329673) (lf 48929945329673)) (node (lf 56630687948871) (lf 1053947873035321408) (lf 56630687948871) (lf 56630687948871)) (node (lf 127558852591782) (lf 127556905664586) (lf 127558852591782) (lf 127558852591782)) (lf 3441021)) (node (node (lf 1351717) (lf 123153356161064) (lf 1351717) (lf 1351717)) (node (lf 129207314768067) (lf 1144042956669141076) (lf 129207314768067) (lf 129207314768067)) (node (lf 1007735) (lf 891813891221798932) (lf 1007735) (lf 1007735)) (lf 109960223064116))) (node (node (node (lf 581639) (lf 123154362826848) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 1035927976698888244) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348809) (lf 107761535320076) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195163) (lf 1071984267011932264) (lf 3195163) (lf 3195163))) (node (node (lf 5436219409) (lf 1053942375476805656) (lf 5436219409) (lf 5436219409)) (node (lf 12953575599) (lf 1035927976699134006) (lf 12953575599) (lf 12953575599)) (node (lf 53332690018337) (lf 122056931524646) (lf 53332690018337) (lf 53332690018337)) (lf 3391835)) (node (node (lf 10738679948) (lf 139646432870440) (lf 10738679948) (lf 10738679948)) (node (lf 48933703852103) (lf 1035937872303800392) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638249672) (lf 7453151213295266594824) (lf 15638249672) (lf 15638249672)) (lf 9328558104)) (node (node (lf 88858040197222780681601030) (lf 981879282806980652) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302214727) (lf 139646433263702) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 7305703369191469744150) (lf 7986798679) (lf 7986798679)) (lf 8053489671))) (node (node (node (lf 109960357789828) (lf 1053968765702455398) (lf 109960357789828) (lf 109960357789828)) (node (lf 106114751766673) (lf 1053952271081603124) (lf 106114751766673) (lf 106114751766673)) (node (lf 15034163400) (lf 127553281785876) (lf 15034163400) (lf 15034163400)) (lf 3440941)) (node (node (lf 3422740499) (lf 126450682986520) (lf 3422740499) (lf 3422740499)) (node (lf 35738356162593) (lf 8634085132875273601078) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976446263456) (lf 114361021104176) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3359079)) (node (node (lf 12819112095) (lf 109956800512040) (lf 12819112095) (lf 12819112095)) (node (lf 128106595147973) (lf 1144024264971419720) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693613) (lf 828752500516749320) (lf 7315693613) (lf 7315693613)) (lf 3489988619)) (node (node (lf 10920940892388331929608) (lf 900814489111822380) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 12396644407632502259728) (lf 1144034160576233562) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 69826438225983) (lf 828753601639006240) (lf 69826438225983) (lf 69826438225983)) (lf 1144014369366392843))))))
set_option maxRecDepth 524288 in
private def p25723 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x181275fc0931d7d3a4e0338e9283cb01940f241e780ca079a0f4c06503d108560498214869b019c1a6412d80c604b2040c061010104a6031812880fb018403e434f80ce0d3a1a8c06706a13a8e1948ea29d2b012474a4f5f9ebe01ba07cc08901f13ed634a86818e3a1a0277ec0d71df9049e031817d024d3ece0f582729eaf05c402e829d1ead3ec6361840286a7019c1a94faf89e60604269465982ea19627d6c4b5143d1b0635086c09f57105c1e5465d8e6a19727d4c0f7025e047a7d3c091030e3e5a7d2c1c91d153e8e0be80ca9f4302d405c84d49e0303a47804f9f84c216aa323c4d507da16e2058c64701613a660218e9880f3010c03080789f3b011c74c40f981f205227cdc0471d5d3e6607883eb01953e5e0788ef387da032a093c127002e3bca041c0490105193e38b864e9f2b1abc3154f9380ca0e1429b83508d7b1cdc35e4f91812609540654f8f8506032a788c0b11e2204827c6c0e51f150f0604a83c09f17019412b80ca9f130a7432c4f8787f613527c2cf8507813b6e12b85b88c8302c476d86408c8b191405846178c2e02627c2c02101951916322862f00e5192e32580b09f07016409a81209f0318bc3634f7f8c8202c20eac1d503c11c8639e87210b9d3df602c81ed006e01ba7bdc28106251a2631786889ef300cc04c4f07826a03540f882430cb11a1e17f82768ce71384202465980b21964374867303be002c0018f068cb3016431986590d0d190e00880b10c8618627bbc063031604a27b8c06302063dc2356c7250d593dd60e881d3037208ea7b9c0631ee305f409446b98d421ae27b7c2b705793db61c984828c2f185c0584f6b809a08d40dc81ce9ed30c341604f6784b616d27b2cf3f06093d8e07282869ec319940cb4f5f9e3e065a7aec28104753d2609a8f489eb70164067809900e23d66317863a9eaf03f408f4f55883613f27a9c4a3085a12ac2474f518956301a7a7c0a50479081604582049e9b07f433a872e9e9709b41824f4980b203540b48197023e19543324f4780c201147794f45810e02647a1c6cb0d4218fa1a5c06707d60c941a54f4181ca08dc1434f3f8e561a9279ec04d02c13cee2f38f398bf21ca439e873a8ceb1c7433a4f37885611d42528eec8c4f189c36a4f359d7213a2799c5d10bcd3cc63a586df8e7a1b7a797c5810b6d1cae396872a8c9319240584f2d88421402367c73d0d9d3cae20d85b88c0b176c25a86048c47188c2fc4f298a063c9e2a38e8a8e8f1d243a38ee89e4b10ac35b4f2387de032a790c41b08fd06c60d8852b03c519be392866e82570624155812a9e3f1994317c7250c5d04ae031812a9dfb01740f88efc8247016c0588f1102453c7607784f703553c6e19383d29e2b3b9c2f34efd806a01ba31cc7370c713a3677e82728d6f173c2fc8e8d0e3d18a631486048cf31cdc33c466b834e0c5230fc05d1e29185e32087350c6d001633586730c2e187c31586b700093c6632280b0800b001403946b38e4a1aca78bc6730dd21ada78ac1b103c11a1e0378001023d09c604c82710c721cdc3434f1387d2032a32ac7250ca93c4632a87250c8909d613a868b8c3e1a2a002c0050685194639a86509df7016c01b80d5026a01bc0588efb0c553c3e0e48bce9e0b3c14335416f82de047a786c7350cd5197e39b865e9e170fcc26a46af8e6a1aba321c7370c853c2633181988ce302d4143407981c201e232bc6570e2e19c2783c11f00de1944782c7350c553c0e30f86729e03010c03c4eff8e961c2639e870883ab19cc058861f0c9107460e8801903a90e561ca807e9dfb02c43428efb8e6a190203fc06100fd3be625484fc9def3a0c2f2439180920e4277ac6030c531d1c31487398e7217e2779c0e700f13a162e88e849de310542da4eef8b2a1832776c43f0daa17a4313c6270e613bae04f83d29dd3174476c4ee78e521a4639e86909dcb109406546258e56189435283009dc709ac1804edb8c2e1b0c20044eb8bf213ac76d873a9dc317743024edf83260c0a34dc7490d353b763678edb8e7a1baa76cc5ed0c091a4e34983030c4a1a9276bc7470e921a3a752c2910bf23a9434947238e46173a76ac41f0b711b4639686d09da71b3436ec7490db93b4636e87490e4d3b3e07682869d9b069c28046d98e921b62765c72d0d253b26142827d01953b1e04f81a502bd3b160d1809f02bd3b0e2f184631d83046c2294ebf84ba085275ec3bd07953aee2738eb98e561cb43764eb7885210f275ac1b905953ace16382cb012606e412f82149d630b8c1634eaf80c203a403c4ead812a0fc419483c09d57019c1a5407b80c2039c03d4ea98e2e195a753c5f90dee3a96396873e9d47019c1f8834a9d4316d42de825b1d3f0fec0654db59ba636d42248dcc9d3b0f5c2014e9b895e13aa74cc0e71d2f018403c4e9581ce01841ca807a872f01841cb807c899f0fac033837d064a0d32265c4cf018e132a1c8c06101d60e4403d4e9387d60e1c1a54e918bf20c0439d873d0d45188e39f86250d261cec31187291cf53a3e2fc86dd1d1b1d2439c4e8b8bce145c744c7290deb1cf437a4e87845217e4340871d0e81108e251848e881f103c21180ca9d0b179c3018e838e4e3a063a487469cff175423485e89cfb175c2f44e7b8bd239e62e2828e9cef128c2f884ab085a123273ac1dd03f9) (q (ReplayFast.packedGroup 6 0x79a849c37503f2144c4c3509184ae423e0db81e68c2b01740d68614a11b03b41868286a117093c0bc8f189c1f035c06c8e0ea1131764301508781da42160bf80caa10703b4840c181019541fe1fc8350a0fb0c0c35186a50d2241ee3958e7a8e8f1d1c39350799d12179a83bc5050a3541d683480cb01220b2a153cf391cf90a8615085c5054d41ce0288116a0e309641434f819f021002837c6a70dcd41b67ac8098a0d71bbc39f50698126097c0654f1180b63c42833c27f0ddb028411d412d8306041c0964445894e139c37586ed0d9e1cac222843f06b6170c2f250658ad2418e167906184060b1282fc2dd058941760528162a0b70c547e48500a0b3140c28b50458852115c21f50098dfe1bca443c6ef0e9d220e12f82fa91031bdc385486f8526172c28d485385121a64147479b8f36220a424c6d50e7d1ed625784a309d11e6e3da87291092221c799879b10dd20ce2bd90088f6b2204437857f0f6a1b7c04680871066214c82280a518c520ce044808d1fea20ca440c849110e17b4388888110a612944194881910221ba431c0a510c5415e052905582a20582829c0ed09f2060475042a585120b5415250518e3e413e386856ca09b1c1c33d479b8aaa1e6a440c70920122204825c151077a127a824c41b0a01411e10682ca9ddb116c77650458af60ef44405043834e0c42820c2cf058d40fe1de8498a07b17442f487271d0240ee30090398b0216d281bc4af092140d6044808d1fea10ac819c6e10da210fa818c5d10bd1407e35586c4a0271ca42f44ff788da10fc21e810b0656218e0b183d3031e0ff427748499fee404c43188490836407c2da4f8f84f63e3a80fd01f0dc21cac44185450baa179a7fbc58f1102407c371870d1fee15ec437502fa04613f280fc089011a20cc7fa901f10a53fd62528ff4a03f404c431901f205b054424d502b8b3a166c0659029a046109c27e50278b3a032a812cf3f0605408e0d2819f019540860c784fca03f022404684a9097e214c424842d0929407622d9004a0370b3c1815013a02621bc2bd857f11021ed480cc58f202f08342ba5013a026129c419501389ae022480988531066220c23681510902328a80ac5f90b7e17a2809c5f1011202347478ff51065404610682c4a01f0b8c805500d850216e2805c58f0c194026046808b1ff1401e395870aa00b3ce42f45003831e0c4a800cf531fff1b847fec72b0bd13fee1f6842701953fde046808b0b02163c7fb4ff98a0a15b27fbc56b11013fd621584929fe702341f086f09fe3023c07180ca9e373c6c1e04f9580a2074a1a1c3431f2a01ca779c18101de3bca7f7c03901ae07ec1ba80729fcb03447f24fed80720d741a18f9500e13fae074839780920e5a7f4c2ff02d605ba7f3c175053a047a7f2c03d01313f8e31580729fc30e6c0404f5787da134a32bc29d1eae195c0ef4fdf87d60d327eec59b0c153f6e12c80ed06160a1a782c1ad1efa3c140ef4fd980c606240654fd789ea06aa7eac37700e218d436584048b47168c3054fd38b1e15da7e8c25b050d3f3e1ee86409f47018c7d14387870e01f27e6c4f7090d3f2e17080ca9f9309640c68f969f8f063474f4fc586320d027e1c59101953c060308f009d3f099c74f4fc187ee0d427dfcf1f03313ef619283f71d553eee2148f7e9f730fac7554fb7851e1a4435183009f5314cc1a94f998cae078a784c3251d55101e7c084068c9f1bc4784461d8c9e18727c1c62f00e53dfe2e7868e9ef3011c74b4f5f884216f27adc4170b793c5e192837f06713c1e304826705f53bee19283389dc317e4742c6a7060509c612181eb0077034401d822104e11d2608181288e8b18b431c809a8e870d542424741805604a239ecf17068509c604382708c2f021c30b41d580ba0752314c5ed0c51001602f80048e7705a477d467387b619ca343c2450d0d06c602f81b08e6f021c7ad47358bda3a12396c1691f511c960338f988e4705a47c1471d82d23c1a38dc0871ef11c662f68ee080e70164039406f80b201ba03ac05900e901c602c807080ef016403b456f8bde15ba2b5c5ef0ad515b62f7856c8ad317bc2b445678bde159a24ac5f1092912462f88490891b17c42464149811205220efc05d03bd0d0e02f83428133021c04c43af811a0eba1a0c05f06810d1e02f8346868b017c1a241e380ba078a0f0c05d03c1048602d8120823f016c08f43ad811a0eb204dc08701350ec604683b08c0317b430044938be2124a247c5f1091d108e2f884228c0717b430146078bda181a38bc72d0e451b6e39686da8d3f1cb434f46f78e5a1bda388c73d0e7519f639e867c8c371c9430d464d8e4a1932378c7351efd185639a86148d771cd438846a98e6a1aea353c6a90d4d1a6635486988d071aa434146778d5219da32dc6a90cb51bbe37886ee8dcb1bc437246d58de21b52386c71d0e191c0e38e87028df31c7437c45cf8e92173a383c7490e0d1bfe3a486fe8d431a8438d46cb8d421b2a374c6e90e31199e38b86668c331cdc30c46ab8e6e1aaa334c7370cd117e63a285f88e7f1d0c2fc473b8e7617e238fc7410bf1188639f85f88b9f1c7c2e740118c42004230ec61d0021186e30d80108c33186400846158c2a00420b7c0d500b23d7a07ec0fd00b605ba07cc16701f13e4e1f58f929ea717c47a946058bda) (ReplayFast.packedGroup 6 0x16cc43c8c299a660dcc691487986ba0da41b38e688f9b1e2c1b1835d06ce399a3c5cd310e3b0dbc691466980c601846be8d9f1ae2138422688448c930d5430fc35d06ce4494694452d8492187a294c1ed1e09113e3a38f32888b019c0308d8d1b220d7c6c7434780ce01846238c4106b230fa0eac1eb03a90d0e3788fb086430544163429f894a42ba14dc06700c23102138c1c90f990036889800c836b02fc05980670356056c17e82711b5106ce2e2829083370a74731416f80ce01947198d851c6102c670d83771c3100360338c7906aa44bc0308d6502de0d54006876f090a358a006c06100ca354c0318d4f1aae015c3348d5102d21c746b184f11ac2356c1a183d906c20d5c06e800d0676112c22781b3033602c4043808d1a9a0f1c6af419b80c201946a98251048635a42d78d54816305a405886490cce3c0c0cd41b380c230a40328d53035a06d408086f30e4e14642f28878833705a40f1829702360afc17e819a820306d40d985ce801b018461480651aa6018c6a780570eae212c14d829f049e0a7478c81230d66003407f8101068e14b4294878a853f01842228d68853714ac1288f190d660d1c00683230642048c14f829b0f1717942e787268e3b04dc336c4490ed519a627984f50c5b358c1af8d60888b356439a8609109d05be03084d702de449c88987431ac50736282857b0a2d05be3a18dbb0a8a365c6e7835d06ce1e2c22285eb0e521cc439986f50d221bbc35384ed09ce17dc251816f037e0a543e0416f8a8a0194705816f0b5a16cc6d58cc701aa063c032806300ae00dc0e68e2f1c7637746ce83c3048e05a40378e351fe618aa0e6c1cd1bd237d41e183e50a5637bc87c831f075a1af433641cd835a090c01b80d5026a1c74037829b0c5618b41488f0d0cd207340f085030a2936ae03280631c42390c7268de11c220f0c1f282511c92023439d416f81aa01940318df11c6e39c470e813502d200dc0d6806f02de18ac17e8f0d1b560c04700c24f1f1136ae0328e3700c637c4121871d03c20a5c700479d80ca38dc12181ed00c637c405f80b3026a381c0d5815b05fa00ec6d5478b9b9e0d9c6dd878b1b2e019400f8f950f3a382e70581ed03ee38dc2d98e209c17382c70e81f10b6638426e7d1271b9b019c6994dbb86aa019c6dd8dcd06f644b26e6c355224e019c2428e6e9b770d9c1b48355090e35223c5c355225e1e2a3ccc69105291e2e3c580c3017e019c0328dbb1b9a373c0fa91310f32441426951318a9a1e723c5cd972262449c2a280671b9216cc6de80651b7607c43ce85eb0e621bbc27384a70f1544c61aa912f86ba31de0108013067231da892c02100260ce26cbd12506ee365c1aa8067225b1214699512b8ba21802894c3bd0ae54496892912788ee117c425512580ce365c03087431b35448e05283d2a2430c240d54d9786ae0d8c1af835500c2447c2428d96a23f0084009835506714476394911b8d220a3a6b3c0bf016606ac88a434380ce01846b383611ab9003e25384e88007003c00183429b8f0a0418a4d5b80ce356c1b1836f1b8d356e03380611aba0d5c6ad511580c6018488a4fed894618a2357c62b0d5e0d027dbc2891f6d202e18c8fec8f771eec0e4880a9b0b019c032806106be0ddc6c24f079efe0a3a739d0bb051d399634482729c0302fc03380631be239ac14e852b1cca3c1c7394d9d80ca018c0308d871bba04d4700476f8ede36744228479103d3676231846710451dbe3b7876308be1daa6b9c06700c601846d08d730892367288ccd91026e35b288acdb7222a355c0318061222f04bc6b6511580c636dc0308d7a9b6f36dc09a813b1b5d36de6db81311ba9444e00e8013022d444616a8719221f0c04886c6a70ea1442e052823e8f6305440ae47a58d220a423bec77d0f4a07140e487b0a213019403182f1056d441e03280611b06387c0fb8e089c1b07c40f68e0ca20b019c03285950a81440e009801f03a544060889044a1ff0e7c04041d584860752002c00503c143f60c18128a1f70c641ac8340a1f306b4879c25103c13e0e7c186c68087010c879439580920e521a6c3f9069943de2d0853a8d7f0ebc2c486e90d7d43d602d81770c9143ce070807ca1e31c7c3868566a1df3c6c1e7479382520ada3bec77d0f2607143e9477d8396071c3be50ed80ca079c01280caa1d71ca437a8514a1d31654305486f8ba61792369c32f0da611042e485cd0a3642ec14846d38da61b5c37c869910dd439e19790e58a0a1452854c5c30b8a42a2871c2e70c1d43862e885e4a1bf1724219851aa1bb0ef41e850db894612bc24650d9814a08ea86bc57f038e09b411750d583ba38aa869c6211d960a3a868c5e10a0e1ada867c4a90939433683584e8a1971b5421e50c9811e008c00a8091218f045c0b050c58b02180a861c11121830a4434c87330bd142fe2aa8e8aa17b145c85dc6f90d2942e61448290a167023c04890b2a16f0254047841b079d42d62828516a167069c0af50b188de42be215843ea15b042c0b050ab8852117421f50a9887e0a4434c86d6a14f023c048815ea14b023c00a8093004a428e0e9823ca1431c342b4509f847a427600a802503a53d7604780931eb93f4e04a80931fa5426e257848e9eb300cc0388f590e35426638b874c9093212421e50978b1e16e284ac25d0376))) (q (ReplayFast.packedGroup 6 0x3e562e8846d1ffe39c2717ce2f0e993e2622d847116c13d2622d8bd29e7311b48024de18bd21ca434886cf1bc13c4688e85ea9e0b17b470d4f038e52179a77ecc2117f617b47694ef79ce210ac23690329abf357c3854e4b9c9639c2776c7290bd506ce38886210e523b2c0d985e69db71ce436e848d096e2f4a769ce8f1ce13b46347828e9d7f12bc25a8b8a9d3f2fd4215830520de436a74dc7990e5139c621590da9c9b10ac86d85d11c9939a62158e691fe939be74086049cd72a945578ac3158a10ac23690db1cd33b4c21e4e6785ea183a731c5551f4939865918ddd163d397e00d81d29ca3106c78d4e4d9da2179a725c505209e1b8a724c3d3083e3f2c1634e47881a0fd42dc4e4584be40a48344e438e8e17a2443c605110e003a720c41f20d138f61c983389c7717547764e3780aa0f4a19bc33707a538d634c82909c6718b43024e31a04a39f2717c72b1e6538b676582909c4305ec0654e1d837e0a5270dc7110e523cca70cc5251851384622b8be49c1717bc8284e078bda1c4439490e08f7f00043df4e05a00e21ba700c46b08da2df26fac5d11d1537c61978d969bdf12d454d481b8002206a6f6ca8b1bba2a3a3e9c7d31bba1f626f5c46b08da115c5b14de988c223da6eec5ef0af637726f0c43f1bbf17341484ddd8a0a41426edc5ed1ba317448024dcf9e7217aa6e6c2b91a1d372e235846d1501372623090049b7b11b423788d08d7f0f8435f47438a8e1d0a6ddc54f21a9017602e908a8caf093c32b40e1811e03826d8c4a7220136ae25290b09b5315ec8734d9f81a6026a6cec259210d366e25190368ce70374339468781b61a1a0d8c24d03611cde01987369b33128c74d479d830e1e726cbc57b20ed365608390fc9b170b5438c4d87894e41126c2c4a520691cb602d872c8e37033c38d40038a56000a6c0c5c9092535be0a8849c9ad30fec13080ca9acb072c1164d6182160a526afc72b0bcd35760d384fc9ab704448554d598baa17926a9c2e70c1935462a581c70afe41626a7c029002e074a63cc1e904ca3b6a002d0070bd1000e00180048eeb0fec0c6860909a11db672b8e5f0aca38f23b4c7750ed2116c3b640e180c2038474f4c77835a093c0ef4c298ba23bdc300434d8a660d3243cc1bb1d7d1f3607390fe8f3b0fcc24b84d08f1f0eec2b9478b8f162c7422d8b388f17115c2308b248d570dac01e80d307b20c643c590fb0d621acc35586c7066611bc1ff478b86d600f4069845d08c60ccc80f83fe8edf1174231846917551d6607490fe8e87174c28190eb0bcd1cee39d882d08c220aa39dc46d08b62112391c2890d6d145628185470bce1ca437a87210be61452060c52b21e5000600080c106aa1cec1ae87228e770184000806318551c8e031912519190006000866d86aa120a334c4a5085610f2324c6010c5b3a0c2f441d5835a075227bc6250bd513be83584ee80030304324800089bb04c43b84001800221e406081330cd9117e0d39114868f05b40cc429b82ee113409040c186aa449414d806701821e2c03383551f9a30a20cdc1751c0103063ac80010536019c032806301aa04ec27b80c1033602bc0b48ddb1bd6377c26e8efd068e18d20cdc29b000204ec06a803506aa019c0328063033638c46f58e4501ee3bf40f8862b0cd2194426b872308be1cec735419b8536000409d80d506aa019c032836f09ba0664332862f03363bf48928e2c8337019c8928e408183019c685800102160304059819b060e1d0a26ec4d71b2d066e1aa80010536066c1b784dd0c5a03dc3c782fd0edd1e3e0338f49053a4494730419b89ee0a6c000806700ca018c7288e311bd603dc3b782fd060e066c7a4476f821603040598743a0ba0a1a39dc1690276035431886670332135c23f462d80c6019c64744f78536000420d84f70216058a27bc35500ce0f24691837322591376033806519ad117e22f846510cd00060008061003a004c08b8c26801b063c7aa400180ce019426e8cd70c5a00e41ba84dd0002003439d874309ee1d640b680671a6e035426b806700c6444c6d885b31b7a07c4334475980ce32b23a1c74300011d5e0338d0a8e77137488f80670f1519a609a8fbf00dd18b626e911f00ce348a30fc4a92041138639785ea89bb0d741aa911318ed11163538300868f1b2c20141b5835a077a0b7c699052902c62ea85e880030034254806500c6018400f83470c3e1114316800101620f8c0b78d8b1b3e35c46c380df048611343ab8f9521ea360478181ad03d6077c14e8d9509f202fc05991210cd105be254835509f21dba058c06700c212a40318d991b3635bc26e844709f22112000c06700c600040b780b106ee37ac72284470f1d02c6033816f0952018c00f8e6b1c8e37b41ed81f104863e5405884f9036a381427087590e750006254806500c6007c1b383631c6e37c47258f950002387427c879c8c3f0d543e6861f00ce019466b806700c6323c1a3806719f61f340f8800d18f237326a6c5e71dce0a42000c3e300ae05dc226875701ae07c412186f11e2218ac000806e8f1f07c43c74c79888e1e3a43cc061188d1f3688980611ac6106c1aa876e8c5b019c31687cd1b960ddc6e447cd86ce0d8c6e8462d80ce01843168d5c888b019c22287cd06ce0d8c72c47cd9ca60ddc728434786aa019c89283470f9a) (q (ReplayFast.packedGroup 6 0x2a4c5df8a1d176a2f040e5904d0dfa1be434c872f1cf5454e2c09152a2eb42ec14a5173974a154c5a751718aaa26528b7c555133d3d9e7b385bc910f12d4443516d88b611c45ad4d5b9ab61cfa8b5cab1153a18145635169839641ae8358e7c800b001482f511d851244742f451678bd21ca437a86911b2e10ec14a4005840600147b650079eda401c73e4f39894e3ce2826c5050af6365c28b832b0a8a0f4c2da85bd012e16041358567209a08ba863c09f218d356e36a8d5aa0073b2480151658af61884765872b0da20a5414885cd0b8a110c28985e6a2c7063c182515b88e2154c7034a5f94be1154236907722b5297e8548e7d14bd45865638583157d457e20d85b494db15ec6ee8f490c42080c2c086f720be29c42c18a6d22a229948aec5531b51454620b9150a2b72acc2c18aaca2b315f479c503987fa40e28abc5810acd44c62e9913087430cac2f687110e5240141d08f3306e22d4a1d0c5d10bda1c4439490051e6611542a283a0a2ab0ff42c085b8a2a709ac2dd51518aba16d28a7c1cb229b0a24147514b8872365a0b7c16f0bf1452622d846d179d451e0e58294a283032405c9140a28b141c2c18566a18b43142da485390a617e28a1c2dd058d45061438e46a27f11b46f050a98a8e21ba594c78b165137868548de0a27b15142da513b9d12438289cc2cf0c213b9e85c8ee70bc944de1678300a26b174479c513385c6183a898c5470bcd44be178860e9bbf377c221512d884213e2742c3a100920e9a3a8cee91d0a1d42248c147092143c617782c4a1171554843c5ef0a0a15ec7538516a0d70a2488e4fbf8af6381a7a4c5ef0a0a15ec8784e619f1e1bb40654837a05a029416c82030752081c3e98fbf1e9220dc730906b210e422c4184f4990ae3d2441c51278ab215344e151219d3617a288fc5db096e18a288ac3c1081a0f4a880c0c705f53ae62748eb90bc943fe25a8bc49ffb17447fe50fb8e161bdc87248278002209a400c001100138c616a8e30a1eb081c0108fdd0c1e0f0417a832720ea028420f83d2a1e717546e44ded88da37b42f54b37968e3fcc59b50eb814a41740af810b028e0a442e68492a0a324b4088847520a1390608882908043008472050e7831e0c0a6ccc26b06090b6681687d3040e029410183a91f7e3fdc16c8e49106e398483585d1210e422c58f90b11b322e9286acf650bd142c62e880a5075212bc85585e90e521cc436f86ef1b3613a40a3818f02bd42ae2308b8ea117080c6ee50878ba202941d48ef71fe63db4837ce6b08aa41bc83bc41b09f139ae2158e6aa0df116c5e74f3782223cda835c3a920d637745da506b814a0ea42158ddd1ff2301c20d84f9124e11540889051a1523cda7fcc46d1bda17a47e7c5d517bd39861d488551cc237745d94e619c923fdc1d48ef71cc23db62bd8ff89cc302941d48e61180a394420d83b3224613e42da89250726044419c82c100a631d2730c42b095e39c437086df0da21bac81b845717b921566ee8c1a906f081c7248ff704060ea441b88551cc237745cd4e618ba2398420d912309f23db42da4e61814a080c1d48ddd165e2fac23690330bd206fc39487331bda08fc34886a70b9a09ac1488fcf060939267fb82811c92391c01083c090ab0ea46ee8bf6906f0ea46ee8bf485b340b41038ff7014a3efc3e98203075221547a48bbf177a20dc72485d11762398416c8ba91b33106c27e818f09f216d42dc8455106b15141358f650bc90b662e88835095e41446cd90db028e17340b0815f0216063c148868f0d2e1a4474086ef0d4613a46cc830508ee037c16c50518dc21cac799904f8aaa266a7a4cff7014a0ea42158f491ca2106c1d9912309f216d41958455072610f419c86cd00a61b740b081471fe93d2621580a50752384482285d11fe63d247355045814a3064607846d1bda17ac2aa89d09c2310ac1d48c0d184212bc86d86e10dbe1b443758e11206f13a421f8fcf831e042c82e42d99db2180412982d91f9d21561038ff7014a3efc3e98855173e2fcc5fe8bfb1c9217444d9903317da106c2dc8231206b0b0465d503388da17a43948ded0d2240a62e6828e936707244d94ef7885602941d4870b0e1e1b443728ff5028e058408584430656448c1f48ef6a043177416a8602a03f175c2f34e4b95722b1c7258ab09fef029404a83f5078200841939123083e032c0a6815f02fe0b1a7dfc60f1fba0b0c77bc3c102c200ac00d81169cd717a439486cf0dbe10fc7fa810b028e0582720c0c30781218e5528863151d37b639487310d9e1bbc7fb47d3840e029410183a91bda1f4c7df8e6b1bba390455d8ab90ba23bdc7248ff31556106c27e91230b6a13e41c98e9511960b0453d806d12ad3fce2158e710dc21b7c36886eb1fed3bde1d4858107ea39445558e71095e1b943a786009cd70ea41018fbf0fa6081c55b8e411fe60ea47248863083613f489185b509f20e4c74a88cf058229fc4ad806d80da30e2431cac3158a2abc735846d1ce23bdc19586df02161bac4314e49814a0254140900d1c8e0f0c20f8e49029a032a7f9c0a507520fd41e08e51064e39ac891832f082e29fa720c3a904061f4c04a8ff31fba399c7208f8f0b713fce1d482030fa60fd41e08327224639063078e671c813efe5528ddd15453e9636a86fa9b031ce470586dd1b01) (ReplayFast.packedGroup 6 0x40b480685b90b6a09ac2a286610bee129442a8bf5166626d428281c9060a145c37b86a490ab438439487330dea1a9c1828b2f12ea1f4e28281c90a2d198641b80a5224608f419386608da7015419c46b78cbe001481686b70bee12945518aa7014a106c72883d309f20fd419584550b6a151489d90e48cbf0014816865f0d6e17dc2528bf7014a106c72883d309f20fd422a85b512320e4c4db811116de072436946b7800a40b420d8977106e13e4891827b014a0c9c7fb823d0b6a198602a8e3c8cbf40b41d48aa9094a106c3e9912309f20b2c1958455028e39a22fec57d0e7d0b662c185d90c0105262158848800b17bc8168ead07520b6433081490cbe001435b857b0a0a2154252842b145e39c42468ff5028e450c7a48739160217f414485ce945f15ec2f78e8e90ab28cc5f781cb094e3d2484385810b06151429d8bf88d6f2fd4252918a800b17bc1d485d114be15ec2828855094a10ac37480052312377435b855504060a2482f8966800b001422d8a20800b14142f7800513e226c61448721202521562e883a910aa26c422d8bc2936328ac0e58005223a2bd242ac57b0752129c236885523123d248ad85470aaa16044c1915113612156282857b0ba217a439486f50e1245748a28567140621545174a5f8bde297c252842b1f2a28dc2be87390dba1234536c4b7179d297e2e885ef17d628b425391588cbf05241d4917b0cbe2a9c5588e4b1ce212bc10186e520be1d3c53187190e270b3c162465fa32a45ec17e83a914be197a374ce71095e1b8c372870d0e9e3db48318ee88cbf17448ca83a915462aac73884af1c9a3fcc3728545078a1d3c81d44b1838e3a2a0a4c5ef07523fe43748a6d0292306c527857b039646247a486210a8a160437b85b51b2e105c1978b8882933fe475683a91ac2052451f91891e9215142a385810a76302a0a4c46d0af610ac2f78f491bba188439c824d0e561b4436e90a9087e12347fa810d095a12c42c581490cbe1c4a6b0c42b0bde291c603857d08da1884368843f0222249a536cbff17ee28d40e590870aaa26da374c3a922f62aec5638ab30a0a11b437486e10dc61cac37b870d215245742b38ac1150621562c091508dd32aa41d48e77153d198616c902d075219843748855094a17bc536918b0af63582536c42b094a17bc2e88f951c1615ec28291650c42376c35b84390dee29b2705ca370afa45246ed4bf1a1be1ada42ac3a910aa17dc2538bef14562fac2e881cb0a0a3bda42ac8551466462c0e58e9e90ab17bc2e888550af614148b286211bb610c437b8717087229b61468d9690ab28b45f5857d08da376a374d1950dd245ec2f788551da62ac242ad17b0bde3e546b08aaa8dd346548bd85ef154244d45534661875239245f88ff90bde198460d88550af629b2330c42b1ff217bc705857b1e9237748b286210e720934086872b0dba12347fa83e702e6052433086e92262162a705c5ef148e301c2be846d0e72401436e85c11fea382c0a3820305952fc67fc85ef17e22ffc5fb8a3508da15ec0e586229c933fe42f7917b15762aa46b0cddd14db1ce410186dd1e510b6681682d913830a0486c82071c9125de41b90d885b317bc81683a9138240dc4bb8d61167230145f788690af6129421582d91e921ce486c86dd04d629b42464d618bde40b41d484a7106e029486c823d04d606fc6b0857b1da63a7e2bd85ef166626d484387390a8a155c3838ee3082e2db26b0cb4117ea3a7c738818f0dc241747658d6092ef40b41d485d1231e25dc2fb84a517d6141483782031eda1c2c39585e70aaa26b2837c0a5047a06fc77bd0bf135925de8c785d10bde40b41d48837014a436411e826b037e41bc2bd8505211610ac77b8567233242fc4bb51998e723a4436e85ff0919422e84589aca0df17448378beaa31f17442538837014a08f40df9033894e40ca81bc9c1205a0ea48ca8837231e029455c8aa7156208f42158e71095e06fc37086df0dee1b443758d97206e0cac6e59197882e448a8cac4a5094e2a828c7c5d1205a0ea441b80a5047a06fc8ca8ff31556463c4aa51959546254c8c7c57b0a0a42fa4e0c5ef205a0ea48c78ff9106e270486c8c1b16922ffc135857b0c421c4439c8ecb0d461b748b190ea9ff312942538bf0938340b441b80a5047a06fc7fc8c07211627027fcc46d1ff215ec2f78622a0f73b2c83d4ff997ee10ac7fc519388b62f5a8c8c1111bc1463e8168abb15522b1c55984a5085602944af85551bd946360a382c8a31717bc6028a4517ea15f476951898396421a8b2c5ef22c929b62ff8e9094bf17bc6ee8f4914da188439c82030b021bdc36e915d14be45447948a7694bf17bc310872b14bd3ca67fa814705952ede50c8a8f17622edc5708bbd039617847945187838a265a8c2c1c9128d45fe177906886770cec2a6846522fd460e0a9849aa3032b8c4f58add15be151c2be85050396174c7454fbb85123eea8bfc5e90e5e1c0c297501b831e406a793c5030ba63c9a8bec2890bc2173a8bdc57b0afa278a8bccd9d0b7139be16385e9059e39bc3935157a2ae16da771c5f90d4e1a6414785cb1c16159c1018581058a16ec1678ee2a2ef15142de4f118d4e159c2c08d990b7115ae2be85d10bd21ca439987090d4e0c1413585b90b7a16042a285670ad6172c10c8f109cf7)))) (q (q (ReplayFast.packedGroup 6 0x436a1d0c00500422ec416b8a190afe2a3c5de902d16460e845df90e9225e2eda1d0ca190afe072c5cf85f11d5a17441d084a31752106c27e84f90cc2063c22a83f50df50e862e886211d961cac37b828f0bce172c2a9851b16a6105c1d042d7800a00845de902d173e0b5c4e08bbf1646174435b84a31752029420d84fd09f23c6c0c7845501923fdc37dc5b5106a16e235bc00500420b5c5df85d10d6e413c2f346b78e661a9c39486df0d2200140108a8f205a27045918b9f07521bea312c2d51d2111161368e9080db2ed48c48a1c804301b42f78005205a0ea435b865f00422e845d98bab0af625d2010d02d1382008404a844507ea0f0401683270e9e189420f87cc8e9f0b7c13082c48c4b3bac3e64445a05a270432f91330bde00140108ead012a0ea422283e9083e0f0401687cd05be0b14163820310f2051c2a1874f0c4a15f46c084a3175a2e9449a8ba68f9b032c10a82e10589111681689c10cbe44cc0028ead075216e42da826b0a8a07443e685f70fa62b7c22282c506160c1c6548d111976136c0e58ba4951b2b642518ada888b080c43c8a8d0a861ca480f844495bf417c8a182dd136721e40a6814f0f251f4e50884a314251f362f789b30f9a175c2f387290dea1f4c2be87108fa7285449c857b0fa52a36384867d1eda28544cb857d038a08a24d9c5ef1d5a0ea482f9143040621e40a385430c4a1d3c2be8d808d6f01b48998005205a0ea45438a9115262a2c2bd85050cbe2a2425184af0d6e26cc546858122a229cc23b85531f7d285e2168a0e922b072c8c347cd95ba46244f5474f942a287449a8a168c4b2e6c5d18935173911165728adf15b22b6c25786b680db01b481684448ad716d41358545092318942f342cd922a2e9a036c00507521d3c20d856b0af614140368b27164a174427c845509222c842f487290e12159c2c09151090501b62b5902d0e9e106c0028021012a0ea41668ba1178213f427c8b2f177201b41fa8599204501b648185b522a21f345aa899d058201b2597c57b0d6e12dc5ca42cd8ad614142bd874f08360ea427e84f9031e115416685d10bd21ca439987091e210b363a7902d08360014166856b09f211542bd83a91cf62cbc5dd9123014a0c9c72883f522a20ce44cf82c100aa2cde0e48cba965f1d0c517c32b224524d62e8857b0a8e357c8a2456ba05a1d3c20d8005059a0ea45da8bb3163e174427e84f9031e11542b585e9142a1ccc35380a5060a39441358e468e9f0014166902d126a1d3a4d9c5671dfe44aa49ac57b0bde0ea449a8ba1175625d6251873f0dca39dc5ca49358a0a15ec1d489351366105c4ba8bad22e6174474581c9132925d62bd85ef09461cfc31086e50e5625d473b8f330aa62d2a4d9c3a91366128c5d685d10a0a15ec517832b22e225da52fc2d51f6d28be8918a13039645c474549b38af617bc7a486210e5626cc5d691711e6526ce310872b0b0225d489e8f3292eb1cfc3728e77172d24d6282857b1746174449a8417169a154c74581c9132524d65d185d10a0a15ec4ba832b126a25de2bd907921c925d68918a1103963a2c49ac555132524562308b908e9f40b400285ef17362ed45d98ba509461d3c2be90b114291d3e2e890ab20091bee4bb90eb0daf09ac8b146cd885a2e52166c0051522299c16686cd151600148748a8d0a0e106c1d4857b22621ca439987090d4e159c2c08611059e439c27e46cd800a2a44549902d059a106c27e84f9031e1154330800514ce0fd472385b504d615147b290e0892315ec8a285471c090b360028a91205a2a1c1d48a89059a43a45468a8b22621ca436f8e7715090b360028a89205a2a1c54984af1522174425185ef07522a2c2bd86291bba1cfc16782030dca124416646b7a28a3bfc16c465b8afe1c4225dc32f1b52432c37d44b98396072449a4005a05a0014222c2d72266450401083c1064e182c2ce860f1cce41d420f8eea85af40b401080951fba183c73382f321ea39820a2cea721c9050e0f28542800b111481680050d6d048e088843e800b40b4002844508361d3c48a842b094a106c1d489751586222427e8d5d09f2063c5a284551256044421f86cd0dae1b74353865b0d32123418283030286051414884b7097612e416b82d501fe035c0914975894a106c1d485d109f211540528e6a922b1d3c5528bf317f6174427c8455122a04442f487290d2226cc14a474f97fa2b1461084a520a11116002902d088a1d3a431cabd106f153c4ad474f8dce0ea443189750e9e292c60b8c0d0afe20da3a7c42b0bda1d3c6018a3b0afe3b6a3a7c5d11ce212bc2368e4d0dca1b7c2a2874f0dd6180481c84e692eb17b43738a3117e62fec5f6857f2269218e60c86238dce2ff45628a4d1842303c2f8857f039611b431148558d3239e241bcf951df9111681680050dce008404a8977106e0a04165814d1f1e1034891844517fa215461046e7894a129c5f64445a05a0c9c1d4800510c60294010809512ee20dc135823d037e353c02a802f1d6a0b140a382cf12ea384459b8ff5088a1b9a4bacbfb17da17448194863a32a218a42ac42b2089197e20d8d5c800b197c002902d0d6f106c27e8661019202e472381a7050d198601080951e36056416582c7033e391232fc005205a197c35b841b09fa13e40c7866107ea029478d466188aa) (q (ReplayFast.packedGroup 6 0x2c862bf857b1431295652a8b2103962864507918b13d52c8687f846117262b5c2f78852959305448d58025206e3acc16582c7164e21e417a8019218e06f24fccb9514362ef4548857f0bde14140e58a671cd627e4571826b0512178c85d914d0a8a1a54347870d0b9e10b45d0849f0752455a533c14702a247345d049f99cd62b8c7db914d059e1a541648681040608a23c5cb251636299c4fc8b230f1617540e5857f23f2151c5908eef05e2447456451f98bca47de74490b4a3eb11d422d8908a3e7178c08d91f2a35b2c344fb8af1235a2bea8f9c4ab0db547c61818f3f1cfd47be2ce8ec923db3bdc06546db8db6123a7d2c43d1f4a365a8f5c42d096e123a28dc1cb0a353c1e0e582891e0d47a628285ef0852173c379868f1b2e10ec1494ff99ff22eb281bc029206d3dfe2f18f7f2299479e8ed86209f77465425281cb17862bd48a685e31f7547865cc8a89171a2b6c8f0842d23cb178c1448f7ea3c7028c0b151e19426453c56d4f85812a3e12720c2891c814106388874b20821c628efc4a3177547760e59184927b072449e51db8512178c38b51d9894e128c5d15185a30a27a277fc6050e322b9a303d1c91dfe181a8ebc1cb23ab09b411451d389461ce436e87110e9618140108f52a3a312bc25182c505960b3c0a386290b86108a8e7c32b0dea365a8e6c4a3236139de0e58e76951b129c54651cb894e1f4a7d6c4af1f593b5e6c58ed7229947262828568a38f072c11691c321694716002849c828b17bc0a251c38d061bf28e0c151093e40b41da8ea709a546fe25384a3173546f625384a3169946ee25384a3150d46e60e38892a36f0cbc33450bba29a42ec85a51b58be217bc51851b38be217bc5f950a18e3e141485051b19d1e3d4a8d7c1dd0a6146b67a986e50bf946ae26383b50939038e0718b268db71b6c2294ee587e61332204c4091dc9466e8cd911aa353051c7a951a7a29a07144c34ea582223a928d2c15d02be012e02581168bfb17bc2fe51a38bd23a0c301447988f22d528d0c5d52001467e1d4919d86560f2a8cdc6e10da219a28ccc04f02c13b0e21684ab1d85464615482c491070b2c44182c6a31f17645af40e3803200a4071518d84da444252aca8f14aa2a148c5c5ef1b9145d6388874b0c0145ce2f685ef184145c6388874b0c0d45b6085815ca2c717a4860873302161a9c8b1815ca2cb376c554461d8516187408a4dab822236aa8adc59b082216d2752c2891d49456652582c7059e3b642e2828f038a273a8a2c475232140762ea901ca28312a4307513d9cfa295289dc4a921d13aee75d85e8a22b39ac0a6814f222944d608888f2a23710ac2115115a0be21e43c9510f9cd605348874bed8be217bc5f6510f85e244bc886c60d0b36133273cc5ef1cf143fe7f98699051e171c2e29004a13710ac84d50fda1fa40e25cfc5f10bde2e7a87ec46f08e62dd287acbad08ee2d5a875c2890bae0a8a873c4a7094a2fba071c11701c52b062e98ac0a1bf09b418050cb97de10ac5d550b1a15a2a04558846b152142b68568dcb08ee29ca856ca7908e22a2281cc91f11e611ac481476380021d8a0dec01f037a083c0654deba15a37ac81c89030ede2e52856d0b122da42b285fc4a3174142c65c68bab08ca2d3a012c091004a2c9a32ccde71c4e364471f8dc31c9e093c14e813101ae1962856cb7508b22f527d5c0051f5542a65538461152941be54d88cf14c241bc2168ec2a11717c42f78aa4a0f3175c2ea8a56a0df2a942558a9aa0c7418c55484ab153d418e25a84af1529414682788c908d22a5a827c47b08c22312071c0e3058e41160bf815ca077024404982c8a07311ec230847711d940de0a78b26a06739ac0a78e6b21fa2cba814c091011e0582071c15d02c2038c0d55015859e183a7fbc5f10bde2fea7f9c73320293efe88a83d09f2b095410a4f6584c218327a4c5d50bae2ba2597c2f1165e0ada794c5ef1c893c46283858320ca422277ec20323193bde0d183129dc7051c1634edba21e180a3c9c2dd0f253b4e0e2828e9c3b042c70e4ead8a7e14f41fc8eaa9d4f06341634dc98bae372274fc4b508c230a273dc147092508ae33f86a506020c14167818f058a058c1018097045539e62f685f117f939de310871f1d961a04149822d012e42b2739c10b1ce3063c0ae4e6b85e20b1a734c2f10589399e0e2914c829317c40a44e61894e128c5cf4e4da29a2c3236dc6db0dc1392e0a391429c9317442eb8b0e9c8b175480246b78d6e16fc2e390c09c7b3ccc716ce8b0e52172c88d4e118b8a39ca705ce9b0bd53816526857f183136a6230847716c136062bf8bba9ac310b42464d5f895e43fa605c1cb039224fa5e6ca33229e2bea5ddc1cb10a52ede0e581c912892d1625b84af17a92cbe43c82c4964f0b2c163825f04292b662e690da92e3154c4b849c18ba224d24bac55308ee1bec28b493d839624f249ac5d5179920d673189ac8f9b3cd42f4474f838e257a37dce890bc91ade80286210b8a38b22a0cea30a8119860e289b88cbf45d46cb451b838e255226dc2ed0589075606d81d487430b541d084e309b20c0c886871887430b5473e8e310e4e136c740871885af3ba4010c14720810016002802117622a3c8168b9f0be20ea416b8a19039615fc1d091330cbe2efc5d484a30c421cfc76586e52052) (ReplayFast.packedGroup 6 0xb7c76280cb063b0ed424f41c382a2177431484a9093506565908bab00222f048b980e31742474c5ca40e382a2038a0c8c1cb1dae12a481640118022064451b84b3174a300c2be85ef15922fac252901d179d0646259801103223ac4171814702a246cc0ca846d095a070c18e8eef148628b44f989e3148210ac28386c0895b44540c8431d9d62053404882e30afa21cc30682238b3647ba0e1c46d03862bdc8d08aea838746fc1534195802206447588151237e46cc0a38bb1142a2e6c2be873f0dca21da0c8c4b300221424253846d0322290c4f18ac9145a10ac0ca81c3221e27ca0e1c5ef1cfa1b0439485070ac61b7c520913b0919065652185ef203a288a0c8c4b3002214242858ac92366143c55b887110ea2fcc0c889f916090646215846d094e378408681130bae39f414482a70d821ca439986910d9e1b7c353914d0cd2088c0e1831d060a0c048b1861b032a064416881471e3212b488d450fa36611b4253857d15da0bc47358e69028e080c80e90050b82170c2878bc495db129c2be846d054e297487f81c512d1142e2538b3f0bde15f480e8b2a8a13142456491be8a1328545d8857d0bde17f4372850917362a2c2858add1cd6051c43bcf53171d142e5d885ef142a15f43108ecb230e4532284c1511cd62e3c6e48adc896700446028a451766305c25385ef0afa12cc758814702a22fd47478f5317b912ce5228ab9182e15f42f78c05094e1cfc37284b317ea142473591a917b914265228c17094e12cc5fa842b0a1217bc2be8b07051243447778c128a132d042be85ef15d912ce2f784a70afa1c44351873f0dde1b543108b4110f621dc0a88e6b17ba2c1c22b84291b0e476c0858113021a1424285815d0c36063c18184e9060a0b4416984b304de3c62576c2cf1d2209b44e34ae98afe072c8a3914b21fd2a567a183fe8a1f17f439c86e50e0e123c287856894cf11b425390ff0e2205242898eec936315fc4d889bb839643fa4d8d08b054e29623efc59521d216dc7e485b489c31be427047c79ffe446a373c55512c9187687d91c88c2747dc2f5450f89521604309443d8a8e15544dd4011887a143c758815100222fb488a861d1e921b9c5e98a9715d22f0c2bd85050512129479246e78a1e44540088eb102a210f430e8bed08b610a43e386e715fe2bd42bd84a520391b9e5f686c10a0a28ec37387c98afe0a9a3e3c43d0a1e3ac40a891150022187422d8f49155e278428dc57b12aa146c391c55523f118765f68c0d17aa2ac486590e716021b6c28291e6887b143c758815100222fb488a8ba91756284c5c68b9915b614147a4842d1e0e2a22145c3cb07524132008c50f222a3ac40a882e30e46129c30e846d00220a2c21e8a2515de2f242bf878b8be20a9a21ec5ef0af6141421e842b0d8227b48c485471dde2bb2360c5d7136110f61538ae6851711b42538eb102a2051c2ea9001051615fc2bd8a3085173ca45188af901f7072c144828f0d323fca008c46d222a3ac40a8814705c641e400889dd15362a542bf85050856404c36f8709084612a41628611040616042b44011a11611b48008aa514b215ec282842908da129c17187c70f9239f439486cf0e121c846c3843d051603ec1968331058a004410186c10ad215b41f083ac8c3b1c8c253850f222a3ac40a881471fee047436d861d144e2eec578461d894e10a430e46db8afe15ec525461d9fee187428291b117f51876310873f23b61b947a98afa823b3fdc2538a9d154e1f8c3ef8ac314c636f421484ab1ea614142f191f323361b6c370832d0662047436887170c3a361a391c50f222a3ac40a8814705c62c84391878b173e2c8459785d508c2299c7309004965f283c56b91df17152a1e25190d294cf14142ea846114ce072c80291f90946151c7778b9c94cf28444f5842d1ea6476c370478b950e2a148dd842d095617542308f530db61b8408c872b165e44f2391ceb102a22e7c5338b948a1f143c3c58723169e27e474585ef0af639c45d34e8b94762f4c57f81cb08b641aa738c5f51e92141432f81cb144227c422d84291361197e8b38435086e197a5d3c621203a3b2c510914f15d12d3e287878b0e462abc54b85ef0af62d3c7358151232a40725a7c50f0f162a5c391845b155e14142bd85ef13c2296c1538ac91f751c8e6068a3d17aa2ac40e58723160227e67358151221d1c8e21485050af617bc14485e323d21c8a3c5cba917562c74416882f14262a245c68b210bde14140e585d51d1615142a38553174e2d3c777859521d20b3c17a82f305e22b6c8f08fb7098e09ac4fc80ca8a1f1e2c28785f30afe15ec56489e514962894887846d0baa10a44fa85e905121ca434887210a1a4532287c78b094e143c2368ac91ce243fc0e591b5054e407488789ec9ce31e2c2878ac9221e41e4564908b1e712a3625390048a1f1e2c2538ac91fee2a343108ecb0dee143c22b8be5144e072c726cd9708720a52287c4a71fee2a343108ecb221e2f3473881490a0a143c7264e71894e3fdc3108ecb0e7e1b545e6842b087e042c738914d23b6072c5134e719fee2bc48d684ab028e39c48664a8d9fee129c4f38a9d154e36f456185fd09561b5437290cd2236361c0c78a55828e45b24fcc4250b751e2e3c589f916422b248878a55094646ec3e98a8d1716072c2eb84612239))) (q (q (ReplayFast.packedGroup 6 0x15ec285422982ce03e404d857b094617c42b483ab0a12128c7358147045224ec0e490fe8ad315ec4dd45099c8a28a21d5c5f11c8a0a9c4f641678136413c28480f90136059c1d5456388560b5e39487270dbe3a0416b848e87572a6c2ea85e91536122439487270dbe1b647a98e4b20dd059e28480f90136059c4ee857b09460eac4f489310aaa381a1d5c5d50ad23ac20b3c50901f2026c03685d1095e0b6c1d5816712910eae8a18563129d0b6e2bd81c70e45059e25785d1094604744a7877f0ef61ba41d581670bd10476282857b0239059e39487270e621bd436f8e810dde457484d8ee909d2139c0b382db01ba19022b4c1472001142604d904f01f2128c2f8809b0a1227942bf873f0dca128c2f882a714c22a6c7a98dd1028e39ac5624563828e1f1a287c5d11c85142607c809b0a1240cc2bd850b0912418c2bd84a30be229c4866819311a5142e2518dda8a1315ec07c809b00da17c428491d314ad1426251878a89c3138428b448d8afe376a07cc48d013640dc008806d032a132c28580f90a1217b42878e6114621f2457c455b942227bc50f84290d81143e2bd85d10a0a398c284850f0a23129c4c9450f8af6376a285d03720c603e44ef857f0a12174452c850b025a18b477f82cf058a21e466f829d192d142e52c91bb0bda4102271c6051ffa1d32259c5e90e521c9c3848e811eda3ba41d490ce891b026c03685d10bf617b424684b3099614242718a31142215ec54644e38a1215fc0e584e31cc214144ba91bd0bd21ca48e78faa8a1311842368b8a89c715fc80244b3813617440a882c7059e12cc26c84e3094e376c2bd8a2513fa12d42758511089d138e26c85d11c66283a26cc46108da283a259c1510ba215fc0e584b3094e142423084e309b21d4458d450989d62c8c2828e6312e513ae83e8e73224112ce2bf81510ba218a425491c4891b01b42fd809b091a277c85491bb0afe4592246c5fb23810cc60e582891efd0cb62bd91f8845311848d041918baa175c573406d8136004403684a701c6065473c819117fa2b1431086d11b5624b20c8c46d045206448c28612845311b425381c323121d3c30941c38aa6155473c89b7131e10ac39c81490dba070a07dca4d161e03ec562419580224702071c57b1c0901b604d8011177e038c8ec8a9322de01b2071c011177e14145908a1d01c6026c0a8914315ca175c4cf811d8aaa12c2071c09b0022038c73c91d9023a11b4311857b0bf21ce438f86990dba1be48ae81950856299c0a48a8303870cac0dec4171f560f2c25483a90919065651a8ae9155106462aa8946823b476450e8bbf152645bc8c440e38136004407184a708da04745268e0513762b1208ec09b0022038c25381510596080c6ee83a9093d038e0a882cb164e006443c82c71d6640dc012811d15ca0bbc071411d977e05441658203052e220c753849d172e0ea423090068137026c0089173183630145d98c17148a15f425387110e9604745fa91d317b904760a882c7059e18145ee409b823a40dc04d8ab1181a14140088c110db606548b9819121ce432c310822901f22c020c8ca3d0396303436d815122860b1c58082cf051217740e191e917a9047604d8a3d1562072c4358867181a004460886db032a45cc59c811d21ce2fbc84387110bf21ce438f88530e961a0c36e87070df22c047888d9706560cbc1988b750966080c87882c505960bb40a384091fea0ea41e5411d81362ce40089037156228f44358c1102a2064416382cb1d662c9c58082ef10f20064071d0c70379026e0ca801101c6026c4f38a4b0a0a293c2539173238228cc21584af023a051c84d86e10da236ac45c42298512177438b411da2860b1c4fb82cf0512177484c87188137038c0ca84a70db600448b9831d0a12026c5fd84af0e221ce43a586dd2136051c8a182c7161a0b3c38c409ba06e026c07cd05f10f2450c0a687928137141436d8509094e45cc08e81cb0bf21ce438f86990dba1be404d820323a22bec14485dd17e20a4a04dc1cb094e1c7c37c8d9706620cb419787390e0e1b742fc86990d0614146ee85691aca08a42c380d1013618dc31f865d0d521b2c1d68401095e426c27580f90529047636d8a63154e142c0a3811c8a1712bc16382cb059e080c38c86070e9616048b086cf22a2372c8db8a808a13129c8b98ac717fe18843688dab125d12b61358228863b05441658879164e3acc0128151058e0b8476281bc81c71b6c008917301c60c745278a3323a6289a18ec6db002245cc0ca84a70e721b742fc86990e221d2c071831d18422b0c5fd84af2136051c8ac431d832a1b6c00880e3063a45cc25387390e0e1c443a58f110e3e1be436e85f90d0612b40a3909b154e2ccc0e591891b2e0cbc19884b304060b141678605179512ce0e591d71aca08a42ad80d1013618e438244ad80220654071831d0db645cc25382cb04061c443a582c7059e18145e584af0c52171473b916a863b1b6c8b984a70e3e1be439c86dd0bf21a0c5638b4917fe072c6cb832b065e2e2418e8147223612a47d5431d8db60b2c10191d713a506f618e81bc832b00448b98bab1642286c5de81951522072c2568ae320be450c101887902a22e8425191890bf207444ce8683045207cc65a44ad839645cc14484ad150e2e82256c151058e054441d883f05c2) (ReplayFast.packedGroup 6 0x52411586831cf2004420d82a705ae17440de89e514623cdc45b41bd8ba215fc16d84a5154a072c2f48e3d22421cac2a2810b03790b6e2bf8dd085af038c32e86cc854f39e45a389fd166215fc36d422b80222c845df8b231432174454781cb0bd238f4890872b0a8a042c20d81bd8b7a09ac11541498322026c15382db00221a0c246857b0bde106c0a485d10bd210ac252872905ae1b3c2548669000a46720a4c42b094a052439f832b065e1b940de8a0c891b15ec51a89df0ba2376c49e865e85b7026c0c882a70af617bc16d84a5085617f40a4871f0bf21b94195832f0df21a6457481bd1ba22a0a16dc09b03220a9c341857b0bde12342e882db1ba214244a9448d8af62aa40e590ff126a197a153c5050af6064404d8683054e287424689da854f004404d85050af6106c3748097054e072c27085450b7a09ac117907b0cfd0a9e04d8a930ba20b6c4a7419181362b2481985fb03220eac2f884a5085612cc4f289f520d61b0428682a6896715fc15389bb14c10eae2598aa4832340cc564857b032212941d5842b094a15ec2f782a70bfa18840a486e51d961bdc195832f15d206f452941918a0a17bc0c8855b13bd06464d8871714b2072c0c8865e8e2f175c73e811d0e521a448a789528bf740cc04d85fb0c0f2a3c50c916915c117ee5648b9f2066026c2828607142217ec4ed460781360094564862d0a0a2c840088607039641ac27087ed23021514388c7df1ddd181e3e084d90c0d1b6e2528dd08bf717ec360903313d51b3656289bb1499146e16a8300851710b476040f986f230c204dc09b01f108b60a68ea681f345cc36d822d177a2f9461080f90d062fea07cc4a501f108b68b986db004a004436686830dd2106c04f87110a3608b454e8b95094a289c0e5828a845b1c442ed80f9094a025c50d883b045a2a42388c097146621645e58aa70bb608b60e5822d029a056427e84d507f63a842dc854504d642d4382d1c3045d08b60e582c705960b3c101822d238e19ec2a28e8121890a2e424871f06561be4145468380220544341801f164d1b360088a4f111a2fa45e08429158e072c3418bff094a1ba43668b89065e3e92366c09f00222234341841b004a1b340a6815909fa140426a83f31d420e4c1e546e988360f3c370c0050da30fcc78d46cd958e2f0481b8eb3164e00644978117022231ca341c151205a0b1c1658ec7097a1304834465d97fa12945df4587804a00440a88b271d8e007c0658331876a12f46b7409b813617d42c384a50a360cc4548458795922e845e5842917f614148198587154d18b617a8623829a0b1a303c41b0926130c065809f21dd0cc65ca8a1b177a40cc282833115c5161e57d91e5179913ae2618610892740ac305409b89d6161c2f886db0136286c5138d5b1171026e2f886db0e721b7438f86810a36004401281cb0c0e051c0a6848f092612a41d4860f05e6188c20a88270135188e27e861b82b20f3a303c011004a0b1c59382cb1d8e0bcc17a801f040641a404d822d0986025c30583f5079d17ee2158a168b0f13ac56486db1fee2e845e58d5b122d13ae27586db15222b0c4f3851b0bfa1b940a4832b065e06f4540451b88561b32275cac9154d136617981959eca0b1204dc41d0816032a036c4bf20590046036801101362e94252819517d503e625b80f8813701b4008809b180a2f3c234891a813701b40088c030bde28dc2be8c051c8a2f3a008c06d0136305c26c8011094e2ec226cc46117b50046036809b182e004460c85d117622f6c21484b509b2142c5f944d9813601b45d88bdb0852004460c8c1702a20b1c16788871ce638ea04dc011013613ac253806d09b246fc5da8b8f02a2174473744eb8022026c2f7806d09b20654275857d142a291c5118a2d085217447d6850a89d740146ed8fce89b34524855422385c63ac4306814d044512ce57c9169146112362e88e6312710c5676483148453154c53241c39c22145a07cc42d0e7e447c37282cf1dc6123a036c0f900da070c51d81cb0afe026c0088c0f0ba238f42aa89bc838708a40e185050af6026c00880f900da13ac2e88e63091a12cc252893f0af617bc0e586211d961bdc72644b38af6141441a4229838608a4282857b013603e4036815122863d2425941c3832a14142bd809b01f201b40e185d11cc626542bd85ef200a129428d448d9cc626520e1c1950af6026c00880f900da2eb451f8ff903864622114c06d01f2004404d8229091a13ac2bd850509b113ae2bd85ef175a28fc7fc86211d961bdc574448d80da03e404d80110af608a4275848c8a372e6451585098396197a275c57b0a0a17447318c0b132a197c6ed448d947e3fe44dd4229802214142bd809b01f201b40a882c705960b3c1018229091a13662e884b39cc6265422d89a0891b464c5d64229845217442594229947e2cec5eb81cb0baa13aa0b3c469124103e60b3905101f1059e0368aaf01f201b44f08a970baa146a07ccab100db026c07c84a302ce08a423084d900da12bc51285d10be215fc24644d9813608a40b380f9094601b4257850909b115a623088b08a1317442bd85f1091b072c31486210e7e0b3c76586e5058e0a3c0a385cd091d08a607c809b045201b425785d109461424251848c8a132894216850a845303e404d85090451142e16b85e88a13)) (q (ReplayFast.packedGroup 6 0x1204080806505c6102c713829d1c9d1e2e230882c8e771204225829700c61cea231c48108960a5c13880630eba118c08d873b857a379a35ac2cf2281181606b8072874b07b41d2444b820209c405f80b30c0a06ac240844b00c6018400e801308c61372302c10104e218143dc87610ff639fc39486cf1b621fb2302c06500c60b9c15b44dd822e1e2a225d1090ec10406240810088170a5c15e4101a226030c05f84d304e2019c03280630fca17b426e85d10e7640c43938e81081612d43028d731cda38e46f98db50fe2093c225879101ee05d4098811f02023e62205c4dd0fca1cec88980c3017e134c35a902d08151ad6000806700ca018c0308e6d1c7237cc6d08dd30c92143c3c883e5068a03dc0ba81310d6a3aa4090473b8e76137613884dd105a212a26ec7e52226030c05f84d3109609c40338063096a35cc6f984dd1b691f963f2884f04e21ddc231888d01621ca43678db110812116253913e9087396c2248e54905b118c3b8482380ce018c729844d1bcd10be07b842f08a503061f281ad0181201e1d485728fe301940318e39053a37ca3e6c2cf0a1d1e462958e18832f03540cb85fb9e3e01c2205c271081612d425788428963129c23687cc8923019c0328e23089a38a21d2c0370c2a3f8a138c79110ce284443085d30bf60e9442f84b1142e201c2f3872f0cea208c13585af09221fc41388e748923174c2f387330d4e1ca4384885f105a21b44228a270921211639a82cf058a080c10689ed10c9208e42285b90002105c4114a27859e442443682c50b060834432484590be12c450885fb10c2174c2f387290b022114432858f10da289639a8a1f859e404250bc4b10026007c0e989fd814a1f1a422c57b0dea1c2482c87af93da06fc101823889632844430885f0a06174c2fd87af0afe12c21d2ca1110c2174c2fd83a51e0520b689b860c8e870a042db43a590be21145088861074a27f43a143a58002208c0338061082e0e923a1c6cf06561d0c2fb8eb71059284600088230aba019c032853e93fb1cec41d845710cd27de29c86da93df02941e840e38af6038a4f6c57b239127ae2bd90e481c3063407040c18a561cf406049e386de00e4038427f84fe09e406547f78fee106c4878af915de2c342ea88df15c23cdc53049bd813e14324d8c4831a1d16a62d4860c9327131427e47f981de3c8a3fbc7f90fee26f426189b1132618324d8c9b1137b1fe43fb860b0c1e3f741339022936313d426187f90fee18248bc49938b3a408a4bad0250bcd25ce2a28ef0926b166c813492d89863f72490c25b21050bae17582e9019506a60d48312921f12fc27e49079b8636440988de68e8f1d1c8704901895e1c6247cc08f012a0f42472c091012a127a471c13b025e35aa458c47508e223b2457c1a702c5110e2158442910f058c0af810520e521de017814f058d21ce28684f890e3164c41f85b890d7164c2ba485d9b6e35ec88b8d5690b3106c1e948538b1a15d241ac09510691e76268879d1d4d212623f8e5c893b134c24e483f84aa096c2ba4671809201fa062c0c50ce11c5e38b8fd0807b00f46cf4835864e00ba3c5c78b1b72358c09a8db28f9303dc09047c7850208fa3c5c78b1ae204ec6eb478b825e04c46be4787968a2f2c25a8bee8d271a4c147477b9b2238fc0f88e268ea3099c2d5414b829605740be8108854b1774152474f8dc61a04113474d8002186c3c3472381ca16f235fc5650d7d186e30d8d7f1c1a3822235ca0b147a11ac50d4717816e02e42d546e9896611e2366ca3f146a12ac514461b8d9a186a36dc26503cd1b462e891a28c931744324465d9d7e197223cd0fd207211e45d546cd83ee07ac6c1440b90da2174255884e85170a2c20546838952156a32fc6830cbe43d234fc0a5079d1a0e5c48bc108d6304232fc47108da2dda32ecb8d096e2e6230dce1f1c1a3622303c053022d17f634f874c8bf71e442a788608b0f204c3c1854f101d15b604e815e8acf179c7998ac08ab738bc895447385be3f2a205c55b16490a2e2b3845b0ace11d4472420f88e6116c23a8906804b026c22a8011004a069c824402581361154008828b004a40dc205841b0a0213e40d2819f0a1a05641658b27058e21e4107801f1f8e04a42dc908d056913fe2e88977086a3c12233c4ff08b611d4487440b802205442338ec705962c9c163840b003e45fa2b3cb1b08d2238a239c8f908d22e2a233c15105962c9c23383ab841e161a1d3c3ab074e11cc22e8b628ab72cb422e88e88517026c22a80110836140427c819f0d060a2c44181590a1b1b441e7428b80221a0c0cf81a5083613642618f850c360a2a285c47108fa23da284c50908b611d44584509941e11a445744ff972611a448044b3896611c422d8a008967283c23289fe891b3e245a984651725119e0088ea7033e13fa145c2c7164e0a2c16543ab972a240c2338b54874f23cc22c8910863b286c513845d11710b6e1d38e851d2d0b5e0e58e3c8457080c11542a782a2127a145c01f20d108ae1d4856c837b02dc05a82fa832329240e58abe829313e428084c3204503ee209842720e9038e28285668137064456f8191037a0c740a480110136181c20d8d5d095239241d584a50856142c07180fa844712dc14541bd802242cc0d382e3058a0c4c13e8223003e08520c8c1910136) (ReplayFast.packedGroup 6 0x2c6c1aa85b101fa08cc11b8aed0aea33a465f8c3f1a5a3a8c0fc8d250aca27142a989ce81fb0db458d835501fa0d2c61f40fd852e2c6c1aa834b1d46317c692816500620dec13d90c90e4a0fac58d836106aa0a0c1408fd9030a2ae457a863915f603f464f416584f616c458d8355042e05941a58d2c82cb00cc067805921921c940b283e10c2e094c1a58d1680630db458d836106aa09ec14082171a5635146258b0d1df62bb42d88059078600540188c6b1a9634fc39280cf07c2059430b82ef04a6347a58dc28105822c6c1ba8d1296370a041b68b0f858230e2586c2b91a252c1e016801b21452bee0638f0895eb32547908c9295732bd41608c888c730dec1b08355042e18e455c8aed090634a257ac135058232a46878fcd1a1918e632986390e352ae66328f2118cd0db61aa8ab886c30d541b0836d06de2ba655c8c4a86c30d54574804306c22bb46958379187d2bb60278efa86c30ff451b836106f23102574c3fd0b6a0d541418ae9158e0f3c11e8571224a0fd45768f9095df15c403383f901962bb6116800495d30d546958379157230fa563c055158d2b96193833883df07bc70a8e2b03da364a0f7cae503ea07bc6bf4ae59c1207e46c14adf8596061416244d189a202ec065494b929612e44bc4ac98bb6463a563c339064e0f3a560c0e901052ae60748080893b00640168338817b10a422d843e817702f405d80950122127229ec1e50a792a9e20b85b4953b02540498578952715540e48e9b1e652a364f589770dfa171471a46fb8df627aa543c553142128a62fb81558aaa28a2017c02f02aa0b1a51bcc4b146e3512533c37506f20da46938a671a6129361b18cc094870edc2b94a3786c634da4edc1b713ed24e61b18d329217242c6478c8d01b2202a44ec89d1509245606c80d719fd242e64985b3190d242666285b3197123de1ec840091cb2ecc0e4899c9163175c78a914c913b36f454b466192aa2aac0e389e088f3302c3308a3688733c3c4d04397846e0742155c519051b172c1474275922a24e40e48a14827b227422a828d026604f409f827508ea11ec1cb8ca9190232cc61782c1057a0aac1898f9b01d23294040863d073a14021cbc28d113a09d423a847b027e04f4085843908f20e5c31e47fb838e276a1cbc0e7010201e40d383970582344c62d839d07161aae68686ab1a1518f65d2899503922a2223cc0e7010223dc4584439851a227413a847508f604fc09e810b18720b044728b8c886305448a14275827e04f4099810b0872293423c899d15222ecc0e4810f0ff618f40d1827508620c344588c3f1862074402a81d303724362458ce971f3a012465f463d9162058a13ac2fd15222ecc4ce81c911ee30e46188309061a30f413a81591ed630b477e8c3484eb30dc1228a91176626740e48c3103a2085c61280d1013209d431e48f780f23e746298ccb073a0e2c66286ab19811fee1608c8919521fec61c4439821623941cb82c1087232a461c899d15222ecc7ce8b36872f23941608d131a1232a461c81a5072d23960d388af116301e461744319a2634246548c3903460e5a146c911118a0a3447b427f84fe47b2146c90b1486227422a8439086211b448488b10ed62394146890c91cb15744724a318afe28c2538c1a709f51456106905e851b140c2e985e70a2a1ca414686f50a31299e02a8efa94cb0dcc1bb8d26828b15ec0a24a638aea33a466a8d251a4634b42b2852b183925d62eb897488d742c423581cb14b32ecc7008c0494a711c45294a5796e238045a84a5388ee2e92527c0491df5293623781111561292e46881cb1249247623684751239290e0859028948324842da48e588423d7c8298f2c913b2394520889c91cb23945ca4a4194822a7408889109483155451fc4751215227644e899108ea26a251ec92902222afa51dc5990ff123965c7855513210cce01f8332899b239426645e18bc246ba51ac181226528ce0e381cc9463072c0e14a298392070a2cfc59f1aa524861fd8920944f0fec1f98572943700cc225403b85fe091401d42d78ba215fc16b4a17895e44aa508d15d08e21bea4eac41b0795238e2c6857291672f84494845d1771000e1f28002911b033c039435187d60d42436c9c712ba072c4a24867838a071c55c486590ca29740e289f290cb07240e389d490bf00dc42f4861806e01c20a0d119028204d46f3485f83ee01ba427c37d0695210e019807084e309c44718d549083022c0448da2905b03ac7f04823808e074a3fdc0e702fa06aa3f8c1bb04ba0792022c045022d1e961f8832906a50e1e07883868b8304443d241c38fe217040e147f19c5a179a3f2c0d71cca01ca3d7c3d70801138e23084e28f17426476c45698f1615a44594791943628f423788b88f1711ec23a8a12863b142418e473b9c8e16442b9468d8a0a1be438687af0a2d191602a88348bc70844103801088c705ec04880ef1e25112e02c86448817037c13984010d961a321a0c3df063e0d02199c31906b210e41994271827604d46d641018b1e16da061c58f0ae902ce061827101661dac425847b00c601848898481120d030e080806500c60b047b782e7057902ce138878b0e76102c138844b02361dc43c58463051212042f18297018602fc059806703560aec4118843099a430408587b0881709c4225878b0e76))))) (q (q (q (ReplayFast.packedGroup 6 0x3e6c44e8d0f1e5a18e465d40f7905a01e41ca83d2809700641408b0e80330a041608018806333c42d98cec80330064119808f0062008c13d82810096056c44e8ce71ee632240a1815d0836135c09880371a1a036407b8d0f09f218f484183d90ead057626b8131006e0f542098d0d01b218f407b8d0e829724e46a040f780b2135c2798d1107b63ec4688817701ee022c32886f10f920a6c1258249049a12446858d071a2a0fe46ce404b82960064011827b0502012c654889d027605740b285011e5a13ec3b18fa682cb008c00c804b050232a444e80310296135c1c68d0d0cda04ec06a840710c1052e00c803100460a04025889d028718e404cc4811a1d006614081b10296036400c8237029603641fe8019006206fc11e80370502085c16081b1013218ec359862f00e607e40f68d1319a216bc0b281bb0286345428f855d1a160f744d2834508d226c20a5c019006200dc1408217058206c468680cf0b66344c0fc906d1119041e224813c80330a0400c85b3020e0b04686410786aa0a041bb82c1136100c60f281e7020e0ff40a581e5050206c408383fd03ca079c84e803100460a0c13d8281042e0f4c06c8f590e3618fc1608607113a1b2c098840119120f547d1410782fa041a11bc2171eb105f60f381e5003216cc0a5410783ca079c1188b07213a00c4141827b02fa31942d985b118d615d411b8c6307d20f0420b810702f6060424d41078e4a3e2c29d8106846f16c463682310aea16cc6358c57213a09ec2b282370e4a318429d8521212221fc0838411015908de636817b02fe0604627849b0c1a317463485ff09162ff20bec281004600c40f3817d042e1cda0bec2c120e62274686813f0262343c0be8c8883630b0462d41ad8582342207ec4010d8a1af41d7403184f60a0401880d5019e32947a08c50806300c40d680fd06aa06c411b8cbf198a2bb452641b186aa052c6628363079e3a8c660414b86aa2b1c1e940fd8062008c13d8281042e03f46628caf1e82052c7ac8c6481fb06b40118281042e079481a80fd1956317c0a5873681fb0a0407e805503a606dc00f823100460a040a58281042e057c39b8c5718aa0c6c363862f0cde01dc0fa8c6b18b616bc78b82b918da318414b81b0863719cc2008c6907aa061c05641e7850240d20d6c1ad03cb0a0411b9034835b00c419583d2829704ec839889c81fb0b0465440c7883637aa018c0310b6616c4063851f0a76105c1f58eab1d4600b400d81d3197e03f411983d081fb333411e8cb7049a0f14661831b0d7d031e2d980190b6209ec063909103ce332c666802d082e3f7c660852101f9031e01885b3003216c413d8281018e3d041188b07082e3f7c0838d2b161a352c6708cf11a6e0a5c18c83e5036214ac39e410787c203f65c089890aaa2de2063cccb199a32d429181f5082e2622056c2831f1e3e44047909e806316cc00c8281042e105c1e4836d0462332c62980330e3618ec317803080470a0416080fd003a008c0638f8f015a03642068d0c815b007401180c71f1e02b408280fd1a9e32ec01b82830502085c083852d02bd041e015801707aa056c0d58c5b09ae104c04c8d0d0c7e1b2c202835506de0ce468440c781fa353c65d8037015a040c644801d004600a413d8217018e041c09a8ca91b3a056c1598d0718b60794067809919a218ec0f6829d0cde31da083c0c7015a040c0828c9d1a9e32ec07e801d004600a413d81071b3a0426052815e820f32241598d0703ca33440f681ad0cad02b600e8023050609ec0a58107021214dc07e8281058222746a78cbb0872343c1c68d0d01b203d40158017005209ec4728339015a34248498d128a6f03f414082c1113a04c46448107820e0584296c23305950e3614082c10b66006468981f9071a04c409d8c89195205f60be8f1c871b228444c8513071a34220a1c9f70a6e16d2056c3d504d616bc2af890b015a18ac4308f7d13c60d8c66a85371a4502b62af851f0a8a0f5432886bb0a5a202c05683f1079502b628f8143052e047c056817702ea162c3a389a506c61c724d2cb7d131a0724540480b8a3e34b4671880b0a6e34e2296cf0d0ca207b47f390f90a5a34841618cf29217147c64c8c8d1216278c29b862b190a3c340f690f891cb03f401b83d506aa3e04038489d858231d221cc01d00460a0c13d8281087222740a5c14b0195227620884131bd510e622a801d004610e428084f921060fcc34f463d81b23f5221cc439029606aa31cc083027910e66a78439010640d207ec01705060a0407e40838c72020c22b84611521020e31c80830c7918e631c863d08b630140e489be8c73115c23088e4887304f444e8c7318f631c427284388c2f342c2268d108a7b0fe41a944cf97c215544d243e187c2148c2928d3887c3338c2908cd68723116c5ae4361857230e207ece97161d020e22d8ab0806301cc0fc903480330a0c1aa8361163600640188d451a4e34c41b48083188900c658d8019006234ac691836506d234a44168c3e806300641c8841b06aa11fc07e803086db08f458386d282cb4254848823c81fb0d546f58d3306d2311a018cc4b1a6e0d9c6a4401996360d5413d8281006216c407e82b91a123bec26780190a7900c601890c906da2c6c1b08355050609ec2da8c451a4e299c576823d15de0f3a07ec03106da) (q (ReplayFast.packedGroup 6 0x10bc777424b87b2092a293c08f1f19142e067884289ff0a0411c44ed810e2102273c57b09fd13063bd865889630fcc3ce433b8baa0cea111c5db0445123e2bd90ba88fb15fc6b2442fa20a1f7a1d3c50b074d0f5626b91ca872b15ec30e434b8992460a19ec5610009098e2a9912683d32d645b784b516cd078e751834b079d045624b847c81ff0614834406984c607a2007c069001e151456187d90fba1c44431406980d22abc5628def022a2b0c56285d1001e15140348aaf14de03fc467400f958601a45578a9b08c2078c56284b5001d078e0f18069155e04545378ac3067a2a6c23085d51d7212a48978a61202a25d2007cac3067a01a455790e10e621bbc0078a8e869b3dd411f433d822a29bc0348aaf0326233a14cc389069904560348aaf022a12a454d84ab205a2a9208ac115153507fe2ca8d52822b21fc08a82cf15860b8c2878ac4822b01a408a8f7b002104560c7887f03c601a45578ac3017b3cd4058403f8852175423684a70bd212c439487270e621b3c36c86ef017a3adc229842f09ce00fc0b4812f022a03743268f6083fb0b3c19041e380d22abc2538a8e81ff064c23d80ff032611ec81886490e62160437785bb07fa13b20e0d05b208506be21590af14aa123a08fc3ef072903fe13590d480d301a483b8483158606bc56281c1084201a43ec87dd023e3d7c2da8f6708aa160407f8a9b03c62a9425b864883c713f407680cb07ea12620e0cac50a8a2b0c0e086f90e5e438422a811e8383157455e8ab712b610846a889e5023e0e4c89141af9586047c54d85d508aa108403490e9157a06bc2a2839312b62adc2f287290dea354489189e4835f01a421087d90fba3d9c8ad902e823f01a483b40ff80d2067c7aa4069883601a2035c2f70c1901a6034887f153501a64468ac3106e16d42a2885f0e4e1b64740872f0cea1ca42dc826b0952256c0358899098213148458aa5158a2a6c21685d11dd2114422983e500d101ae4ad888d158620dc2da854510be1c9c36c8e810e5e19d439485b904d612a41ea84bd09862a6c8458aa5158a17542168ee908a2114c034c17504a615143eb87db00d62af4293852b067a1c840ff81fd01fe0a6401b81af0c8618640348653023d01ae0ba82530a8a1f5c3ed851f0aba162453f8ab70e2a1a84337864b00d608040ff81c1053a078a44cc8370b721f643ee8f8f01362ada446cac3106e16d42a2885f0e661a9c2dc84a90fb21f746148ac5098a130c7648f8f14de27944ad90df059e183241bcac30952160444684551132223422a8ac3095212fc2ca8aa515362af45478837094a217c39486cf0dbe3adc6b0832b0752275244cc6491589223654d87dd0fb214043c885450302160456184a9151e116c6148ac5034a24d243fcac308d2233a286c0e50a192186050850c90bf356454d48238672013c1e7474782da05ac3a3480b8902108424147c9972e11d4489450b8f92119428547c98f9211a423a8b4a8f9323ac22d88ec8f2329042de476f80a60ce23abc5d71e750c46171831122650a360e4871f0bf21be434c828c8e7b15fc0e586f50d220a3614685168e4b1184058471d9d920c4a382c02d1d591b1e234881e8d7f0634304815f07f6054426a45a78986169c305431186220c3c490860c8d77163c6a946af83ee3fa211bc24f03da08da0f2c1e507b21aba250c0511e79122e0a384a90916128446346739f3e1d44162466d931e15545bf46578f0e304231ec4c1230518e631c863d1af207b46fe463d83ee07ac6bb46399bf635d40f88df880ff011c03f46058e0a145a2ffc57b2141162e2c690168acb0a042de45398b263f0a29bc58d22a114b64e0852d0baa175c57382f10c1914b629689c087830c9c1e0452d8baa174c2ca8bc68a431dbc290847508f62e32166c91d0599148e04a83f3210114863b78bd50ede11bc5ca41319bca37040988d8e88ef11dc48f890308ae244223ec1871dc904ce48381331b5e04fc6b64133827204cc6ab447788ee47d447d447788da37a2225c6db0ae90ace140830e8283365415941278282049a224c2271f6a0a3a21cc55d0e85104616a90de880f0cac8cb4401851217043948e7e87ff063426943e9841a15e21f0d0e7217e2eaa1e2c3db02f21bc21cac26721090e3604780a310ed077e14e81de804700e401141e586c60792011c36f00450e1e0248e9686db06dc4114353873a09320bec32502f909ce0788272868b18247d0431b81723aaa17fc1f10c090a6e1eb83fe84e7096c791424d81d60202125c3571f89092614e8c76847b035c42f423781b2112a119c241043209ca0f3c16b048a1bc20f2c0d900e506ee10c8fb282fb0dfc1a6416588fa11dc47d414388ea11ec5d241279c0635ec09c8dd4815b30dc17f8c3c809715a43c8402381b23e0c3d7401985020064587804b0502008c15c8ca9015a05946e640ad8502008c15c804b1952049c644814318ea018409e8449088e342c68881810159008e14082c1009632a40118d0f02cb3a54416807907a5008e0a18c75009632a40308023027a3dcc0258ca919120acc224844702fe342c68880ad87ee02b2083ccc7190633040838c728287008c02240f780920f4a025c04b00320a0407b8b0e8097063c01182830502012c022814282bb3a4c00d838682b70fe44fb8539005a0d4a0a1c2c10102) (ReplayFast.packedGroup 6 0x4c60e48503051245f4768412f800242dc20d84c51f1e16e42c788611269049e05289ef02c20ea473d4117890641da089c57f0af62822087c41b014a1a7c00c8e47021b425c78d4101850e03940af40bf820202fc2da40c18aaa151c4c440bf800218347e4860a817b1514217401f8bda007c2f78b870be2412c5b740b390463af2030c45b16c9007e2f780bd170a12340608061097e12a42f780bd170a02cc08580bf003d03068168060817f063c3d840bd817a37ac05e847f184502f6030858f00e102ce2fa85ef0be6003c35b8b8480e312fc30540618be22d3405980bd0d4a018413585b907fa01c45b385f50b7e2db42368ebb0952182a05ec0bd0a8a17c42df872b0bce2db2030c5f10bde2dac0308b1306020b3c80540bd8be217bc5b580b300e22d9c0308b130bea16fc2f981010b6a09ac1fe8b6d16b211847f98ebb0d4e12a489c8300816717c42f7858f16d501c62f885ef16d602bc03884c30b4502be17985a50c1901c62f88b6d000217c40308b130bde2dac41085bf0b1e402c30582cf05ea032c7fd856b10bd018e04e884280c317bc2f882e32266018425f900b16d501862f880610bde403c5b5406185c6402c00080612266132426384a905c640ec2fa85ef0b7e2dcc5c28da920063ae2030c0010a8a44cc26484c705c640ec2f78061170a3b2408040618002151489984c9098e12a4171903b1d920c4c0c78101003f17d42f78b7316c236a405e401d80020294885827b050641740b088e1081a1a7c1db83f30009004e18c80c08003444c009875b000202cc22f80bf0579004e00f882700e2007c40d84750002120c00981a70165004e0318061003a004c26e4071803e1d8a032c1eb1865007e059800100ca018c0308421003e0a042b285452206444c0f782bd056e069c6ae82cf05ce18e425480af00e1007e009801f017e0af40e7877d197502fe00080bf00ca00743c940af80ca018c0308271015e32140f88c2a815f04d40978c2680e31dc4227877680cf3c3431582fe80bb12a432440018582043c3b38001021e1d7202bc4a5035d0006087800103ba045c059810d0226042c1aa806500c6135c09384550ee21dac2ea80b108521ccc3538057095204cc11b805d0922376202ec0710c62199c3a9806700c6017405783e30332378c0988302846f035406b90d480bb01c4318862f0cce01741a383028267019c03180611ada11346c6405788aa02c439986a70e4e1b642ea875309ae0194030845108a6015c181830102d2036c0cc86650cc618bc32a80710e5a30ec6c1906b0d820c8c30a40578ea6135c032806300c2015c167817502620abc6c184910ec213cc27882d11bfe389406a83d90c9d049e26b83550ee2049c3b5413180ca018c167829d055e1d82093c06300c2175422d80b11bce364439986a7024e05a406a85fb0331049e032806300c24354181826b059e130208bc01d0026045c63a410f83ba019c0318061003a004c0878117026621746b384f3024e1f8442581111b5e36fc2268dc4824f004c00e81170262049c0888c74824f01840318013003a045c42e818f00ca049a098c06300c2004c00e81170266115473e87290d2239043e1811b1911043e000835503ba02fc033806500c6018400e801310761f0408b87550266217422a818f1e3a04c44158e7f0e521ccc34886a706060b3c15787ed217241ac08d82d3021e378c6b68dd907b208da093c7b90f860abc73f82cf204900063df852b104e1d8c2c3810b000201940318061024e115440f85d521820a2415a87ea8a57209c00081dd031e1d8c3a687eb0f7e1b1c73e87330d4e41ac18281bf04d614aa3a6c06300ca0abc167800123e2207a2c3c06300c221743b1452b80ca01843a641ef80ca018430d41dd90020774407855d22060b04032806103de1e0a0eec2c100ce01940ee91030b0e384c704852b1c2d161e3dd878283bb204c03182c100ca161c16782af03ba1fa22c3c58111ca1fa42c3910910261cd440b45878a3e161a472c81303bb0b0403287831b7607742d79103220d15b60d1856c8aa3014c8cc431185c640ec18845498a9215446098557170115462a8854b16f915264c689c70a92272a330c5450ac911e644080e286373a4c18d43cd88f2198218dc0431d460c6c1e648e18122388241bd063106e2a821c0cdeb1a910c6e024838100fa0c941c0831a91b33d1420148d7810e02346d246438baa190a23bc52108ed233e30684d49133116c23689a0911b14040c084f890ff183c27d811f09f1218e1f483f5202d013602681d290bf109c2dc4843841a08ea049c0931ad1210606b81fb1cca3fba375c50303921baa41bcab3096e2a5a3efca6d180d1f7625784ab16c91f6e73e8e8320411f668ee895f038e07244f447d787f616e222ec7d708ba238422d88d888bb117423a8af08faf235c56b846915c51e7630689210c1d1dee04582411e311cc64b3896f08da2592302c57f04da071c3024721814a3efa2d4c2f70b511bae2a585188cb3196439446b58aba10ba274c5d30a9e179a0c9c6eb0d46064c76f86b509d10f061fa83c08e230c0c79f8f328ddf1bbc2aa855916291bbe4b889788d43015478b46598d9e0a7a329ce81211119365d2857b1751192e20d85bc8c87175c2e88af28c3b1e1c5ff411f81de047a0efc24f03bd18660c08fd6885f))) (q (q (ReplayFast.packedGroup 6 0x15142b287430b32047c864861f1ef6067424842298aaa154c4bf866d054a149c02e85530aaa258c2a282290fb6160400c85b68453154c00f82d104522c5c21485050d81149e152811f099f017415e42a580ba026c1528ad3140e261c53d861520d505a60b486ee81631b5c3218aeb161227cc56e8b05159602c42be87271e723a042678afc854b026c02e86430ab21c5c45040bda19202f20eac7db0b02149c28d4169a0621c9c7408d8b0fb60f9c16a87330d4e1a6c394869112ae1e548a682a521d638c4180816903a91d7602e89690ab22b4a3a6c4a515ed1c5e2ac85530eba1c5c4ab89970512430a38bc05d12c6154c4b443d587aa1f4c2528a2a85ef02841e7419585ee06521a2c8990689112e84a844a8cbb19744cf461f859e0c1c79786d0823f371c86485450e86159408f82b285cb107c172461385f2184a27dc4fb147e2e3a300c601172211a447f42cd82160b32300c47508b62432267c5d122be192c20d858104d6180430f90d48883160430640bf8b1e02fa1f8c46d17210b363a68320856b246c23688fc80bb0ad4864854501820b34210805d05e244bc80584d9125a131425f850d0195017615a83f10eee133c15a82cd0926017406084210a8a1104210876109f90fc615a80c1059a108402e85470aaa228c1f88441833e069486485450b6a16f426e80190e2d0fc62aa8547084214044cc845507e211044ac472384d6192a267c4690ef9098e59e854f12f1017602e82cd056a030421090c90a8a098c6ae81a70d7e1c8c11b405d859a0ad4864826300ba06a4871405d8926160406084210eb6115402e8d5c8927124c26747779142153c49142cd856a07be16687830eee1df42a788a112ae26e40f789968f07151c2aa83f11332256422088a28efb268c2a78bd88eef2f646008ab5124607bc5d746398fbe2faa267c9c90a9e3052131c54504c616d2249c5470aaa27321f8c547099d0b36166854f0a8e050c4504263856a105c060c2630182098c31c898685cb103406542b5856a1514172841b0eed0b9615a854505ba450c3be82e5002205341f842e5a19215143a18f7b05ca124a3bec5650ad600423bbd14320be0b742b2856b13650b96172819d1ef50fc6864854507e216340ee85b68ec312a481e456b8b1a16d2293c26b0b6d0d164c8846113290ad615a848108ee0b0468742ed85da0bbc06542b58ec21ddc2cb82c1056a0d143ad84f30a8a05040c68f5f0a4e1afa1a2c7610eee16642cb90c9084214e215ac2c10eee16642cb8761084243242a282b1056a06247ec812902061df41a2856b0f611df621084fd21921514191864a8eef25cc3b047718996134c0c3849e8ed70fb42da414182820b1a026c239009a08ea1c8c75d0ed615541c8476b9302116c4bf47678826032a3b0c2c1074e26c2336c66d0ab21d823b1c01901891d862a989c88a1b1434325475d8ab2154c23889968eb743242a2841b20ee15ac82447558ba2128c2578eba845308a453547538ea6230c2348a848ea7116c23a88c48a271f2423dc45b08d22412168cb2b0aa62c420b3c16717ae11ec489416788c2059a0a4c2d10291110621481110baa02c439486cf0882144c890474da0361ec2396d0e307f6354a01fc4b5007d1c7615b8d95058d13ee234845b11f9073e79b8431135d05260a484fb098a073a383c4a722891b5e2f685ef18311b1e25a84610c91015620d910b0d3e448c02a8ae48d6f469c503439187222d42030c06116ad1a362bd868c8d4b07a425784b716b5199e2578fec8a831fc42a045a1834e0c4a0e0c1a72166070453843f18b4243dc1f88572833306642b94665830e0b1a331c2851da91916138856a825f130c09746398a9e2de2318c58f0b690a0e14181488c5f1bcc38389ec8b47168c3054615838a071c53d4613898a183a2fdc5fb129917d68a690b9037e042c2fa45fb839624da2fad05d0dae442a275c613001d06be7938a7c830b061482241a9898a06bc0d4848c835f0a14275409381260b8c0d785f30502402c00845f385c640ec1898ef7033a123430641af85c640ec0d3831304fa120c0d744eb83ba123427541ef9b62189c39241af94e2052426281ee81270e9c04941178baa3cea049c11716a22d540498a730c5a06bc567916920d627fc087c1bf0032442a049c11716a2207408740018002024a2d2c00111c10c4600083108b47000443f458780021e7208fc001023d03fe00080fe838300040e0456b80021e42291c0010a4514e6000902e8a57000438e44dd800214e21c6c00107191346000864484e70004139427f800209fa017c001005d131e00084d08927000451d42eb80020baa248c0010ff11236000893488e7000443b4463800220d222fc00108e51146000849281f7000407d44098002102218ac0010629103e0008f90869700048344347800241d2191c0011b390bfe0008f8e85a700047f842d18002408a157c00120550a0e0008ffa84e30004779423780023f1a0f7c0011f2d07760008ec88197000406541cf8002103a08bc11708fe37ac3168dcd035f0bc489783212219045e08b90c9021f00040d7810f004a18b426c892d2016030c06582c31d8d06be00084bf0696124a08bcb7d022e23bc8a28a7a822f129408b8b68829300040a441999d46150a099c001014a417489189ef08c6058208bc4bf022d) (ReplayFast.packedGroup 6 0x28e44f88a21051628aa377c20701951ba615e82b289a7285c26990da87d30ef41f44683841a4044431906708bd1966894903f0b021a0a21cc58d0871190e19786428ca7416432986f28b8f196487045bf85e2402a0ccc8530fe20662145c503051506ce0d985bf0b8e353219fc5df067d158e25285628c230d7469445f385c6081c7bd8a3505a6166c308900c866342cc19885f28dcf311c68081f7198d1b5e80685810d191b1e50b91550ea91b064a0854712851abe4a389c91462257a352d0b105ae1ba2187c2bd061d1a6e2af8d128d13099c189467583ba117c187428385061142269c581100d132e2698f570fad07a62658e5b1ca639646c8836303d115f61c9857c8cdb034c46c4669830e032a332ca710732357232bd0952321190e23886688c7b151423c46398b1a1574778462f80f23e6c11d42db89020b6a308c3ef07da18420ccc58f0d6a066230fc3b70195187631781cc8c3315742dd46158b72105c2af4457868a26fc4d48457133905fe0bf860e8c070b941e5460189ba15d22ffc5d50ba62f621d0c5030a6106862f683a1034117d62c09128831304b44418189058d17ce31e80ca8bc30b1456f82fa8afb0e3c28043bf82a20efc24f40c9819244022abc5030a5e402428b454994ae294c52c45418bda45d2270cf5117ed137e4948bb908de3022255c7870cae18742558be8897f10ac25d44bd8aae229a015c02b067112e64a28557148911e62c688e30a82214a001c1ed000511964a2893f12761b1c4a3406f84ee1a2403741e98d4a07a43ee8b7688bb11e40e64437a0ee106c4ea888d1e15038e37a870913d6467c071442d883621ca093c29f0cd2042c09344018a0a25dc25f81cc8723141c2c185e085e70bcc8df84a517d50c7618e847108ca2a1218eca7508b629ca145c42d22f9046e145846702350a2e08d845d0bae02c42f387290d220a2c2f7811b063a15f43ab8391086e42e43a94391823602c4145831d07221d4c2eb85e70e521a44733889a8723046c2eb828b08d211d450784fb05eb04744c8428b82361d4c058828b0bae15242f3428b8516046e058811b080225b456688df05ea27d425e800e85eb046c20088df001e2b848a2811107220bd426f8151014a220c0cf815e8803046c05885d70bca1ca434884e1114a100425c88b689c3100405885d70bca1ca4348811b001e39042ff8e671335100608d800f080202c42fa44b99cce003a200c11b167e046c4be80b10bae17943948691001e0b460e4914c8237046c16888950162237420088bc85a30b4408d80b1097112f62f587330d4e1cbc33a826d1e960714100813b1c1512e625c85eb0e521cbc39986f50d2219d435384bd10ca07344f98a5d04da3d2c14a813b040112f64b489331462252225cc96114a2100456542d1823602c425c8a5d0c022b746e6914505a2054481680a5025e12f47d7815e897317ac39487090dea15ec28284e1097e27aa200c5050af6072427040bd83e202f2111d12308c61a7a08dc4b908022a2c05885d70bca1c9c36c8a990faa232c214811b08a612a40028d6f1546088c7618abb155618b422844018162175c2f287290d22100485c914d097217bc15f85f504ea180c2f98dce8c07344c6878275090610ec1c981ac8beb175c2f285498e521a4439986a70be912e605885d70a92026a200c0b10bae179439486f50d22100425c897913f6399c53544b9839a12e44a581c713ad10062eb86030802239a301c0b10a93179439487090a9110062008b2a8c032b7452e88dd0e0e2bf20f2c31903c917fe45b8e41143117ce2be917b1c8222d22c2c4871a1d15262bd832d0a0a1bec25fc1bf065608aa200cb1f080229aa19fc5070b0a0cfc29742ef85de1992097c4bf025d030606085488b8703bc30c455981262dfa2a9c08911ad149e2538dec8a3717b43c5448b8752122a0f2c36303c9143601b86ae83cf17bc2ff40db81b6079a0ddc241037500be81d802e84a31804459400384a2000a115cf4f045627ba26fc0b1001e1fdc2eb8ee6898728442e184ba80c301842328471172d0d1e22a850108ed0bd657084a515f10bce8df8ba4850f0bd41798346824f0cac0934229850e11b42308ad6817b090c3f240b1817a02c420b801922ed07be6af863882a7054c24f40b1816202f40f7842104510b463a68adc84530b442a2822885a343242a28d5d0352131426181dd0b750ad659a84a7163d06a630481a8850f236c23a8ada81630b4424982d1017a01742a281ef0842137c13180b108aa0ad427c8777095211d41438a15231a265a058c09b054a02c226fc1ef017a108402e8d5d1d9a12a422a82bd0f9a410a0f7c2d103dd0ad62a38555133211d4451426384c6151c2aa897a8287050c15a439195fe129c57042d1a1921514217801100ba02f415e8421219215148af8f5b1ece165c29c82d1018a0bec19084d485a3410c142845e854b39f439986a70fb6454c28d428780ba1b9c56e4229a2be1674325841b1d9e0a1c7aa890f0a19075614085f2817b02f406041a18e723a046c582d509be3b820b4c113140e15f45bd411f8ba2180a05ec0bd072201743218545054a08a40b48b7f16ba2b4c08f8b150bd21ccc35381d4823f43242a287430aca047c2c085990c3e1b1c7bd8b71034212420b4c66d054a08a4168851f0eba15640b442d18cda)) (q (ReplayFast.packedGroup 6 0x307c14080c5110a0af451e8dc70cd6063c0d18c0909be109c11b902d17f1097e0b1822f05c20b7c442900d0812157a117c163018a1ba20c2c2070475058e55f825f1492221460982930d2a1a041c8822f115e025c04f847d02c6080c0c286008527304c062914f1615097e1498011149203145858885157e2ee4609857f04be307c2f68ea51251097e188900b0186097c18380c8852730242538bb8818b417c16e9095018908be2c9810b157e304c0c88bb90422412c5858bf9051210ac25282930d2e1b5421f844308aa0cbc76684151701058e55f85a104d6069c0b1905d012e29245dc8c130afe0644117867f1d9628f414a4391804a304a1a0c5ed0c490c1629a8265211d0a8e02e809b0575023e11b808f0d7d09ce108801084df09cc1fd84fc8423417c13782112192450c16e814d076e0a4629581a3019509be864914305ba05342b9859109ba077477b40c583b20312123c1d119960816436820510ce2edc4f34205938e219c522416d87ce091c0b6826f0c9d080625b813283b712d409941938bba0a8c2fe87188247129c088846f03261a443678122826704cc53a412385221734091413382662d720ecc6570e3904ce29f809316ca2b245af850302662d842c1857b130207242a585170c3a11742ab86f30dfa080c1a086ff0d4e19dc34c86b10d720e4429886790c6a2b440ed81d920be0814588826d0c0a0a5410083050276142a099c09316ca14fc5af8b630a8e0b5c500820d1592179c39486910dea260454986eb05a2042c1958ad109b604ca29fc09316ca2d7429f85810b1a2d845b185d101621cd42f382cf0e521c2483089ec8ae3017416b453f8a7e26045b08a7516ba024c282857b03922d945b18551816237d229fc98116c62d7429f9017140114fe2aa8a3114e912162f38f330ba62e0a0dac24303d606d2082c63f0d961212022c16302be041402244eb838613aa288c09b02350bee17d85fa88e7017402941ef88e607bc5ef450f8162386a270cae3094e2c020a2c57b028a421c38f832b037e1c3411544d5845a1352269c41b0c9616e42a286d6898302c42f342318aea08c40e844bb8e521c9c36f8e8109a5124e299907e890b0d5c47b447383de1382015c01700550f961f383e51ca9118e52588b888c3021c50d445980ba1cd2225c5710b5510f62ae853e838311540e08476884f1ed476e829e869b10241a6440f85ca0f3a1dfc5d50ba62f420dbc1b708950eee2ac84af16d10e3623183ce869b13742da43378656437219ac9bf094e267217dc1c9038e276215fc1c90ff50ac61588995094a26b2158c4a30a210a9605080f28313062444881c911550a2e89a8a8085072ac42538a9084c72c942538b38842710a422c84ba83c73a8c0f183d083d32ac46de8a90837b0bc480841a18c021374108861f0ae506260e591b881e303c43b3412d884e26f2080c3b705d902ce1df80b281ef010c07b807c81d703ac1e9402785f20b9200ac015004e0ce447c40c98b1e425c805860b031a0b92062c2dd0561014e04d811b00a602be0528019108501a6052834c80a7026c08d804b082e014c2a284790181014e04d811b0096106c20b840d083e014c15f865f082e106c2c24053850e402a025c09b0236012c2a285470aaa014c3ad856b12b21154360916912d5014e04d811b0096151431890c900a6214c2c684790bc61e3c2dd8337018a0bec3524053813615542a38545087a124c360826312d615fc0d082a48097026c08d804b216e0ae40e89035161a21c402981890bc232243f88cd100d2341c14e88651292072c499406981920bec116853880a721c485b90970c5a0a0c49680c3081e120c1c98eea8097026c08d82b900d207a42af804b11c60edc2c6878f10a6084c2f187f1015e43248258101071a11cc24383d30aa2014c3388607025a130407685a48203238c0de8081020107a6034809b05721b3442440698136046c05790c9066e07a435281bd20e201a42c6861880d3026c864811b0d4a412c025806883d30eec19a83ca80d3074404d82b908c21c9c16781bd00d23a5c838861b0d5e0a2c2874101890a3a8c0f440afa12e402c7ed80c3015e0b0c08046cd896628c418e428b906e28c414586cc8c0f0ce43b791e28147028c71b40b9814a417405c815e866f028c19b420984124362059c3bd016510668ca91bb15110c2e20c8eea81730414303409b813602e43bb830b21b2442c16181b90942074a3bbc6e90135118679985eb0bce175c23040b98172026a39bc3930732448a33acc470e6e319a05cc0a502be0a047bd82c321b1026e05c809b0021185630a85b68097012c5189050851717b47d6828a862b15d42b985e30c3d040e08191a481732a7405c819d03460af426e8a430ce902e654e877705c21df405c82bd06291df61708a9d08be13745214777861e0b1c142814d153a1374521852a8c231844699409b834e106c7aa809b014a3dec35f900c8137069c82484550136069c7aa822d2166069c15e8a2706291d360168e5e8d4b1d34239465f8d4a197a3b0c20d20cd1186581846115e51d762bf81cb1d0d1d5e20d858d003216e23aac20d0bc11d3610982c48e2f024c383c58f154d17ce27f85f30f8d1b5e2c080e28d070a0420b86d68b2742dc34142f7877a126424f9129030e164c26e82e505ed1bee7ae86828517) (ReplayFast.packedGroup 6 0x4761e6895500ba2784555857f15661744799811d0e52003c33e88530282080c8ea8a68830b0f347934141956201742cf811f95662aac08f80691e09047e02e87d10afe15ec4f0800f0d7610e417b8ab314f22a8479981010c4e190a075c27b0309020602180810ce203aa069c35d1a5500f6069803c822f02c403140bf8392229a038c8cb11a2045c05f88cd0282047c03888d28283045c28880bf119a003c05881ff11a617441318f330e5e1a0c4608a871185045e08b826304f1045e13c8235117e287c0de844f0e22045c254818f118e12bc7aa88c8822f17d411140718b2a003c2bd85ef016201c408b88c480e309c403888c8823f234405f88cd0ba20a540a0855d11820cbc46140bf801e14142bd88d122621ca439387091d0202fc4698583023d06f62a28547037a2332131c8d100a6017479987290bda22ac32d800504c508d6108809a84472894468420b84ca43b2017cf870c8d0016002802e83131f644e48a47038a2aea0a9c205197502860c48222805f05441654005854e0ef40508005005e2c9c11683aa8143125c002402fa05a00bc0a990a50032082c11f82390142081c00082e50b71082e01790a502a640b41058207046a103a105c019214a08ec16280a1046e16e420d840d050e132a017d02d092e0ed40178019045a0b1c165834b0142107c105402fa05a0ee41da8497012a00a400b802f045a0b2c1a582ff0142353c11f420b847608fc1e9820b09a10ad611d815f8586057a159c20705be0b22158c42b09750a560078293816225da141c41d1dd509e646980bf85261d7c05f80270b2a23342c088d10ba609e2013c1950b72009c306427985261d7c05f81950192003c28388d100ba179c39488c50676230420b8282817f0a4c05f85af0a8a09ac13c8d530c1a234445f82cf20a213da05fc293017e2342149c8d100a6232a05fc75f085e23342e9805d0bce1ca439986a7017e0a148718d5305de123205fc8bf0ebe02fc007826b06020b3c30685810b620a0e07188ca84f306543af841b0c2624b406580e501da0f3c48785bf1ca109c626b806880e301c4131c8c7094a230a118c1950c1a0be43014141837a046c00788cb01620b042bd85050ebe10bc4698f330e521c243938e81023e16040a082cf089e12a419e8e570eda0b0c2458df6823f419408f41bd837a163411885b6837b0b0444988cb0aaa38542c5818882ab14dc23c41278856049a080cba51756014c5d5806900ba04045d485ef0c9a098a080cbab04e22c740aa8a1300ba20bc0de820d20222eb41678f3308b21ccc2c086a70aee0c04135884301420402138cbab05ba05545098515056609c45d681ff03b109c602e80690c9a3c12131cf3b0baa2e320aac263132a2eac54481551749098e2bf8ba484bf25440e389dc844722d446581c5114107f61fd86090ea107a634380db0d09053e82881e8819f142c0678744814712ac02981ee807b2a5401e4069814601a4087c217025d02ee02e8a3080d301a4051c3e1029e0bca034c22300d207540a880bb044601a4084856d0936028c13c820721b1028e29182710d3d01a6051822304c60a4c03440a38146088c03480a504be0a0c08781fc829f17dc0a741fd8bee070c0fe91ba8507043c2fb81c320a107f62f58e8903f9028e11180690146014c270826307c201a412f904b02a2415c1418c0d0212042c247818f217206fc348910b0d463662051c22300d20a54111806904be028a0a7c41902aa0ac2051d0c9056a081c10582e31cd618b400c814f05ca028c88542e3856a083408785f7038613ac5598a8909ce003a15ac5f71e9e0b2c0df8151038610620fec5f70a3a0cdc2754069866a0ad4179825f00d2442c13582e303fa13da171c143066901a6171801900d10b8e17981510941097e12f82e3066b2ecc2538c0485c7097c14ac26305270a0c1f0815120ae0c84084810b059e063c18186a30d220a540e4833484bf017412f805305e5097e82580b0844704bc1ea41e780ba113a097d04b0021028e0518222824704ec29440c5869600044674063957e097c0918c1f0bda03145a18063149204bc1018c130eba09b44e5412f80c629240918c1f025e30241498bf9095e097c0f385ed182615fc0e582e30e7217e42c086dd0d3215dc14783a915b10b8e2f6857f039617e442a854080c7048c60f812f18120a4c5fc84af03ce03145a18885041a304c4e581c91dae2c2c87882e30b22137417f806285c7405c0f342af8eea12c42bb4293a096079a12fc1e7025e3024251904b17f108be00c90d883cf04bc0088c1d0246307c2f68c091772129c00c8c130a0a43640a282030a8a3cbc0f34123957e04bc6048bb9018a2d0c0918928825f2afc097822f17f104be2f8825f025d06467708e910bf2063c135869920ba3874885412f825e29246098bb90afe064451e816e84bf08bc5fc84a5177108be097904b072104be12f82cf045e04bc808867307ea104c34f412f84be0b3c097860e84bf08bc12f82671772221400c8c130526307c2f682e3205a2fe420d84a5055d0b8e1fd823700c619ca157c0c51686221427e8539031e1644770857b18390a4e304862d055d015600c805484bf03141608d06845f0064795416385c6097a062c22f05c6058c44280c504bf15943a183ef08be1d843a840c584be058c5dc822f05c6)))) (q (q (ReplayFast.packedGroup 6 0x22c10786950d0211f443d40fb85aa02240468d9b1e622402078c18d098d023e0a680f1040e069c17082df05020ad407d809d09fa023c2dc414d8f3e1edc43d80f1038e022404581d1196e0b0c64d40f18fc6081c0d38f7b040e168413581a7010a0224046808701161edc3cf81c5044e112433d85cd0dba0b1c1628321029a095442d80f11df21252103c2070ee5083e733879e840f21a4103885b0fc620f4088846f1b09081e8258207011202340088151056615b48e28ca1045a0fcc263420782a23ac2097c805103201b440440bb817601a42bf820702ce26ec05d8207042e01a42bf8101153e43cc2f8812f1551081e034857f040e053c6ed42078bda01a42bf85711b0208a46ed40bb817611cc51840bb88e601a405d857f1b9e17bc00785bf00a502ee8278053017604020dec1bd052108062438deb1a1d07ae1b68cd083b700642de41bd833a0c4a0d9c0791e8e0112027c339009e08fa072c0e504be2a62072c1c901c9055e6a7907282930c8c2c340e5838a288a062c0e5018a02c410784670be213ec288857b0ea63cec14681490baa11d44c841498ed20e9c23b84551e0a3cec28985d304a2169c2d4814881cb119c23b806d0a2613ec2f78157018b13ec03480b1018a01b423385131e661ca438486f50ba217dc2008024818b13ec23380b1018a10d4252852d12ed03160348455018a029421640c5818a03945078b970ba20bd2072c0c500d211542ea8293065610da062c0b1018a039423485d50bce1ca437a81b30a1103965428a31141d031628880690c26115405880c5065625dc2ea8a85027a2a32062c72113de23e414183b30b4603140de40b7816e1c1c064839301ca21620bfc4c502fe264a0e1c48d0196183412c85b8837b0a1c162419385123b5c16a911103d6064a0dac00f016207320d9ca33023d06966ef810b003a06fc15541a180ba179a0b6c50305a207242a590bc828f03bc47981a1028e05b403841a18aaa047a0a3c09311ea051c47887651e661ca437a869100e20b5c45888ad051e235410685cb15be136c28c82e5145d061625184af22e1051e0a3807082db072408f414791e6051c2b0801f012603bc47a81578af6143a0a3c8f301de28a408fc8a7028e17dc03888a102ae22940588505038606fc050811f1152174479989770e520cac0c2411f828e226c03484a5023d055e44d8147094a412c44f41479136051c44b88a71142014c02e81570bd61ccc35387290dbe1b3c0388a311122049c6f082cd113d055e4538157113605a622d813c82af11540a388a7114201c4029805d1462224416081b30af622941a2904918ea055c8234147828e08d445041479142009445088a50a0a17bc0a280b1114d047e036889e819f00cc067411d8baa2a1a025c11d023e263402580ef00a6017405285d1028e261442c832b12ee262c3ab82c10d35012e0a38985131a24dc20d80ef009615c44a6414789ae25344c68147130a25fc034846d108a17ac08587290d9e1b7c0778a31126e049c05290551305051e02e805301dd04764c6811d00ba026c077411d823a047e049898e823b03bc4c6894d1e661c9c74087290e121bd42e88a31126e0a0408e8985023e262c2bd8400823f1e2417b897f130611b4363411d8836192c26985b90abe16344c54067806e019c0da40ef8ab22df42e880ef0d321ccc79985e908aa1d6c2a440ef94f6047456980ef0d6d047608e8b1502da03bc1088169023d04765a88559028e2b4c002811d16d22df42b1816380ba3cca08ec559000a04720a3c16d01de20940b18147095206f40b48f55033e06940d0416d96a212940b641bd8ab20b540778a07003e11144c3416396e206f40a3c55901de281c8c68986823f156400f82110a1e2df2077cb7d01de2c5414088250ab2047c0588f3316a2051c25481bd16e216846ae82df05c203ea0a3c7271d0215647748563059e0c845b4411f8b1640442af816281df03bc5be809305fa046c106886b0ea903be5be80ef059e0b1c0a381db0bee047a0edc55900ba3c1402a8068837b076c2ac411f8ab201742e885e70e521b7c08f416d800a2da208fc559000a2da48f58132823b08045b440ef80ba156439a81e70b0212a40778b15023a2dc42ac800d0e2104762ac84e3026503be14082dd2286417c8068313040e03bc2d2841316e20c841dd410182da040404d8aaa82032ac40b6811d00ba047c55685d315560844002800f20a22a842f281010d061cba08fcab100ba05b40ff811e820329e40348101216212fa0b6c16d155a06f42c5811c837b2ac405881bd001e29e48568aab00d2130c08041bd8fa204740b68aad0d6a2acc54b85db001e2aac2bd8505156202c479982950aa21ca419581bf030b1c24115416d82da2ac42a7895482db2ac40b6851f030a2ac42b387271d022acc0de800f05b2001441b41bd8a3e061455885670e661a9c5598a69037a1164180858104d618520deca1f0239061655885d30bce1ca437a811d0fa202945558019047e140c02981bf032a14640e6832b001e163c80580c904620be41db82fe823b2ac44f081bd023a2ab40c28aaa837b15fc555416d80a62aaa08ec9e10f961f3c555857f023a296c04d85d714d206f455985ed05aa01a40808ddb0c520d0477a8ee108ea05b20decaab023a14443e88198823b04740a0c2f11ddd) (q (ReplayFast.packedGroup 6 0x16cc2d6802681b70984723844a818b02fc065848d0b6e096430640bf8b361dac7ee406181b602fc02e85eb0342174c2ea8f33018a2f8c31c806081b701742f585bf018902fe0d085d30baa01742f580c5017e3f4c6f586b507e20efa05fc05d0bd63ccc0b340b984ba21e47bd817b017e02e484a40bf8aca12443a140b984ba21e429a82811ef6403442f817b0ecd001e00381e88167001c06d40ab800e0f12054c0070749029e0038342813b001c320409b800e1bc2047c0071d1901fe1fd860907fd007603f801d05f6106c3ab855f03b501fe00e807f0126023c541800f02c61744394829506560bec38485050af608aa047c01d0392012a00ec07f012601740478a8314e60c742e8832d001e106c00e85c7016629da00ec0931506058c39486f500ba0c74539801f021600744ec857f0a3a10ec6e7408f80fe017404d81630e52023c10890348137024c5ab80610222382a03fc09300ba06fc04d807f011e1ca4242407f813606fc049805d00fe1214394809d13b227fc0888798813b28c42bf81ae80ff0064025855f00fe06dc6828ce103e2312a04dc1bf01361d5c0e8409b80ba023c394820e811f1bd40da81cd0f3204445a9408d90a60302045cbf7174626dc5548bff1452451448c4087810e08741108ce4810f32dc10d8cb8810b0fb4334404d85c2188a004c08700120044052804d07520f4405c818f0d3e0ff4004891f010e24ac04280690bde11dc277404d809a080c0458903010e24ac038811f124a3db40e4870b0dee365c6f8840711e50216043892b0af62492026c08b010a23a482f82bd09fe0a046e3804d0476056475a408b810e022a004c08511d2021c00489fd011700944924009810a23a40e881a70011021e04288e90422021a044c57f1aa2018c429858d040612b42dc4087810e021447486fb057a074465d4087924a02fc0384085810a24ac4928005122e17c4044891f0946021c28281450a8a022c20b84bd028d022e891869f078216d2044c087010a001420d80a50dc21a7a043c925004a021617e8085041a07442319034810b08bc45c885300c62494231857f0aea1c4c00289170be216042c7892f0bb2194c0c28edb0a8a1c8c48f4009814a221a003c009011e021c39480070342175402e884714621f12004c08f010e1ca400381a10baa02243d5400781161e0404580870e96026c04282d52042362c04680870e52026c0478e7d0d461a7404e85610012001c05580a70152162438a86550cde07841508447024204dc181408d811e021c394808c810b023c0438729011602143cd808da2621e52042c08f010e1ca42eb85e70a8a022c042842f0f45022e0438729011e022c04685d70bce155443e808f0136021c394808d0bae179c2aa809d0e961a8c81084110b02405c3d9408d8116023c043872909d21e6c04e87ff040e18e43f787250fe5022e04e808f010e1ca4274879b010a0662043c087011302bc04e40878cfa026c04380fb01121ea486b878c811303ec33e809b010e022c044847d21ae1dfa044c08d01121b7c7fa87ad2096027604e808f016204bc0878832825f04bc394819e825f1b7c044808d000a04ba087c70b0e56054204ec08f01360bf408d809d10fa03ec394816281f7022404686df000a03ea04ec09d0f36067c3948709011e026c17e811b011a022c43a850705e211042b7409d811e026c17e81410235026e047810f02aa02c404d81e7203e1fd204dc08f02aa02c4111810f013a026c0a6816303fe222a0aac09d046a043c04781e7044e21f4799854502aa1e6c2748794844f403c04e4223813a0214111809b044e21f4116822903321e6a116c08f013a088c04d87f50bae043c2604229811e0274111809b044e21f43fa85d7021e179c2a2854d0e2d089e04e8223011e026c0878f330a8a02c40aa879b0a9e1e52111c10f013a023c0b181e7044e1f9c0ffc1ff0445079e047810f02c6017404e81e710f9089e0df81c90396023c0878163013a1e8c2f98778840f023c2e88163040d088e898879a841f01740a84207811e179c2748545016211e43cd41e78d7607fc062886f0f35043e04e80050e521c2436f8089011a043c4198235025f215c7fa8838821f022404680fb90a23fd4418409d811e203402987bd101a023c042805d01f6043c40c82d70f4e006439d884320220274176410f8b7e03ee07d880d09ae023c044808d102220cc385870f0e561b9440181631fea04ba07dc10f101a03ec3de410f811e043c40880b1029a20320cfc08f0162054606285ea829b07344408832821f2024047880d00a602ec3d385bf07d2404440c8805059e12bc0f340fb83921e12047c089011a023c33d86dd000a043c42d408f81f61edc0478815010e21ec86b879e81f703ec043808b014a21ec0a8885b029a1b8c38688331112083462b4151814a02140a88ec70212154c276819f076a1bba0a6c089011a043e7fa883c81f705344448869000a216c08787b7010e022c07d888f095e083480882af014a369a0a6c869000a216c25185f1029a1b9439f857b10f503ee07d89f90ff905360448f531099043e3f18869021e216c0478815042e03ec3fe8089011a021c04580110b7e223c3cf8d9b04da07143a740fb8fc621a40a687b700d2023404580fb1112377443d40fb811e20541f4885b01f64064447414d810e) (ReplayFast.packedGroup 6 0x423428080691bd6308c66382251b9e0812026c0550006003465d8d0f08e209d418e40458006120a01fc0030a8a03042b58f9510f21c12018c25500063ee47518351005a238c10a4021801a351462583571a5600ac24e80490719007e04b8003001a007c0f1802100620da4560803e8063000c04b801f03c600840068ac1007e0d8c018821d199616cc662403f986a0874618403d8006106c2d9810e803f025c001800d003e078c010835b012e0f4c01e821d0b6633c201ec5b319950086660821d19d5007e65f821d19d1000e8648002802f053c22b80830392050c5ee4003803e000c00b4009806e0d541c48399072613cc0108d0b1a1a3424688844d01b20c6464480a901ea3dca001c045007e03b41aa876305822c3c0d585af1a2a00f462d8397206a002468783890732342c68680d90006334412b80191d9d0026026800900e2047c0e484fa807b0b041aa803d1a1e0134067403d89ae0d541c48399072613cc1f28d0d007a3422026c139027e32247b88c74808b0c34026403f9f363fac3ac838b073a3d1c03c81611b2a041c05a803f061a0704687403f858206b40d886ab1a1d007e00f803580f2011200fc01700ba15141aa826b003e0b0415e82fd060e00fc6528c31197a05ac02b8089032e075c01a82b7013231ca02bcca50126032201fc0170212017400f82c101420c1c15e80b7007e030c052805701720622061c4551e5a148205cc5d112ae073c4cb4057816e06242e8805704ea3cdc218893c80af018439386d90e521b7c3678951129e24c421480bb0afa199414184a908a6015c08c80c312a500fe02e801f057a018439386d90e521b7c36782c1016e028418382fd01721d4c05281890ba203540e3825f057e10a401f81010afa199414184a908a6015c08c80c313bd03562e880610e4e1b6439486df0d9e0bf454c8a8b085200fc080857d0cca0a0c254845300ae046455180c3856e095c19840b980c21ca436781c9038a13ec052827502220a7c2188a2c814b1cdc82e8cb1188e026409a8c9481430d540048071023e02840e481c50e6e029427d8674803f007c65d80b58032028202ec397110d007e00f805c81333654081401f987232a400f813b0306040c63a405d995230e400f813b0e9231d200bc0171ed2005c07580b51a2602c4061804d834e070404c4017809a03ac05a80171a2602e40584017809a03ac05a82c1057a0c1c02e8cb3002e0adc7c580ef03b1005e16083071a3e0af414b82ad02521d2467080171a9e31fc1278eaf1996312c06a8122809b01343b140eb81d61d8c0ce80eb001200640e88055040a024c6188f010089024e65282bd0126060c09291a481d703ac084c019040903be05a83490a760fbc13782da81d700640e88055206a09f4204830d03ba0d1c2da826f0902331a05ac28501690326049813b0e9231ca05ac0ed01d202d413582c1161e344c0648009023e02dc02e855503f201c446e892714be239a064c2c119522c3c09d801f0e922272061c763017320fc1a64093827604d463781571905007e00f8c888113002408f8f4d00c101560e88152809730c41ba8cbe804b050c05d856880430e641c983891a1634340f28d08803f30e409a8ca8803b0814639400f86de34aa006c00d0042003c077801d0a21003e0778021001a007c28880610e5601a431081130af62dcc288800f00c21ca436786910dea02c40528b53108a0224293402181de0034029800d0042024c012801500960152044c43303490156160820080970034030805d00aa029402582810f8e1cec4438201061206f202aca0d13fe281432c82b11405012e13d8208804b03bc00ec01d028d0086030872900ba03bc05d873d003a01c2006c00d0042450c0258d950049012e010800d05ba00145b68b7504e637ac0ea8f7b16aa2e240c7828b084d0096006802120be08448a182dd105202e415b402196aa03bc54080211416072c2bf800516da007c252828b02dd008602a800516da2dd4251800d1502007c0128a0b002216fc5c484af01de15fc0e5873f21a61b942e685c5084600843334025815e00145b68b7509462c645408829003e2e1404980ef171215ec257873f0dca00941d48191014a0b3c0758623081d00960028b6d1ac204ca006ca8116aa024c5c4800516da02245ba84af00960094006828115aa0a242ee80ef003e10ac09880630b162e14282851b059e0c3a044c0ef009607240068ad5051200940498b890bba00145b6801f16aa10ac09880630b162e1428285cf0de6106c33081cc801b2b541448093171203bc0028b6d16320b540258193039212a42578693001a2dd2012c0ef141600940778a8103962b54144857f01262e240028b6d00963b4c0b686950d1e018c37c86810dba163447184790c7a02241d485b30a2e172486d8f2b16e902de090810909b2163c305900b031a3f4c05b80c9062a027c076815f018504b62388164824327e405bc121125a04247e980b6824342dc0ca8613125a1144065806d0b7e04b205bc58f22be106c795817f038605242808199016e157a084c11b02120af41884109a1c6354c08490b3035104268718109033a354c0d180011cd104261398d5321c60b9c39690a7024209fc0c38108809f1b4c027412184b61a22087c47f07010316306866305d502fe05f84cd018903ee24985b8804f))) (q (q (ReplayFast.packedGroup 6 0xebc11982a50ac208546764029995e000c67f8005064e0f1c3b786d301e631ec66282370276143468d4027802a00341b1836908fe007e0028d411a920fb420d83c30ee216b400283ed001303140138dcc800b0014004805b001a0174014801f00420cac1e183c9083612646f58d331a7a319c1f18369063e0e042d6860b014607bc25580bb00c21c6c39486370dea1aa44f583ae804318441b983671a45007e002841b000a0fac00f802900ba016c0068009004201142d68eab0c160ca424c8deb1a523e4c0f78cdd065e07c432e4045809a0112010c84f0009007e014805b001a002400283fd000634041b3837b004233ec68283250d42242420d804f003d018e0f881f719c2276c665405d80b6001479080c71a8d016e20b80048097035c037402990160012004c0050012202c623400988ee10841d340058006018c48a8059000a01740048d011a1e13e46a08d47192a04ac15e82ad07b6365468e860f19ba126c0bc8245095607bc0f8804a8013000c031891500b2016c1aa80050902135c27e80091912321c6498c9705820f6c184840519161b0c12280aa8013120400185bd0aba16e47b980291a9e1b6c02081a7058240d40048cd080c7000c2de805b06aa001402e8c37188a31246158c4700ca0f6c1c48c4100be12046ca8c3909ae30b4095840502e630f436182450135016e02e80030b7216f42498057001a120c0a540539a46349c1b18c3e8047000c67f8c37004633f2002c05d000616e42c085bd0a8a00140df909d03a21d34182821700d2016c031807100a601f42c780030b7216442c688710a7212ac8c1849909ba036c376407d97ba000c5f2861d04064362029c1190b02000c05b805317be1b441679011056e0c3c08d40538232160405b807d0da22a7c514805300c22e5c00187290e5e1b3c36f868d17ce40fc093808a80fb0b3c15b805280e3268c4d480b71356174419680af134d018e001806280b7000c2de85b9000a1d3403481d1042e0c1402d80639a8631246818d3519be090c1b183d903e2102a02dc05b02ee1134031406987f23ea2031c0031a6233ec6208cd700ca0f6c12181f1011d001602e80030b7216042de8071000a010429a909502b608e40318205016e0624324844d19f607dc62040639992113466040058232000c2dc85810b7a1514034855f06aa01f4041895d00c6177c2818005212e273c0718701074214bc19f844d1a86340c66482430396102a002c11900d2000c2de855f0b72274c0028d4719920e4c10283cb01b608e2002c4b7000a26d2041c0030b7a151408c80690b7216042af807d016e000c2dc8581010602ec88584648107000c2de907709fa069c1c482c10c2d01f64e3899712ae270c2ff80b70bca2724394872f0c921c0c226852f023e172c2e04069800616e42c085bd0a8a16342ca85970aba166429a800d00d21e5c4e389c91d3e14e44dc406980fa26743d089cf042614e4034407d8a220adc16786d1133e04744e84071800616e42de80710b1a16542ae8535001a01044d189a91322269c4d5832f0ba20a4a038c0030b7a151403889a31352254405b89ab05ae442c49d4071800616f42af805b00ba16e4020909502b608e4038839301ca30c46628cc9197232dc6608cbf122a05dc1ed877b0d66092a038c0030dcd0196001891501be30da02ec45509f211da025c0bb011d0106020804b186207c465a404b83ee0192020c003186e32e40f68cce807f2934662403b8006021c62c8c530432315a018c00319f63464656803b18c100860018c3706e633e200fc00d025a11aa009cc3f188230c40098c32803300c461f80411861003e00181f503e630da001c021003e003c001800d018200642c680b10971008600f85af000600fc574401f807e000c006801f0abe030462580e91582010c03e8d2b00360d3c69b802106b220b46a4401f809600fc00780030b6600640e8801f186208142598056803f000c00f40578906311a025c03f000614ec75185730096312c058801903a20814618404b81d201f400d831a807f000c006803f0096213c2d9804d008a11fc75189d48097000c01f803d9d4600f40f1403f801e000c006804b00ae34c41bc83771a6e34cc23f80190b5e135c0e88d39198200fc1ee80370cd9015e0258003001a0d8c02b404b8b66000c006804b1a6e0d9c2418d488097000c006837b06d2012a007c21703a2003a026c37b06e634aa022cd2906ea3522018c039006e32fa007c0030062003c00fc0e901ed003e10b801f006200fc00780030b5e157c2a2800d184a31146188c4d040a0f7405b8189187201142a18c4104ae017c1af8f63211a311c1838c2f08fe30f406e874709ae094c053403f8006003401f8c6506c6078c630403f8006013401f8003001a34c402bc36709063502026c003001a0d8c1bb80450097120c6994045800600fe751803d95da0f2a007c003001a00f46a28c6b008628dc6258aed001d00f6001800d007e0234058820518a6331402180f88063007c10b8003001a16cc018803d008a02342d880b10a760814427815d0095011610b80310b6633c46658247043e02dc0c48f05083601a201ec0030b6600341a880c11a6e31ac02183c901a6312a018c0030061007e10b8003003e0114018c5b3006216c429d80c1007901160228217003e00fc12a8003009a) (ReplayFast.packedGroup 6 0xd7c20286c90d163de40dd8cba800b001c20b800f000a000c2dc8009093e0042004c005000616e41fd8007001e002c0048355012a004c00a859d0c12132403680cb019a00641698477090235046238cdd1a0234cc68e8c67194607c412183d902e2118200cc003000e00542dc8005012a0fec00984c90b3a032c036800901e60f1c24083a2802b003c00185b9000e0024005843d01b60b2a009c005000616e4008c3fb09aa001400185b9001e1824163400f800e00140018091030e003c1f9849700220f1c08a802f08420c2c0e14011800a003c24b83f3030e001c0018115005e1084086400f801e00441e5400f800e003c0098005030e0fb421284210b5a03fc3068f568023001c0078013071e007c00840138122001c00280030b7a16dc21282610109004600580410656003c1018007001210f400280030a8a0e3c2dc858107f6004400c80b71f3d00460018007071e16e42c080130a8a002c020800906aa0014254801519f6335c6608243006e1f9410b8010802b000c003838f212e15840028187001e16e40008013122a027c0058041000e0d54002801500460c7c0104023806600dc629402187be01cc31586a91f4212241d84015801601040038355000633f466c8cc318c6090c01b82210fc9004e0078005030e0244004800706aa310462183df063e004c2b0857309ba033421280fd1889004e0058c33001231041018007087a001400180151896004c195838f0b7216041fd8f9f016e0064020801f9ed60f3a00cc9cf072a271a009c0070012002c21e8c33188200546258355187e00640208013189a16b41e54019800e00246208003186e3dac0e88c251eea085c0688fe500a218ec0828c270d5a31141998399188d003e0038009001610f40028579001e07f416240158a4a045a007c005030e02440038009001610f41aa80030b6e16e41c78425010a09a400780b700d60ba45318361057200e402a8cf519a2085c05e400f800e000c2dc84211eae0012005c007082e00240038355000a12a400185bd0b7215142ae83050b0231e484a8239002230c46628cb91982383c65b8cbb00b20f6412082ad0552320c65e81750139002600380050952000c00580090a8a15741c285b90b02003c1829095186208e4008c205016e007a007c00b000e00241c48c47070a3114001800f185e14042728011062602b45944011800e00241c48385001e140400185b900fe0012007c003000e00241c285b9002200141fb8181001e099c16983d2801f00140c08003000e00241c285b90aba003c15b87410a79003e0058003061e0d82004c003001600141fb80070b7a16dc6258f5f084a0e0c0048029188e30ac61e802318660adc007829d0e610046003800306fa0dfc2de400b800a0fdc00383550006005400c842508420e0c1be83850b6e0084014800b1a2e33e464680d7004e04e4864819b00ee335431982650d1619143438caa8017000c0038019070a16dc0088d05001607e40fa8cb913b6333a005c0150032001c1c1837d070a00840018011190e04e400283f7084a10842db802919ee00e41aa80750c561944786802b199e3f9c00581de8057001c00c83850047000c0114011807200141fb8007003210942108003070a16dc014835501ae009c00880728053182413380f0804f07ec03140118c66005400c800707060df41c280210022000c00383850047056c2db40118d16000c2db800708421094002802319c2334c86482450d0e210465382170021008e15b868b01ae00e40038355048602f413b82fd004e4324011402782720aec64440238d16035c121827705fa085c15b80030b6e001c2108425000a008c343819b190200460c084dd0021008e15c8d068043000c2db8007084a00146948d011a923fbc06b90c903f618cc11b868b1a3a0914343827719620bf42e1401f8ab6062200cc007000616f41bf83890aba24542dc801506aa01a40ad87a50e9a006402080730c6a1b2c00f84570006245400383550032010403986350d96007c26b8f2d031e0084011829b1a4d008e00383550006245402080730c6a1b2c3158f0d0b7a151401187af19b633146498243017a092403381390096085c4ba82048043324409c811e803f001c1aa8d410f5e34f200ac0050006062c00485bd0b721d040344009800a062c0038003084a10841c280bf0995001e00a801f000e0034004836706ee106c6984015803e001c00680090836000c00a401f9bd6001a00ac5bd0b7205f453240098012031c0034009800e003400185bd0b7231141af836b188205f461f400780ae00140038009002a3ef46944015800a000c23f84f1003d0026003800d007a0dd420d847f1a9216b4002841b08fe00541fb8ea300121dc200fc0fb0b79001e0068005000e008400f836f06ba009c698401f801a0084002802700a5001e00280071a66007c013c4f1090d007e23f80030b7233ec00a800d000a13cc00f8d2f064e0f1c36980f3007e08dc0fb8030803f00142798cad09ae34c400185b919f6035c02c83a907ae3a7441186c50d860c5c35e80b3075a34642448609031a00ba003c02b002a0034002800306c60da400f8027083613cc7958caf0052208c69d802d062e0f7c3a68cc5000e04d47bb8c92800f32bc0018cff122a016400281f7047a001c31586331a361aa4345823704ce)) (q (ReplayFast.packedGroup 4 0xe1c1e9839d07363522000c001000a115423b84f9049a11548964001800a002c7ce80e70b02000c2548181000208e400886490ab600942a284f50b790046001800500163e740738181000208e400880131d3200ea009c0b7117611d450e40118022001400580131e8e31f2009c00b07f602dc7d74011800a002c7ce80e7030200041fd84a9016e004c7d780108027001c2c086490ab605a409e82a308d223f2008c003047202dc0088d01198e33bc10c88bb143a04444f44011816e11ec09e400f899e001a006c0810009002e01a8004801301e40024007800a000c0038009001600341cd85bc801b002c689800319ea00146878457002e07cc0f58cba801700141cf84771a1d00260048d130b5a002c2498d0a80173434006800b06ae3422005c00500920ce41938043079d0026003800d0012342c1b285848013001c00680091a120dc42c24009949e0012003c41b000a000c2de8007073e0024685853305323f0400d807b09f9002600185bd000a001c1cf800d19ea343406f84d700be0f641ab8d091d2a012419c84fd19520c9c20183cf0d8603840598d06800f343400185bd000a14044468d0f09f2039c1fd800119ce0024685835f000e0034668855d04150026002817d071634241b5800c800f0014073800319ea343406f84d707b2) (ReplayFast.packedGroup 2 0x2000c2db800506a6000400185b880030014000804703a2074c0dc862e80030034002800300020e6c1cf85bc80030024000810b000e11dc0028079115e0b02000c001000a000c663820500f208fa004c0050366000c004823f003a0006002800b01ce0004006800f00f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25723 : (runProg 6 (evenMask 217) (s25723,get4 s25723 0) p25723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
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
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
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
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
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
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h78 h84 h90 h93 h102 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u122 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u118 118) u125 125) 126) u128 128)
  have u123 := (R u122 (R u121 Z2949 121) 122)
  have u113 := (R u122 (R u121 Z2951 121) 122)
  have u105 := (R u122 (R u121 Z2952 121) 122)
  have u89 := (R u122 (R u121 Z2953 121) 122)
  have u58 := (R u122 Z2965 122)
  have u124 := (R u126 (R u122 (R u121 Z2992 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2996 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2997 121) 122) 126)
  have good : Claims4 f s25723 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4422,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z996 u28 28),(R Z5249 u107 107),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5838 u114 114),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R Z3232 u64 64),Z7419,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4695,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u120 Z1223 120),(R (R Z5361 u90 90) u124 124),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R (R (R Z2291 u76 76) u106 106) u107 107) u124 124),(R u122 Z6174 122),(R (R (R (R Z2291 u76 76) u106 106) u107 107) u124 124),(R (R (R (R Z2291 u76 76) u106 106) u107 107) u124 124)⟩,Z3531⟩,⟨⟨(R u1 Z402 1),(R (R Z4864 u76 76) u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5492 u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2506 u110 110) u128 128),(R u122 Z6518 122),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3786⟩,⟨⟨(R u71 Z740 71),(R (R Z5129 u84 84) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1848,(R Z5700 u124 124),Z1848,Z1848⟩,⟨Z2825,Z6802,Z2825,Z2825⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4484,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1088,(R Z5278 u107 107),Z1088,Z1088⟩,⟨(R u120 Z2073 120),(R Z5871 u124 124),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3327,Z7584,Z3327,Z3327⟩⟩,⟨⟨(R u102 Z289 102),(R (R (R Z4762 u76 76) u84 84) u114 114),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1362 u28 28),(R Z5390 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2347 u105 105) u125 125),(R u122 Z6270 122),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3613⟩,⟨⟨Z515,(R Z4888 u76 76),Z515,Z515⟩,⟨(R u1 Z1674 1),(R Z5612 u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2619,(R u122 Z6598 122),Z2619,Z2619⟩,Z3835⟩,⟨⟨Z794,(R (R Z5158 u84 84) u107 107),Z794,Z794⟩,⟨Z1865,(R (R Z5766 u106 106) u124 124),Z1865,Z1865⟩,⟨Z2863,Z6878,Z2863,Z2863⟩,(R (R Z4184 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4586 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1132 7),(R Z5298 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2160 u58 58),(R u122 Z6002 122),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3382,Z7705,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4787 u76 76) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R Z5411 u90 90),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2431,(R u122 Z6374 122),Z2431,Z2431⟩,Z3670⟩,⟨⟨Z564,(R (R Z5067 u84 84) u114 114),Z564,Z564⟩,⟨Z1787,(R (R Z5641 u114 114) u124 124),Z1787,Z1787⟩,⟨(R Z2664 u123 123),(R u122 Z6674 122),(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3877⟩,⟨⟨Z868,(R Z5177 u84 84),Z868,Z868⟩,⟨Z1923,(R (R Z5788 u106 106) u124 124),Z1923,Z1923⟩,⟨(R u57 Z2939 57),(R Z7132 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4274 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4654,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5323 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2248,(R u122 Z6074 122),Z2248,Z2248⟩,⟨Z3447,Z7769,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4811 u76 76) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1582 93),(R Z5469 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2463,(R u122 Z6442 122),Z2463,Z2463⟩,Z3737⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R Z5089 u84 84),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1824,(R Z5676 u107 107),Z1824,Z1824⟩,⟨Z2719,Z6743,Z2719,Z2719⟩,(R Z3990 u76 76)⟩,⟨⟨Z940,(R Z5201 u90 90),Z940,Z940⟩,⟨(R u7 Z1993 7),(R (R Z5809 u107 107) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),Z7244,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4306 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4443,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1053,Z5254,Z1053,Z1053⟩,⟨(R u102 Z2057 102),(R Z5845 u124 124),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z3257,(R Z7491 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4715 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z5375 u90 90) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2295,(R u122 (R Z6194 u28 28) 122),Z2295,Z2295⟩,Z3547⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z4869 u76 76) u107 107),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1638,(R Z5498 u114 114),Z1638,Z1638⟩,⟨(R u57 Z2524 57),(R u122 (R Z6538 u28 28) 122),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3803⟩,⟨⟨(R u71 Z748 71),(R Z5133 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1852,(R Z5707 u124 124),Z1852,Z1852⟩,⟨(R Z2848 u56 56),(R Z6829 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4508 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1098 u30 30),(R Z5284 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2086 57),Z5959,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3341,(R Z7594 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4767 u76 76) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1372,(R Z5396 u90 90),Z1372,Z1372⟩,⟨Z2401,(R u122 (R Z6310 u28 28) 122),Z2401,Z2401⟩,Z3620⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4896 u76 76) u124 124),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1698 65),(R Z5618 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2629,(R u122 Z6614 122),Z2629,Z2629⟩,Z3859⟩,⟨⟨Z804,(R (R (R Z5163 u84 84) u107 107) u124 124),Z804,Z804⟩,⟨Z1871,(R Z5770 u106 106),Z1871,Z1871⟩,⟨Z2869,Z7018,Z2869,Z2869⟩,(R Z4215 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4603 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1141 7),(R Z5305 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,(R u122 Z6018 122),Z2198,Z2198⟩,⟨Z3388,Z7719,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4792 u76 76) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5433 u106 106),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2443,(R u122 Z6390 122),Z2443,Z2443⟩,Z3694⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5073 u84 84) u90 90),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1797,(R Z5652 u124 124),Z1797,Z1797⟩,⟨Z2669,(R u122 Z6694 122),Z2669,Z2669⟩,Z3881⟩,⟨⟨Z879,(R (R Z5182 u84 84) u114 114),Z879,Z879⟩,⟨(R u102 Z1963 102),(R Z5792 u107 107),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z2945 57),Z7153,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨Z158,(R Z4667 u124 124),Z158,Z158⟩,⟨Z1177,(R Z5345 u90 90),Z1177,Z1177⟩,⟨Z2252,(R u122 Z6090 122),Z2252,Z2252⟩,⟨Z3489,Z7813,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4836 u76 76) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1588,(R Z5474 u107 107),Z1588,Z1588⟩,⟨(R Z2477 u64 64),(R u122 Z6462 122),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3756⟩,⟨⟨(R u7 Z710 7),(R (R Z5096 u84 84) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1828,(R Z5681 u114 114),Z1828,Z1828⟩,⟨Z2741,Z6747,Z2741,Z2741⟩,(R (R Z4012 u76 76) u106 106)⟩,⟨⟨(R Z968 u84 84),(R Z5207 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2007 71),(R (R Z5816 u107 107) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7268,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4455,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1064 93),(R Z5269 u106 106),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u120 Z2062 120),(R Z5852 u124 124),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7518,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4751 u76 76) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5380 u90 90) u106 106) u124 124),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2319,(R u122 Z6210 122),Z2319,Z2319⟩,Z3564⟩,⟨⟨Z456,(R (R (R Z4874 u76 76) u107 107) u124 124),Z456,Z456⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5589 u107 107),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2573,(R u122 (R Z6558 u28 28) 122),Z2573,Z2573⟩,Z3818⟩,⟨⟨Z768,(R (R (R Z5148 u84 84) u106 106) u107 107),Z768,Z768⟩,⟨Z1857,(R (R Z5756 u106 106) u107 107),Z1857,Z1857⟩,⟨(R u120 Z2854 120),(R Z6844 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨Z35,(R (R Z4567 u106 106) u114 114),Z35,Z35⟩,⟨Z1103,Z5288,Z1103,Z1103⟩,⟨Z2140,(R u122 Z5974 122),Z2140,Z2140⟩,⟨Z3355,Z7613,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4775 u76 76) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1389 u89 89) u123 123),(R (R Z5401 u90 90) u124 124),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨Z2405,(R u122 Z6334 122),Z2405,Z2405⟩,Z3644⟩,⟨⟨Z548,(R (R Z5057 u84 84) u90 90),Z548,Z548⟩,⟨Z1732,Z5628,Z1732,Z1732⟩,⟨Z2635,(R u122 Z6634 122),Z2635,Z2635⟩,Z3863⟩,⟨⟨(R u1 Z823 1),(R Z5167 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,(R (R Z5775 u106 106) u114 114),Z1897,Z1897⟩,⟨(R u120 Z2914 120),Z7046,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4230 u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4627 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),(R Z5314 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2210,(R u122 Z6042 122),Z2210,Z2210⟩,⟨Z3422,(R Z7749 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4797 u76 76) u90 90) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1558,(R Z5445 u107 107),Z1558,Z1558⟩,⟨Z2451,(R u122 (R Z6410 u28 28) 122),Z2451,Z2451⟩,Z3710⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R Z1816 u107 107),(R (R Z5666 u106 106) u114 114),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2676,Z6733,Z2676,Z2676⟩,Z3886⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5189 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5797 u107 107),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u57 Z3019 57),Z7163,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨Z163,(R Z4677 u114 114),Z163,Z163⟩,⟨Z1203,(R Z5351 u90 90),Z1203,Z1203⟩,⟨Z2256,(R u122 Z6110 122),Z2256,Z2256⟩,⟨Z3503,Z7843,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z370 71),(R Z4845 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u93 Z1592 93),(R (R Z5479 u107 107) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2485,(R u122 Z6486 122),Z2485,Z2485⟩,Z3763⟩,⟨⟨(R u7 Z719 7),(R Z5115 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1832,(R Z5687 u114 114),Z1832,Z1832⟩,⟨Z2761,Z6760,Z2761,Z2761⟩,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨Z976,Z5215,Z976,Z976⟩,⟨(R u71 Z2016 71),Z5822,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7283,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4467,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,(R Z5273 u106 106),Z1077,Z1077⟩,⟨(R u102 Z2069 102),(R Z5859 u114 114),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3319,Z7547,Z3319,Z3319⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4756 u76 76) u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1353,(R (R (R Z5384 u90 90) u107 107) u114 114),Z1353,Z1353⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),(R u122 Z6230 122),(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,Z3570⟩,⟨⟨Z493,(R Z4882 u76 76),Z493,Z493⟩,⟨(R u1 Z1663 1),(R Z5596 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2584 u58 58),(R u122 Z6574 122),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3824⟩,⟨⟨(R Z780 u14 14),(R (R Z5152 u84 84) u106 106),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1861,(R Z5761 u106 106),Z1861,Z1861⟩,⟨(R u120 Z2858 120),Z6864,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4575 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5293,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2151,(R u122 (R Z5990 u28 28) 122),Z2151,Z2151⟩,⟨Z3373,Z7627,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4782 u76 76) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z5406 u90 90) u114 114) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2415,(R u122 Z6358 122),Z2415,Z2415⟩,Z3651⟩,⟨⟨Z555,(R (R Z5063 u84 84) u106 106),Z555,Z555⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5636 u124 124),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2658,(R u122 Z6650 122),Z2658,Z2658⟩,Z3873⟩,⟨⟨(R u65 Z843 65),(R (R Z5172 u84 84) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1902 102),(R (R Z5781 u106 106) u124 124),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7078,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4642 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5319 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2244,(R u122 Z6058 122),Z2244,Z2244⟩,⟨Z3428,(R Z7759 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4804 u76 76) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1563,(R Z5465 u106 106),Z1563,Z1563⟩,⟨Z2455,(R u122 Z6426 122),Z2455,Z2455⟩,Z3716⟩,⟨⟨(R u78 Z680 78),(R (R Z5083 u84 84) u90 90),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1820,(R Z5672 u107 107),Z1820,Z1820⟩,⟨Z2686,Z6739,Z2686,Z2686⟩,Z3947⟩,⟨⟨Z921,(R Z5196 u90 90),Z921,Z921⟩,⟨(R u7 Z1984 7),(R (R Z5802 u107 107) u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),(R Z7217 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4298 u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4686 u114 114) u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1210,(R Z5356 u90 90),Z1210,Z1210⟩,⟨Z2260,(R u122 Z6142 122),Z2260,Z2260⟩,Z3519⟩,⟨⟨(R u1 Z392 1),(R (R Z4860 u76 76) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1598,Z5484,Z1598,Z1598⟩,⟨(R (R Z2501 u110 110) u128 128),(R u122 Z6502 122),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3780⟩,⟨⟨(R u7 Z725 7),(R (R Z5121 u84 84) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1837,(R Z5693 u114 114),Z1837,Z1837⟩,⟨(R (R (R Z2770 u113 113) u118 118) u125 125),Z6782,(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R (R Z2770 u113 113) u118 118) u125 125)⟩,(R Z4123 u84 84)⟩,⟨⟨Z986,(R Z5237 u106 106),Z986,Z986⟩,⟨(R u71 Z2022 71),(R Z5830 u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7398,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,Z4356⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4431 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,Z5250,Z1023,Z1023⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5839 u114 114),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R Z3233 u64 64),(R Z7449 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4703 u124 124),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u120 Z1224 120),(R Z5362 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R (R (R Z2292 u76 76) u106 106) u107 107) u124 124),(R u122 Z6178 122),(R (R (R (R Z2292 u76 76) u106 106) u107 107) u124 124),(R (R (R (R Z2292 u76 76) u106 106) u107 107) u124 124)⟩,Z3534⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4866 u76 76) u106 106) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5493,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R u122 Z6522 122),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3789⟩,⟨⟨(R u71 Z742 71),(R Z5130 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1849,Z5701,Z1849,Z1849⟩,⟨Z2836,(R Z6808 u28 28),Z2836,Z2836⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4486,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1089,(R (R Z5279 u107 107) u114 114),Z1089,Z1089⟩,⟨Z2074,(R u122 Z5939 122),Z2074,Z2074⟩,⟨Z3331,(R Z7590 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R (R Z4763 u76 76) u84 84),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R Z1363 u28 28),(R (R Z5391 u90 90) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2351 62),(R u122 Z6278 122),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3615⟩,⟨⟨Z519,(R (R Z4889 u76 76) u114 114),Z519,Z519⟩,⟨(R u1 Z1675 1),(R Z5613 u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2620,(R u122 Z6602 122),Z2620,Z2620⟩,Z3837⟩,⟨⟨(R u78 Z798 78),(R (R (R Z5159 u84 84) u107 107) u114 114),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1866,(R Z5767 u106 106),Z1866,Z1866⟩,⟨Z2865,Z6920,Z2865,Z2865⟩,(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4590 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1135 7),(R Z5299 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2161 u58 58),(R u122 Z6006 122),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3384,Z7708,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4789 u76 76) u90 90) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1487 93),(R (R Z5413 u90 90) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,(R u122 Z6378 122),Z2435,Z2435⟩,Z3689⟩,⟨⟨(R Z569 u28 28),(R Z5068 u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1788,(R Z5645 u124 124),Z1788,Z1788⟩,⟨(R (R Z2665 u113 113) u123 123),(R u122 Z6678 122),(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩,Z3878⟩,⟨⟨Z869,(R (R Z5178 u84 84) u114 114),Z869,Z869⟩,⟨(R u102 Z1951 102),(R Z5789 u107 107),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z2940 57),(R Z7133 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4655,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5325 u90 90) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2249,(R u122 Z6078 122),Z2249,Z2249⟩,⟨Z3469,Z7777,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4828 u76 76) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u93 Z1583 93),(R (R Z5471 u106 106) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2467,(R u122 Z6446 122),Z2467,Z2467⟩,Z3738⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R Z5090 u84 84),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨Z1825,(R (R Z5678 u107 107) u124 124),Z1825,Z1825⟩,⟨Z2725,Z6744,Z2725,Z2725⟩,(R Z4002 u76 76)⟩,⟨⟨Z943,(R (R Z5202 u90 90) u114 114),Z943,Z943⟩,⟨(R u7 Z1995 7),(R Z5810 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),(R Z7250 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4307 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4446 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u93 Z1054 93),(R Z5256 u124 124),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u102 Z2058 102),Z5846,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),Z7497,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4719,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1250 57),(R (R (R Z5376 u90 90) u106 106) u114 114),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2310,(R u122 Z6198 122),Z2310,Z2310⟩,Z3550⟩,⟨⟨Z440,(R (R (R Z4870 u76 76) u107 107) u114 114),Z440,Z440⟩,⟨Z1640,(R Z5501 u124 124),Z1640,Z1640⟩,⟨(R u57 Z2525 57),(R u122 (R Z6542 u28 28) 122),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3805⟩,⟨⟨(R u71 Z749 71),(R Z5134 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1854,(R (R Z5753 u106 106) u107 107),Z1854,Z1854⟩,⟨(R Z2850 u56 56),Z6835,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4150 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4554 u106 106) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1100 u30 30),Z5285,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2089 57),(R u122 Z5962 122),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3351,(R Z7595 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4768 u76 76) u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1373,(R (R Z5397 u90 90) u114 114),Z1373,Z1373⟩,⟨Z2402,(R u122 Z6318 122),Z2402,Z2402⟩,Z3633⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4899 u76 76) u124 124),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1712,(R (R Z5619 u107 107) u114 114),Z1712,Z1712⟩,⟨Z2632,(R u122 Z6622 122),Z2632,Z2632⟩,Z3860⟩,⟨⟨(R Z809 u76 76),(R (R Z5164 u84 84) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1885,(R (R Z5772 u106 106) u124 124),Z1885,Z1885⟩,⟨Z2877,Z7027,Z2877,Z2877⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4614 u107 107) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),(R Z5308 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2204,(R u122 Z6022 122),Z2204,Z2204⟩,⟨Z3390,Z7723,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4793 u76 76) u90 90) u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5437 u114 114),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2448 u107 107),(R u122 Z6394 122),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3696⟩,⟨⟨(R u78 Z626 78),(R (R Z5075 u84 84) u90 90),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1813 u107 107),(R (R Z5663 u106 106) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2670,(R u122 Z6710 122),Z2670,Z2670⟩,Z3882⟩,⟨⟨Z882,(R (R Z5185 u84 84) u124 124),Z882,Z882⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R Z5794 u107 107) u124 124),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u57 Z2946 57),Z7154,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4285 u90 90)⟩⟩,⟨⟨⟨Z160,(R Z4668 u124 124),Z160,Z160⟩,⟨Z1182,(R (R Z5346 u90 90) u114 114),Z1182,Z1182⟩,⟨Z2253,(R u122 Z6094 122),Z2253,Z2253⟩,⟨Z3498,Z7823,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4839 u76 76) u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1589,(R (R Z5475 u107 107) u114 114),Z1589,Z1589⟩,⟨(R Z2478 u64 64),(R u122 Z6466 122),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3759⟩,⟨⟨(R u7 Z713 7),(R Z5097 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1829,Z5683,Z1829,Z1829⟩,⟨Z2743,Z6753,Z2743,Z2743⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z971,(R Z5212 u106 106),Z971,Z971⟩,⟨(R u71 Z2010 71),(R Z5817 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7273,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4462 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1067 93),(R Z5270 u106 106),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u120 Z2064 120),(R (R Z5855 u114 114) u124 124),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R Z3263 u123 123) u125 125),(R Z7524 u28 28),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5381 u90 90) u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2320,(R u122 Z6214 122),Z2320,Z2320⟩,Z3566⟩,⟨⟨Z460,(R (R Z4875 u76 76) u107 107),Z460,Z460⟩,⟨(R (R Z1656 u94 94) u128 128),Z5590,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2576,(R u122 (R Z6562 u28 28) 122),Z2576,Z2576⟩,Z3820⟩,⟨⟨Z777,(R (R Z5149 u84 84) u106 106),Z777,Z777⟩,⟨Z1858,(R (R Z5757 u106 106) u107 107),Z1858,Z1858⟩,⟨(R u120 Z2855 120),(R Z6846 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R (R Z4166 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4571 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,(R Z5290 u124 124),Z1105,Z1105⟩,⟨Z2145,(R u122 Z5978 122),Z2145,Z2145⟩,⟨Z3357,Z7614,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z319 71),(R Z4777 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1390 u89 89) u123 123),(R Z5402 u90 90),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨Z2406,(R u122 Z6342 122),Z2406,Z2406⟩,Z3645⟩,⟨⟨Z550,(R Z5058 u84 84),Z550,Z550⟩,⟨(R Z1734 u38 38),(R Z5630 u124 124),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2645,(R u122 Z6638 122),Z2645,Z2645⟩,Z3864⟩,⟨⟨(R u1 Z825 1),(R Z5168 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1898 102),(R (R (R Z5777 u106 106) u114 114) u124 124),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u120 Z2923 120),Z7049,(R u120 Z2923 120),(R u120 Z2923 120)⟩,(R Z4231 u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4631,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),(R Z5315 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2212,(R u122 Z6046 122),Z2212,Z2212⟩,⟨Z3424,(R Z7750 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4798 u76 76) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1559,(R Z5448 u114 114),Z1559,Z1559⟩,⟨(R Z2452 u107 107),(R u122 Z6414 122),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3712⟩,⟨⟨(R u93 Z641 93),(R (R Z5080 u84 84) u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1817 u107 107),(R Z5668 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2680,Z6735,Z2680,Z2680⟩,(R Z3895 u76 76)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5192 u84 84) u124 124),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R Z5798 u107 107),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R u57 Z3020 57),Z7167,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4290 u90 90) u114 114)⟩⟩,⟨⟨⟨Z164,(R Z4678 u114 114),Z164,Z164⟩,⟨(R Z1205 u56 56),(R (R Z5353 u90 90) u106 106),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2257,(R u122 Z6114 122),Z2257,Z2257⟩,⟨Z3505,Z7845,Z3505,Z3505⟩⟩,⟨⟨Z386,(R (R Z4847 u76 76) u124 124),Z386,Z386⟩,⟨(R u93 Z1594 93),(R Z5480 u107 107),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2487,(R u122 Z6490 122),Z2487,Z2487⟩,Z3775⟩,⟨⟨(R u7 Z720 7),(R (R Z5117 u84 84) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1833,Z5689,Z1833,Z1833⟩,⟨(R (R (R Z2766 u113 113) u118 118) u125 125),Z6761,(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z2766 u113 113) u118 118) u125 125)⟩,(R (R Z4043 u76 76) u124 124)⟩,⟨⟨Z977,(R Z5216 u114 114),Z977,Z977⟩,⟨(R u71 Z2018 71),(R Z5824 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z3181 62),Z7287,(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4474 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,(R (R Z5275 u106 106) u124 124),Z1079,Z1079⟩,⟨(R u120 (R u102 Z2070 102) 120),(R (R Z5862 u114 114) u124 124),(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨Z3321,Z7548,Z3321,Z3321⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R (R Z4758 u76 76) u84 84) u106 106),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1355,(R (R Z5386 u90 90) u107 107),Z1355,Z1355⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R u122 Z6238 122),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z3572⟩,⟨⟨Z503,(R (R Z4883 u76 76) u114 114),Z503,Z503⟩,⟨(R u1 Z1666 1),(R (R Z5608 u106 106) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2585 u58 58),(R u122 Z6582 122),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3825⟩,⟨⟨Z783,(R (R Z5153 u84 84) u106 106),Z783,Z783⟩,⟨Z1862,(R (R Z5762 u106 106) u114 114),Z1862,Z1862⟩,⟨(R u120 Z2859 120),Z6865,(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4582 u106 106) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5294,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2154,(R Z5991 u28 28),Z2154,Z2154⟩,⟨Z3375,Z7629,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z324 71),(R Z4783 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5407 u90 90) u114 114),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2417,(R u122 (R Z6362 u28 28) 122),Z2417,Z2417⟩,Z3661⟩,⟨⟨Z557,(R (R Z5064 u84 84) u107 107),Z557,Z557⟩,⟨Z1773,Z5637,Z1773,Z1773⟩,⟨(R (R Z2660 u113 113) u123 123),(R u122 Z6654 122),(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩,Z3874⟩,⟨⟨(R u65 Z849 65),(R Z5173 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1903 102),(R Z5782 u106 106),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R u120 Z2929 120) u128 128),Z7100,(R (R u120 Z2929 120) u128 128),(R (R u120 Z2929 120) u128 128)⟩,(R Z4262 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4643 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5320 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2245,(R u122 (R Z6062 u28 28) 122),Z2245,Z2245⟩,⟨Z3439,(R Z7763 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z342 7),(R Z4806 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1571,(R Z5466 u106 106),Z1571,Z1571⟩,⟨Z2458,(R u122 Z6430 122),Z2458,Z2458⟩,Z3719⟩,⟨⟨(R u78 Z689 78),(R (R Z5084 u84 84) u90 90),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1821,(R Z5673 u107 107),Z1821,Z1821⟩,⟨(R Z2691 u56 56),Z6740,(R Z2691 u56 56),(R Z2691 u56 56)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z924,(R (R Z5198 u90 90) u106 106),Z924,Z924⟩,⟨(R u7 Z1986 7),(R (R Z5803 u107 107) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3030 57),Z7220,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4299 u90 90)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4687 u114 114) u124 124),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u120 Z1212 120),(R (R Z5357 u90 90) u114 114),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2261,(R u122 Z6150 122),Z2261,Z2261⟩,Z3527⟩,⟨⟨(R u1 Z395 1),(R (R Z4861 u76 76) u106 106),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1604,(R Z5486 u124 124),Z1604,Z1604⟩,⟨(R (R Z2503 u110 110) u128 128),(R u122 Z6506 122),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3782⟩,⟨⟨(R u71 Z733 71),(R Z5122 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1838,(R Z5694 u114 114),Z1838,Z1838⟩,⟨(R u62 Z2777 62),(R Z6783 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R Z4125 u84 84) u90 90)⟩,⟨⟨Z989,(R Z5241 u114 114),Z989,Z989⟩,⟨(R u71 Z2023 71),(R Z5833 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3211,Z7400,Z3211,Z3211⟩,(R Z4362 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4439,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1044 u29 29),Z5251,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2055 u56 56),(R (R Z5841 u114 114) u124 124),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3234 u64 64),Z7470,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z194,(R Z4704 u124 124),Z194,Z194⟩,⟨(R u120 Z1228 120),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u124 124),(R u122 Z6182 122),(R (R (R Z2293 u76 76) u107 107) u124 124),(R (R (R Z2293 u76 76) u107 107) u124 124)⟩,Z3545⟩,⟨⟨(R u65 Z418 65),(R (R Z4867 u76 76) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5495 u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),(R u122 Z6526 122),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3794⟩,⟨⟨(R u71 Z745 71),(R Z5131 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1850,(R Z5703 u124 124),Z1850,Z1850⟩,⟨Z2837,Z6811,Z2837,Z2837⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4492 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,(R Z5281 u107 107),Z1095,Z1095⟩,⟨(R u120 Z2075 120),(R u122 Z5954 122),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3333,(R Z7592 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R (R Z4764 u76 76) u84 84),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R Z1364 u28 28),(R Z5393 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2354 62),(R u122 Z6294 122),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3616⟩,⟨⟨Z531,(R (R (R Z4892 u76 76) u114 114) u124 124),Z531,Z531⟩,⟨(R u65 Z1689 65),(R (R Z5615 u106 106) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,(R u122 Z6606 122),Z2623,Z2623⟩,Z3854⟩,⟨⟨(R u78 Z799 78),(R (R Z5160 u84 84) u107 107),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1867,(R (R Z5768 u106 106) u114 114),Z1867,Z1867⟩,⟨Z2866,Z6926,Z2866,Z2866⟩,(R Z4190 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4594 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1137 7),(R (R Z5301 u114 114) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2162 u58 58),(R u122 Z6010 122),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3385,Z7713,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5414 u90 90),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2437,(R u122 Z6382 122),Z2437,Z2437⟩,Z3690⟩,⟨⟨(R Z572 u28 28),(R (R Z5071 u84 84) u124 124),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1790,(R Z5648 u124 124),Z1790,Z1790⟩,⟨Z2666,(R u122 Z6682 122),Z2666,Z2666⟩,Z3879⟩,⟨⟨Z875,(R (R Z5179 u84 84) u114 114),Z875,Z875⟩,⟨(R u102 Z1954 102),(R (R Z5790 u107 107) u114 114),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z2941 57),(R Z7134 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4658,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5340 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2250,(R u122 Z6082 122),Z2250,Z2250⟩,⟨Z3471,Z7787,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4829 u76 76) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1585,(R Z5472 u106 106),Z1585,Z1585⟩,⟨Z2472,(R u122 Z6450 122),Z2472,Z2472⟩,Z3739⟩,⟨⟨Z705,(R (R Z5092 u84 84) u106 106),Z705,Z705⟩,⟨Z1826,(R Z5679 u107 107),Z1826,Z1826⟩,⟨Z2735,Z6745,Z2735,Z2735⟩,(R Z4004 u76 76)⟩,⟨⟨(R Z964 u84 84),(R Z5204 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1996 7),(R (R Z5812 u107 107) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7252 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R Z4310 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4447 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1058 93),Z5257,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u120 (R u102 Z2059 102) 120),(R Z5848 u124 124),(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z7512 u28 28),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4730 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1296,(R (R Z5377 u90 90) u106 106),Z1296,Z1296⟩,⟨Z2316,(R u122 Z6202 122),Z2316,Z2316⟩,Z3551⟩,⟨⟨Z450,(R (R Z4871 u76 76) u107 107),Z450,Z450⟩,⟨Z1649,(R Z5504 u124 124),Z1649,Z1649⟩,⟨Z2567,(R u122 (R Z6550 u28 28) 122),Z2567,Z2567⟩,Z3806⟩,⟨⟨(R u71 Z751 71),(R (R Z5136 u84 84) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1855,(R (R Z5754 u106 106) u107 107),Z1855,Z1855⟩,⟨(R u120 Z2852 120),(R Z6841 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R (R Z4151 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4562 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1101 u30 30),(R Z5286 u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2095 57),(R u122 Z5966 122),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3352,Z7605,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z314 7),(R Z4772 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1375,(R Z5398 u90 90),Z1375,Z1375⟩,⟨Z2403,(R u122 Z6322 122),Z2403,Z2403⟩,Z3635⟩,⟨⟨(R Z545 u107 107),(R Z4900 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1720,(R (R Z5623 u107 107) u124 124),Z1720,Z1720⟩,⟨Z2633,(R u122 Z6626 122),Z2633,Z2633⟩,Z3861⟩,⟨⟨(R u1 Z814 1),(R Z5165 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1893 u38 38),(R Z5773 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u120 Z2910 120),Z7042,(R u120 Z2910 120),(R u120 Z2910 120)⟩,Z4223⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4615 u107 107) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1145 7),Z5309,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,(R u122 Z6026 122),Z2207,Z2207⟩,⟨Z3415,Z7729,Z3415,Z3415⟩⟩,⟨⟨Z334,(R (R Z4794 u76 76) u90 90),Z334,Z334⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5439,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R Z2449 u107 107),(R u122 Z6398 122),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3707⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R (R Z5076 u84 84) u90 90),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨Z1814,(R Z5664 u106 106),Z1814,Z1814⟩,⟨Z2674,Z6713,Z2674,Z2674⟩,Z3883⟩,⟨⟨Z888,(R Z5186 u84 84),Z888,Z888⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z5795 u107 107),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u57 Z2947 57),Z7155,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨Z161,Z4670,Z161,Z161⟩,⟨Z1193,(R Z5347 u90 90),Z1193,Z1193⟩,⟨Z2254,(R u122 Z6098 122),Z2254,Z2254⟩,⟨Z3500,Z7827,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4840 u76 76) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u93 Z1590 93),(R Z5476 u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2479 u64 64),(R u122 Z6474 122),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3760⟩,⟨⟨(R u7 Z714 7),(R Z5098 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1830,(R Z5685 u124 124),Z1830,Z1830⟩,⟨Z2744,(R Z6754 u28 28),Z2744,Z2744⟩,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨Z973,(R Z5213 u107 107),Z973,Z973⟩,⟨(R u71 Z2012 71),Z5819,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7274,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4330 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4463 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1072,(R (R Z5271 u106 106) u114 114),Z1072,Z1072⟩,⟨(R u102 Z2067 102),(R Z5856 u114 114),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3317,(R Z7529 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4753 u76 76) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5382 u90 90) u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2321,(R u122 Z6218 122),Z2321,Z2321⟩,Z3568⟩,⟨⟨(R Z461 u14 14),(R Z4879 u76 76),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5592 u114 114),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2581 u58 58),(R u122 (R Z6566 u28 28) 122),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3821⟩,⟨⟨Z778,(R (R Z5150 u84 84) u106 106),Z778,Z778⟩,⟨Z1859,(R (R (R Z5759 u106 106) u107 107) u124 124),Z1859,Z1859⟩,⟨(R u120 Z2856 120),Z6852,(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R Z4167 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4573 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1108,Z5291,Z1108,Z1108⟩,⟨Z2147,(R u122 Z5982 122),Z2147,Z2147⟩,⟨Z3359,Z7619,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4778 u76 76) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1391 u89 89) u123 123),(R (R Z5403 u90 90) u114 114),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨Z2407,(R u122 Z6350 122),Z2407,Z2407⟩,Z3647⟩,⟨⟨Z551,(R Z5060 u84 84),Z551,Z551⟩,⟨(R u102 Z1739 102),(R Z5632 u114 114),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2646,(R u122 Z6642 122),Z2646,Z2646⟩,Z3866⟩,⟨⟨(R u1 Z827 1),(R (R Z5170 u84 84) u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1899 102),(R (R Z5778 u106 106) u114 114),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R u120 (R Z2925 u118 118) 120) u128 128),Z7050,(R (R u120 (R Z2925 u118 118) 120) u128 128),(R (R u120 (R Z2925 u118 118) 120) u128 128)⟩,Z4235⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4634,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1158 71),(R (R Z5317 u90 90) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,(R u122 Z6050 122),Z2242,Z2242⟩,⟨Z3425,(R Z7751 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z339 7),(R Z4801 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1560,(R Z5452 u124 124),Z1560,Z1560⟩,⟨(R Z2453 u107 107),(R u122 Z6418 122),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3713⟩,⟨⟨(R u93 Z644 93),(R (R Z5081 u84 84) u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1818,(R (R Z5670 u106 106) u124 124),Z1818,Z1818⟩,⟨Z2681,Z6737,Z2681,Z2681⟩,(R Z3935 u106 106)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5193 u90 90),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1977,(R (R Z5800 u107 107) u124 124),Z1977,Z1977⟩,⟨(R u57 Z3021 57),(R Z7192 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4292 u90 90) u114 114)⟩⟩,⟨⟨⟨Z165,(R Z4679 u114 114),Z165,Z165⟩,⟨(R Z1206 u56 56),(R (R Z5354 u90 90) u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2258,(R u122 (R Z6130 u28 28) 122),Z2258,Z2258⟩,Z3512⟩,⟨⟨Z387,(R Z4848 u76 76),Z387,Z387⟩,⟨(R u93 Z1595 93),Z5481,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2489,(R u122 (R Z6494 u28 28) 122),Z2489,Z2489⟩,Z3776⟩,⟨⟨(R u7 Z722 7),(R Z5119 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1834,(R Z5691 u124 124),Z1834,Z1834⟩,⟨(R (R (R Z2767 u113 113) u118 118) u125 125),Z6779,(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z2767 u113 113) u118 118) u125 125)⟩,(R (R Z4044 u76 76) u124 124)⟩,⟨⟨Z980,Z5218,Z980,Z980⟩,⟨(R u71 Z2019 71),(R (R Z5826 u114 114) u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z3182 62),Z7289,(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R Z4347 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4476 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,(R Z5276 u106 106),Z1082,Z1082⟩,⟨(R u102 Z2071 102),(R Z5864 u124 124),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3323,Z7557,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1358,(R (R (R Z5388 u90 90) u107 107) u124 124),Z1358,Z1358⟩,⟨(R (R Z2345 u110 110) u125 125),(R u122 (R Z6254 u28 28) 122),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3574⟩,⟨⟨Z509,(R Z4884 u76 76),Z509,Z509⟩,⟨(R u1 Z1669 1),(R Z5610 u106 106),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2586 u58 58),(R u122 Z6586 122),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3830⟩,⟨⟨(R u78 Z787 78),(R (R (R Z5155 u84 84) u106 106) u124 124),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1863,(R Z5763 u106 106),Z1863,Z1863⟩,⟨(R u120 Z2860 120),Z6866,(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R (R Z4182 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4583 u106 106) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5296 u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2157 u58 58),(R u122 Z5994 122),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3378,(R Z7650 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4784 u76 76) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z5408 u90 90),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2429,(R u122 Z6366 122),Z2429,Z2429⟩,Z3663⟩,⟨⟨Z559,(R Z5065 u84 84),Z559,Z559⟩,⟨Z1779,(R Z5638 u114 114),Z1779,Z1779⟩,⟨(R (R Z2661 u113 113) u123 123),(R u122 Z6658 122),(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩,Z3875⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R Z5174 u84 84),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u102 Z1905 102),(R (R Z5784 u106 106) u124 124),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R u120 (R Z2930 u118 118) 120) u128 128),Z7121,(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4646,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5321 u90 90) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2246,(R u122 Z6066 122),Z2246,Z2246⟩,⟨Z3441,(R Z7764 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4807 u76 76) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u93 Z1580 93),(R (R Z5467 u106 106) u114 114),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2459,(R u122 Z6434 122),Z2459,Z2459⟩,Z3733⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R Z5086 u84 84) u90 90) u124 124),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1822,(R (R Z5674 u107 107) u114 114),Z1822,Z1822⟩,⟨(R u120 Z2698 120),Z6741,(R u120 Z2698 120),(R u120 Z2698 120)⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨Z926,(R (R Z5199 u90 90) u107 107),Z926,Z926⟩,⟨(R u7 Z1987 7),(R (R (R Z5805 u107 107) u114 114) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3031 57),Z7223,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4300 u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4691 u114 114),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u120 Z1217 120),(R Z5358 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2262,(R u122 Z6154 122),Z2262,Z2262⟩,Z3528⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4862 u76 76) u106 106) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1606,(R Z5488 u114 114),Z1606,Z1606⟩,⟨(R (R Z2504 u110 110) u128 128),(R u122 Z6510 122),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3783⟩,⟨⟨(R u71 Z736 71),(R Z5123 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1845,(R (R Z5696 u114 114) u124 124),Z1845,Z1845⟩,⟨(R u62 Z2781 62),Z6789,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R Z992 u28 28),Z5243,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2030,Z5834,Z2030,Z2030⟩,⟨Z3228,Z7412,Z3228,Z3228⟩,(R Z4363 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4442,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1051 93),(R Z5252 u114 114),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z5842 u114 114),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R Z3235 u64 64),Z7479,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4707,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1229 u84 84),(R (R Z5374 u90 90) u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R u122 Z6190 122),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,Z3546⟩,⟨⟨(R u65 Z424 65),(R (R Z4868 u76 76) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1637,(R (R Z5497 u114 114) u124 124),Z1637,Z1637⟩,⟨(R u57 Z2518 57),(R u122 (R Z6534 u28 28) 122),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3801⟩,⟨⟨(R u71 Z746 71),(R (R Z5132 u84 84) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1851,Z5704,Z1851,Z1851⟩,⟨Z2839,Z6814,Z2839,Z2839⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4506 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1097 u30 30),(R (R Z5283 u107 107) u124 124),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u120 Z2076 120),(R u122 Z5958 122),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3337,(R Z7593 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4766 u76 76) u84 84) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1366 u28 28),(R (R Z5395 u90 90) u124 124),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 Z2360 62),(R u122 Z6298 122),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3619⟩,⟨⟨(R Z540 u76 76),(R (R Z4893 u76 76) u114 114),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1692 65),(R Z5616 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2625,(R u122 Z6610 122),Z2625,Z2625⟩,Z3858⟩,⟨⟨(R u78 Z800 78),(R (R Z5161 u84 84) u107 107),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1869,(R Z5769 u106 106),Z1869,Z1869⟩,⟨Z2868,Z6979,Z2868,Z2868⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4599 u107 107) u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1139 7),(R Z5302 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,(R u122 Z6014 122),Z2196,Z2196⟩,⟨Z3386,Z7714,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4791 u76 76) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R Z5417 u90 90) u124 124),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2441,(R u122 Z6386 122),Z2441,Z2441⟩,Z3691⟩,⟨⟨Z599,(R Z5072 u84 84),Z599,Z599⟩,⟨Z1791,Z5649,Z1791,Z1791⟩,⟨Z2668,(R u122 Z6690 122),Z2668,Z2668⟩,Z3880⟩,⟨⟨Z877,(R (R (R Z5181 u84 84) u114 114) u124 124),Z877,Z877⟩,⟨(R u102 Z1957 102),(R Z5791 u107 107),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2944 57),Z7145,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4281 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4666 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5342 u90 90) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2251,(R u122 Z6086 122),Z2251,Z2251⟩,⟨Z3472,Z7808,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4832 u76 76) u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1586,(R Z5473 u107 107),Z1586,Z1586⟩,⟨(R Z2475 u64 64),(R u122 (R Z6454 u28 28) 122),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3741⟩,⟨⟨(R u7 Z707 7),(R Z5095 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1827,Z5680,Z1827,Z1827⟩,⟨Z2740,Z6746,Z2740,Z2740⟩,(R (R Z4010 u76 76) u106 106)⟩,⟨⟨(R Z966 u84 84),(R (R Z5206 u90 90) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),(R Z5813 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7253 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4311 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4450,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u93 Z1060 93),(R (R Z5268 u106 106) u107 107),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2061,Z5849,Z2061,Z2061⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),Z7517,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4731 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5378 u90 90) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2318,(R u122 Z6206 122),Z2318,Z2318⟩,Z3563⟩,⟨⟨Z454,(R (R Z4872 u76 76) u107 107),Z454,Z454⟩,⟨(R (R Z1654 u94 94) u128 128),Z5505,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2570,(R u122 (R Z6554 u28 28) 122),Z2570,Z2570⟩,Z3808⟩,⟨⟨Z758,(R Z5137 u84 84),Z758,Z758⟩,⟨Z1856,(R (R (R Z5755 u106 106) u107 107) u114 114),Z1856,Z1856⟩,⟨(R u120 Z2853 120),(R Z6843 u28 28),(R u120 Z2853 120),(R u120 Z2853 120)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4564 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1102 u30 30),Z5287,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2099 57),(R u122 Z5970 122),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3353,Z7608,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4774 u76 76) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1388 u89 89),(R Z5399 u90 90),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2404,(R u122 Z6330 122),Z2404,Z2404⟩,Z3642⟩,⟨⟨Z547,(R (R Z4903 u76 76) u124 124),Z547,Z547⟩,⟨Z1726,(R Z5626 u114 114),Z1726,Z1726⟩,⟨Z2634,(R u122 Z6630 122),Z2634,Z2634⟩,Z3862⟩,⟨⟨(R u1 Z819 1),(R (R Z5166 u84 84) u114 114),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1894 u38 38),(R (R Z5774 u106 106) u114 114),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u120 Z2911 120),(R Z7043 u28 28),(R u120 Z2911 120),(R u120 Z2911 120)⟩,Z4226⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4618 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R Z5312 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2209,(R u122 Z6038 122),Z2209,Z2209⟩,⟨Z3417,(R Z7737 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4795 u76 76) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1553,(R Z5444 u106 106),Z1553,Z1553⟩,⟨(R Z2450 u107 107),(R u122 Z6406 122),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3708⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R Z1815 u107 107),(R Z5665 u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2675,Z6731,Z2675,Z2675⟩,Z3885⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5188 u84 84) u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R Z5796 u107 107) u114 114),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7156,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R Z4287 u90 90)⟩⟩,⟨⟨⟨Z162,(R Z4675 u114 114),Z162,Z162⟩,⟨Z1196,(R Z5348 u90 90),Z1196,Z1196⟩,⟨Z2255,(R u122 Z6102 122),Z2255,Z2255⟩,⟨Z3501,Z7828,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4843 u76 76) u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u93 Z1591 93),(R Z5477 u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2480 u64 64),(R u122 Z6478 122),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3762⟩,⟨⟨(R u7 Z716 7),(R (R Z5100 u84 84) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1831,Z5686,Z1831,Z1831⟩,⟨Z2745,Z6757,Z2745,Z2745⟩,(R Z4022 u76 76)⟩,⟨⟨Z974,Z5214,Z974,Z974⟩,⟨(R u71 Z2013 71),(R Z5821 u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7279,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4335 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4466,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,(R Z5272 u106 106),Z1076,Z1076⟩,⟨(R u120 (R u102 Z2068 102) 120),(R (R Z5858 u114 114) u124 124),(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨Z3318,(R Z7530 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z247,(R (R Z4755 u76 76) u84 84),Z247,Z247⟩,⟨Z1341,(R (R Z5383 u90 90) u107 107),Z1341,Z1341⟩,⟨Z2336,(R u122 Z6222 122),Z2336,Z2336⟩,Z3569⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z4881 u76 76) u124 124),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1659,Z5594,Z1659,Z1659⟩,⟨(R Z2582 u58 58),(R u122 Z6570 122),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3823⟩,⟨⟨(R Z779 u14 14),(R (R (R Z5151 u84 84) u106 106) u114 114),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1860,(R (R Z5760 u106 106) u107 107),Z1860,Z1860⟩,⟨(R u120 Z2857 120),Z6859,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R Z4168 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4574 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,(R Z5292 u114 114),Z1114,Z1114⟩,⟨Z2149,(R u122 Z5986 122),Z2149,Z2149⟩,⟨Z3372,Z7623,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z321 71),(R Z4780 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1393 u89 89) u123 123),(R (R Z5404 u90 90) u114 114),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z2413,(R u122 Z6354 122),Z2413,Z2413⟩,Z3649⟩,⟨⟨Z553,(R Z5061 u84 84),Z553,Z553⟩,⟨(R u102 Z1751 102),Z5634,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2649,(R u122 Z6646 122),Z2649,Z2649⟩,Z3868⟩,⟨⟨(R u65 Z840 65),(R Z5171 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1900 102),(R Z5779 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z7072 u28 28),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,(R Z4247 u124 124)⟩⟩,⟨⟨⟨Z88,Z4635,Z88,Z88⟩,⟨(R u71 Z1161 71),(R (R Z5318 u90 90) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2243,(R u122 Z6054 122),Z2243,Z2243⟩,⟨Z3427,(R Z7757 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4803 u76 76) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1562,(R (R Z5464 u106 106) u107 107),Z1562,Z1562⟩,⟨Z2454,(R u122 Z6422 122),Z2454,Z2454⟩,Z3715⟩,⟨⟨(R u78 Z679 78),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1819,(R Z5671 u106 106),Z1819,Z1819⟩,⟨Z2682,(R Z6738 u28 28),Z2682,Z2682⟩,(R Z3939 u107 107)⟩,⟨⟨Z917,(R Z5195 u90 90),Z917,Z917⟩,⟨(R u7 Z1981 7),(R Z5801 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),Z7198,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4297 u90 90)⟩⟩,⟨⟨⟨Z166,(R (R Z4685 u114 114) u124 124),Z166,Z166⟩,⟨(R Z1207 u56 56),(R Z5355 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2259,(R u122 Z6138 122),Z2259,Z2259⟩,Z3515⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1597,(R Z5482 u114 114),Z1597,Z1597⟩,⟨Z2498,(R u122 Z6498 122),Z2498,Z2498⟩,Z3778⟩,⟨⟨(R u7 Z723 7),(R Z5120 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1836,Z5692,Z1836,Z1836⟩,⟨(R (R Z2769 u118 118) u125 125),Z6780,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4046 u76 76)⟩,⟨⟨Z982,(R Z5220 u124 124),Z982,Z982⟩,⟨(R u71 Z2021 71),(R Z5827 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z3191 62),(R Z7360 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4478 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1083,(R Z5277 u107 107),Z1083,Z1083⟩,⟨(R u120 (R u102 Z2072 102) 120),(R Z5868 u124 124),(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨Z3326,(R Z7578 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R (R Z4760 u76 76) u84 84),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1361,(R (R Z5389 u90 90) u107 107),Z1361,Z1361⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R u122 Z6262 122),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3575⟩,⟨⟨Z514,(R (R Z4887 u76 76) u124 124),Z514,Z514⟩,⟨(R u1 Z1672 1),(R (R Z5611 u106 106) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R u122 Z6594 122),Z2613,Z2613⟩,Z3833⟩,⟨⟨(R u78 Z788 78),(R (R Z5156 u84 84) u106 106),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1864,(R Z5764 u106 106),Z1864,Z1864⟩,⟨Z2862,Z6874,Z2862,Z2862⟩,(R (R Z4183 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4584 u106 106) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5297,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2159 u58 58),(R u122 Z5998 122),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3380,(R Z7693 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4786 u76 76) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R Z5410 u90 90) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2430,(R u122 Z6370 122),Z2430,Z2430⟩,Z3668⟩,⟨⟨Z561,(R Z5066 u84 84),Z561,Z561⟩,⟨Z1782,(R Z5639 u114 114),Z1782,Z1782⟩,⟨(R (R Z2663 u113 113) u123 123),(R u122 Z6666 122),(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩,Z3876⟩,⟨⟨Z864,(R (R Z5176 u84 84) u124 124),Z864,Z864⟩,⟨Z1914,(R Z5785 u106 106),Z1914,Z1914⟩,⟨(R u57 Z2938 57),(R Z7130 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4650 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5322 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2247,(R u122 Z6070 122),Z2247,Z2247⟩,⟨Z3443,(R Z7768 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z344 7),(R Z4809 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 Z1581 93),(R Z5468 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2461,(R u122 Z6438 122),Z2461,Z2461⟩,Z3735⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R (R Z5087 u84 84) u90 90),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨Z1823,(R Z5675 u107 107),Z1823,Z1823⟩,⟨(R (R (R Z2716 u84 84) u114 114) u124 124),Z6742,(R (R (R Z2716 u84 84) u114 114) u124 124),(R (R (R Z2716 u84 84) u114 114) u124 124)⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨Z938,(R Z5200 u90 90),Z938,Z938⟩,⟨(R u7 Z1990 7),(R (R Z5806 u107 107) u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),Z7241,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4305 u90 90) u124 124)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4694,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1222,(R Z5359 u90 90),Z1222,Z1222⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),(R u122 Z6162 122),(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,Z3530⟩,⟨⟨(R u1 Z401 1),(R (R Z4863 u76 76) u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1614,Z5490,Z1614,Z1614⟩,⟨(R Z2505 u128 128),(R u122 Z6514 122),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3784⟩,⟨⟨(R u71 Z739 71),(R (R Z5128 u84 84) u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1847,(R Z5697 u114 114),Z1847,Z1847⟩,⟨(R u62 Z2790 62),(R Z6796 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R Z995 u28 28),(R Z5248 u106 106),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R Z2052 u38 38),(R Z5837 u124 124),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3231,(R Z7413 u28 28),Z3231,Z3231⟩,Z4367⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25723 ok25723)
