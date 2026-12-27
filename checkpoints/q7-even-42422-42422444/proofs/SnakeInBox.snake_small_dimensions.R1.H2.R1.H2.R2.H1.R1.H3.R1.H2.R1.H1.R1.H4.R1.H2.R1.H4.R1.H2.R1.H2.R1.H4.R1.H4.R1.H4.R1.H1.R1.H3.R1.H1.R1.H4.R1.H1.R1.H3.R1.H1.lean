import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s33089 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060614168) (lf 90117) (lf 90117)) (node (lf 18144022470681) (lf 94562295316520) (lf 18144022470681) (lf 18144022470681)) (node (lf 46734412161093) (lf 1026940569324912730) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273269289) (lf 6272586621870053474326) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 79174032212100) (lf 102263910432826) (lf 79174032212100) (lf 79174032212100)) (node (lf 57727649128487) (lf 9150404810258172526636) (lf 57727649128487) (lf 57727649128487)) (node (lf 119310502109321) (lf 7305577260705321746440) (lf 119310502109321) (lf 119310502109321)) (node (lf 16712106168) (lf 972862188887408666) (lf 16712106168) (lf 16712106168))) (node (node (lf 1204243) (lf 1035913683047514136) (lf 1204243) (lf 1204243)) (node (lf 35737416605737) (lf 1026920777310011446) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307530437) (lf 7969822176946659196936) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162407) (lf 7231952432688632627242) (lf 3162407) (lf 3162407))) (node (node (lf 48930482233353) (lf 981902372551442456) (lf 48930482233353) (lf 48930482233353)) (node (lf 66524279136309) (lf 1035945568885194816) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853149) (lf 6789194529629104635916) (lf 14832853149) (lf 14832853149)) (lf 3211615))) (node (node (node (lf 1138823) (lf 1116978478823964700) (lf 1138823) (lf 1138823)) (node (lf 11476983971) (lf 1116992771199516712) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853765) (lf 1103500665089097736) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906726115) (lf 6789149499130388987926) (lf 15906726115) (lf 15906726115))) (node (node (lf 42334217805837) (lf 1026930675263766600) (lf 42334217805837) (lf 42334217805837)) (node (lf 1400875) (lf 7896161321232462676012) (lf 1400875) (lf 1400875)) (node (lf 8634058123378647646346) (lf 675614717204676616) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3252619) (lf 882793494874718240) (lf 3252619) (lf 3252619))) (node (node (lf 46731190542357) (lf 7516520472) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550840499) (lf 1035927977370370102) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748167) (lf 74773770780680) (lf 119311441748167) (lf 119311441748167)) (node (lf 3391797) (lf 909823888732012592) (lf 3391797) (lf 3391797))) (node (node (lf 120407060603027) (lf 85766202261532) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279021593) (lf 8043699260418551283784) (lf 66524279021593) (lf 66524279021593)) (node (lf 14765719712) (lf 7969669061156398088212) (lf 14765719712) (lf 14765719712)) (lf 3441003))) (node (node (node (lf 1409392645) (lf 94567060209708) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499013) (lf 954873077803057192) (lf 99517413499013) (lf 99517413499013)) (node (lf 98530627489893313900199942) (lf 1103490772168654896) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925351) (lf 7305793441184017317910) (lf 1925351) (lf 1925351))) (node (node (lf 253969) (lf 1035945571368353878) (lf 253969) (lf 253969)) (node (lf 1053944578863022218) (lf 837768494254080052) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8707854107422429315212) (lf 720650713478463496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3293453) (lf 7453277329477995986980) (lf 3293453) (lf 3293453))) (node (node (lf 7822230220957683957892) (lf 98963563118616) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973740197) (lf 918836586081779770) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972287513) (lf 6272568601973985820684) (lf 48933972287513) (lf 48933972287513)) (node (lf 3408193) (lf 909834883848290372) (lf 3408193) (lf 3408193))) (node (node (lf 88521223397525) (lf 9150404801462079504412) (lf 88521223397525) (lf 88521223397525)) (node (lf 12550824091) (lf 9150611991234194735176) (lf 12550824091) (lf 12550824091)) (node (lf 57731139264581) (lf 7231844334202947633172) (lf 57731139264581) (lf 57731139264581)) (lf 3473785))) (node (node (node (lf 73735) (lf 954862086109429812) (lf 73735) (lf 73735)) (node (lf 88858040197222780681601030) (lf 119854284357672) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57730333745223) (lf 6051162634893771505672) (lf 57730333745223) (lf 57730333745223)) (node (lf 134155586912434) (lf 7305649328194964455450) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1140957193) (lf 128651921064042) (lf 1140957193) (lf 1140957193)) (node (lf 97318390243469) (lf 954862084565925940) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 7969741112153366380552) (lf 14295916739) (lf 14295916739)) (node (lf 3408153) (lf 7231952430489609371686) (lf 3408153) (lf 3408153))) (node (node (lf 13745439023113) (lf 7516717080) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104703966975552176150) (lf 1035937872303685696) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16711885001) (lf 7231844329804901122060) (lf 16711885001) (lf 16711885001)) (lf 3457357)) (node (node (lf 8117414155484147122316) (lf 7896161312436369653788) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187618644951072) (lf 9150548947436481200212) (lf 1441187618644951072) (lf 1441187618644951072)) (node (lf 57731273252903) (lf 7231952420594004721684) (lf 57731273252903) (lf 57731273252903)) (lf 94567060045848)))) (node (node (node (node (lf 155659) (lf 810733703893778460) (lf 155659) (lf 155659)) (node (lf 10625612834976808763408) (lf 1026915279751708712) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 55531042021381) (lf 1117012562409291866) (lf 55531042021381) (lf 55531042021381)) (node (lf 66527500738633) (lf 693636812966674454) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 109960827576454) (lf 116557292929088) (lf 109960827576454) (lf 109960827576454)) (node (lf 31339370061861) (lf 918828887084367916) (lf 31339370061861) (lf 31339370061861)) (node (lf 50033081294923) (lf 666607518621007880) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007229) (lf 7305658338692754096160) (lf 2007229) (lf 2007229))) (node (node (lf 10134659219) (lf 94560953106456) (lf 10134659219) (lf 10134659219)) (node (lf 91880723694654925561987088) (lf 1116992771199598646) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307415701) (lf 7453367386077380771848) (lf 119311307415701) (lf 119311307415701)) (node (lf 3309863) (lf 882798992432857130) (lf 3309863) (lf 3309863))) (node (node (lf 84628054252196339615170568) (lf 1117010363385823256) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339772715033) (lf 1026940568519524416) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832804045) (lf 7305739392490930634764) (lf 14832804045) (lf 14832804045)) (lf 3342687))) (node (node (node (lf 1204363) (lf 9060220968) (lf 1204363) (lf 1204363)) (node (lf 15235113123) (lf 1116994970222805032) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311429) (lf 1103483073708097556) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442827) (lf 6494019608349008805910) (lf 15772442827) (lf 15772442827))) (node (node (lf 81000834017453136196747268) (lf 109960491827272) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 58827831894059) (lf 963864885774172204) (lf 58827831894059) (lf 58827831894059)) (node (lf 182524098199620) (lf 6272586614173472079880) (lf 182524098199620) (lf 182524098199620)) (node (lf 3514795) (lf 6494001601647080685604) (lf 3514795) (lf 3514795))) (node (node (lf 83418980732527781374738436) (lf 900814488306286616) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388643) (lf 1116992771199991862) (lf 12282388643) (lf 12282388643)) (node (lf 118761685926086) (lf 6051198665889813790732) (lf 118761685926086) (lf 118761685926086)) (node (lf 3522869) (lf 7453376419664914595896) (lf 3522869) (lf 3522869))) (node (node (lf 6862900449933387776138) (lf 85769423487004) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 136351858475188) (lf 8486457146985404858440) (lf 136351858475188) (lf 136351858475188)) (node (lf 7181492323) (lf 6125012668180596998164) (lf 7181492323) (lf 7181492323)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 963864887317676076) (lf 4630814725) (lf 4630814725)) (node (lf 810742502000967812) (lf 1117002666804314152) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217821735768159698950) (lf 134702523285560) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974947) (lf 891795195900248086) (lf 974947) (lf 974947))) (node (node (lf 385031) (lf 1117012563684425818) (lf 385031) (lf 385031)) (node (lf 24741897609229) (lf 954862082686713908) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679561) (lf 6493992579054663139336) (lf 1679561) (lf 1679561)) (node (lf 3260687) (lf 7305739405685070168100) (lf 3260687) (lf 3260687))) (node (node (lf 84022336846697872777953286) (lf 1116992771199516696) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916265447589) (lf 963872582355566650) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691760790363645214744) (lf 6125012663782550487052) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3342661) (lf 7969903275824812474438) (lf 3342661) (lf 3342661))) (node (node (lf 103914386186389) (lf 900805692213428252) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107373) (lf 1117002666804641864) (lf 12685107373) (lf 12685107373)) (node (lf 13134550210374361710628) (lf 720657311219318804) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3219847))) (node (node (node (lf 1122439) (lf 1035926879402246196) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 1117018059967332392) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166948361) (lf 6789032397843495747592) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007221) (lf 7453232287984164061210) (lf 2007221) (lf 2007221))) (node (node (lf 3288473609) (lf 136348770959472) (lf 3288473609) (lf 3288473609)) (node (lf 103915460010125) (lf 8486529193584326639668) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134419) (lf 6789167505832317108232) (lf 14430134419) (lf 14430134419)) (node (lf 3195163) (lf 828753597209968678) (lf 3195163) (lf 3195163))) (node (node (lf 31338296188951) (lf 981894675969933336) (lf 31338296188951) (lf 31338296188951)) (node (lf 12416639143) (lf 954875276826345536) (lf 12416639143) (lf 12416639143)) (node (lf 1558297154224275482) (lf 7969732107153134878732) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3424597)) (node (node (lf 2214846487) (lf 9150539909450900865052) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 9150611997831264501844) (lf 5033746499) (lf 5033746499)) (node (lf 127008828350631) (lf 828743701605318676) (lf 127008828350631) (lf 127008828350631)) (lf 9328656408)))) (node (node (node (node (lf 548883) (lf 954848891969896476) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 1116987273641295912) (lf 1335331) (lf 1335331)) (node (lf 117111478853827) (lf 1117018059967430756) (lf 117111478853827) (lf 117111478853827)) (node (lf 66528037642281) (lf 7231844335302459260950) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 221195) (lf 126450682822667) (lf 221195) (lf 221195)) (node (lf 57728185999397) (lf 1053936877918748716) (lf 57728185999397) (lf 57728185999397)) (node (lf 99740291179273090748661770) (lf 6124994647185017716744) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 134156258083004) (lf 792721502327144480) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 10403111059) (lf 109955994943512) (lf 10403111059) (lf 10403111059)) (node (lf 11879678096) (lf 9150539923744552026166) (lf 11879678096) (lf 11879678096)) (node (lf 9002984002601856041108) (lf 7453376393276635529224) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195179) (lf 7453313364872084783152) (lf 3195179) (lf 3195179))) (node (node (lf 32437673631771) (lf 125351842578456) (lf 32437673631771) (lf 32437673631771)) (node (lf 35737953542169) (lf 1117012562409111616) (lf 35737953542169) (lf 35737953542169)) (node (lf 1576312102422495262) (lf 882782499758440460) (lf 1576312102422495262) (lf 1576312102422495262)) (lf 3424613))) (node (node (node (lf 1597587) (lf 119855827861544) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 117653516058664) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 134700510019610) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1062978719843958954) (lf 7305703369191469744150) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 112711552868493) (lf 963886877550231636) (lf 112711552868493) (lf 112711552868493)) (node (lf 102815948431523) (lf 1026915280557473836) (lf 102815948431523) (lf 102815948431523)) (node (lf 13758980237) (lf 7969687068957837836296) (lf 13758980237) (lf 13758980237)) (node (lf 3227913) (lf 747687705076613156) (lf 3227913) (lf 3227913))) (node (node (lf 99516339626117) (lf 1026915279751708696) (lf 99516339626117) (lf 99516339626117)) (node (lf 6863008549520194945170) (lf 1053944574500143162) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777753) (lf 6789068428839538032652) (lf 1777753) (lf 1777753)) (node (lf 3522871) (lf 7969903268128231079992) (lf 3522871) (lf 3522871))) (node (node (lf 8043618172539877081226) (lf 7822194192156302082076) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1531963) (lf 8634040106774604464200) (lf 1531963) (lf 1531963)) (node (lf 15369789603) (lf 7305604288900155785236) (lf 15369789603) (lf 15369789603)) (lf 3391859))) (node (node (node (lf 13221568645) (lf 94567329038380) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 1117004865827602472) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 1103500669249847366) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811059) (lf 6051252716781923729434) (lf 811059) (lf 811059))) (node (node (lf 81605370723245044590002182) (lf 125353386180708) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 1053941275965259828) (lf 97318390292645) (lf 97318390292645)) (node (lf 13691846800) (lf 7453223270889304653832) (lf 13691846800) (lf 13691846800)) (node (lf 3195157) (lf 891802893152731172) (lf 3195157) (lf 3195157))) (node (node (lf 118209782145171) (lf 109955995140120) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424759972) (lf 9150620990736868098106) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384981) (lf 7305604284502109274124) (lf 14564384981) (lf 14564384981)) (node (lf 3260743) (lf 108858631241798) (lf 3260743) (lf 3260743))) (node (node (lf 103914654638229) (lf 1026906483658850332) (lf 103914654638229) (lf 103914654638229)) (node (lf 12684992669) (lf 9150548943038434689100) (lf 12684992669) (lf 12684992669)) (node (lf 125909316706469) (lf 6494001592850987663380) (lf 125909316706469) (lf 125909316706469)) (lf 112159246352395))) (node (node (node (lf 1122313) (lf 100064618348598) (lf 1122313) (lf 1122313)) (node (lf 126456052375686) (lf 136347495825448) (lf 126456052375686) (lf 126456052375686)) (node (lf 13490512069) (lf 5534689829625983565832) (lf 13490512069) (lf 13490512069)) (node (lf 7986798679) (lf 792718203792261146) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456909) (lf 819740897712504856) (lf 11879456909) (lf 11879456909)) (node (lf 8707655931444491223180) (lf 1053941276368257076) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1744981) (lf 765686710423339016) (lf 1744981) (lf 1744981)) (node (lf 3375389) (lf 882796793409601574) (lf 3375389) (lf 3375389))) (node (node (lf 48932092846103) (lf 1117002666804314136) (lf 48932092846103) (lf 48932092846103)) (node (lf 12282388631) (lf 963886874261880896) (lf 12282388631) (lf 12282388631)) (node (lf 120960977617098) (lf 7305658327697637818380) (lf 120960977617098) (lf 120960977617098)) (lf 3178841)) (node (node (lf 6375596055) (lf 8486529180390187106332) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 981902374027870294) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755045) (lf 882786897804951572) (lf 66527500755045) (lf 66527500755045)) (lf 116557292929048)))) (node (node (node (node (lf 1138821) (lf 1035913685262712860) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 98963563118632) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 1103463281693196296) (lf 125908377182403) (lf 125908377182403)) (node (lf 1925227) (lf 6125057705276382412822) (lf 1925227) (lf 1925227))) (node (node (lf 1269899) (lf 136348502523968) (lf 1269899) (lf 1269899)) (node (lf 57727649128457) (lf 7896107278036934131756) (lf 57727649128457) (lf 57727649128457)) (node (lf 129207314768067) (lf 7231799291609604079624) (lf 129207314768067) (lf 129207314768067)) (node (lf 3162371) (lf 828750298675085344) (lf 3162371) (lf 3162371))) (node (node (lf 14161240211) (lf 119852807553048) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 9150566945342316298294) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 7969903241739952013320) (lf 52232775721031) (lf 52232775721031)) (node (lf 3457325) (lf 7969876242132420296752) (lf 3457325) (lf 3457325))) (node (node (lf 85232590957989897410068490) (lf 1117021358502264856) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 66524279119897) (lf 1117019159478976576) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810649) (lf 6124994653782087483412) (lf 1810649) (lf 1810649)) (lf 3408231))) (node (node (node (lf 872488965) (lf 9329049640) (lf 872488965) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 128649974513704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 1103483074916057126) (lf 1630279) (lf 1630279)) (node (lf 15906676941) (lf 7305739397988488773654) (lf 15906676941) (lf 15906676941))) (node (node (lf 7526974222789667537028) (lf 1117009265149542484) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 837764100167843978) (lf 1116987273641852972) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13758931085) (lf 7231844327605877866504) (lf 13758931085) (lf 13758931085)) (node (lf 3178765) (lf 765702103586127908) (lf 3178765) (lf 3178765))) (node (node (lf 810733704834072708) (lf 98960341893144) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11363446580124630417428) (lf 8043681238323460374586) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 66526426882121) (lf 7969660049559096819724) (lf 66526426882121) (lf 66526426882121)) (node (lf 3473723) (lf 101162049847352) (lf 3473723) (lf 3473723))) (node (node (lf 15944730714125) (lf 8412526031313100505116) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414162721943142426) (lf 981894677446475848) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772442819) (lf 6125039689778361270292) (lf 15772442819) (lf 15772442819)) (lf 3252619))) (node (node (node (lf 11074183301) (lf 819754097288069172) (lf 11074183301) (lf 11074183301)) (node (lf 30239724216359) (lf 1026938369496236072) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 5460866824533992112136) (lf 1646665) (lf 1646665)) (node (lf 2007219) (lf 6789122479731647971354) (lf 2007219) (lf 2007219))) (node (node (lf 1302667) (lf 126451354222603) (lf 1302667) (lf 1302667)) (node (lf 95119232770189) (lf 900818889037381684) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933395) (lf 6789149491433807593480) (lf 5704933395) (lf 5704933395)) (node (lf 3227927) (lf 6789194543922755797030) (lf 3227927) (lf 3227927))) (node (node (lf 963870385950048390) (lf 119852807749656) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9002857885867424645268) (lf 954873077803057216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16711885015) (lf 6125039685380314759180) (lf 16711885015) (lf 16711885015)) (lf 3162443)) (node (node (lf 6936696433977169445004) (lf 8486403079600620503068) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1532063) (lf 9150639015030982262860) (lf 1532063) (lf 1532063)) (node (lf 1099004218327990436) (lf 6494019607249497178132) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 85770966892568))) (node (node (node (lf 79791760533807327459983364) (lf 1116992772206690358) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 810742498443296812) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512009) (lf 6124985639985762959368) (lf 13490512009) (lf 13490512009)) (node (lf 8121032793) (lf 7305793443383040573466) (lf 8121032793) (lf 8121032793))) (node (node (lf 1187977) (lf 954848888546885656) (lf 1187977) (lf 1187977)) (node (lf 3288719403) (lf 9150422830154240180278) (lf 3288719403) (lf 3288719403)) (node (lf 12544182333624451366932) (lf 7969786148149640167432) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3211553) (lf 972868785957175334) (lf 3211553) (lf 3211553))) (node (node (lf 31337759285257) (lf 1026937269984591896) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 116555749425216) (lf 1515577) (lf 1515577)) (node (lf 120410617757850) (lf 6789167508031340363788) (lf 120410617757850) (lf 120410617757850)) (lf 3440987)) (node (node (lf 10671579287) (lf 9150620974244193681436) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 9150611998930776129622) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243913) (lf 891794097059708948) (lf 62129454243913) (lf 62129454243913)) (lf 119856096296984))))) (node (node (node (node (node (lf 155653) (lf 9329049624) (lf 155653) (lf 155653)) (node (lf 18143888220177) (lf 900814488306286632) (lf 18143888220177) (lf 18143888220177)) (node (lf 55530505183301) (lf 9150612001129799385178) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642341) (lf 6789095455934860443670) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 900799099506311300) (lf 1116994971498381370) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31338833174537) (lf 8412553061706957799468) (lf 31338833174537) (lf 31338833174537)) (node (lf 14564270217) (lf 7453151213295266594824) (lf 14564270217) (lf 14564270217)) (node (lf 136905573990584) (lf 7305649331493499338784) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1543675923) (lf 1053928081825431576) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672361) (lf 1035927976698970166) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307530389) (lf 828737104535552008) (lf 119311307530389) (lf 119311307530389)) (node (lf 3211559) (lf 7305739408983605051434) (lf 3211559) (lf 3211559))) (node (node (lf 48932092911641) (lf 1035945568885194776) (lf 48932092911641) (lf 48932092911641)) (node (lf 35737953558569) (lf 1053959967663112256) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810645) (lf 7969786150348663422988) (lf 1810645) (lf 1810645)) (lf 3244383))) (node (node (node (lf 1204359) (lf 94567328481320) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 102258876825640) (lf 12013854883) (lf 12013854883)) (node (lf 125907571875973) (lf 134699302060040) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906726091) (lf 7305658333195195957270) (lf 15906726091) (lf 15906726091))) (node (node (lf 80999653353768227677749252) (lf 1035937874518523976) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 32438747504683) (lf 954857686519414828) (lf 32438747504683) (lf 32438747504683)) (node (lf 1053962173196812426) (lf 675614717875765256) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 3260675) (lf 7453376406470775062560) (lf 3260675) (lf 3260675))) (node (node (lf 46732801155093) (lf 136347495235608) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170915) (lf 9150620988537844842550) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 5534689831825006821388) (lf 119311441748119) (lf 119311441748119)) (node (lf 3424565) (lf 972874283515314224) (lf 3424565) (lf 3424565))) (node (node (lf 120409073885339) (lf 954848888546983964) (lf 120409073885339) (lf 120409073885339)) (node (lf 136901614297269) (lf 918844282663174216) (lf 136901614297269) (lf 136901614297269)) (node (lf 1859683) (lf 675621314945531924) (lf 1859683) (lf 1859683)) (lf 3457387))) (node (node (node (lf 2483134469) (lf 94567328645164) (lf 2483134469) (lf 2483134469)) (node (lf 125906229502117) (lf 1026930672914726952) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 1103489673193881656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1917158) (lf 882787996645490710) (lf 1917158) (lf 1917158))) (node (node (lf 385041) (lf 117656804786262) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 9150422829054728552500) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 720650714149552136) (lf 5302214727) (lf 5302214727)) (node (lf 3326221) (lf 7969786163542802956324) (lf 3326221) (lf 3326221))) (node (node (lf 954862087519248516) (lf 1116991671687872536) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101716973740181) (lf 9150503897146556252218) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426865689) (lf 6493929530858903093260) (lf 66526426865689) (lf 66526426865689)) (node (lf 3440961) (lf 972885277960503364) (lf 3440961) (lf 3440961))) (node (node (lf 88521223397517) (lf 837755296893321244) (lf 88521223397517) (lf 88521223397517)) (node (lf 12550758555) (lf 1035937872975020104) (lf 12550758555) (lf 12550758555)) (node (lf 57731139018789) (lf 7305631310497920057364) (lf 57731139018789) (lf 57731139018789)) (lf 3506553))) (node (node (node (lf 188423) (lf 954862086377865268) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 1117012562409111592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964745) (lf 6124949611188743929864) (lf 48933166964745) (lf 48933166964745)) (node (lf 2040053) (lf 6494001596149522546714) (lf 2040053) (lf 2040053))) (node (node (lf 2214731789) (lf 128652189499498) (lf 2214731789) (lf 2214731789)) (node (lf 130304007577765) (lf 9150539922645040398388) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916691) (lf 747672311242735624) (lf 14295916691) (lf 14295916691)) (node (lf 3490073) (lf 7305739406784581795878) (lf 3490073) (lf 3490073))) (node (node (lf 31337759301653) (lf 136347495432216) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416639155) (lf 1053952271081603136) (lf 12416639155) (lf 12416639155)) (node (lf 1117012018962530504) (lf 7305631306099873546252) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3490125)) (node (node (lf 8117414157133615890572) (lf 8043735265026314502172) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1597507) (lf 981901274516242516) (lf 1597507) (lf 1597507)) (node (lf 13208400238713586335782) (lf 7305739396888977145876) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 94567328481304)))) (node (node (node (node (lf 286731) (lf 810733704162213916) (lf 286731) (lf 286731)) (node (lf 10805829789) (lf 1035922479140667432) (lf 10805829789) (lf 10805829789)) (node (lf 97926090784102505085681668) (lf 1035953266137808996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500738601) (lf 6125039690877872898070) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 109960827576452) (lf 116557561364544) (lf 109960827576452) (lf 109960827576452)) (node (lf 26940786647049) (lf 954857684640202796) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979623499) (lf 5682272789415183171592) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941725) (lf 747685506053357600) (lf 1941725) (lf 1941725))) (node (node (lf 10403094675) (lf 98959536488472) (lf 10403094675) (lf 10403094675)) (node (lf 91882494582086001678942224) (lf 8486403093894271664182) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510330671253) (lf 7969876220142187741192) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326247) (lf 972870984980430890) (lf 3326247) (lf 3326247))) (node (node (lf 84628054252200188107210760) (lf 119854284357656) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 66524279136297) (lf 1035947767908483136) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832803997) (lf 7969822179145682452492) (lf 14832803997) (lf 14832803997)) (lf 3514795))) (node (node (node (lf 1335435) (lf 9328656424) (lf 1335435) (lf 1335435)) (node (lf 8338730055520019054755) (lf 109955995140136) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182341) (lf 1103483073842315286) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442795) (lf 6789167513528898502678) (lf 15772442795) (lf 15772442795))) (node (node (lf 95117487743109) (lf 1117002667811340360) (lf 95117487743109) (lf 95117487743109)) (node (lf 90067113590792198824411146) (lf 9150548925446248644652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980293) (lf 7231817306008113594376) (lf 13758980293) (lf 13758980293)) (node (lf 3547567) (lf 6789149506826970382372) (lf 3547567) (lf 3547567))) (node (node (lf 99516339626131) (lf 954857684640038936) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388627) (lf 900822184887844922) (lf 12282388627) (lf 12282388627)) (node (lf 118761685926038) (lf 6124985642184786214924) (lf 118761685926038) (lf 118761685926038)) (node (lf 3359031) (lf 7969885253729721565240) (lf 3359031) (lf 3359031))) (node (node (lf 8043492070650799079562) (lf 1116978477548240924) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136351858475188) (lf 954873079682203720) (lf 136351858475188) (lf 136351858475188)) (node (lf 15504023779) (lf 6272586620770541846548) (lf 15504023779) (lf 15504023779)) (lf 3457393))) (node (node (node (lf 9463472261) (lf 1026915282100977708) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682631049378) (lf 954875276826345512) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127007083520195) (lf 1103490773510832196) (lf 127007083520195) (lf 127007083520195)) (node (lf 974931) (lf 891795196571336726) (lf 974931) (lf 974931))) (node (node (lf 385055) (lf 1035953267681312868) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 963869282075672628) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758963857) (lf 6789140484234552836104) (lf 13758963857) (lf 13758963857)) (node (lf 3293455) (lf 7969822192339821985828) (lf 3293455) (lf 3293455))) (node (node (lf 84023517438318590189256710) (lf 102258876825624) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916265447573) (lf 981886980865081402) (lf 103916265447573) (lf 103916265447573)) (node (lf 103972048106303450790821912) (lf 6272586616372495335436) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3162439) (lf 909835983359918150) (lf 3162439) (lf 3162439))) (node (node (lf 121506572230805) (lf 954848888547180572) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685107357) (lf 954875278705459276) (lf 12685107357) (lf 12685107357)) (node (lf 1603336999258325028) (lf 6272631656766815633428) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3416479))) (node (node (node (lf 1237127) (lf 98965107114036) (lf 1237127) (lf 1237127)) (node (lf 100066766635142) (lf 126451354222632) (lf 100066766635142) (lf 100066766635142)) (node (lf 57729259970569) (lf 7305541231908302716936) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121147495) (lf 747682207518474266) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288604689) (lf 85764591550488) (lf 3288604689) (lf 3288604689)) (node (lf 130303739076749) (lf 1026919678603984948) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569923) (lf 7305676339897124077576) (lf 14698569923) (lf 14698569923)) (node (lf 3244315) (lf 828753597881057318) (lf 3244315) (lf 3244315))) (node (node (lf 48930482233367) (lf 1026930672914726936) (lf 48930482233367) (lf 48930482233367)) (node (lf 12416639127) (lf 963882476215304256) (lf 12416639127) (lf 12416639127)) (node (lf 1558295504352788506) (lf 738667311682322444) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3473749)) (node (node (lf 6375612447) (lf 8043744272225569259548) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 9150621005030519259220) (lf 13356277955) (lf 13356277955)) (node (lf 15503777959) (lf 828743702276407316) (lf 15503777959) (lf 15503777959)) (lf 109960223064088)))) (node (node (node (node (lf 548899) (lf 954848892238331932) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 819754091852234792) (lf 2617548835) (lf 2617548835)) (node (lf 125907571876035) (lf 9150639029324633423974) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129453998121) (lf 7305631311597431685142) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 352267) (lf 128651921014848) (lf 352267) (lf 352267)) (node (lf 57727112224777) (lf 94565516705836) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233317385788735498) (lf 6272568599774962565128) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 991345) (lf 7231952427191074488352) (lf 991345) (lf 991345))) (node (node (lf 12013723795) (lf 112155286634520) (lf 12013723795) (lf 12013723795)) (node (lf 11879678096) (lf 8486466144289054965814) (lf 11879678096) (lf 11879678096)) (node (lf 9003002017000365523092) (lf 7969885227341442498568) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244331) (lf 7969822198936891752496) (lf 3244331) (lf 3244331))) (node (node (lf 50031738724379) (lf 1117018059967332376) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524816023605) (lf 125351842578496) (lf 66524816023605) (lf 66524816023605)) (node (lf 1576312102422429726) (lf 891789699013197836) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3457381))) (node (node (node (lf 1597603) (lf 125353654517800) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 119852807749672) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670170696942895236) (lf 1103490771094913056) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726117) (lf 7969786155846221561878) (lf 15906726117) (lf 15906726117))) (node (node (lf 95118293049477) (lf 1035944471588290644) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204227498147) (lf 9150611975841031946284) (lf 129204227498147) (lf 129204227498147)) (node (lf 130305886871749) (lf 6125039683181291503624) (lf 130305886871749) (lf 130305886871749)) (node (lf 3260681) (lf 6494019616045590200356) (lf 3260681) (lf 3260681))) (node (node (lf 117108525670533) (lf 94565516541976) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482805) (lf 102262098100282) (lf 1482805) (lf 1482805)) (node (lf 48934106603593) (lf 7231790286609372577804) (lf 48934106603593) (lf 48934106603593)) (node (lf 3359035) (lf 909828286778523704) (lf 3359035) (lf 3359035))) (node (node (lf 1286173) (lf 8412490002516081475612) (lf 1286173) (lf 1286173)) (node (lf 32439015923739) (lf 963880278936961096) (lf 32439015923739) (lf 32439015923739)) (node (lf 15772475619) (lf 7969687075554907602964) (lf 15772475619) (lf 15772475619)) (lf 3424627))) (node (node (node (lf 10000375941) (lf 1116987273641295879) (lf 10000375941) (lf 10000375941)) (node (lf 1026919682631049348) (lf 1026937269984591912) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8486466154191170060422) (lf 134703462809670) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 679987) (lf 6125039693076896153626) (lf 679987) (lf 679987))) (node (node (lf 1187979) (lf 125353654616164) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 98963563216948) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 7969732104954111623176) (lf 1728595) (lf 1728595)) (node (lf 3227925) (lf 972867686445547556) (lf 3227925) (lf 3227925))) (node (node (lf 118209782210711) (lf 112155286831128) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424759956) (lf 9150639005135377612858) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441764553) (lf 7453178237092054122508) (lf 119311441764553) (lf 119311441764553)) (node (lf 3293511) (lf 972888577166475338) (lf 3293511) (lf 3293511))) (node (node (lf 103914654638221) (lf 1053928081825726492) (lf 103914654638221) (lf 103914654638221)) (node (lf 851282596235411612) (lf 9150566957436944203852) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 130307497435301) (lf 6789149498030877360148) (lf 130307497435301) (lf 130307497435301)) (lf 117656804573195))) (node (node (node (lf 40134926016521) (lf 900819990092513334) (lf 40134926016521) (lf 40134926016521)) (node (lf 1035927981061849222) (lf 810742495222071340) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502125765) (lf 5682263782215928414216) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798647) (lf 7305739400187512029210) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187981) (lf 85766202163224) (lf 1187981) (lf 1187981)) (node (lf 8707709976289488486540) (lf 9150639001836842729524) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933972254741) (lf 6789194527430081380360) (lf 48933972254741) (lf 48933972254741)) (node (lf 3440925) (lf 7969885243834116915238) (lf 3440925) (lf 3440925))) (node (node (lf 18143619751945) (lf 954875276826345496) (lf 18143619751945) (lf 18143619751945)) (node (lf 100617327796375) (lf 981901273039798336) (lf 100617327796375) (lf 100617327796375)) (node (lf 120960977617050) (lf 7969741114352389636108) (lf 120960977617050) (lf 120960977617050)) (lf 3277145)) (node (node (lf 10805829787) (lf 1026906484464451612) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 9150566962934502342742) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498697) (lf 7453376399873705295892) (lf 57731273498697) (lf 57731273498697)) (lf 116557561364504)))) (node (node (node (node (lf 1204357) (lf 85770967580700) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 1116991671687872552) (lf 11476967587) (lf 11476967587)) (node (lf 117111747322053) (lf 1103464381204840456) (lf 117111747322053) (lf 117111747322053)) (node (lf 199018786078794) (lf 6272631657866327261206) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 1400971) (lf 136348770959424) (lf 1400971) (lf 1400971)) (node (lf 57728185999369) (lf 900814490990870572) (lf 57728185999369) (lf 57728185999369)) (node (lf 981896882577490058) (lf 7305586267904576503816) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3187075) (lf 828750299346173984) (lf 3187075) (lf 3187075))) (node (node (lf 7748434236364146507923) (lf 125351036780568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 8486529194683838267446) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 909801897828368392) (lf 52232775720983) (lf 52232775720983)) (node (lf 3522861) (lf 882802290967740464) (lf 3522861) (lf 3522861))) (node (node (lf 102815008792731) (lf 136347495825432) (lf 102815008792731) (lf 102815008792731)) (node (lf 35737953443865) (lf 128650377510976) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832836769) (lf 6493929535256949604372) (lf 14832836769) (lf 14832836769)) (lf 3342697))) (node (node (node (lf 1409359877) (lf 136348502523944) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499043) (lf 7516717096) (lf 99517413499043) (lf 99517413499043)) (node (lf 47833655337027) (lf 1103490771497566246) (lf 47833655337027) (lf 47833655337027)) (node (lf 15906676909) (lf 7969822184643240591382) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046280383705464964) (lf 981902375571374166) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1053936882281627786) (lf 819754092523339828) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14832738445) (lf 7305631303900850290696) (lf 14832738445) (lf 14832738445)) (node (lf 3195149) (lf 6789194542823244169252) (lf 3195149) (lf 3195149))) (node (node (lf 954848892909928580) (lf 900818886352863256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1387137825643986964) (lf 8486403096093294919738) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106505241) (lf 666609716973174796) (lf 48934106505241) (lf 48934106505241)) (node (lf 3506491) (lf 7969885260326791331908) (lf 3506491) (lf 3506491))) (node (node (lf 18143888187405) (lf 810733702350274588) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107371) (lf 9150566955237920948296) (lf 12685107371) (lf 12685107371)) (node (lf 15772442787) (lf 6272613642368306118676) (lf 15772442787) (lf 15772442787)) (lf 3375481))) (node (node (node (lf 13221666949) (lf 98965106720820) (lf 13221666949) (lf 13221666949)) (node (lf 56628540153895) (lf 117655261069352) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166964805) (lf 5534653800828964536328) (lf 48933166964805) (lf 48933166964805)) (node (lf 1859795) (lf 7231844337501482516506) (lf 1859795) (lf 1859795))) (node (node (lf 1302663) (lf 126453166243942) (lf 1302663) (lf 1302663)) (node (lf 130303739125925) (lf 7822338320538517733428) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107619411) (lf 7231871349203642138632) (lf 6107619411) (lf 6107619411)) (node (lf 3277079) (lf 7305703377987562766374) (lf 3277079) (lf 3277079))) (node (node (lf 963870386419851398) (lf 125351036977176) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1499191) (lf 963880277192015936) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 6272613637970259607564) (lf 136903762043081) (lf 136903762043081)) (lf 3195211)) (node (node (lf 8117288054694580748428) (lf 900805694897848348) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1499295) (lf 1117004865827897420) (lf 1499295) (lf 1499295)) (node (lf 9003074083391570215076) (lf 7231916391796985692180) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 85771235328024))) (node (node (node (lf 79791760605864921497911300) (lf 1116992772475125814) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 9150395803058917769260) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125705) (lf 6493920521460625080328) (lf 119310502125705) (lf 119310502125705)) (node (lf 8121032761) (lf 882790196339834906) (lf 8121032761) (lf 8121032761))) (node (node (lf 11879587985) (lf 963856087935844376) (lf 11879587985) (lf 11879587985)) (node (lf 3288719399) (lf 900819985864589366) (lf 3288719399) (lf 3288719399)) (node (lf 1531270608053633044) (lf 792708308187611144) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244321) (lf 6789194546121779052586) (lf 3244321) (lf 3244321))) (node (node (lf 48929945329673) (lf 1035944469373550616) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558581) (lf 1117009263874179136) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810651) (lf 7453250294686092181516) (lf 1810651) (lf 1810651)) (lf 3473755)) (node (node (lf 1302683) (lf 9150638988642703196188) (lf 1302683) (lf 1302683)) (node (lf 15235375299) (lf 1035945569556414550) (lf 15235375299) (lf 15235375299)) (node (lf 62129454243881) (lf 909808495569223700) (lf 62129454243881) (lf 62129454243881)) (lf 125353386082328))))) (node (node (node (node (node (lf 286725) (lf 136348502523928) (lf 286725) (lf 286725)) (node (lf 35736342732825) (lf 954857684640038952) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042054213) (lf 9150621008329054142554) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454227529) (lf 7305604289999667413014) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 900799099506311300) (lf 109960223064128) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57728185999399) (lf 9150422824656682041388) (lf 57728185999399) (lf 57728185999399)) (node (lf 972888033719779464) (lf 7969660047360073564168) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2007277) (lf 6494001599448057430048) (lf 2007277) (lf 2007277))) (node (node (lf 1812111379) (lf 85769423388696) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446957) (lf 1053942375476887606) (lf 62126769446957) (lf 62126769446957)) (node (lf 117112149942421) (lf 828737105206640648) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227943) (lf 7969822195638356869162) (lf 3227943) (lf 3227943))) (node (node (lf 48932092846089) (lf 1053959967663112216) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953558553) (lf 117655261069376) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810637) (lf 792710507210866700) (lf 1810637) (lf 1810637)) (lf 3277151))) (node (node (node (lf 1335431) (lf 98965375057960) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 1026922976333217832) (lf 15235080355) (lf 15235080355)) (node (lf 125908377247941) (lf 1103463281961631756) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906726059) (lf 7969741119849947774998) (lf 15906726059) (lf 15906726059))) (node (node (lf 81000833945388945089052676) (lf 1035937874786959432) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58826892337187) (lf 9150539918246993887276) (lf 58826892337187) (lf 58826892337187)) (node (lf 1679437) (lf 5903651732698609958920) (lf 1679437) (lf 1679437)) (node (lf 3318163) (lf 891800694129475616) (lf 3318163) (lf 3318163))) (node (node (lf 46732801187861) (lf 810742494416699416) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 1053942375879884854) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 5682263784414951669772) (lf 119311441649815) (lf 119311441649815)) (node (lf 3473717) (lf 7305793459875714990136) (lf 3473717) (lf 3473717))) (node (node (lf 120409073901723) (lf 1026906483658653724) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416630964) (lf 9150503904843137646664) (lf 12416630964) (lf 12416630964)) (node (lf 6913040483) (lf 5903651739295679725588) (lf 6913040483) (lf 6913040483)) (lf 3506539))) (node (node (node (lf 4630618117) (lf 900814492534374444) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 1035937872303685672) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821732469624815622) (lf 1103490772705525816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161841) (lf 882787997316579350) (lf 7584161841) (lf 7584161841))) (node (node (lf 647185) (lf 1117010364392734806) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 900818886352961588) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 6125057697579801018376) (lf 6375989323) (lf 6375989323)) (node (lf 3162383) (lf 792723701350400036) (lf 3162383) (lf 3162383))) (node (node (lf 1237015) (lf 900819985864507416) (lf 1237015) (lf 1237015)) (node (lf 103915996995749) (lf 954865383100809274) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526426767385) (lf 6789077436038792790028) (lf 66526426767385) (lf 66526426767385)) (node (lf 3547567) (lf 972885278631592004) (lf 3547567) (lf 3547567))) (node (node (lf 103914654638235) (lf 837755300114546716) (lf 103914654638235) (lf 103914654638235)) (node (lf 846779546229620890) (lf 9150620998433449492552) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1603338648727339076) (lf 7453205263087864905748) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3539321))) (node (node (node (lf 319495) (lf 963869285364187188) (lf 319495) (lf 319495)) (node (lf 88859811120685952419553286) (lf 1035953265466703912) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 57729259986953) (lf 6272523563778688778248) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007269) (lf 6789149501329412243482) (lf 2007269) (lf 2007269))) (node (node (lf 3288473613) (lf 1117021359777448042) (lf 3288473613) (lf 3288473613)) (node (lf 103915728511117) (lf 981883682330198068) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698602707) (lf 747672311913824264) (lf 14698602707) (lf 14698602707)) (node (lf 3522841) (lf 7453313359374526644262) (lf 3522841) (lf 3522841))) (node (node (lf 48929945346069) (lf 918844280247222296) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107957927) (lf 109958679560256) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 7453205258689818394636) (lf 1794139) (lf 1794139)) (lf 3375445)) (node (node (lf 1302559) (lf 8412670146501176623132) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 9150566961834990714964) (lf 4765294659) (lf 4765294659)) (node (lf 15504007367) (lf 7453313349478921994260) (lf 15504007367) (lf 15504007367)) (lf 98965375057944)))) (node (node (node (node (lf 548875) (lf 85771235622940) (lf 548875) (lf 548875)) (node (lf 10805813393) (lf 1053936877918584872) (lf 10805813393) (lf 10805813393)) (node (lf 97926681079912863791333380) (lf 9150621013826612281444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139051561) (lf 6493974572352735019030) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1138699) (lf 117656804573248) (lf 1138699) (lf 1138699)) (node (lf 57727649128485) (lf 963864884029161516) (lf 57727649128485) (lf 57727649128485)) (node (lf 58829979639883) (lf 5903633718300100444168) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941693) (lf 7305676353091263610912) (lf 1941693) (lf 1941693))) (node (node (lf 12013707411) (lf 100059182333976) (lf 12013707411) (lf 12013707411)) (node (lf 11879678096) (lf 900819988549009462) (lf 11879678096) (lf 11879678096)) (node (lf 9003002018649834406084) (lf 882780300064096264) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3457321) (lf 7231952435987167510576) (lf 3457321) (lf 3457321))) (node (node (lf 84628054252200188107194376) (lf 1117012562409111576) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 66524279136281) (lf 1053962166686400576) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832738461) (lf 828739304229896204) (lf 14832738461) (lf 14832738461)) (lf 3375461))) (node (node (node (lf 1597579) (lf 109960223064104) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 112155286831144) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 1103489670912180246) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772246187) (lf 765694407004733462) (lf 15772246187) (lf 15772246187))) (node (node (lf 95118293082253) (lf 963882479503720524) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 981879284283686956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832738507) (lf 7305604282303086018568) (lf 14832738507) (lf 14832738507)) (node (lf 3178761) (lf 7305658340891777351716) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670547) (lf 963864884028997656) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824099) (lf 954865381221597242) (lf 12550824099) (lf 12550824099)) (node (lf 118761685827734) (lf 6272559594774731063308) (lf 118761685827734) (lf 118761685827734)) (node (lf 3408183) (lf 891813887597920312) (lf 3408183) (lf 3408183))) (node (node (lf 8043618172539944263818) (lf 6641602571436743295004) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16644513974) (lf 9150539933640156676168) (lf 16644513974) (lf 16644513974)) (node (lf 15772459235) (lf 6789095454835348815892) (lf 15772459235) (lf 15772459235)) (lf 3482023))) (node (node (node (lf 10000343173) (lf 1026915282369413164) (lf 10000343173) (lf 10000343173)) (node (lf 1026915284114751620) (lf 1026932871938015272) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023060679) (lf 1103500669115629636) (lf 127008023060679) (lf 127008023060679)) (node (lf 974899) (lf 972859989864153110) (lf 974899) (lf 974899))) (node (node (lf 647199) (lf 1035953267949748324) (lf 647199) (lf 647199)) (node (lf 1351106279510458404) (lf 981883680853590068) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1679505) (lf 7231862342004387381256) (lf 1679505) (lf 1679505)) (node (lf 3326223) (lf 828752498369429540) (lf 3326223) (lf 3326223))) (node (node (lf 84023517546408279848181766) (lf 102262098051096) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101716973625493) (lf 9150566947541339553850) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691900403601495359512) (lf 6789095450437302304780) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3211591) (lf 972886377472131142) (lf 3211591) (lf 3211591))) (node (node (lf 103914386186381) (lf 963856087936139292) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058221) (lf 9150539935839179931724) (lf 12685058221) (lf 12685058221)) (node (lf 1603338648727093284) (lf 6493992585651732906004) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3383707))) (node (node (node (lf 1368199) (lf 1116991672695062580) (lf 1368199) (lf 1368199)) (node (lf 126455045701766) (lf 1117019159478976552) (lf 126455045701766) (lf 126455045701766)) (node (lf 57730333745161) (lf 7453115184498247565320) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121147479) (lf 6494019610548032061466) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 774704900767711256) (lf 9731940489) (lf 9731940489)) (node (lf 6936768500368374268044) (lf 9150611980239078457396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698569875) (lf 7453250292487068925960) (lf 14698569875) (lf 14698569875)) (node (lf 3277083) (lf 7305793449980110340134) (lf 3277083) (lf 3277083))) (node (node (lf 31337759301641) (lf 1053952271081603096) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107859607) (lf 112157702848576) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 6494001588452941152268) (lf 121510733373595) (lf 121510733373595)) (lf 3490133)) (node (node (lf 2080595991) (lf 981870488190664732) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 9150639019429028773972) (lf 13624713411) (lf 13624713411)) (node (lf 127008761233574) (lf 7305793440084505690132) (lf 127008761233574) (lf 127008761233574)) (lf 109960491499544)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963856091224653852) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 98960341893160) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 1117019159479058534) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500509225) (lf 7969714098252183502870) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 614411) (lf 9060614208) (lf 614411) (lf 614411)) (node (lf 31339370061833) (lf 1116987273641459756) (lf 31339370061833) (lf 31339370061833)) (node (lf 129206375243971) (lf 6493929528659879837704) (lf 129206375243971) (lf 129206375243971)) (node (lf 991297) (lf 7305739403486046912544) (lf 991297) (lf 991297))) (node (node (lf 14161207443) (lf 116553870016536) (lf 14161207443) (lf 14161207443)) (node (lf 1450128) (lf 9150548930943806783542) (lf 1450128) (lf 1450128)) (node (lf 9003002018649834291348) (lf 891787499318853640) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3309867) (lf 828759095439196208) (lf 3309867) (lf 3309867))) (node (node (lf 85231410240267290920763402) (lf 126451354222616) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 31339638497305) (lf 1117018059967332416) (lf 31339638497305) (lf 31339638497305)) (node (lf 1576312102153994270) (lf 972854492306014220) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3506533))) (node (node (node (lf 7158066364012550996100) (lf 126453166161960) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894308389) (lf 125351036977192) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670172895966150788) (lf 1103483074781839396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906726093) (lf 792716004769005590) (lf 15906726093) (lf 15906726093))) (node (node (lf 112711552966797) (lf 116557293158484) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167038635) (lf 9150620983040286703660) (lf 129205167038635) (lf 129205167038635)) (node (lf 112713566560397) (lf 6493974564656153624584) (lf 112713566560397) (lf 112713566560397)) (node (lf 3293449) (lf 6789167521225479897124) (lf 3293449) (lf 3293449))) (node (node (lf 117110136348821) (lf 1116987273641295896) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387139475112869924) (lf 1116994970222854202) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 66526426882133) (lf 7305577262904345001996) (lf 66526426882133) (lf 66526426882133)) (node (lf 3391803) (lf 972878680890736696) (lf 3391803) (lf 3391803))) (node (node (lf 18143888236565) (lf 9150359765465805717532) (lf 18143888236565) (lf 18143888236565)) (node (lf 172627285393450) (lf 8412697192288196706376) (lf 172627285393450) (lf 172627285393450)) (node (lf 15504007363) (lf 693635713455046676) (lf 15504007363) (lf 15504007363)) (lf 3506547))) (node (node (node (lf 11074117765) (lf 1116987274648551468) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 116555749425192) (lf 1368103) (lf 1368103)) (node (lf 1035945575462789254) (lf 134703731245130) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1666396739890462770) (lf 6272613645666841002010) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187975) (lf 1117018060974129252) (lf 1187975) (lf 1187975)) (node (lf 130304007577771) (lf 1116991671687970868) (lf 130304007577771) (lf 130304007577771)) (node (lf 5839167571) (lf 738665112659066888) (lf 5839167571) (lf 5839167571)) (node (lf 3162391) (lf 6494019617145101828134) (lf 3162391) (lf 3162391))) (node (node (lf 819742003734659206) (lf 116553870213144) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9002839869819446395028) (lf 1116994970223247418) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136903762043093) (lf 7969687071156861091852) (lf 136903762043093) (lf 136903762043093)) (node (lf 3342663) (lf 118754235891800) (lf 3342663) (lf 3342663))) (node (node (lf 121506840682637) (lf 85769423683612) (lf 121506840682637) (lf 121506840682637)) (node (lf 12550856863) (lf 9150611993433217990732) (lf 12550856863) (lf 12550856863)) (node (lf 1099008066820260036) (lf 7305658332095684329492) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 9060614155))) (node (node (node (lf 40134926082057) (lf 1035927979182309430) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 7822230229749414133804) (lf 26940786663461) (lf 26940786663461)) (node (lf 110514274869385) (lf 5903624711100845686792) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986667575) (lf 828747000140202010) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805715081) (lf 900805692213133336) (lf 10805715081) (lf 10805715081)) (node (lf 8707709974640019669132) (lf 1116991671688364084) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1531272257522516036) (lf 7305703361494888349704) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3522845) (lf 891803991993270310) (lf 3522845) (lf 3522845))) (node (node (lf 31338296188949) (lf 1117004865827602456) (lf 31338296188949) (lf 31338296188949)) (node (lf 12282290327) (lf 1026937269984591936) (lf 12282290327) (lf 12282290327)) (node (lf 120960977551514) (lf 747674510937079820) (lf 120960977551514) (lf 120960977551514)) (lf 3342681)) (node (node (lf 10805829783) (lf 9150611967044938924060) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 8486529212276024311894) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498665) (lf 7969885233938512265236) (lf 57731273498665) (lf 57731273498665)) (lf 117656804573208)))) (node (node (node (node (lf 1335429) (lf 85771236016156) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 100059853537320) (lf 12013838499) (lf 12013838499)) (node (lf 125907840344261) (lf 1103483072902791176) (lf 125907840344261) (lf 125907840344261)) (node (lf 199018786078762) (lf 6493992586751244533782) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 1663115) (lf 963880280480464968) (lf 1663115) (lf 1663115)) (node (lf 89464347826477860678582308) (lf 918828889500385324) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1053954476615417994) (lf 7453160220494521352200) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 3195139) (lf 7305793446681575456800) (lf 3195139) (lf 3195139))) (node (node (lf 1220629) (lf 126450682626072) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 1026920778115612726) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 972852292611670024) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309873) (lf 7969885249331675054128) (lf 3309873) (lf 3309873))) (node (node (lf 120407194837147) (lf 774704900767809564) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524816023593) (lf 1117021358502264896) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810593) (lf 6789077440436839301140) (lf 1810593) (lf 1810593)) (lf 3359083))) (node (node (node (lf 2483101701) (lf 136348770959400) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565667) (lf 136347495432232) (lf 125905692565667) (lf 125905692565667)) (node (lf 47834058006599) (lf 1103483075587145776) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906480301) (lf 828744801116946454) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046286980976582794) (lf 1026938371845161046) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1053944578930204810) (lf 8412535051706494795828) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 15906480269) (lf 7453205256490795139080) (lf 15906480269) (lf 15906480269)) (node (lf 3244301) (lf 7231916400593078714404) (lf 3244301) (lf 3244301))) (node (node (lf 954862087519248530) (lf 963869282075574296) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1387139475112755220) (lf 900822187572265018) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 66526426882073) (lf 666609717644263436) (lf 66526426882073) (lf 66526426882073)) (node (lf 3522875) (lf 891820484667686980) (lf 3522875) (lf 3522875))) (node (node (lf 1279039888305635348) (lf 9150395794262824747036) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685107355) (lf 8486529204579442917448) (lf 12685107355) (lf 12685107355)) (node (lf 8634112179769926238370) (lf 6493974571253223391252) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408249))) (node (node (node (lf 13221798021) (lf 98965375156276) (lf 13221798021) (lf 13221798021)) (node (lf 30239724199971) (lf 1117010363385823272) (lf 30239724199971) (lf 30239724199971)) (node (lf 57729259987013) (lf 5682227753418909384712) (lf 57729259987013) (lf 57729259987013)) (node (lf 1859763) (lf 7305631313796454940698) (lf 1859763) (lf 1859763))) (node (node (lf 86871083401350) (lf 1117019160485757030) (lf 86871083401350) (lf 86871083401350)) (node (lf 103915460059277) (lf 9150503893848021368884) (lf 103915460059277) (lf 103915460059277)) (node (lf 14430150867) (lf 7305658325498614562824) (lf 14430150867) (lf 14430150867)) (node (lf 3293463) (lf 7969786164642314584102) (lf 3293463) (lf 3293463))) (node (node (lf 7896026205551422750854) (lf 126450682822680) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437512781245968695334) (lf 981894675969933376) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 14564368585) (lf 6493974566855176880140) (lf 14564368585) (lf 14564368585)) (lf 3260747)) (node (node (lf 8117414157133615939732) (lf 9150485866255372320796) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12483739806) (lf 8486466160781729382484) (lf 12483739806) (lf 12483739806)) (node (lf 1099008066820014244) (lf 7305703368091958116372) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 9060024344))) (node (node (node (lf 79791760605869319544422404) (lf 1026922978950807610) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339370061863) (lf 8412535047308448284716) (lf 31339370061863) (lf 31339370061863)) (node (lf 14564270277) (lf 6789068426640514777096) (lf 14564270277) (lf 14564270277)) (node (lf 13872496543862660726840) (lf 7453376403172240179226) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1319057) (lf 981870486713761816) (lf 1319057) (lf 1319057)) (node (lf 3154468903) (lf 918834384642506806) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522401300) (lf 7231952413996934955016) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3277089) (lf 7969786166841337839658) (lf 3277089) (lf 3277089))) (node (node (lf 48932092846101) (lf 116555749425176) (lf 48932092846101) (lf 48932092846101)) (node (lf 31339772813353) (lf 981902372551442496) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832853205) (lf 7969759128750899150860) (lf 14832853205) (lf 14832853205)) (lf 3490139)) (node (node (lf 1302679) (lf 1116978477548830748) (lf 1302679) (lf 1302679)) (node (lf 1613893) (lf 9150621006130030886998) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 972858890352525332) (lf 66527500755017) (lf 66527500755017)) (lf 126452897726488))))) (node (node (node (node (node (lf 548869) (lf 85771235426332) (lf 548869) (lf 548869)) (node (lf 10625473221738958618640) (lf 963864884028997672) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 55531042086981) (lf 9150639022727563657306) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454227497) (lf 7453178242589612261398) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 109960357789828) (lf 109960491499584) (lf 109960357789828) (lf 109960357789828)) (node (lf 57727112241161) (lf 900814488306450476) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 666607517949919240) (lf 1663051) (lf 1663051)) (node (lf 2007261) (lf 6789149504627947126816) (lf 2007261) (lf 2007261))) (node (node (lf 1812127763) (lf 1116978477548142616) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446953) (lf 100063074844726) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510599237829) (lf 7305793433487435923464) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260711) (lf 828755796904312874) (lf 3260711) (lf 3260711))) (node (node (lf 84628054252200188107210772) (lf 117655261069336) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 66524816023607) (lf 1117010363385823296) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810589) (lf 7231952416195958210572) (lf 1810589) (lf 1810589)) (lf 3318163))) (node (node (node (lf 1597575) (lf 102263909990440) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 102262098051112) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289221) (lf 1103490769752735756) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307900137643) (lf 747680008495218710) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 81000834017446539126980612) (lf 109960223391816) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 8412679162496524402732) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 6125012661583527231496) (lf 42336231399437) (lf 42336231399437)) (node (lf 3482023) (lf 972865487422292000) (lf 3482023) (lf 3482023))) (node (node (lf 83417800140907063963435012) (lf 94562295316504) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550856883) (lf 9150639002936354357302) (lf 12550856883) (lf 12550856883)) (node (lf 118211661586583) (lf 5903624713299868942348) (lf 118211661586583) (lf 118211661586583)) (node (lf 3506485) (lf 882806689014251576) (lf 3506485) (lf 3506485))) (node (node (lf 120409073868947) (lf 1053928081825529884) (lf 120409073868947) (lf 120409073868947)) (node (lf 136351858475188) (lf 8043735289215570313288) (lf 136351858475188) (lf 136351858475188)) (node (lf 7181475939) (lf 6051225691885624573972) (lf 7181475939) (lf 7181475939)) (lf 3539307))) (node (node (node (lf 4630683653) (lf 954857688062918700) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436549) (lf 109958679560232) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768226848774) (lf 1103500668310323256) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 202317723664432) (lf 7969885235038023893014) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 253963) (lf 1117010364661170262) (lf 253963) (lf 253963)) (node (lf 26941055131661) (lf 918833285130879028) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 6272631650169745866760) (lf 6375989319) (lf 6375989319)) (node (lf 3244303) (lf 7231952429390097743908) (lf 3244303) (lf 3244303))) (node (node (lf 47832447000599) (lf 963870381587218456) (lf 47832447000599) (lf 47832447000599)) (node (lf 99517816152213) (lf 9150539925943575281722) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691900403601495457864) (lf 675616916899020812) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3195205) (lf 107759119614020) (lf 3195205) (lf 3195205))) (node (node (lf 86322065875085) (lf 9150422815860589019164) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107381) (lf 1053952271484534856) (lf 12685107381) (lf 12685107381)) (node (lf 1603338648727339044) (lf 7969714097152671875092) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3187075))) (node (node (node (lf 581639) (lf 1026919680415924276) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 125351842578472) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745221) (lf 6493884492663606050824) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007253) (lf 7305658335394219212826) (lf 2007253) (lf 2007253))) (node (node (lf 2214731785) (lf 136348502524016) (lf 2214731785) (lf 2214731785)) (node (lf 130304007577741) (lf 9150566944242804670516) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134467) (lf 6494019600652427411464) (lf 14430134467) (lf 14430134467)) (node (lf 3162395) (lf 7969822193439333613606) (lf 3162395) (lf 3162395))) (node (node (lf 18143619768329) (lf 954873077803057176) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107957911) (lf 1117002666804314176) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 7969714092754625363980) (lf 52232909840411) (lf 52232909840411)) (lf 3391829)) (node (node (lf 2214846491) (lf 954848890426392604) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 1026937270790029396) (lf 5033730115) (lf 5033730115)) (node (lf 15504007335) (lf 7969822183543728963604) (lf 15504007335) (lf 15504007335)) (lf 9060220952)))) (node (node (node (node (lf 286739) (lf 900805696709787676) (lf 286739) (lf 286739)) (node (lf 88521290514576) (lf 94565516541992) (lf 88521290514576) (lf 88521290514576)) (node (lf 97926681115941660810297348) (lf 9150639028225121796196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642313) (lf 6789122477532624715798) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 106507) (lf 117657073008704) (lf 106507) (lf 106507)) (node (lf 31338833158153) (lf 1026915279751872556) (lf 31338833158153) (lf 31338833158153)) (node (lf 99739700883462732043010058) (lf 6051207670890045292552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1810621) (lf 7305703374689027883040) (lf 1810621) (lf 1810621))) (node (node (lf 14161191059) (lf 4295295000) (lf 14161191059) (lf 14161191059)) (node (lf 1450156) (lf 9150503894947532996662) (lf 1450156) (lf 1450156)) (node (lf 9003002018649834406036) (lf 882780300735184904) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162411) (lf 7305739412282139934768) (lf 3162411) (lf 3162411))) (node (node (lf 1269787) (lf 1035953265466703896) (lf 1269787) (lf 1269787)) (node (lf 35737953542185) (lf 119854284357696) (lf 35737953542185) (lf 35737953542185)) (node (lf 12913148743045081579550) (lf 7305793435686459179020) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3391845))) (node (node (node (lf 1335443) (lf 117656804573224) (lf 1335443) (lf 1335443)) (node (lf 29139809902627) (lf 116553870213160) (lf 29139809902627) (lf 29139809902627)) (node (lf 7822338331541218279556) (lf 1103490770692259866) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 129207851638955) (lf 6789194535126662774806) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112710479126669) (lf 1117004867103031372) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267569981440010) (lf 9150566939844758159404) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15906480331) (lf 7453178234893030866952) (lf 15906480331) (lf 15906480331)) (node (lf 3211529) (lf 7969741127546529169444) (lf 3211529) (lf 3211529))) (node (node (lf 117110136283283) (lf 981879282806915096) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824083) (lf 963872580610555962) (lf 12550824083) (lf 12550824083)) (node (lf 118211594469526) (lf 6493920523659648335884) (lf 118211594469526) (lf 118211594469526)) (node (lf 3424567) (lf 891813888269008952) (lf 3424567) (lf 3424567))) (node (node (lf 8043618171440365453450) (lf 7527046286976412385308) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16644513972) (lf 8043744296414825070664) (lf 16644513972) (lf 16644513972)) (node (lf 15369789635) (lf 7231817312605183361044) (lf 15369789635) (lf 15369789635)) (lf 3359091))) (node (node (node (lf 11074084997) (lf 94567060602924) (lf 11074084997) (lf 11074084997)) (node (lf 1026919682161262724) (lf 112157702848552) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 963880284776317062) (lf 134703328591940) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 811091) (lf 82470352175126) (lf 811091) (lf 811091))) (node (node (lf 647215) (lf 1053967666459263076) (lf 647215) (lf 647215)) (node (lf 1351106279510409228) (lf 1026919677798383668) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1646737) (lf 7305649318299359805448) (lf 1646737) (lf 1646737)) (node (lf 3178773) (lf 891802892481642532) (lf 3178773) (lf 3178773))) (node (node (lf 84023517546408279781031942) (lf 1116994970222805016) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103915996881045) (lf 9150611983537613340730) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691900403601361141784) (lf 7231817308207136849932) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3227975) (lf 972886378143219782) (lf 3227975) (lf 3227975))) (node (node (lf 88521223348365) (lf 981870486714056732) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685058205) (lf 963882477960216652) (lf 12685058205) (lf 12685058205)) (node (lf 130307497681093) (lf 6789140490831622602772) (lf 130307497681093) (lf 130307497681093)) (lf 9059893259))) (node (node (node (lf 1630343) (lf 1116991672963498036) (lf 1630343) (lf 1630343)) (node (lf 1035927981061849222) (lf 1117021358502264872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12101532535098123517960) (lf 630578721601978376) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 8121147447) (lf 7305676349792728727578) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 810733698323546136) (lf 10805715085) (lf 10805715085)) (node (lf 8707709976289488486564) (lf 1035926877858742324) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8043744303020015894674) (lf 765686709752250376) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3326235) (lf 882796792738512934) (lf 3326235) (lf 3326235))) (node (node (lf 48929945346057) (lf 109958679560216) (lf 48929945346057) (lf 48929945346057)) (node (lf 12282388647) (lf 1117004865827602496) (lf 12282388647) (lf 12282388647)) (node (lf 120410684874907) (lf 6789149493632830849036) (lf 120410684874907) (lf 120410684874907)) (lf 3539285)) (node (node (lf 6375596059) (lf 9150566931048665137180) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 1117009263874408532) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243941) (lf 7969876226739257507860) (lf 62129454243941) (lf 62129454243941)) (lf 112159246352408)))) (node (node (node (node (lf 1106053) (lf 963856091493089308) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 1026919677798285352) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 1117021358502314090) (lf 125907840311491) (lf 125907840311491)) (node (lf 108807751456828358694338600) (lf 720658410730946582) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1155211) (lf 9329049664) (lf 1155211) (lf 1155211)) (node (lf 57728186064937) (lf 7822320301741961707564) (lf 57728186064937) (lf 57728186064937)) (node (lf 129207314784459) (lf 6789077433839769534472) (lf 129207314784459) (lf 129207314784459)) (node (lf 925761) (lf 7969822190140798730272) (lf 925761) (lf 925761))) (node (node (lf 12013756563) (lf 117653515862040) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 981884781841825846) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 891787499989942280) (lf 1761367) (lf 1761367)) (node (lf 3440941) (lf 7305793455477668479024) (lf 3440941) (lf 3440941))) (node (node (lf 85232590831888008332066826) (lf 1117019159478976536) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 66524279119913) (lf 126451354222656) (lf 66524279119913) (lf 66524279119913)) (node (lf 12913148743045081579550) (lf 5903633724897170210836) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3539301))) (node (node (node (lf 1089541) (lf 128652189450280) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 126450682822696) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167501956) (lf 1103490771363348516) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906726061) (lf 7231952421693516349462) (lf 15906726061) (lf 15906726061))) (node (node (lf 6346382602072256233604) (lf 116557561593940) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129205167022243) (lf 9150638997438796218412) (lf 129205167022243) (lf 129205167022243)) (node (lf 15906480325) (lf 6789122469836043321352) (lf 15906480325) (lf 15906480325)) (node (lf 3326217) (lf 7969759141945038684196) (lf 3326217) (lf 3326217))) (node (node (lf 117110136283269) (lf 819754091852234776) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387139475112869908) (lf 7896107285733515526202) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 48934106603545) (lf 7453151215494289850380) (lf 48934106603545) (lf 48934106603545)) (node (lf 3440955) (lf 972878681561825336) (lf 3440955) (lf 3440955))) (node (node (lf 18143888236557) (lf 810733699129049116) (lf 18143888236557) (lf 18143888236557)) (node (lf 172627285393434) (lf 8486484168583169130568) (lf 172627285393434) (lf 172627285393434)) (node (lf 15504007331) (lf 6051252713483388846100) (lf 15504007331) (lf 15504007331)) (lf 3539315))) (node (node (node (lf 13221601413) (lf 1116987274916986924) (lf 13221601413) (lf 13221601413)) (node (lf 30239321546787) (lf 1117009263874179112) (lf 30239321546787) (lf 30239321546787)) (node (lf 1035945575395639430) (lf 16442523742) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2007251) (lf 6493974574551758274586) (lf 2007251) (lf 2007251))) (node (node (lf 1302673) (lf 1117018061242564708) (lf 1302673) (lf 1302673)) (node (lf 103915460059301) (lf 8486403092794760036404) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107603027) (lf 6494001586253917896712) (lf 6107603027) (lf 6107603027)) (node (lf 3211543) (lf 6789167522324991524902) (lf 3211543) (lf 3211543))) (node (node (lf 963857191810515078) (lf 117653516058648) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9002857884217955877012) (lf 918844280247222336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384969) (lf 6051252709085342334988) (lf 14564384969) (lf 14564384969)) (lf 3408201)) (node (node (lf 103914386137229) (lf 1116978477548437532) (lf 103914386137229) (lf 103914386137229)) (node (lf 1532087) (lf 9150621000632472748108) (lf 1532087) (lf 1532087)) (node (lf 1099008066820260004) (lf 747678908983590932) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 136348502523915))) (node (node (node (lf 79790579942186610048679940) (lf 100064618741814) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833174565) (lf 8412526040109193527340) (lf 31338833174565) (lf 31338833174565)) (node (lf 14564270279) (lf 6051198663690790535176) (lf 14564270279) (lf 14564270279)) (node (lf 2039929) (lf 828747000811290650) (lf 2039929) (lf 2039929))) (node (node (lf 11879456905) (lf 918820090991050776) (lf 11879456905) (lf 11879456905)) (node (lf 8707709976289488437388) (lf 837769593765707830) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1531272257522515988) (lf 7453277314084833198088) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3178785) (lf 891803992664358950) (lf 3178785) (lf 3178785))) (node (node (lf 48930482233365) (lf 963886874261880856) (lf 48930482233365) (lf 48930482233365)) (node (lf 828762948696850582) (lf 1053958868151468096) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 990912328639266970) (lf 6494019602851450667020) (lf 990912328639266970) (lf 990912328639266970)) (lf 3359067)) (node (node (lf 1319071) (lf 1035913683719208988) (lf 1319071) (lf 1319071)) (node (lf 15235342531) (lf 1026938370301657174) (lf 15235342531) (lf 15235342531)) (node (lf 66528037642343) (lf 891794096388620308) (lf 66528037642343) (lf 66528037642343)) (lf 117657073008664)))) (node (node (node (node (lf 1597573) (lf 1116978478555529244) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 100063074762792) (lf 15235063971) (lf 15235063971)) (node (lf 125908377215173) (lf 1103490769484300296) (lf 125908377215173) (lf 125908377215173)) (node (lf 1630361895557480490) (lf 6494001593950499291158) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1155085) (lf 963880280748900424) (lf 1155085) (lf 1155085)) (node (lf 89464347826477860678565896) (lf 9150503889449974857772) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1053962173263995018) (lf 7969669054559328321544) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 3227907) (lf 882793494203629600) (lf 3227907) (lf 3227907))) (node (node (lf 29139004497941) (lf 128649974317080) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282405043) (lf 9150611981338590085174) (lf 12282405043) (lf 12282405043)) (node (lf 52232641372183) (lf 972852293282758664) (lf 52232641372183) (lf 52232641372183)) (node (lf 3375413) (lf 891809490222497840) (lf 3375413) (lf 3375413))) (node (node (lf 102814874558611) (lf 819740897712603164) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524816023577) (lf 136347495825472) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777825) (lf 7305586274501646270484) (lf 1777825) (lf 1777825)) (lf 3391851))) (node (node (node (lf 4630585349) (lf 810742500255236140) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436579) (lf 918844280247222312) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687899719) (lf 1103489672657010736) (lf 56630687899719) (lf 56630687899719)) (node (lf 1067481769849749676) (lf 828744801788035094) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7527046286980775231620) (lf 1035945571099918422) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633913990596238000266) (lf 819754095744565300) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886822541) (lf 7969714090555602108424) (lf 130305886822541) (lf 130305886822541)) (node (lf 3260685) (lf 7305703376888051138596) (lf 3260685) (lf 3260685))) (node (node (lf 954862087049461892) (lf 1026919677798285336) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916265447603) (lf 9150485882748046737466) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526426865737) (lf 6051207673089068548108) (lf 66526426865737) (lf 66526426865737)) (node (lf 3350935) (lf 891820485338775620) (lf 3350935) (lf 3350935))) (node (node (lf 1279038238836817932) (lf 819740898383806492) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 103916399583387) (lf 1026930673720262728) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876069) (lf 6789122476433113088020) (lf 1876069) (lf 1876069)) (lf 3449251))) (node (node (node (lf 1105927) (lf 900818890580885556) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 1026940568519524392) (lf 56628540203047) (lf 56628540203047)) (node (lf 40136939708425) (lf 5903588682303826657288) (lf 40136939708425) (lf 40136939708425)) (node (lf 1728691) (lf 7969714100451206758426) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 1117019160754192486) (lf 1187857) (lf 1187857)) (node (lf 103915728511141) (lf 8412670159695316156468) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698586323) (lf 7453232278088559411208) (lf 14698586323) (lf 14698586323)) (node (lf 3326231) (lf 792724800862027814) (lf 3326231) (lf 3326231))) (node (node (lf 18143619768341) (lf 128649974513688) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512781245968695318) (lf 1026930672914726976) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 16711885013) (lf 6789122472035066576908) (lf 16711885013) (lf 16711885013)) (lf 3342667)) (node (node (lf 8117414157133615939724) (lf 7822338307344378200092) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35737953509409) (lf 963886876006727764) (lf 35737953509409) (lf 35737953509409)) (node (lf 1892455) (lf 792714905257377812) (lf 1892455) (lf 1892455)) (lf 9328459800))) (node (node (node (lf 79791760605869320014209030) (lf 1053944576715079738) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786663433) (lf 819749697698054188) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490495625) (lf 7231790284410349322248) (lf 13490495625) (lf 13490495625)) (node (lf 16712106200) (lf 909811794104107034) (lf 16712106200) (lf 16712106200))) (node (node (lf 1450129) (lf 1026906483658555416) (lf 1450129) (lf 1450129)) (node (lf 1450033) (lf 963870381587300406) (lf 1450033) (lf 1450033)) (node (lf 121510599237843) (lf 7305739390291907379208) (lf 121510599237843) (lf 121510599237843)) (node (lf 3195173) (lf 792726999885283370) (lf 3195173) (lf 3195173))) (node (node (lf 31338296188937) (lf 1117009263874179096) (lf 31338296188937) (lf 31338296188937)) (node (lf 31339772813337) (lf 1026938369496236096) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832853197) (lf 765688909446594572) (lf 14832853197) (lf 14832853197)) (lf 3162463)) (node (node (lf 1318945) (lf 819749693805658152) (lf 1318945) (lf 1318945)) (node (lf 46734143692867) (lf 1117010363386036310) (lf 46734143692867) (lf 46734143692867)) (node (lf 66527500754985) (lf 81370840547348) (lf 66527500754985) (lf 66527500754985)) (lf 126453166161944))))))
set_option maxRecDepth 524288 in
private def p33089 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb0604d82c08573026c15c42bb81360aea7b5c09b1ed50afe04d82be8a1f199c2874f6d81363db2228c06f08a10556035815482b701ac0ad415d80d60572044c069011102e604b80b8816f025c05b40bd812e02f20acc06b02b1055e03581568bab19942ea45dd8cca17722ecc6650bb1176e33285da8a2b199c28a45118cce1442286c6670a19144e3338512810b01a404243538cd20d4a1acc66906b10d4633483509ebf02647af41ab813206aa0d4c099035106be04c81ae88a701bc229445580de11527cac6691f2941861f9844e9f03013c7c04f8780a23e1a139c06d04e5417e17486908d631ac43dc86fb040d41760c08206a0b707d47f7c06b1fdd06560488105036a065282cc5b90069415e31a86908e331c943d68718a02303a48085055897a3dfa829c6390d21076e03581f502a907660ed868f03b119fe1e6863d05dd156e2ad867ea0a30ccc1d2445780de115a7eec0fd09a11d7e39f875e8dcf1f1c37346c185f603947ee82c70d81413e04780e50596010c051504d8206057c0a446c984320932041c0690105034636480d09fe3012c0348ff08107155c041504b81fe0372040c025003a0202380c701014d022e028808aa09303cc0f150478e961ab2822c6e90e991c26384879884cb0994068504385fa3f72820c0ff207d1d6e3e4875aa07f026c06e449f813a127a362c06101a21b143e386ad00f60014129500381a2400c0a544a3813a128a81ec039014d1a8607484c70bc21a82363c0d10d8e406403d46cd8d9a034281dc06102ce052a350c29908ca018435047cb8a3e405a3d8c6c501a1094e12982628e131f2c3d886548d83028c3608708a0731ac43dc86fb0411402e0308279007a01da800c16701ce09fc17d86dc9fdb1ea437e82068f0f018401f846b00f11b7603086dd0f0e1c24130800f000a3fb236ec0610d6a1b748054265a002099281bc2c3061940d636c86eaa06704247f047558e7e1d52380c70101a140c602a82d9205f086c124502d84323fe27eac10900d63f52815c06101c2028c03c9029a0321af2155c09305551cd63e587349fa301a40268fd08e2b1c54360c7870d811c4604b80f105c21c42386c7250f5a1c32813c0d701b64022354c6a90ed91b2e36580d08ecf1f2c3b3502586360cda811c31b076d408618d83348d4b03b43524fd981ae03647ec501f832640527f0c06b03fa3f8280ec34d0491405618d90148e1f1f1c38747058f721c1280dc6fb20331ee4358501180ca09fc808501780c60344801814ea02b0cd47e183b68e671f343995011807601da35dc7c90d753f9632a8fe50f191c4602a80b68e071c0c3e48710a00340043824ffd80ca4042380c6c50f8e1ae2352c097009602da34dc7010e121a6c35286ad0ea63ff23a7c6c701a11a8606886c50d8e1a6c35086ad0e9e3ff67fe807aa0271ee43a75011842e098a807c1cf041d40361f4851f0891402e03b8003029140260268080a00f01347cc5005813a03727ffcfff01a11b663dc86d8a0071b64800c7b90d8d3ffe36486db02911c76352871c9ffb001c22146d58f8e1b527fdc0771fb703447ed86ac9ff301b41b4826a8ddb1ea43764fe99fd21c027fbc1ed02913fd63e387008def1bdc36a46e98f921ba23a5c7c70e951d7637687a90eb906b604c81ac9fe7034436286f78d361bdc1034ff181da02027f7c10902a93fb60a480771fd71b547f4c7c70d593f9e37c86d18f921b427f2c7cd0f5d0af604d82bc9fc71a94384479f8f961e7a7f0c36b02a9094e38480d10d4a1b2a125c24b003a094a7efc481010d06c604c81b09fbb085c13041b1822206c27edc7c70d893f6602980b69faf01b410c826a9fab07f40aa408780d2021a3d5c06d043209b2353c6a70f553f4e00f803304913dee0288f7a9fa303d40404fcf813206c2398c6670836162428646ab8d561cc27e1cfc30e65088e11182250cc11aa635487c29f9b064c0de4fcb8f7a1c863e587209f9319a418f83529f8f3e4c01a4ab1860e2ac27e2c05504991cae3e6872a9f871f3438f4fc189ae13da7dfc14706bd1ece3d986548de71bcc3b4c7bf0ed11a0633186808efb1c9c0c686e38d521b8a39dc77d0f161cea7dec7650eef1f343bb4fbb81f60c327dcc6630cfd1de632a87790f7e1eca7dacfb50cc13ede37987238f7e1c8a7dac02f006216f2057c58d015e3ece10681de9f6308a415d4faf8a663eb626a84f49f57006c018842e9f53087410d83c49f4f0f147d2c09b04360aea7d1c21b05ae0ae27d0c3f309353e7e04e83f309453e7609c802f049d3e6e1e483c49f3301a407a80829f2f1d4436dc7a90db53e561e3832106a13e4e10e821f0cc1113e037844e9f2301a407e848301053e3e08784ee9f1b196c2954f8b81ea3e2603480809f0f03d4034848101051dfe3e3877e9f0b042409d4f83952a0f2459a46838cc61a0a7c0c06901ee021224dc09d09353dfe2ce86909ef302741f68f789efb01bc23883eb08a13dee03480f908fe020a7bcc4ab09353dde23c844e9eeb139c274865f0cae0d447b9c247047e00d27b8c58d07a21a427b7c58d0d213db631282bc9ed7088415c478f8f961e3a7b4c63d1ecf16143484f65891615aa7b1c5eb04e53d8626780dc9ebf04640d54f5d8cb609ac2f64f5b89c2138c01a4f59863a0ed2139c22104e53d5e1c3839d143d) (ReplayFast.packedGroup 6 0x461e8c38cfb05063b7a8c3c29704fa0a5467251858c12180c5e151838bee17f42f88bbea2d301ac8b4518189ca442a8bfc5a70b9545f602e908ca2f740fc06e8099078945e68b683aca2ef1a4c5cd51758d2e305a8b9c697181145c634b8b04a2df34e40b78d22a2db15647dc516b8a9a1dd435b516980de14b21fbc3f70bca11428b3c35b22be0c841d251658ace123a8b1c059027d45862ac852aa2bf07dc1ee5035808e40d28aec4f30a91456e08181071a49456608b8fcea007018c8015157858e085c155515580ba00d28a9c21505920aaa8a8c5b50cc10ab617c8215058a0ab28a7c1f9022205728a6c1fb07860f728a5c3c3057145261d18682a28f15442ab842ea28b03c405d51438b1a02d40f151418b4a171a89fc5830d2144f62c1850ca27713942b94143821606a209ec143003604f289cc65b0ba944de26f850ca26b0fcc22851338c761a423c5c5c50f161e8221bc5b1047a175a216c42d003e10da898c0f3017544be1f6842ea25b1ca419a512b8cba176a894c57d09be143a893c321078944963b3878f0b8a193c27a512389be144a890c24306ad447e20f851189ba144288ec41f0a29446e32d85d70baa01741f7842ea23313742875117863e0d5288ac4250bb5444e7e19024a2230ad47cd510f8ed21cda886c5812217068c2b951098b6200d2883c1330a2544162d885af0069440e26f8570a2030f2434850ff841a082c06e48d9826a0d5a448c8d90d2e2242378c7330de143f618d83b8a1f7169c30f50f989ae15aa87bc0650ea6404c7f1800b8e9e002c13150f580360922879c3eb08e6113a384c7090bc543c602b80b8a1df0d3402c824ea1db0fa423290eb8886411c03d50e980c6147c3e38f97029d439e020806301c643943db86d50d7138c671a84651c6143960dd80a2a1c719a4332824ea1c300fc074829908d601ea86fc0e5094e01140534f198b0e078a78bc03f08be110c82380789acb359478e84691e2d359622f84631e3131b66368cbd01c23592636c0e701c631b286ec04b0171436e2728570a1b307e408881a8a1af18f426050d583f20552869c4e50af615c2868c10b03e607040d450cf84960f3c125824d06460d4a844c633211143360d481ad023215c2865c483011141662dd9058a193179433050c7878e0e92862c5bd0cc1430e2c58690a1830b9434850bf8992021285ec3f707ea198285dc3cf06a142e683983b4a16f0b947bf50b587e210ba859c13f0b16077a833c2e720cd42c618f8350a15f00a40aa50ad805e04e2855c079215340a405250a78c6a18c2358c6b12015429600c8f88a14716b42ea50a188f2021284fc6b100f1427607d84d0a13715940cc50998276050c0868350a12f16cc318509587ca1102849c6b100ed42460fe806b01b9423e10380a50d761be2846c3f10865422e1b88660a11316b431850878da61af2842c1b7040d40ee164903aa1071e142ca5075a0ea049a185d0190da61b6418580788e2b00e40708714a1030c6c1da507f86b60f7283ec3eb085d41ee0198430a0f33e4c12650778cc61a4283ac6d50d9d41ce39e8654a06b13cc09442af829640d40cb4261842e3fd43878261055e0d6c83150718b121a427f4cfe9208541be1f58450a0db19a433183a8a0d71a8c38f500986d64022834c5e107ca110a833c4bd01750bc61c9894085db0bc434682eca0cb1b547fb506387620f727f6c0a31fda1afa355c6ab0ca9417e07984b9017541361f58432a07b18dc179503b8086085438ac0a30e2a0ab2185c1290a66052a184c30b0d2e0c22815c1091f0a15440ab41d583a6075434843f187e20fbc330501d85d6417a806c0771fd63fda804cfe102260f141ee50018e561c7a7cec04d1f111f3626b840109e91f260278f888d83023c3604701811e1c02129c06504a5099603282648d430bec350469b80ce1a6a3e3c4c520191efe047902a8f7301647ce47b783d241323dac06f20951ece0f4903a8f6307a480047ad811e40f23d4c059203901ee030807a80ef018403b407d80c201f203cc06100f101fe030807e84c3019413040a7811e029a054c08f01510ab604982ac832f02440cb419981220662222c0670889110e03384428147023c0514491812a1242220c067088111260338448888f019c223426780ca099a131c06504c5053e031814e8297018c0a5414d80c605320a4c0630291123e04a848e814b023c05242af81260aba249c0950925156e331855a8f4701ac80447918f7e1eca397c7bf0e5d1e2e3df87908d3f1ee434f46d38f721b4a3acc7c70f611a663e386988e8b1f1c3ac473d8e8a1cf2394c7450e511c6e3a2871a8deb1d1437a46e58e8a1b923b6c78b0ed91d8e3c587628f3b1eb43d147618f5a1d823c9c7ad0f251a8e3e686a28f371f343ce473f8e7e1e6a3c4c73f0f111dd639f87748e931cfc3a447858f521e123b9c7a90ee51bf63d486fc8d3b1f2434e47478f921d1a37fc7c90dfd19563db86548f5f1ed432a46a38f5e195200ac6a300291a7e34f80148d3b1a7400a46998d320052821c06520853fde08380631fed06560f381949f63026c7d84fa381363e8a7bbc06f1eed02fe04b80be8177025c05d45d78cca175a1aac66906a90d5e33483569ec701b47b1426b80da09aa24ec09d0939128604e84a084df01b4137426d80da09b2138c06d04e1)) (q (ReplayFast.packedGroup 6 0x7a409f813b069a06cc3588ecea507116423292830a123d1a941cf471edf009c00b927c9c8711640138023002e390c2848433085e04fc09d86650c723dba721c06b0b3e390c0b38e9ea503341422e8cfca4ff342c22e8d1ea4fb10cc217863924e937de2358f4e990f321c6fb527b80de36c46e181d924f634d26fbc06f1bed321e64384651bfd421e0db9086a4f706dc3ec4c8780d2321a93cc4611911237635187ba9197232c46e52778b56175a465c5fd0c12232a924d24919c949d60118017027e04ec939c6691edd49c6390833ca4df378c936c4651bd549ae935846d08c63cba935cf2b08ca3cda71bce3702ce3a4a792cf2508d6117c7974f259e4a1194793526983ae02da933c06f00da3b8c1438f2ea4cb036c0118017039226e41e38140a10f023c01c80a50d7a1ae480c86d90eb201dc12c81489cbb06ec8434d519aa239740dc8d629aa306ec0da8d50a4c701bc0358e1302c2370a930c3e9091d497e6528c7518b206dc6394ca5a4be317c0dc8ca4a4bf06ec0da8c5ca4bb08dc2e65087814a421c09450eb8026001487552478796491a92dc40d24b31d1c357524b8b4a171278bc06b00d2492a715c2a71c553b6e1f28f169d5b01bc036806919ba3ab41458edaa4af41ac19a525584ea09e467c512da25a4502929c16f0fe9493e6468171196d492e434924b249e31f4928c16918e1493e035806902ea49360af8c96a49701ac4348069191a31d40b18cb69b2f008c00b813b079e04fa434c86902fe059c0b98d9c90d321a46df816d1b2d21a60b081791c1d20664348f6f103133060358069194233040af8c86a49309d467d514387a2450a923c581034607723fed23108651fee3fe92310ff549161408cc8a4870f1c3484f6f879e3dba920ccb3050232d2742c28705323a1291fc5810d2148f609190250e4e1db48dd523b9bbe31ec1438dd0a47346c481247eb8ffa1fac21f87f4a46f09fc13c8ebaa46b18ec121912b06a148ce31d85dca46301bc036922f8b5617b2916c06f00d233fc13c8ec8a45701bc0348cff04fe3c3a914c017004a093c1e6824ca44f3e2400e826aa44b0bec129469b8d36098a911c1f90a4a055a910c3e508b6110290fc13f027248762c5850ca3a3012c8e84fdf80a23f7a745ce9104fe3a2a477c90711e60e4c477521b896a48661f6849aa42f04140dc8196a42b088c135521387963dba0ccc567033148460f68107029d483e273920d87f61982133c2fd04cd4746076808495bf0e6c1c88a1a93cb10ac02c85da937307240a149798aae45a47b0486187a2077c78c810b1f9d1e9e5cb864117351e6e31483fb09391dee2a891af0b42474482d837109ba199c294850d21923df239ec79d0ef519363cd871e8c9319ac336866f0c9a1924349869510c21e9c39e8b8512f22e3c583857b22760f5c0c783b7166525e644a8b97112e2c1c32083db07ae03745cd8b33076a0edc153818f03262a4c4ea83d1015a161c87f81de90c32e144308895172e225c583864107b603745cd861b091613345b64861972e2e3c32090d31736121c30d45c18e3e1ca435187c50b8219f2408c81110c223fc09189e490c3047c0928978902324fc4dc812115bd2026430880902462042430c121023e2182905c06d04da00ac06e520989ba1982903c457090948160268086a40713842185201880a13f43b5876f0f261ca42e58651067147fe20291fd8b4e1712325c64b0c9a46d28fdc4e50ae244d429751f9880618242e251f7880a44928facfa3211147ce24b84c0a3e316ac2ea512f8bae175402e912e8f17169c3c5861aa3df0c940978356a3db16a430d51eb8826108c01a51e980ae02fa84bc09d0136425a8f3c1471c7d479666c8ee108be3b8a8f1c38b04b63baa8f0c5a70b8e44b68968796a3bf025c04d863b04860bd28eecf071b1a0b1c78a4e01854e051c70051db832646f446451d9846617328ebc02b04d547562af8682a3a7156434151d189ba14aa8e7c65b0bad471e04e809b2112025c01680190c6a471a8e6c7af23971db427a51c98eda1eba6d6cdbf1b5a06dc69851c78982132421951c58aba14328e1c5c723831e4c39251bf86320cda8d7c5830aa24462852cdb7036e34a26ddc0d3214935de04b809b1aee06e46ec486790ce08c411b883290cf209411988669b5708cc6adc5a70b8d218e04d8dab10c606dc0dc8dba90c736ac04b809b1a5a06d46ad4813813a02642be91ae8fe7204c43187e5024a1fca431c121023e218a409c7db1016048c4094fbf8cea3efa8dec09d013215ec2ba51bb89aa14dc27b51b98052006409d51b78b4e0a9c245861ea36b13dc8d9c33723631ca43b750b3812e00a400c8099216607628d7c4df0aed46b6303883ca15f036485751ab807201da8d4c2a70772187439cc79d0e71469e3c985c49cab08cc8a04dab812e026c04c8d4b1caa06ec6d550ed898643b28d2c0d3062115e62728578a3471cd439651a185c60c42814c09d013213942bb47ad807201e481487ac9acf06e46b34a4b80ae02ea520ca531496100c520519f844e08a4330519da2620f4405c469980ca084c34c519b893a128c2bf913aa33302542628758a32f0a648c38eeaa32b03940758c5e85a703c416980baa32707ec1e181a8a32307dc06e518f9ef216642b9518d85a2462e10d82b8a31300c48a88f5b0275) (ReplayFast.packedGroup 6 0x116406a84d091631ac43e987e109b2211c34888ad80d2008c00b86690cce04fc60c486580d2008c00b86630ab2157c6448d0f116204ec20284010b0e22f482988ac90970bf4673484980d601a464c845d1945211e03580691092211c651484980d211746ee8c7e908f147c0348025108e0d244258c8918de49d46cb929b1e7a0f2c2a88cfb057221241638cf090970d2400b802505d20922423c51f0d1a01a46448d0f19aa17741a58d971e7a15444238865046e22f2423c8490fde15442ed8847080a212a3ebc4d90fc201bc036806919ba336c22e8ce489b301bc03684d9188211ac77b8c41007e11ac26c87d30d62036c037806b0fae16642cf8dd501ce07ac6fd8de31c7231143488e4124ea0d3c7ca83cd245a26e49348db51ce606dc6c44e4180d601bc71c80e7002e00940d983d1079e36d4124922c9bf716640378c531bf237ce3488ddd8696365c2af83ae9bab01bc7524db582ce424a3ebcc4108d613643e9806f00d6392c2cf8ea502ce035403787dd04fe09e478f91a11da1029e16580a68fab1f5434987d6988301bc3f084d90fa601b4776806b1c82167c74e816718820a1c3ee4c418fc213640378f3e89b3119422f87e118821f4c22f87e108ca167c26c81671d411fc60b38e4489b31f8422f84650d621f4c2638c410a3e1fd40f885310ab2154440287f11a161ef43b384f909b2135c0a5858f0f121b7a620c06b1c891f863e986b108b201ac01380170fc2310421785091b6a11946d1851f228e167c3fa81671b9136d60348459004e005c217850900d631c4644851f228e157c4628615105d31063e984591dea3102641c06b00d207ac0f88c8c9883129435887e1098e116479687d301b60354036805f0b0a37540f8851f190611946eb9299095612e42cf8dfb1a7a3724348809502ce31049158db51bbe0ef418991432199320e28f81f1098e01b4034805f18f2322425585e119061f1c84187509bab01a40358c7108ca368a6cfc0d521820c32643c551118520c61538f588fdf01bc035865b0a5d1f8641887d30d6211643f085091edd1f862cc806f00d23cb494c86910b3e036c06a806b004e008c00b8c811b3e370c0b38c87233a10bc69a855f24f61fbc6ea87d9035202841e487e09bab0f3c1d74c8780d201bc640806b1b3e059c07381f100da375406d805f094a12ac25c8df31a6a131401c8c411b620ef486681b3211d31060b380e7188120c622c8f2d0d6201bc0138017190e4a64723842f095637746f1883124ca1a42418c06900de33fc9338f291ce615d42b388309d9f1dbc394833c9bbb116472380690fa63b3c6ee8c7c917715d42b388ba9d9f49b422c8f6f1c8f01a43e9806f0a1249bc63e4df58dbe37be3c485949bbb009c00b8ef5085d342e324867c990f116401380170fa6141c9464c4d8cbe14ba3e9c7d308b2009c01180170b0a161c2c1842f190e04ec62646a98d5213d2643c023002e04ec0378069190e32042348dec990f118c22d8c7e989b01bc0348c851bea117c6f74c41820e421a3e9c06b1a16310423284631c9a11643588c871a163cd4620845f08ca118c6ee8c4d22d23d146fe8f2325323d0c3e98f7f02ce3a9a6eec06d1df13106685806f00da3104779846d1ded3106685806f00d63104628ce4708da392a620cc871a163cd422c806f18a237746b28c411e8649e2628cd0b04fe1ac479a91691d9e11640378df518a23d0c3489253a53237da3e9c4c700be07c428f87d3245703a413f82fb0eb2400c356800300ed3cd6685806f190e1ac48b4806d00d63cd47958e3b1dce3c4c28f827f105d3cd603786b122d201b403584631c723b8c9158ecf8a3620ba685c06f00d23cd4037806924a6344c6108ecf1e86116468f845d1a1649e694c8690a4a73b3c7a1845925064a6422c92831e5a1a4279dc46108ce341a767c06f00d23cea643c06f00d2321c7678f3b990249e46424ecf990e3b3c23284631bf93b3e358916900de01ac6cf8ecf1be9321e643806f1e763d0c9354f3b9e763d0e94885a09e7701bc0348f3599fe34042308d049d9f146c9294df79bee3cec2368f3e9bef11a46fb4c879d9e321a721c45f08ca118c7a24c8788b2168434880d5213a18f418946b188b2321c3588e432526117c2318f431e693cf60118017079a3cf27a1d28f1e853cd664386b11c864a4c94e84631e6a1682950c21704a5454e17e91529e6b4a4479a529fa382173294ec45908be118c94e8c4d9e5a313294ec46308ca117c22c869125323d12949c6b12526390a7fec2fd1ff94a6e16f87a8a533035494bc4b709a14a5617f827f1d594a4e0378f4d08da3d42948c023002e0d2c0e88138a51f009c00b850b251b16142174e438d62390a945ccad25130f240d452879a2e116c687526981aa005c9345285a4fe344a941c06f00d24a0c68384671a2d4a0e034845b08c2343a93ec275244949d6011801702713cf61e881389e5b009c00b86670cca10ca721c06900de345468e84611a411ac6643845900de01a401380170d623454690845d1c853bd62848ef49c87390c6864ef5a4ea142474f4ecf8046005c3348667027d1ac6358845f08d601bc7a846b18d62321a74fc027002e10cc31c842e8d63116401380170d62390c2cf8e9e9c87142493e46b19c8601bc036806b0046005c07392831e7a3cb477a8e490a12))) (q (q (ReplayFast.packedGroup 6 0xb9c3fa851f1a05095e94c80d5002e12e48ce88650d2101ce12b80730fb9095e0378f2508b20b9c23280d504ae3ccc12cc4ab09a1095e173846504ba13640368eeb20223c548058ecd00d638fc081806f24d600ec03b805f012a130c1f486990dae167c74d87b703d2095c12c874e8d3301b477580d500be232c78382d1061909760378f2524d6167c12e43098a3e1fd212ec6ad0daa1abc26c803b05ce118c08e845900da01ac02f87cf06123a5c71d8ee70fb21edc0f481031e62130c1f4825d0d390c2622c8f2d25321acc37e84d900d6166434883091c1e38f40f58207037606d46a2869f1c050c2626c87cf0d5a1b54173810306123a6421dc1f10617147c0a5430989b2040c35686d50d5e00ec173806d00be1ecc3db81e90876147c21e869d1dd2097612e875885cf0b9c3f0806f06121a641858f1d08da3c7a185c699061613643f086b502c203a408e845900de01b402f87d9105e11b477b8f4b05f6404435687131ea120be0b080e900de01b402f8ef31e920bec80886ad0e263d323ecc027002e1f462558f790e3b44a4217471383e2466235ac06f00d6314234cc59f05cd0ffe16580a286170b9c3f0806f0b3e37da184c3ff06120c2a1ffc59f08b201bc929430b88b242742c280db01aa083c34883d11f750c2622c806f1e5a1f62173c7e109b201bc18583091d1e0ffc34c82e70d6a035400b80b900de30cc2c38d9e8d6b1a64173806f186612ec6cf469980de035400b80bb0d323a921ffc06f0076358c07086b507fe1af405182c3183d0ffe0378d6301c201b4744811d24c600ec1ff46b580de358c08e9263007606cc6a8802301b606a41d880d500de464c746903700da01bc744821705fa0384155871307ff406403b82871d490c2626c806f061601b4744811d0fc2498c06d802320220bec356870f07fe06cc1848d631aa2464c0d48e8d0762455a184c4d90fc20c2c03783ff03660474931806d1d12404435a871d05f609fc07480d5002e02dc16183088d3311ac25c8e9c87ff01bc0358e1302060474931806d1d12404435686af0da21aec074803b08b2017c094812709e20ccc4178e9d08020ffc05288cb1ac63a348188e830d3202543e884b11d4520be0378027002e10bc25284b9014a358a34fc0db01aa008c00b81cd251202da185c06f00d60c2c0f481eb1c91095e36c81030f6e095c34f47d9989611ac629430b8fc213640b980e70076047406a8017117a1bec80c80771162212c185919d0fb203540378017004a450c1e78311049230ba185c84b203205cc073803b00de1164036806b1832388c61d8103061620bc7794c19909605cc073811d08b20354808900b183220bc3ec84d101aa01bc8a184b906223592417c599105d30660378017004a438c61b48b18fc213640b9811d18323c6445887d898331f8426c817301ce00ec37d901900ee1be435d806f183243941619267183e309c617d2951d5a402c75f4c27802e00941a48248983f03541864c1980de01b46b882871b2522f63f084d902e6039c06d806f0046081c0d9884b1aa206a41de88b181b606cc011806f09b21f844258d51035615ec0dd845911624a646c7846b1b2522c60378c270d21212e0da81b301b6035401180170172161425c84b1109622c40d580d5002e02e42588585117a195c2b848bd81aa005c05c858508b220ba458c06f08b230bc417484b81aa06cc00b80b7036a05cc073803b01b601bc036806b00be008c16e82e9079206a473e8e611cde39e47338e0507ce402c08188cb0d5d1f86037806909b2116406a806b183e326c08187e11162344c45e8cbb02be07a40a586d90df6166442580e301d631ac67a882f05ca0c4a425c59900d201bc0358c9b03d2057c60f8207109606ec4178c6a918b06ec46248cb8126085c34e48c581c6029245ec06900de22c42cf8d12916301a4037806b1936059429888ad8a5a1fd2375c041037204a2369c6d30dd5219601380170b064a32425c06900de01ac64d81e901b6017c42582070df61be436c86e90f6e0d6c1ee83b1077a0654656484b80de01a40dd8c6b01b6035403780690046005c0d981b5251602da3fdc1bb211d1f86034806f00d6326c26c87e11976057c034806f1a2e20042fc86050ff5211e02080e31cb91f86034806f00d6326c2cf8d150a36344a3e9c5d50d63196c28944d989b21f843e9806f00d21ac4423859f1975211e03487ef8fde167c65c47ef80d211743ebc59f19851f5604782fb01ca1b32358c4d90fc201bc03486b1250233fa358c7d709b21f843e986b100de01a445685990faa341c3f78c80905f20bc34847ef80de01a422c87ef18d620bc3488f3d24d11fbe0f5845901c601146f980d500de01a402f802509a2129431e8635095e0aec6888ceb098a0bf438082c7062233d23eac7d30fc2136435887ef0abe15443ea88490a3e23143078c86905f035425e84d08fdf1f8426c80690fde31fc22e8c888fdf1f5c26c87e10fa61ac422c806b00d2008c00b813f069a1f542f0845d1932333428f827b105e158c3f785d9119601bc03685ec905f156441747d589b21ac403580690faa147c65147d58fa61f8426c86b10fae211c43285991162131c0f580d5004a22f431e8635097a1f5415d8c19062607fc034805f10961b348ca80e318cd212e17d884a9833131c0f58dee917b) (ReplayFast.packedGroup 6 0x10748f84dd583f204440d54db58f7a1c843b383370ca613da6cfc0ff0629364e6c9838f06f6287a6c9ca3b06fa2c1a6c7cf8f0cc135c601a832f1acf13a43304d6589ae43e47de84f49ac713a40a8852e9aab049409188f29a8b10147d74d1d863619c42d290b89a3310742ed4d1386f646fa681c42919e309142ed4cd193fa04945f74af195a21a5c5784ccd83e60372660c381160932f61c08399072e2432659c221058132c61c0800a994b17bc89648618b0e2182650c071232d326e0718fec8d83019436041c581d607123f0c0e30fc1323e7428e8a991717fc8f14c8781ce4172375c1f121d1084e31b8212814f041437540438086029a641c283246d32067218df6833307bc0cc4adf873e2b7a63fc57f23e531c6333920898bf17c48c24c5d808243923e3c0670f8d1efe01c87be98b7160c8e24c1b8b02306a462c041118931462c291c6989707d40ab4c458222488a620c5ef228130fe079919c987716048c04c3782224352619c0f320cd30be1e691de985b18ac7d84c21893e127426f83ed0a25307e24f849d00660fe488582be9837068c2ba4c198d1a1a2c51fc1a3135f15cc32f83c491f323e4668827f1d8123e613a827919ed23d62b08fb89197048c8dd48bf8aa6143245ec5f51ca922ee017801b049d22ce10c826e9163126c84448ad8cba17b2432c5ad0c66175a222c3e5088902f607980bc909718b4321469ba1d61a6a133c21704cd212602c8140905f101c8bf481f91f223d429f890684bb09746b38e5e9033160c287417d82fa31c23fdc6050ff5205630285f90c1e3032404c809158a0e644a8480987260e7c49d4805998631bc65190e719111ff63fd8bc10c22290a3fdc6130c1e29a23fac407080a28fa3f7c5ef0c0a180c5e247eb9782460c5de47e789064742076c0ed21b91f560268f848f6f26bc4d9840713611d7610d824c8d5315ec26f85728d3f16dc01a450787d6113a26cc221057510f60fa80ef201d0ffe0888fe086270f3491a42e781f60c5212bc01f07da483c18f921e84270ad41774073990a05b46d0400b80d60b9c00580730426118c2328e4c842701ac0348c9f08c2328a0e2c1bb07fd01ce005807305ce136422c81c508be119410982570b3201ac34892991c89095e0358f2d1859084e232859f00d6084c12b81eb1c9d095e0358e16842711942cf806b1c2e119422f845900d6084c722806b04ae351a109c17301ce00ec035806d0376081c7f686fb0586406403b8c1f184e084c13f828b1c31084e037806b1c6107162cf806b00d2002c17384d908b2306c6468ca1190607143ee83130f6e084c62d4313898e01ac03480d5002e095c8ce869f193212942588c8b07ca327408281b50ace123c3ae8196842701ac034800b18360b9c0e287dd0b3e32846418c8d09b2036c011804101c606ec651845d1932084c16183d107920f348728fed101206a435c850119161b9c8c792170ace3272109c069001601ac0368c9105ce178426380d5087a323c1098313192910f66138072838b116494c8848801707142cf800a80bf1624289400b89b21f540b082e708ca117c28381c502061164036805f0b323a8407387e71dde002c354843c8fcf13643ea816105ce071428f87f50ab21fea3eac507038a136417380690faa057c3f747d7838602e23eac507038a0b9c03487e7100a15643fa851f1a1a117469046b589ae13d2283c459038a0b9c26c811d00da01a43fe87eb02c21f5c40a85070b3e32cc2f091af117e147c660450788b24a6422c8027002e141c91884308a0f11640b088150bbe04748d784591e5a058440a85070abe0474036806900be167c65982570956317c65e8cc10d6a130c3e381f1196a1d543ea48159e5a009c00b8433085e3a7c918806d00d21f5c40a85e10b3e32ca40ac8b30246048440c47d780d21f5a3f5c1c50ff6157c0e287fb08b20b9c0138017086648c42ac87ea8ffb13640af81c505ce11640138017102a15642af87fd0fd5205626c815f0ff720143f3c6950fcd1f8602087fa8427084c93e47dd8b321a423ecc3bb1f451f3e0f480eb20051ede048808f0126036c0348023004a1edc62e8c65077e0ae41e881a88f6f024404a80d500d2005c34f919d096232ba389c35b22991ad606d80d500d2008c348831307a20b941e481a9194a207c40a881b0a3e183c690443d83d2040c21e86d90df6081c0dd8d908d5307a407380d5002e095c21e86d90db61bec3598207201606cc05b8315187e407475e443d88763d1a12bcf2d04ad002e0f480e70206404413f82fb0d5a406436a8ff50f6610fc21e800a8d33135c354430989de198212ec1bb036a35520e2c2e7038a13640b091690fea147c173846508c63d520e2c4d9038a0b9c0b2851d00de01ac45641c5838a0b9c0349169061234720e2c06905ce49fc173845909b20474034815f197e01a461080db01aa1f6494c8d1910ca3dfc8b48d1d0a3e083c0e288bb196101ce26c806900e6097434c816102ca340234cc25d05ce01ac0348c9708c638ea12ec07309b204742cf8f1680e701a403982e725021ad425284d900d201cc22c8c1d04ae31a4020806b192e040c34c8cb704ba07a446285170d7a1b640a5469980e60b9c034859f1a0245a434c46b589b2047422c8027002e10bc8d7825c8d33340c28c87f484bb01a40358073192e)) (q (ReplayFast.packedGroup 6 0x22127d1cfa3033541ae55c823715e921e694a86b490db21e44364f4d955e2b9c58c8bbb046e4adc18c84051e993e8e1eb8ab707b20f2c884917f1c87226434b88e6956f45e48e94a9f8b4223862648562916b49f41674893880a18147d1488d86661a5c45a48779fca31020cdc3cb033621dc44692cb11c241ac1eb8893156e2e745ec8b27080e390c76848938b4e35945b78a9f17a2224c587506b97c22a945f68b7b0b4e224c1eb8b1091c3066c43b888d0796161c44288e11cbb19a45e9c63f0d212e862028ba491c32b746b28e5c911b30646038be5155e2fcc5e985a709aa101c27a876b0f26172c1198a6290ef0f2c2c3863f20ed19562038ba08337195443b92cb033619a4444888d0d2e0f5c45a48c38b4e224a45acc1715722ffc9588b290b4e4a32449c67520d63b42446c8772596066c334888916f62e745c385a707ae2c2433a8319239a10142648b6691132b5434b8af483370f2c8848c1924a6066c444869711ce45fa444c3cb0336442444c917e910b2dec34b8bee90ef3064438d1731721210658c928d2105195660c83cb0cc60f5c929888910d64b144208697109e230c470865510ed2106420889310e21954446486b8796221434b92c5004a005c43584c925920de48e3488587964b14012801710b61324964888506f2002a444c3cb1832198c92988890d2e22d4962488991124b125d0c405174121e643c8898a597135c26d8be0a59309341a852c780162212962c19b079644248bfc4cd01b930661e591090b0e068c81b83d918363a7c0128c19015e0372733c65f1ccd1cf639e8f649f8b086c7e24f4d9e9a0cd2747c2371d1e45fa961c6610d3f16d434f52af8cde4aba960d05d00694afe20a8512a57b017421892bb8066093295cc3d707594ade5c8837b16314ad6742893715be2b52959c55322314ac657a8ed116511d163a286b8a55f0c641c086a3239a17043dd83350b8619f292bc3190702495a940c7bd0f1e1d9c6ad928109ed4ab61d68f94a557135c8da52a9a36213ea932d26522fd1ebe33a83190f5d4a9e203840517454a9626a85a723994a8e18c837f1de520be6fb882ea36b048c2a091b4a53b3ee43ca929b8a624a663b686b49e9b47048bf4655846e0c642d384d50cea19543948f4ca52b37dc8bf4f6f880e13547b7882ea393472427d529381a21e142c74f2d82463cb2948c605080a15047d1528f8ece46ea946c67520d70c64835528b86320dfc0918336a5130c6433a8790a5070e8c3405281823a08b41ab527f80b21b2293ec71b0f2d49ee119890a9ccf399c20a9142a4f308dc8f052758c0e28aa501c6050c0e280a937c0f503c5178e2d4867304b6178a936cebd094549ae87c873d0c3549a601984eea4cf13ec6fb91fc8953122c2544f3186fe3c5e11b8f169acb122c20386b51aca1dac0c7879d1e620f12929d037078a00bc92952658eee1e32931d0bd08ad494e01984ef233d48de20386b5246b37dc2e6522d880e3e8a911c11d0a6213da90fc3ad06a5191e1818646a42f0c6426b91b4a41f07740ef920d80a604fa8f9c1470602096c70f51e3874a1a028efc4e71ee5472e08a8158a38f002c45351c589ce19828e1c6d10e9946ce098824706ad3d0e18c82311e8546868f585d4a33b108c2ec4ef382463bca8cbc2190bd93ebe2008faea32b139486047798ef23d928c7c5ab0bb146160ee81e101de02ea78fc01d006610ba581c6650b56198255dc66f0cd62c0a509ca13070e3c7a509ca13073a2aea8c1d05b0a5546061c98397121d455e1c78922926f3a1449b8939070e250a42fc00b10bd442604c802b206d3a1665e91091d09450e196832f0069449604c809703c1442e337866d15fd44261c9837b07222522742ce851611441e25184c0a1f70c1c58450eb874a1a0a7f3c1291fce081a874c3ed093943961188334a1bb16ac22850d584d2430622785ec9bbb18e46ee509d8cca18e490950939f2609222aac4dd0aa9421e02980b68aab15542945083955e2e447688b18a0cf00c400f8138a0bb16dc330503785760f12808c05b0861403e8e1833c9fdb14c42874fc38afa137c7dec05d00b2144a7d8c69515c53e8e8fe8f6fa3961e527acc4d517e53d3676083349e9708dc11a8a009e93101c6b24f45824613da7a1c37d06693cf620391249e6b0e4c51a4c1f9a6a147c69d4c198d16307c60c4f31854243ea796c54124013ca68d984fc9d133a243ca4f258a623ee2689c31920d6344a78fc38d12713c762ee85d70852442278bc31906693bd62b786609d3f0f2c0d18e9e9de746cc4654eef8c1247fa776c31906f60cd2768c31906f608dc19a47618ec212a2760c3790d013afe02a80be947f16041e58a3e9d7b0fe49064ead84b602846b74ea381fe0c3274fc5730cae1a4274cc05501713a3e8e0833a99830e4c6604e8d80aa3a2e07980b89d131db427e4e8586fa28f2741c4ed034e15ca73ec235228139e62038fac9ce70fcc24e4e6f9f3607ec0d54e678b12109c8834e61821604e272fd0d10b4121e6455887906f6002a658c89910e232c4442473b8e760ee272ecaf30d2a2b4272ac031003e04fa724c79d21f5391e00f824e9c8746c427a4e41805e3f3a718c39307022c02711c6951735132e26580dc9c0b139c01a4dfb9f8642026fbc76d0f2937ce1f685d49bdf0b0401984a29bbb) (q (ReplayFast.packedGroup 6 0x49f48efc6651ace477a900c3cf24014a0654c89390742285293ec31f0cc13d669658f5917c949960ce8572a4a70f2c49e52019ee645dc900522ba2ea1982900c12b06a5362e01d80789907362c6658c831d550a76118829ca3f308c48104f1386ee3c1608a86609d973c4c76582c51e092bce56182a715e5471e0958034a30f16b4318902f0bad46061d68350a2ef0c8c1928034a2d30f3c20c9168a2eb0ca48ba505f80ae417a1b3c3670cc13e8e29186609b173e8c6c55175865600d2416c00b105945ce032922aa2d304d4884515786b20d5c18f83aca21347bc1ab832300693e8e145827519b1217e09a83588e63217c3984f4d9a0a3a3e78a827f1dd5399e274832b0cc137ce2c58f5b006a04b42874d8b9db2320c6794cbd8662198256fc05b085e04fc18f83f0872b49f41ca8adf22ad0e5651e839512c5242e56f839d1215306660c894992920e0c1c28922929325241cd8a2098332c2451e838912c524361cf8387073a24325f9d18705360a5c1428cd697a7161c83b4bb1821a043c3304b718c6e1a424d7c9af1db20a1c6794ad18b1a435a550c5810ae12a661cc918090c343fc06e80ad10c12a5e2768572942729c41c78b9e935f0a0414c8cd8930b24ec95a496d87a20ad44b681a30b0226ba4b6d09d0b5a18dc15a86311be6126a4a3c63707a224f62c38690927732f45094533927a24ec2a0853312ad24f65b88b590a762552398c73116f5217e42f853510be150c4ab493b92a214dc5ad4937a21a306c496c4eb0939066e1eb819a925314f44be485f96e214f44aa480997de266c29b8bfe8e632e1c29b89628337066c404873090b7216c29f85431251216e54b8545125520262c3885b10be1dec264880910db21b454c8545125921b629c853d12512026404886d176215144c2486d8cee21b43048545127a24dc7d1894690db1a545ad48098a7214f44b7880912da2514436893a90bf216c29885870796217c8b483d922fe25c60148f4c90bf217c444c8890a6a150c4964889954214f4495485f9112217c34a8b70911319dc29a8543130a261c49e8947126e21b63018fa290bf14f4349897c90b70f2c19084c910be04d442d835306f245ca42fc3cb0a620c8488483d910be1324435c69310b31a545b28b850a662de242ac4af0d211cc60cd873110d6215c42a85310b0e43fc2d0473190b2066c43585310e620f2c26684c910da25c444483d922f525c62988731099220fa398c5872402197c18b87310a1e1434436811d07fa399c4728e8f10dd21ae42c819b0a6243aa42cc3cb064244240cd853107b2216442fd16922fd21662c3866907961a44190833310b212f443581de90b319a41908ad118320f2c92992c50382009400b824d06ad20fe442883f12e214cc4c44843954a2aac29b8934907f221429b8bff0d2e2e1a20dd29f0669066e5f9819b0b0e0f2c8ba867710be197c196832722ee143c28681330752094441f8cbd1d9608dc20d86670b0e2f4a20dc327197a106c42188451ccd210e34a8842907f066c5f9917510be161c32f91770a1a19dc193850f0752284c196813304a23b2c41f88590cce0f2c5e94859864e106c42c8e66907f026c04b883f1e0a0b246c551778336217c333858707961a448bb863e9963169c8fc485f87ae217c8ba86770336199c2c383cb0d2218fc42d84c919620e4c8b9485f87ae217a577c5f10c062bba42fc19b0cce161c1e58bd322ea2fcc264885e908b002c4224e238d26388a8b9c693238d217e42c885b879644248b9461f8542187a42cc85910be0e1c42d4f65a4ca3d9293ecad515be250a30fc4870c3d495e11b8235142145d62c3819b0cce0f2c348863f22ea2fcc900865f096e1432900c3d907ae161c1e5910922fe009481b85a10382145420d8fb910d945d60cd85870796199c348863f22ee45d28bcc5a70c3545de2c3866707960f042cf888d03bd45d60cd855d17e60f2c88485870cce1a4431f855f07ae21b48b9c3d922fd420e2f98c14998318243058603148d2fce0cd8ad1879604d433385870d2218fc56883cb064204d41a9855f25712b4625b85148b831ef433e419b83362fcc32f8321064e2b4434a8b77221a1702568cbf3064e0c8432f819b15a21a543498b0715a6443484184d7171d2c160a38e3a95a325e40cd4a91889a155c24245c195a22e345488b05046e330418c84d70cde0cd439385c12531420e2d392ae9f470c6493c4bf398322fcc0cd8fa30d2a19245698b79171e2e6c549823709ae169c92b83d7160d3e8e349819a97e7066c60c869517e645da742c6950d262a4a5f9c6930d2a19241eb897907962e3c58384d717c22fcc940867c97e70e344b04be18c1628ea5d0c4d709aa2df24bcc69311871a545bc4841880e2e820cdc19b1f4619642c383cb17a62224420488d8b0e12f43484889864e0c8419783cb07b20f0405785871e9a25e443680dc90830c9c19083170cbe443472e88891186169c42092cb1d0a223419a8337046e048c49a488d9d0a1c7c351864b111a048c4b1484197e6135442048c397c22a945f68b1116f62f9426d88c29f470c9c19091e29e9b006409f91249acb048c900419b833645b46b28e5da2ea2e726b2d0831f46066c8b683cb221235941ec89789acb30ec1e583d71cba135c6b28ba511262f6a72ec5871cba3d32841c19b22da) (ReplayFast.packedGroup 6 0x8f488a53b39f2a05e402c9398a763048c52b4aef8d262b4a575c69312c12ba65778ae90bee2baa9d7c10303e2052a9d6c65106691dc63a58770a757411c98c53a989624e9e07984d0a74b16947f2cfe50b894e8e5d5869317594e8624290f181e612e4878539f8cae07d429549918bee26429cec9e9024626f29cdcbef0bde2faa1dcc2a707714e6615a82b704990a76386829ca72f199c1e890c2a0f7007483d539580a602fa9c9c63b1fa54e461918350a71f18ec1219276a71b18ec2eb538b8b12109428652e1a5c200d29c4c4e5253d49269c4924919a94e269c4827f04f23b129c4ceb105163b7a9c3c4350aba10c2727c1ed03de393a9c2c06101d20be406853838d161a340ef4fe7820607a47f353818af6161c0d5537f8d161a3c179532b8b164caa9bec05522610b5616a830ea6eb46bc2c185511deb016c2864e599dea0f126a6d3751a9a06e472c537b8c7217729bcc10b021e15ca9bbc58b0a2522fe26e88bea6eb06ec6a65373837606d46a4530797fa265c29b8beaa4b700fc1f384a724b60a5e070807a851319cc12d930684fb0a2414b827d1e2a09d47754297852e0a3413d8ed8852f3aec1408eaa85130a2414b8291050a3aa2144c27d04ee0a2476f4c8397e6320a13ecec51d6209f47664e5b8b1214526b0c0fd0b41353e6a781b9036a35826a7cd4f0376396a6d8cdb11a6936a66d48d2a9b8f113c00f80849b6734e46d981b71b8d4dc66d781b71b8136c66e181b71b6136a66d481b71b7135366af81b51a994dae9b6936b14d229c42f78a6ca6df29a450d823714212bb6118823315d94db69b6936f14ce17dc532536f8be2180c535536d8bfe182c3088c0aa6d74dac60885fb18194dae2fa860718294da63068c10a3af475c06e535184fe35d271dc03d26a138ce14c807e99f300f403c47b9869a1ee264fccf9193e05ac0b48d00993f33e464b8183193d33e60c0817f02ce38ea64acc950302059c7194c95992a05ac67c536784fe1c1a9b2c22304d94d8e01c80a2a6c31a4c499535f820e052a9aecbb102714d6e0838196a6b307ec1e190cca6af34542b38d109f9714e43368615072e19f47e590e49b47059c6d14dff9bfe368a2c9c5670b2537fe6ff851f1bf14d562c185a0a6a7467c15c5351851601da9a7c4710a0d4d361f484c308854d2e01c8078a693035c26852dd80364d22928c31d076d05d60ba925098f7366c96e8c7aa4a307fc434925124994d2601884308e93241c34989048d871d2436150cb81f2432a9a3c63b0ba94d161e8863717a527de4ec860513ed4d0e110826aa59704449655341809a04fa99fc3f308ad004e87b8443001b00340098252a67b15ec2b9533b8212056299cc1fd02b54cde09291bea003400477653358abe3ee2999c26904914cc61e38356a65f2a7434b8a8891131a342eb48439112210a969c66925a54cb62c781970dd21e02995cf5b0a194ca624c85709afb01746be4e8f80e226bc74753278ace3992992c1f303514c8e31e830e802b0f9c02480148d8f01843635321844609ba98fc09b012e0bb441152db807604140da80e7032e4b6c03c531d83e2146c958531b898e488298cc4c307d2110298bc10503ce065a855c469094e42aa98ac1eb190d4c4e0f6814a9b3705cc0b38d9a994b08d465253118d6601e2987c62d09394c36771930b8a3e3ba2984c16102be330a70cc65d06ed382e18d86a29b3301b403580691922389c705829302e638641a68d98a60f0c741ae53058cce19842818356a607107c8f853018bd609b20e2c04103894bfe0af92fe95a302d456851b3879e46ca681c63d1a0537be3168deea22b18e488a42138792084a021c0e5008531fe31a8c7e98bb038c62e51898af644ea0d0c581034110de31d843682f30f1c0bc51378afa44da625c10918951dee2c1877a87f300cc8c4425787f2095a7ffc0631ffd40260fe900884c30bf413052ff83d24ac2383c7070d6601dc0028262a5fb016c7d5813aa5f7081437952f9809a021297bc78f0b994bd62ae85a0a5e7049481252f1879a1a428b8c05b085d2c968b88b24a5df3f347db9024a5db07dc975c0fd01b91bce26b812109ee1bcc7e64de780e6379c68081611c754ba602b805b03b14b9e04b809d09814a166409284a5cb054429552e382a20dda970d1751acd4b7e2d784190ba94b760b9815f1929227e29e8545113d4b6e37486aea5b3135c27d5169885645a296bc1f31f9d4a060f181df0216458a54cc05b027d242e0fb81d8872b0e549408a99121548061239200a5ab0e3448752d3863e4542166c2a705994abe7668d8d05923c1a926c869196e493463e464d8c9a187277ec3af1d751f1639487c50cf93ade20c84e10a253ad604c809b0789390677d8eb5059635e26c1ce41057135f604e92ae9ad30f3c0cf812b03c12a5e54b8efd1b060b247614a97952e0b141658d7c952f35a41638eb68343068454b52d189ca1982967c2a707694b360288086a59707e40ab51878b5a175c95b9186a593086c15f417986420d4a039c07302f2058c64f52c583f63f3a87ac02f21e94ade02e85d4a55f0fb401a52ab8cba175a6d0c31b255532169578dc7190a059c6d052b18206052a957d2af193e05cc70a52af82be058465f4af395e629ea94fc3f909354a661bb929583fa055a780cf0119d2117c781528d8cca))))) (q (q (q (ReplayFast.packedGroup 6 0x330a433d0cb02e9064691d8191191209fc6eb48639b0a439c71a4753a1ce389a1aec117035106460c8828118f105d6924817506ba1d4a42ec4f308b6259a428ca151e9628d20bad249051a0a4c13d8cd682c721a4926817518ea058c646408b81ee022a41ec0f7011120de897842c906b11c42ea4833826a0f3c2c591249057135429a84f6901b18e4406482789ae048427b481d812e02640ec881d10a2218a412c2a7013a025c04d8099014235ec6a5848b032621fa12ec25d1b65203e20f913918b520362c4842525cd202e20f88be900f160c2ae911c8fff0064015824e8fcb157440c40218042099634a8693112d064614382991ba1057616482c71b990086010802d10fa45b447a844e811b18f47b8402182ba00844378191011a4a0c13282df81a60c52132c097013621d4179408d811a21bc94180d3061a0a6c1498299003200ac12488a510790646046886f0d020e8c0c8868107460a6414380d901a6025c014801901320f4409c820f04ca0b7c40687ff0fca202c1028dbd1aba06e472b47ff8532201c00c80290272025c04c878308ca1ffc102811f1b79203606c80d3041e00640148139012e026442e880d0fd2047c6d48dbd06da366a132c0d901a6083c00c802902720a4c04b809904ca217440687e9023e42946d34265803200a409c8293012e026413287e5101608146ab8e51037236da132c29304ca201e3ed807511ea203a132c019005204e404b80990f06119413287ff91ea1fb2132c205023e36da0c8c36910790236437808d07ae209a046c66310de1a041bc83a306d20d8c7dc88350fbe2094415835b01b2034c04e8097011a00a400c809907621ffc1e888070272083c102811f0f06218c6d28d271b8a36e4261819101c2178417e82648fff1a341bc80d3003200ac186882304920f4c419859f0ffd20d6069801900563ad43ee831510ea208c1248833276e48bc3214833904a209c18d883310ce0cd438f8733210220dc32093c5106921d604b8019013600ac31d824f05d921be06c83dd0d0221341d2483d81a60064015830d04920d76143829905263aa2010c0d906ba0f740ae883d053600841aec35d02ba20f41438299053621d447283d7110621bc1e880d3062a025c04d82f30c76234a437c0d301360c3442b82a71daa0da477d435d82ba20f414d829305320a1c0698019005621bc441884d10f60d7418682491d5222961b48eba90f7057441e829b10de220c010c84d01b2008406991d7074e0c54747486f904220f443a88e502ba0a6c149829911a621ec617886f20421c7c39991db204521ee069809b005602641868857054e3acc77d8e6d0f5235da38cd1f90e320b3243ad3b711ae181c47447ff812e00a400c802b013207643ff87a9027e14242ee47ff87a242ca1aec09b01320c9c7cd415d82ba4edc1ae86428e0706e46ac435d86ba05742d585ed10fa0da4340435d82ba1ffc38191a502ba18ec61791e3012e026c43d88df107a21bc95a889b0ce6096c375831907920bd41ae822d20011c0e6dd87028f0735446d8470382ba1bac381884d0f051c0e04b809b0c761c0a3c1c019005609243c191e310ad204e67a85e119ad1ffe015826b245d1e0e04b809b0f03204c3c08c61058a319a3c0c2c705923322381c3c905e51bae06c83dc891f34a42e18d3282bb36ec0ae86eb0e061e049e185e100561a04136836b091e32423c0c8cd11be20d430688f511491d4e9228cc482bb1bac38187810bc2233446f815d1182156c467415d8bc221d406c809d0052026c28b815d0f061ffc0a38c93193a130c1f484430ea63f8c46d8ffc919f22943c1c60d10691e06015826f0f0242bc6484781805609bc247cce30132329c0f6809d19be0fa4261802d0032147c2b385970f061e04809875b0882123c22c845d094a10c466d48818a1210ca375c6eb0d02234a43ec89b0d2e23a2426c09b01320f1c89346eb8e061bac46947c78f8e41140cc46eb81363194426809919521bac015826b0bda197463646eb8bbe0d6c1b58c93020e1bac677484d8c82034c00c802b18d617b432e831518da0e8c1eb824f012e026c1768851106e181c467884d054e21f241bc837263e0a9c413485190a2238c153888098db03641ee90c71d6931ae0158ff898cb3ee40158c651ff2026c04e8ced013232bc2ef80d3011a337c17e82171a3607bc263825305020c5467b4c65813a025c2cf8c6c91a7235c8d688e89027319466382cb19cd1c0e04e80991a2232b4469870311ae333c345909711ca4d5c46488130afe31ac45c4ccf813232b404e93be98d722bc9e08d068e071a0404b80d30032026c01587030746093c6678c6b19bb0c541764c6b812e31ac04d8ceb05924694411828d19e91c0e2ef802b04d617b432e802b04d6337404c809b01b200643818ccf049a3e6c1ee4703813633ac13d91530e063ff28a9c09b19d6025c63580d920c6454a469d3bd11a617d49e2c5ef1071234e46985fb10654f0e46b85f510794f060168019115e10d424588131191341e2038d06a77f15d49ab88c8a77b233441a88db8c0e236a78ec6391e394eee019803106614ee631c85d4a513136c24592890f431e8430d46b18b1210943589114865f00c415a832f21123e6c0d3849aa76f026c04e908899e318ec2158cf084270ad41e4821305ea03c405c53b58b62) (ReplayFast.packedGroup 6 0xbc1354007891e033c06180310036008c014802f001e309406e8593058234b417c8d2f19b603ec62c8d2704da177c2f385eb047234f469a8d29205a3f5c698835b24560dd4221817f053604646918007201a34922c9c0290046123c018801b005e30948a18593107b09b43e3c5e70cc1164e01883b1091e0404017811509da046469184a31a4a34dc2c985df0bd634d43e38d3a8b270f5c137448f804634ac240c00f19ad111e3158660888b003c0ab40f780d2003c07b8c7501b90c2e073818100f1094e07c8088834b05ac69c4081850e34f2009c459090234f48348d32801f003c62c8cef1a4e004c69c80810dbe07f469182531a6a11e40d2425382d60c2a009c0131a5e003c62c8483107902063aa81a51a7a003c62c80811a561164241847908fe34e469a8d330bc2111428c8d3a802734f40078c5919de349c0408d2b03ca0a0417d80eb034a116423c8d350bc232a400941a5801e316406b8088801f34f400780e7088d003e0408d2b050e003c69a8465034a0c2c7f5807e801f003c0d2c1f703fa349c0b38d22801f069469b8095010234ac1438d3b001e079406d80d9184a123c69c85930f0e402c03b8d331a5200dc00290f307d63df429085df0bca1984129922522860bf4697918d1a59164e0f286ad0efe07ec2c98d24891f020469582871a7611b403f86ad0daa07f40fd8d231a4a146c8ad9312834b02046958287001e069423b84711a6600fc46982fd1a5a18b424748d39a7e0204695806503ca3fec04881fb1a49123e2648e72834b0fcc0408d2b050e309489a90610bbe123c699803f08d601ec3568ff51ffa34b43168f9f233613940d287c9a33e0b02247c0d704b1003e0408d2b050e035c69d84c51a6e003c22c846b04b234ca007c0c51a76131c69a800f0d5a131469b83f300fe01ec69f8037007e11dc69990610956451a007cff50dce1b5406780811a56123c2ef8ffd04c634b4108800f0f92348c0fb8d271a761ecc26285170a3634dc83084771a711f260f281f91a4a34ec2628d3707e618b416084a30762426a247c6d503ee07f40fd8d271a46456c69d87b3098a145c99f8d3686db03ac0748d2719de3162185c1e503fa07ec691915b061634ea0a9c0e91c7502060fe8d2301020db40a9848f18b2059c223448f9a4633bc693816b219634e21b6c0d7003a3e24223836d1a45111e0fb8d2686db316404080e702ce054c10c8d29007a01dc35686d503ca07ec60f915b02950a4669c851b1a75020606b8447244e111c0408d2301ae0db46988f89009e0a446944081891e0204223448f81ae09ac00e82191f12352c62c40818102035c13481451a7a234c697828d0f9234a2040c0d70101111e69e8c5905260a6c694902d1a61054e1368d3d260234d4135835b0bbe079406b8153091e316423289111a76131c6a18d230a3e111c7cb814c9a87131c0fa8d2701ce3b6c23e8d32891f34f47c48fdf009e463c247891a82a734e469d93011a6a09ac26385191a86245c0a98d229a9734a41498d3c9a87146c0f2826d04d64c042ef835b1a6a34f40a684610dbe1d542234d3f9a7245bc0c081f51a4d346e2c18512888f147c2234d0786b609aa60fcd070bd6307a683c5170066115c60f4cf785f203fc697444386ea0da46918d3102da110a469c0f704da3e2469180511a66177c6778d2701ee34f41ad90cb1a72119c0b5808908f234d428e88d31f2e111267ac3cd1f910a461488d3c99df3e2c03480f503ee006406e46ff83d20dd46914239847203e462c4239842a08b42f58d351a7a177c06f803d08ca0a4c03d90ed0d5a1abc69b870f01fe1bfc69782c5055a08e430c8c79091d33b60898f0499d7059c0aa8d2285570be41629063055509ce3a586d504e60d6c1ba83691a4634c40b6814c84e73d8c1398d350bbe111c2328d3c99cf11b407486ad1c660604671c0fd1a4d337e007826299b701a407b80dc8887119414d8443208e01fa66bc2fb05fa34bc8208d2c999f42f47bb4cc987e63dda663c3f122a933160368c251c7601dc6948037043200fc01a83f11a6532fe698836d1a4532be2f08d3c9953131c69d4ca783e234ea040c08104d9327600d8f9899273f5c6944c8f81264a8263cc4ab21d131d60108d3c98df4d0c69641db8202076a636c1fd00d63d82635d1132045319e1dd83d105713196170905e98c70f4405681e298c30d447e48a7580b204ea52ccd4d1b5926c614c828b1da526be2908660935b26b465f8e9702da38524d6d24f02de06147074985930a0b241628d42930b34fc1638e1c91db2dec4eb812515a9238e1e9869091bf237c47189b1024626b2471c11f024229d246fc92b11da049449248db8b02499246bce3702fe05b470848d383d214740a648cf80ba10d23d6c0e10f59233602981409183016c0a048bf8cc619a41d38985188d22965298a690a6a296243fc4b11ce521ee33188758cd20e9c4c28c4890df0044220427984f63b3477582791a0909ee437828704f6332a437ceab05263362147c28f1d620a6c662428f851e0a44672486383f63e6a409c81310c6319c1408c6290c70a1c14c8d6c902736149a88c6e900b2fcc4d78f4c8ea706444348813100a1d4c13f88628ea71d4c6ba481390260a1c14c8e1f21ce35b2409c813050232448738c62902731ec4098c6703762402434cc8f2482)) (q (ReplayFast.packedGroup 6 0x98406686c51a6e349c6548d35001a348c62c80091a56000c35686d51fea133c83091350a2e177c66f87b28007349c0048d2b001a348c1308c5902ce0db40668d2f010200046548d3501be01dc0aa847b000634cc7be85070bbe145c9b386db0f6500260408c93001a348c1308c5902ce0db46978081019a037c0078e3b0d5a1c3c06380091a59031e040800119523d8c69a408180020d6c0408d2b001a348c066826118b203f407f8d270f6234ba040c0cd04c231640408d2901fa03fc6938d2f0516067a040cca91a6a0864980400584c231641b684931a5d00061308c59000a34ac000808106d234c414a80fb1a5d02061308c591fae352a000c0051a560034691826118b2003c000816d1a620da481683dd074a01fe1909330800301fc0004009842a0aaa000c0051a5600040068d23019a037c1308c5900c23fec001803d1ffe34a41ad8fd68003003469180cd01be098462c800f012602440638001001234b4692807707861ab436a907f029100160068d23019a098462c80810472003469183df194e001203fc00d06cd00161b68d2f0472003469180cd01be098462c80610eb21d3c7fd91730d5a1c14002851700fe098c22c843f0bbe115469a43df801a348c06680df04c231640498091018e34b469287130db90db607f80cc8473033406988d282ab098462c803f019a037c1308c59000e003c03b80fd07bd03de10c8cc68103059c671400d819a03fc11c80cd04c23164697800d1a6a149469c808119ce34f2040c77f0472003469a8d3b1a5e055469582fb04c2316413f8517019a037c03080fd1a4e07ac07b8d370b2a16440408565226a19047cf400d9a5e055469582390a2e34ec17d826118b209fc06684c7001a07ac671400d819a037c0064155801e001c1ba815486cf329c69140cd819a34d4037848e819b0d9c066859286cf098462c844506da132c69582fb04fe32bc1b38d3c8b2711142658d2b05f6098462c827f06da164c2ef8d3d19520d9a2c9c445099634ac1308c591a7a178444886a11a75132e036848f9a7a003c01080dc888b0c5469743df99d6349a1b3c4650d350a6e0288f88852303e47c4426181f234f40108069001e037211cc007088906960278086833f34bc0cf86ff06da001c1b4836f1a620f7c81c87df1989067e0b3817f197d06662d685da829f055c0aa852306cd03ee036800f1a7a008482540f783d64662040c00f1a7a008403784c51a6e03142388d33007e116403d86ad099639cc30c862d04c234b2009c46b1221001e0408d35195234ec01780131a56341c0098d2b0332348c0f880811a6a147c0a78d250232045c0038101184a164c80b8093012a34b469b83c3196618bc3304013802634bc0cc8d2303e2020469a851f029e34940038101001e164c11c901701ee0d6c69380fb07ba067c10740f7802634bc2c981991a4607c40408d350a3e001c080900302ce03dc62c40138332348c0f880811a6a147c03180070202006c1b681a518b233bc693823920061b340b587551a72004c0434239805e024c04a8d2d1a6e08e431682c08473053c1e18d24834b0db40cc8d2303e2020469a851f000e09fc006ccaf21ee0034224414f829e008c014800f2095053e697836d0332348c0f680070122018c0a786cd0f1234ec0408d350332348c28f81ed0b29053e0408ca91a6902060cc8d23194e123c6958029001e0a6c0d285e5000e0db404085df0522316413f8c8f1a5a053c1ad80310036008c014802f001e30941ee914d1ae2349422780910471123e2f581a4852311e400d80868103020462c80230052003c07c80dc8103066469180230052003c040829102ce4bac6934081829e0d6c017826b01010a4614880c5019a06942ef81991a46001c080803100fe1164227851702961b6c38386ec852300c408080cd0332348c35686d50296145c2278477052106960cc8d23020200c422b84510a2e11dc23c8c5922de069406680c502963fac23d41a58062114423c8c590332348c0118029001e34ec0f8848f034902060408d2a834b00c4228845908ae145c0cc8d23000e04040d2814b20061b6c0009310834b00c4228845908ae13a40a7835b0332348c003800f22de05b40b384731a62349c6998d3d007e069469582870d8e459c04983dd02360f0c69641a5805e09ba0a7c01b034a053c0438c58829f1b2c6978031034a113c28b84510332348c08085971a7607c40a786db0f6a059c2cf8d268f6b0db42ef800726ce1bb62f58d2a8b2f00c40d2844f09d2066429541a5833211640d286db0d6611e462c86cb1a5e1bb48b784730b2e34ca376c36d1c6634f223dc47708e245bc69e87871a6506960cc8d23194e066469181010292069462c847722dd0696677847b034a349a365c029001e1ed2362c4c51a75165e8708d3c89270a6469e423988b21b120cccc1f0052008c00780dd01be08e469580650222349404881150226001c0808031005e30943308d3b03de17a469b84c50ace034436586cd0dda1e147f1875f0332165c1d8851709260b04696907f2085124e30c85b30926115c1f48d34983f00a411c8d2b11a7234c69e45e98c5217a2469c00f05020a1c6978cdb18b117a6251849d0afe15ca2c9c0230052003c247c0df01b908e61ba8238888717a43304007800e1904247802f04d90a6e3da8d2e8473) (q (ReplayFast.packedGroup 6 0xf341e482c31bae273c47789cb138626dc4798da11391375e2ac8dd715ab2bbc56a4dd78aa2375c6f38b7312aa2cb41cc811f18d7064c6354de78d262e3c0928fc10eca1ccc599831b03260eda6ebc5510ab22e445bd8ae31f0637467e0819318e937361e883c915812b8e6e6939d0242047c5714dcd92fe241c09289429b93046c34f436786ce266a6ddc6891b7537166e493091c2d123e18d848e9b67197419591a091df23bc6d989bd073e26da6d9c8ef07320e444eb4ac189ca1a3c344913b1b6615c486c86290a5e179432149c5968a27140928ac09b77110c1bb4db983f60f726dbc79b0ae10cee8d8833a9b67139489d866103f60d726d3cda723f536c62d6868d0bae44bc8fa4dad97261a546084da7a1b244ea6d2c9ad0aed34ce0f38d328d8f17e43634c2583ce309245ac03f116936761c182889b37024c9c24d418cb635020cdc5bf0335328613f8ca09b07130c9304d078b06341a213c137084d098631e8260881f0dd42074d7f85b23f12040c3cd010135de2c492be9ae303849a5429780720a5a6b6c165263935ae28c931a9abb06d498b4d598aa6447a6abc57d2205354624192048e0f07043834d4d8c66428a6a5c4dd26e906c60fc81b087f300b41fc4d45863e477a56fcfab15bd350e1958f1287ff0ffc8044d4189d64652650c2ff194134fe334927c907f21ac41f4d3d921a252269dc5af21b934e6194905c9a6f160474f47d787d60fd428940ef81de1f5a69ac0591f8d34ce07190849a6307b49af4d2f858e4d8a696c059006a04e48b1825108324caa695c3c301ae4b146c1810b18c534a63168fa499c716942f8853519c50e161c28d229a4f48bc7eb927699c7338c7d64d2584d208aa691c31d1f7d341e2af850e99ef338c6a24cef8b5644523e6c53f0f9933ae31e9100960b14f45824ce78cce44fa671d1a70ed53316300825b1ded2afe26f8fc320f111266b084d0837b04940de43938b8e4704662437b86f62b4c57a8387157d0dee1bd8b0707262ca21bdc37b07022e7a12fc0e1007201dc35686d50e96023c03081f1098e10ec28f8ffb0022053412f844899bf0bdc17683c90581336e1e6824322ad31fe24b857109da04ec02d805318fd29162c4850c9103016c4404985948a26146a04cd7a30616822f1c5fb0bc5335602d85091f5604fa662c31b067532fe9b28376995f3a1c710816719b11bc60c982051f9a1bc492841998c66197c27084e31ee6066428283569953122c39e861a994f064c9284c9f8b4a164a64bc31f2519324e31a9212991f18cc0cc46c3808a102c36180a484f308dc3c78721275a171a13bc27904ed2f2e9538bab08062f2a63ad10f204531be4a8869712dd317e0f4820698b305dc81a4c2582e64b6a60fc11f0246272a20dc31b08352b8620e937a949b17c489649ad8ae206ba3fac7f5135a2932532c3cf17a5291604f89851c360b2c7144945813e0b1c7204389871225141c1895087130e6c1c48afa948342f422749e7803a00bc09d49bb805e00cc78f8f1d086526b652087f50802290a485c13102561a7a46cc05b21191fd63fa8a4091a7131c28c84410ee21522062c74d0d5e11040628078881f07f41ee42938526170c03e9259081d22d6234931520360c2a448c4c522c920560ef805303b91fbe02c805503c11fae20392668f6b043c70247b3856a0cbc4b68e6e8e73187439c83b48f63175485185af220d1e2618f92d325811dfe882824304411d6608581aa8e27014c7454707821607cc0d5470580a602e237fc3a31f911bb685e84528dbb08d4305900e84c7090c345868f04c644ac1ab46cd8cd21a041a086608d9713b42758f72851f18c490d82f4850b1b2c2f785f9148509e613c8285051d1b2e522860514c91b1e2f9860114cd001600288150d8e18242fe8c0a8d8f20543638c1084ef09e4147828304ee3352363c5bf102a420a362c0330571132e11a84cb06791a86017801b04991a6e45a85c68b9344142ec45978c6e0ad41e482f487bf04c41ef45958bb2177432e868d06ad164e20385c4884f197c32d824708560d5c34685da80bf109c02f45918b564672285c3d103b9132e8e085c88927175c34690b0891f08d48f04481889a48ba23dc3cd2241111603a8d0487bf090403f436d86da048409189ba86db279c08f8ae0801300246c28d6b058a35fa1b3c9fd023e2bd2157cde7001a0abc6ce817b192d0abe0b7816518f90aae3329132852b18f426840f780da03da139cc9f1359098e20c842b0a164422130c57f047319a497842218c76176a0cfc3cf11b105f608382ae82ab14d473c40fb8b16143c23e9376819f0c6477940cd803604ac8c240cb8c6e0ad431840c7892e429a040c241026e0d5a039c0f3016d003e1e58667218500360398171030a05f2004c0091dfe0b24762400985960b1c75c400783f6242a002c7eb18be1fbc5e440038cb21a42000c00306b602046958001019a33dc6374003810234ac002800d1a46098462c80091a4e059c00080cd01be001c007836d1a5e0be40018d2d1a6a34f411084651c66031c35690651a49031e1e1919322963f3c2c08c628103033400080d50901002607e80cc8007000417c8d2d05f634ac06780cb001a348c06680df01a6098462c8007184a17ac7b1836906de34c4931816d0a2e331413986ac8003033400280fd0002) (ReplayFast.packedGroup 6 0x21045e048e7801626fc994803491ab15ec32d86290ae1189e60d8d370c4e28fa468c57d0abe229a455c00b20b1229e00591bd1285228e2bf90569143101c5ac489d8bf6181c5de4873850a291a427c563227630dc8fd461d801628fc88682b1137d0ed61da86510c39211696b81e2905b07cc0e0820e90530da49a143c3878606b240dc00b0262471a400c10902ad0b3e676815682ff328c0bf8e1681b705b40b48cc281ab402c1ab406f826a067c32f937680db04d40cf865f0a1d01ae2a181211d1501a620285a519ed009e05082ce804b15749aa40238a6e3eb200bc57d2245002e400882d1c260de400580d500da01a400b802500460c340ba87a9049a438c613819100de01ac2cf80db1932009c4558611114d009e403802681b720b40118829060e0c04427406b80d203544168023061a01b40128e1302ea1ea40c8801704922004035886918f6057c40d82811b3101be0128017004620b4036806901aa0c340ba8249049a20047098379001620a4035916d074648c47dc856110e6228c42291f31139008e400882d1c26036c06a806d00d2005c012831502ea438c450802311aa43bc91488d1032201bc473860b103621a449e820e903701ac034815f02e6328a037c82d01aa0c5470983790016229c06d806f00da01a45e98561041e4e8440d8c9590d206ec40948d59c260de40058023114e01b4034882d01aa0c540ba824311ea0eba011c8a100da01a441680d5062a05d44008e13105201ac18388d504860ebc67d8869192a31ec2af802299f7036c06a8ffd041d2356414882d060e01b403480d5062a05d44008e1301b601ac01290ef2452064463d8cfb193221a4308820f17a62352450c06d00d220b406a831502ea20047098379001620a4012863b21de064480088a111a223d418388d50c223262800c82d004a384c036806901aa0c540ba90ef06f2002c4148cfb060e229c47a900099f701a441680d5062a01b40c888011c260de40058c990c0e182c45388f511cd3266035806919f6058471a480190521a5c400482d90521a54416483b8aca126a416c83b105a158464c500b8cbe144a721c63b272d32667dc8c991c8520b67098379105940260ee8c3f03b1400634a88e69fff0f4405a863d05ed3ff61e8863b17a503060608078804f01bc0348027002e12142648f7f0ba610d2709c8290d2a1a047214d97826a0f3c9bb865f06a533f646b8cfc99331a5441440238046005c09d8d9717a53236646845f1c25225646b8c9902d232e2414c89501aa01b40348829062a201244cc40719c5225644a8379258e1a4c47a889899c30a2c6704ff98b4a17bc2e240038c6e000c8884ff78cba197c90a85ec86c34d4c31842558cea051c12a83608fa718e421285890fa53fae08c91849fc7162c28a4fcd824220aa7e3ccb304dd3f163338bb10a0a34d2659c5b10432175a1ddccb309b20eec17b4ccd813233323fec57b0b0613ba38dcd8d03763a6a166c71b05991fee3fd8cc10ffa2efc30a8a668ff71fec5e4936914e11fee3fd87fd0c0e29227dbc0a1000110be219842f0c7249da7d8cfb116ca1a4c5b34fb18d2a1a5c5e44d53811e02546a94f9f860e3c5243ec26510f93e6e5ca869718213a467488d85036e39c2148c04f05213d262458f489f333ae47c5c301060e2ae27c1c307060a26727bbc69317253dc62ae8f638b0614527a6cf5b0a253c7e8e292e09e3b1a4c51d4f1389e6234a5a0c69316813c1633089bf89da13ac01a499f933e3c144df838b13ad3c161c1839d1381267e4cf89ab070e268277fc6950d262db26e4c65b1b91284e5098af49dab010464d4ebb84321b2412783cd06a53ae65388a11060a28f25f0cb9317c22e7a759c57b09ca26dc2954eb18a0a3e3a460c8491182176a2b6c66301960ad431b911110c61a442b68f5f0cc13aa6284813c9d3f0f2415a903c925314d449443c18a3634c21aec1fb07820d7274bc66720e13a3e1b68905024a25026a3c0a11a8d05760ae80008e1b040c83a8ff68127024c17c874e853f1c3414f469b860208cc34d4e8b880e3a242c94e6f824a135420391c89caf355c24e9067184132a626d8193195138ee1e88e3b13ad394611a860708353906159822a9c771a5c4fe4e37a716196c88a49ef9f7214c44f786809c6749448d18d9c9c5314c409189ce8f8b1f14812441d883a3532713d175006a16ec6384e1f93aa2b4c08f896099bf43c466f4e1da2be168270dc09705d9385601481389c1f04f46a581389c0b197432d8151023526de2d081f51ac123be4778531136d06f60c992f31f6e06f26f3c4372341375e0488567098a4a4a6e8c0e12355373626e913c936f0f4434789b69ac3358410785a091df0f4434788ef136d27be1bc89ce936f35842d081f7041d250e97685a091df26dc2a885570ab237341e683c911de250c4f781250d2a375c4c68dd1129d375e09286951b9a0f241c882051bae2eec5a690250e4e1b8c0c6807514c5375e1c881250d2a0f244e78da18d2e2d524f7c9ef0d2a25fa4f7c391040a047c34a8b4725de2f924a1cfb112861a5456149438d2a2b9c97d894291df26dc2ac83d1079a23bc34a89bc91df0f342ac83d111de26dc2a88dcd079227bc34a89e893df368434a89ee9b43368434a89c69b43273c34a8ae2939f48e47e049b78aa2155c2ac8dcd07a2)))) (q (q (ReplayFast.packedGroup 6 0x1d9418e86a28ed315ec2b188a68e73139446d83dc8403080468e46f58b4a19c443b45c1892e15d2100cfb10d023ec410085c10afe229c2ac8c5706f21ce45b2896f17661e744ed87690de91e761bc8121247a46ec56c876507461cac1c28b0c8e733ec410085c118ae1ce464c478b86d64ce23b4c57f24e60e8c1ee81fb095e15d239cc57f114e156439c876906f21a5c4a889c9247a048456291bb07461d9457d872b1a451ce62bf88a70ab21ce43b4c69716b51ce6331808d06f2135434b8951150e48f456283a30f162bea37fd0cd0ae917067d88c57040232642e08bab16ca2e8c1db85310ab22ecc4b78e790eca1cac1c28b0d0d020de41d186f5a47a2b622e0cc991f6208041db85310ab233ec34b8b5716b6101c26a8e790ed61e4c7fc8b610c822d8c93a922c88133cf42e043b78af6229a1c9c1931c650cee26b812306763d12113c193104e443c92842019a3a3ec4100822718ae0edc1c98bb915b227bc091896e876f1a0437a83a307262efc54d8b0d148e1bfc2fa87008727319c30386971455089e7d8820118ae089c1db8409177e2d9454d8ad912de08dc18d812307220e4c93c85a50e032f1c3208bc28813319c34b8a87158a08dc4a881230726169c2d28b630c822d821dbcd990cc6023411383b716ca2b644ed81bd12dd0ede11386630c7a0edc0c98697158a3d9c4a888ef16b631d446543b78cc6023434b89c8837b0e4410281bc844f1bd41138d98859b0b346ad422789ae32641db8b6515361024586831d0dfe2f1c31a927313b6064c92887370c822f0c2d282268dff0c742d382a70e71102626b91490a6225bc20492fb13b510261d1831f24e60f3c85d8635081208b437f8bc6876f135c3808697150e16143c589c90016064c443831d076e1cdc3b489430a62209c4a8478b863a0d6c9398ab70c6a2d6c5b186750b4e0a9c85c470180161a5c4438afb07b645fa37fc76b0f26356a37ac663091b0f347b44409a292488c37f43b38c7a02d417a42cd859a1e5a154c6730f221e82113c6730f21080e2d3848b09ae101c7a48e79239a1dac1d98e488403089c70941bf89ae048493384090326169c7e086f30ed61d943b7820304021e4c3ce87770e661bd42e3856b037e08cc246870105520ed2113cd9919323ec41138d1d0d0b122c2038fb90a621ad43b5862f8f3a45e2113c227178e1a5c5b1456989161e2a244c48b080e1e2a113ce13044e2d6459b8227844e122432081b11932101c2b48bb9176e3fe43ca876d1f7214c427a8e7909a645845d745699932101c244864110e6326420384890c8239ba244c641174a4e8c11380050362063c2168bc1080e39142b4840717722f0c244924a8ad306c42038e450d0a101c0c78ff9177612263ca876d0f1a1ddc26b90f90d6a15a427d84890a3607c46fa8d6c844f19047098d1d044e18bc94f84d31932101c4ec8bc31f7214c427a876b0f26492c2fa8a4693b334dc59d85ef1e8125a601792688c5f19045d293a3044e00142168bc1080e4a7c59f8c271771089e3208e131a3a18bc64c8407044e21cc5dc42278c5e3264203822712d22eda113cc99044e181c1424227844e18bc64c8b39080e10b47dc8e7b0a62064c35a876b0f263fe42c389d89677101c2168c269673101c59c8b3d16764a747fc46558d2e2efa317c641174a089c9d18005085a2e9c7d08bc1080e39ec62a8b670c5e19525d3c005085a2f042038e7b167e2ee45b3cb3d0326161c4ed4b3f99ee2eea317c1930d26161c4ee4227844e1904709862f1a392cde34b8baa8c5f366464c84070c5e21ce5e18fb90a621ad43b58793249617d4439462f880e39ba113c641044e31549d1862f000a10b426b8b67167a2f245e18bbf179619ac2d28e7b1e120ecc7f246858d262f1232ac407167e2cec6718ff9166e1e5494d85288c5f18bc9d18005085a135c5b38bc917862efc5e585a50cd6313c7f283170cc1089e1138c311c2619043428ed1176a2e9c5dc8bb70caa25a67fc87950eda3ee44b4855900462eba768c641193234742038e6f15362f0c7dc85310d6a1dac3c988bd148d39be44e869716c24a74925489d913a0a12342c6630c6e08e431886910b4623bc1e88e131cde2ed45d38bb9175e195426a86849cdf326468e84d7080e1a1459e8bc313b62b645d9831b0ce239ba342c6851e8217bc768869706362b127a0c69716c13b462d28fe50d2e19c45ad4cf7880e309a5b3c6930d2e2d9a113c2a1044e30c433193530c6e08e4320869111de33dc709cba30d2e2d5a67bccf71b332ee469bc69716b933de64c8cf71a3b2eac67dc69716b133de26b8cf70d2e2cf45e18ad9176619c42d2831b1cdd33de5958ac516c234745ad4ced8ce216948394c99977e319e34b8b5e98632e943208c3098af2cf4342c6971655089e11386850c6e4d4a5d2cba50d262e8a618cc3118ab2ee45ddc693177530c6002842d184e21046188693175530c62038bc0984f3d1c7a085671cf52f065e08693177d089e2168c270572089c32084470cc630c2613c2b3184e198c3488c6713921a5c4ed4c27885a309c3208c31800a31546188c57189e159c5da8655174d309e159869118ce38ec34a89c880070f2400149e5885627942894c1b817e47a402a8c8e977b2ecc54d8bbf17462c3476891b11cf12eb62bf8497018e4d642ba4841975a) (ReplayFast.packedGroup 6 0x410285cc4190646389a859c90d071a28726bdc48b054e02846bd46158c2a183c84b50a582420002851c665213718e47b350978d2a28ea842d2c5033a0f72841c4e90f3138c602d813a9b4b3a3c09e8000957b15ec6d2473998761ce21c3ce31157a0e1c567480f8c76203a840c23f048e195462d4bdd8b56008496f85d5218209a47e245d18cca17445ee4db78cb636da83fc3d1055541d68989382a0e31a545995069882e4ee2724c6931c91419617a82ef01e21c12831cfe707b600843725059976204ea825c485107d285650a861115a5412602a805903c5411e2d5922f07d64302822c9a11446064c5194ed189ba199401085ab1a72399c69f8ed084570da4115500d8d2a17fe80686110bfe2e5a768ced11f8b10647e24ed18b56463c2ea93931da1410621293b89fcf19dc34a8fb10c2a3f9a81fc4cf1f393f9e7f3860f147540e60858fa6a00b00cc802500da01a28ea80dc0210bb2165480bc5af0b62389a5ddc63b17750c4606b8310a01f042494a500d8bee28da802c031003e3f4c31d8fbea00316ac010918f0856106486a8f4c9da3199401085d50d163b427f3ca2b0c222d927e2c5ab08563d324c1c01b0856260c96f86650042175432d8ed099bf10dc2ee886519bd3efe01088bd167617525eec5010cc10bce74c82f2930700842ee85d708562cea4bdc7990b5e276229ac53517ba14f44bd45358a8614d44c149c9882227227bac57b0d213cd6245819324d5285e79a8a169ee700cc00f824c9ec3137429745779b4a042c2bb4f5d8caa19827adc66709be19827a6c6670caa2cfa7a0c0e71db53cf635084ee87ab0f5406e43738cbe0dcc2974f3191de0bd278fc4eb09da1274992857487f3007c1fc4f098a72151448b4e27826e389a6e6cd4b1b993bd677a850e9e0b352c2a88dcd88623732768cbbd0a253ace7098e918c062f8634a8be09cf71a544b04e79821606ba737c6951709397e0d0920e87331a5456942f185e225841cc8ad285e30e7c1784e498d2a2752713c12f0069384e3498695172537d613485ec9a87350c94c4df38f6a19826f3c4e7174d376e085813a9b93057c7f34db389ae4aa48124cd789ba160c66b4d998aa2373266bd1af0aa2335a62ac13518aa20626bec5850f4115ae18e82a70ad535168cf82be9a6b4b745e5473d8326136c39e473b863229322b5c48b09b6064c39d856a8e7b1cf48db4d2d8e3e1cac7df4d238caa143a68ec58309be44a472f933c81ab0f3428980d509c61384120823b006933ee1828e9099ef4d241ee4845a5ba2e8a3dfc1b90f7d078642281e099c7449406e8873209133362c5813500da3f8c40c805d2405008e7d8933500450ece1e883b2998f001c1ee4c99a192114264bc3cf026a487a62ac3cf026a315263ad3bb1481319e43980dd01e63c6262bc1fb03ee4d2425e938298ab197c90f4c3193ce0d5a613c1ab0eb21a8403f469b8b4a028434d400b80163f125e5c00b1e992f260058ccc978f002c78249bf801626fa5e2c00b1b91250e00589429783002c78f4bbf8016389a5dec00b1a692eee0058de6976f002c6d94199801606625dac00b25d92ebe0058d2c84c7002c13145c980161722365c00b0d951dfe005877e9377002c4dd47b580161ed234fc00b0d3d2e9e00592c29217002c485478980161e225d2c00b20092e8e0058cc696cf002c6be4b5d8016412a5abc00b23212cfe005922a9677002c8824b3980164caa59bc00b1a892ade005920093b3002c64b49c9801637ca4b2c00b22ed25460059168926f002c8bf492d801645d2430c00b10c1232e0059142917b002c8f543f980160fe2453c00b207d2276005917a90e7002c87f479980163dca3b7c00b1ee9037600580dc8dcb002c7b04035801600d232ac00b1eb515b60058f5c89fb1e7c3cc439187ae0ea2011c0231a39080695c81788047008c5b28b5f1f6208041c88ac50ada0e4456289c9024a2d7c44386630402254427e85850b2633ac5ad8a87119608dc3b787291d820cf227ec391027a254456289c9024a2d7c100842d16ae101c27e876b0f263fe45b086550c822d8a32ac00b080e221c8fe864507b2412c6ed456d92a221cc5ad88cb0ede1ca42b6934507ae2a1c7988afa8adb198c2c3879d16ae2d8c342893716b90e465af88870cc608041e3927512a219544e481210ada2a1c372840716ae16147b385930c6a2d6c5b191bb0ed61e4c1c88d5a8dcb13f43b5879323b228aa2b6c3c70cc615b47b48b568adb25445af9275080e13f43b587930ada47f45b144fd939204848dd84fd09f62d6c29884d71d662d7232ac20116be49d4331858710e61e745ad853316ae13542038e79245a1dac5b18793268a17345438391846628aa0c3c8cb07223b3a011c0230d2e08047d8896f13b6061c8b68bb2830f0484102853723761dbc3728a470736061c1eb81471619164e0058559128515b619083c70ada19042d1889d0b2518762dc91c4804708047d886630b0e21cc32a879d0d2e2f2c0118ad90c3a4d141eb8f251779187633185870f3a2e8c5e38685126e2ee2011c6630b0e1e744398bb307962f4c4b780230ed61e4c30e863f1536190452388bd1785187633185870f3a2e8c454861c90ef101c4b2461da68a0f7c5e386850c3a2ee2439c3d7156d1e8631e82388f3b33ac649819a8ecb4cf449685748d47)) (q (ReplayFast.packedGroup 6 0x1f0e2d58bc68f770d743304263884a005a110c263185e090c110847b1d6e10ac4b2432d865a0ac41e288630eb108e631d82388cdf017c1a941898d2a2bac34a866f0312150c3498b788dc71dec7a3466f8d2a2bac34a81890a7a0ee2222c53f12dd0ee6349877b17090ece02c875c871b336c18941898312388a1c5c79f14e50626884885f0d261a540c4435f8b5631c20c4c445112e0ecc33280cf0cde0e2c33e87c30dc61eec39587bd0ece1cd439089d5220a2a4c0c48b791f9a048441384f7170a2e3c26986530c860d741af818ba19214ba0c4ca3b071619dc1d6838d16ca01d46aa8b85028e06240c5811d036a05e41dc8b32871b160c2ae880b17ee0e3244bc0cf0766111433b83ad071619bc33e87bd0e421a5444b4cdba1720d4244bd105112e090c66d8313079a0d4402d896508324262222c6931cf61a54222511f828e281a88ec301155111161d980cf0cde0e2c33e87bd0e424474349838b0cee0eb40678a3b112e2a4c7a18ad3156e00c400f911f22422d940438444a243225c855511f871619dc1d68b8502b2479a88ec3b31fef19941e88f778c7624f2777c30315191e7e6cb883308322ada1d9ce1310be1a54349879f019e19bc1c5867d0f7a1e3c1d9876716f2225c4ea8eef1f9a008c4078b848f3f1e7c42fc69515d51e7e34980cf0cde0e2c33e87bd0f1e47f41fe8d5b07661c8434a8d990b060e2c33b83ad220a28ec44b8b850466051c5498ff701a90ece34a8f77019e19bc1c5867d0f7a1e3c6ad822d0cee0eb488e885f1e3a08cc349867d0f7a1e3c8fe83fd1ab608b42d3879f22260ecc549511d8cde0e2c33e87bd0f1e356c78e823515dd444e5bc840916d92c861e38b2106423e540bc9037048e376a887c41912c935568d78551240a340260fcd55183e25521c5c6771a7a0e2a867c133025a2cea1afc14506bd3d2e3589115026604b44068b3a94e7217c09a8d9700ba433a1c5c38b25a921467a58851046629ca884c6950d262c1a747ce8f06da25f2882cad31c3e46fa855c5871cad405e902845f1a091dfe88a880d202e1ac2110c3cd23de1dfc110865d01013ac607090aa80bf197c02f40ab879a02aa3cec58d0f3934be0708d2e937700ac4dd45e98cb617a24a8c951125320cc494406d906601b21e1c1fb07850fbe1f78eb0a0d316bc8344d538122354a7fdc0611ff5095e018825698ff15fc63f4293807a0a4a36ec3970db91e26334878898c30c7c63050ab808a42aa59bc1ef26592afe32d8b36928b199c55f47b18c721ec217fc2ff128926ee00e89ba819b0f3c06645e987f617a2109c637042514d629a9306802b025400a4ad18c66461a0ccd3b70331098e61782628eff30bc3bf4ab7956e43ba13cc6950d262e4c13c8e848c3f4d240ad43b38766187c5684ff7a67638fa1ccc69307313d4602d909892a320cc4a84f478a8a3fda690cf471ea2117c69050dd8d2620aa1aec65f06ba4cf286ac3f12103016c21a4973880a100c4b947a18b121e82814c693130d406e33083f10a0a45c2806c41118b53fde29c89569fd71a7c7ae485f879e217a29fc53f0a8a25f27f3c5b523893d5e81484e5174d35de32f8d7700bd369626f8db92679017e1918e2700be259244ec3d91139104621084111c4e19543f247a98f5222f48c74bcf8d1619845d88fea819f1a4c0674b21847e30c250ac26b09010ee618e83b8925304d40379377048e4352067c0cf1ca63f9a1c6c961071a2e12067c0cf179d19ee085813e86f70b848a240cf86f640347f390630cee24a483185870d2a19ec0108e57142a2c1c4b08b79019e2e12494c021164224a41e785ab0cca19842ff83ad156e46022ffc03307ea15b21bdcfe700420dec5e785ff083e420480d45ff8d2a275434a8da50bfd395e2ab89429b4b2f3c34a896106f619a47f390630b5637749c78b21125202fc34a8b7916da3a1409080a10cc20004087813a960b2e4c2f88b96871b0e345824bf782b24cec271881897c32fdc2f88bfa97bf00c424e4bcf8cee2f825cdcbe70c162952494c669004224a2590c2470b21261e7ab8a3b07162c1a494cff708962592415c92917be150c4c3437b9fce394c7f384c90d261a545bc8ad31fce0dec010880f0cf61a5405e8b2113aa4cdc09287270eda20ac5548bcf01423692590d063160d203e6d68642886f418c58e85f116410dee7f3837b101e3f9c21b84c90d261dec5cd4e538b06157401089429737418c34a8b6d17262b4c5cd8b07171e2e142d39288886f1324729437b9fce13247f3906306f610dc31d900d0cca16ac41a8659245e15b43e3437b8d260dea6d6c4cf089a155c6d6437b8cf20dea6d6d0910a590dee1bd90630cee36b434a8b6d16f22b4c4ea8b07080e0c6486e4af786322bda729c57d1cad0e1e34a873086f7418c33b837b0c060e1a055c24101560bda32cc6591fed36a629584730a5d1c0e6d493730e06394a881c31d235143fe10d8c30962719ac58950f79ce631e424250f389ce14a2877c3cf21760d640988964a1db0f3c40d896506a5439e1d68178a1c70d441a986a114e930c61918c30a1c3465c2b64b138cda19bc58950a5814242926dbc57b1b6d0bce17982eea1bb049479450d9879a339a86ac23f0ca901b62c581351d6e01b428784e30f3143363469276a18f18f474b43b58e6a1e7c1da50c38b56) (q (ReplayFast.packedGroup 6 0x18c21b0d18b0c610d6647288211106215c457882511910c4e1e6831282e3464434b918282d305c40b441838cd20d64346868f06c248640c151999b6e46f45e34e178d2e1fa25f4cbf91326385c29b8be88c57196c31583ff0a5e14ac2ab83f69f6b13a47da4c41933631044cb50a5a14a258a6a7cd4f26e20002676c31d19d9465e5c391bb16f5465622a881e9e3f101c7b24bdf8af63c7c3b2857117be4c928c9c5830b3e14528c8ca9513ae2c245b78b87166a2e442b58b9c8f071e0c232925e913f227c5cf518d93f217bc4fa50a5952a275c5b790a516f5426684c8bf8a30f1a5c5cc5183982e2f6c5948bff157227f4604856b16a945fe9a481aca2ef27f45aa899b22ee2e7a8bdc8091d251fde40487f6913f2e543988b9916de227c5bd5179952a2a1449a8a81136a1bc4557517796521bc46044e7b8d2e275c4b18b9916de39ec5bd5175803e007415c9173893618c27f0c4e91fc145be0fd81aca2d31a5c4ba51679572459634b8a949c1b1a5c5b74dbd806a1ed4084852a996b084c029859698f731ec6de8cb502c238323e6c6950f994586334895d2411372e0ae8dcaa2b70fc418451558cbe0d841f6835d0935454e1ed80dc9b8b15ec9bc4d8f890a37122dec5bd1b1d451e1ed8d609c4b01cc71248c38d261a5470988c3171e48dc5b651458d261a5432491131c25450e34a91431c2541c68a28fcda0522c1a55dcb1d0d2a2aec599c6950d2644245b68b8f16f22e5c18e84d7080e4e9258ec69320e12c6e5838fcd1c252c1e0c491471c2515f658e85f7163515de26f857d026a15da4b0c6930d2a258429e8b84960b13743348343025e04dc455866091bb384c34a88dd0d262cca46ecb130d262c1c5c78b97160a2e1418e84db0b4a237468551478d26192434a91130c822c125d6c8d517593f36349818918a2161430c88c30d2a27544b08fcd0be21e9a7e6cd0b0f7a1d9c8fb8fcd0046395c5c248e78af63a0c47351438d26450a8a2c6950d2625842a18b78a2872c14889513b8c6a3d9a497c92f1f8224aa3acd03722721d62887c3c5221e1d6289cc2bb221d447e9bc813a8a1f1a2c346850f0cbe0d5a887c1fb078920ae4158808a017142465b49858b0603523c0c98502c21e0267dc563089e207a483c9071336258c67d89349d272d544fe8b2913362fbc1138c089c2f264c5f48c03169e27d497d8b9492eb25d44cd4da38fba12bc2b84ca39b46328c6444e118b12415a4b5c66917460d5243bc96710ee25aa65bd12d1ff52576215910e92b730dc3544183a0160d520b5d11f03c105a60b48e9b02d638fa0b8c16902e2060c70b495392b625544b08953113e25724a7ccb7129e3a4a646cc8d1c21449e2cf9074a23f02ec06b8fce9e833a9c88f44958b721b1424a4e95898e3d025e6cbcd1d2a2fa2806c2b9214d3a56200840517a92f36201840517993a0e2bd8e8282d339340b48f36931b17bc4cd49898caa40324bacb29028e2ffa4a7c45f1d291cf64cc8907131226344a7899312ea1cf449a511f931a25fc4c9923712e91bce5f7899b13fa30243798b54830b06040c28e9aa20f3a0473b81711c11125624a90a6988331044c947f797b6304460a87f717dd43be2038bee9d4f036c6828e9b02ce38fa0b4c1691d4d43b617682f70c6e1f22870c52706ed4326877823b048243b2757cd4d0c8537362a88d9907d637326e0c6691b810a0e1418a588e073abc06d8d048507497c1418702a1731e64841d2df0d163ada79dc58712853c268ac81d89bcf142497e4dc5903e008a6d1cdc502e6368a640c6690cc24714841481fa50a320479d91068a8b207c2a0854513d1325664a81909b8308fc2d58dc29b5f1e0c92f845f1a9e00046e081b71b5d370e6b38de7006937066e0845f1b853b762d98c7090b7002442d4a0d82ea0024506485b90b62a942a089349b2f00c421947f19d421fc46874415906610546cb4d95896e49ca68fc58b0b1a10b2651d309194527fe49190b9144126c66ca8f231da6347c72682cb136227fa2e4c595026e1722522ca45101a1952761cf0921c125964b290c89c4b1624260416d82da3b9c0b78e2082db06140b68e249d5f235c22f846b01b63cba670d127124527fe4ff911f12112836506890899a7338492a8cd304fe3b0a670cedd19c23aba899c05b20b13fee02d8432941b2824506899d1ff6281277bc45f1ded3c3e02c8f930cc22ef42d7824c9abf03840738d5e85933aac6b782c91dad05fe7878f0d08be33ca06dc0db02fd44be95d8432a25b00c400f813aa2573eb455451278d262482891c7dd224324dc31f420981ce0822883cc81250d2aae49a853b15554386491853b14b9392e32d90e08cdf248c52e8a210cde051c725466f94ba10fc53644158a1210543375105a40a06941ac4e978c723a5a864ce2706a542e60a38a5ca133051c58f4ffb82423a227a8c57b0ec93a262028e8923fd3a2e1a8835300b23e12189c31304863d441ac4e7b8242227e2f787f78b4a3a2a3f6c89f0fee14e43f64d75885604cc00b46b18d622f2e40684250b1218e475b910700aa2f2c9da80729aab0f6c2bd83d70dfe12743b280310351336e1458ffa97ef133405b4aeb8af61682549c4e50a55193e32784fa91431ac421293b5048a2f2a44bc26512851f365bc8b6516da1f345c7486388062282413c25b1ae9) (ReplayFast.packedGroup 6 0x114e0fb832506ba114c1a3857703120d643cc9083179515de2298ebf03ee0d1c1a28341064a0d740d786690cbe4c84319913f0d22267c34986951ae627544c3859b14b1114e33481f70aee0d742298bca8aef19743199155191d114e192845303120d644ae85c888a74edc4ae8c8e886318cc7e3428383122c9c5ce8c0713f507de21889c726d60c3c141857b03ee4de41d6933b076e04ec4d889e70a620164029826f04fa13243818d468863271c9b5830f05060eb40fb86690aee1aa468e933f028615748138fd9004633dc25787dd04e220141a78822850707dc141834f075a271c8718059049a087c0158f7308621574662800b240d10c64e3936b061e19a40fb8283069e0eb47b988b300b24cec011920508a620143378189227610c481490168507271c1d681f70506279c1378387861e1a8c13e83870e072c6c3818b50936344b465b920519f50a0e4e381f70506132400283ad023a0c3c4d8818918321bd48bc9177060a3c524d8c1f7026e0a0c5fb81f70506132424a8453240a271c0028023075a208c13882769047481499d8ec31362402c80b859f1a7a036c487428383ee4e5409b812f075a0d44347868d138e0c3c9b5828310462f7c2ae8cc517ca4cfc7bc848497cb07dc99d89c726d64e541d683510d1a1a3c0978137061e0a0c4118bdf0aba33144d88631268609f44b08d4697bf0a0c9b5830f2676008c9028bdf267e4a7c24d8f791fba00cc28690171d4e09bc4338b50904719a432d85bb057222ac990800904fa208a5efd20500464dac187933b0c624d0c22a827d057241ec7ee90171d4e2d4669e890e93d32f944f4499f964a267c540ca811529267e592830f16a2267c6028bdf16de2c245cc8d4917212f7e34b838316512d465a88b6f13ae2c247568b9896a30c0434b8d8117b602844fe4b258fca29c24e3c1f7138e428c1a7877f10ca2c945e549c783ee271c14191bd1b6e15ec5ef8cf726f20edc97a912d08fa1e642ec49c78c6607dc33489c70af63dd467b9379076e0d3c2ae8e31191d271e31985ad03ee19a4432834f06c244fc8968def11611a6e5a889c716861a6c59a4e2d93fe284451482a71c59351e4ff8a511422351c4d54cc5899e3e2246ed02911b915ae2b58a10982710fc6624bd78bea2f5a2b5ca6314de26ac52e8a21145215ac5284c0796a6301c1c98c129ebb2a0450846f597222e5451e8a9516122e645c38b35173e136c11986f4956b1a5c4fc48dda1ba2372540ca81156a2a144da8393155d2fae6048b9f14e230545aa8b29072627f25f2cbe516222fac52b8393168d35ce3498e850d2a442486e8a3b13aa2db45cb80a104b635ca3f2c69714790a0e0c4817083ef0eb41aa828303ee3d741db85310fca2eb432147e58d42056475f87e51f9a40a460c4fcda6d62c6c71f916921491f9626f80170fca4af27aec643075a0d5414181f70d9619a42d686609d6f1b943b44283813200ac00c809701a60364857826f041e3e241d681630fbe0a0c3ed41f783ee487a704cb55181227f44ba81931c11352612d819301423522700ceb71ee507de1d683550d1e07dc7b98eb7179607dc1d683551ee612548fa92191a990c2685286970de507de0fb8309179706244cc430983ee062460c83ad06aa22cc187830902e24dac2648f15034a201475c4309847e091c3cc8bcb100e195430f917f023507de1d6835503ee0c242d685bb049a013c02e86a319f6481c26485311f990c260fb83ad06aa19a470086a1061133ee67d80229c030eb41aa91f51ef235324b5c4c909351c0e8598b1a83ef0eb41aa868f03ee196c2d685bb0a261a844b541f7875a0d5433481f71c020934350804f00ba01540ac81af1ee21bb4011800522be1c0c715cdaf0e9138061d683550cd2091c7ae41f7875a0d54459868f0d1a19a400e802f043608fc0ac81af22e6429c9b584c9061e4cfc0118087100a19841ee80d703ee250c05b8ea70a0236bc4754db99b72462262bc0d9127a42ac62b494992921a5c4ba8ab91c56305a6d0cb2917fe305c5f78997063a135433a85a720e52f364cc8b2591c20eda4ccd339057a45bc37989991b4230124ccc84317991bc65a98b25133227ec3788c069b431a5c4eb896316122e1c5c88b9d03263802355c6ab070920267cd8da10d2e2d545948bff1012305c5f788e5063a19d49524da196122dbc5c38b3517222e743988b7b040719d4101422793ae258c5848227166935de5b78b910ad22e72676c69f26091d962bd8db90ec907768af908503b9329e34b88f2953f16348af8a9e8b7b44b44f385bc8dd71bac6bb4c41a2b6176a602cda1166927e660a8bff16aa2fbc6088b29132e1354676499793fa2d545948ca7181114d65f486f3132e2fe4620914116a22e644fc8beb180a14d497d46f3973e27f4404899b040a1bca5fcc7950eda1a5c5fc499797d246342f78b5117322fac602853525f6265a5fcc96317f2465a80bcf2f202e3c9a5f6cb9d13f62d4c6038bed25f626625d0d13b0c851a8e8bd8be90d2e258c5848b99166a2dec5d08bf9232e19cc2d286a2a1df161470e4227844e2e425fcc9d712c604845bd4bcd95022a144da8aa5126a089c5574841979a21025ebcb5113f22ff46028b2317ae15ac55a48e5a1de2f6a37ac31d0de923265ea8c0f169e27d458f8c03156615ac5fc4825a53e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c2048581079e36e41d680cd071a0edc865830f100a0c7460c8eb913fe38ba18ec3ad0812017c1e783b707160e34865830f100a14c4334893d031218cc9b58b07121a0c72289cc8106ad03368a780cd02b10dee02a837a870f299c1c38a4e89fb25443cf806d12520d042e8440980be10240c4857718320eb41e78669127a35f42899339057a4c8c27e45778bc6017c2bb859b081206241e786690a262022225c5b50cd217fc330865908960fac3fd88411e4d178e02f8409031230641d683cf0cd2161c289933920fe0c3c15e84fd964a30144a484fd173d166e1d6838b026a20cc2c58c9721921f5c32c4415875a0f3c20a8c548aef190c204c66900be0f3c2898408863b243c51b8a2f145a28d4859831c8a27315c1ee44098c820eb402f83cf0cd224f489d86330c6e29cc9b5830f20e2306437a8f991e290c763358408844f43fc1604183a102233c1ab41718916060a02fc05f02e2089c18e864103121dec6dc90ef0a623a4a18ec22702e2017c18e86410312305c5aa89fd17b630442d3877b1b722fbc79a8c08863b089c02f81710c8206245388db9271e45bc18782bd0a25089e02f8693063a1a5c3bd822716f50c7602f8171063a19043498697147a2e543038b6f0ef636e45bd84071aed089e6dc90ef0a62089a1a2c30315290c763498697147a0c740b8805f1b724e3c8b782bd061e2a541818344863b19040b8c05f02e20c7460a8b2916aa27f45388b9f1c66064c6dc8c08863b05c434b8b99147a17ec02f8b09147a2e6412d89d7166a36e4138916f1722064c735417182e20f343348ba10d26062402f831d26d61a545c9877b1b722aea19fc693212d0c7619f817182e2190a101c2a1090e42220fbc5ad276e45846a6417180be36e40b88beb00be36e48b78271061e1f9454083030ad61a5c59a8b0913ae2e4412d81931cc505c602f8db90ef60c3c58e81f726d61a4c324909702e22ccc70941f780be2c746dc916f04e20c3c349909702e2306c742869522122e5c5c789d51a922db20b8c27121de0eb4865880480bf05c402f8d7d0c821d94101831d00be05c49c781f70aee19bc2f1882b0c0e297452b8537124515de18e81f700be05c46be8641271e15dc5a98b47169a2d0c2448b4e8407166c02f81711afa190418e938f03ee19bc2f182030c0e30244fe8bef182e2f6c0c98f48840729bc5108a5d14ae298c1018a508cdf28a45aa8607169d166e02f81710c8235f418e81f70b3615de2f185771b41178e02f916f02e219046be849f271e07dc60789f518062f540c9848b2672264c84c8e068b373d645a98b47168648b49c78b4e863b05c46be866909ee0c722bbc6970aee2c2227bc4df1b6e1eea18ec1f702e235f402f86410442127c2d2916f09ee166c6028c09165227f45ff8c1717b6064c26d831d0cea169c3bc45a59ca61fea2cdc1f702e235f402f916f0c82127c11084f7180a1a5c584805f02e219046be8577863a38344eb8b87173a2e4433a85a70326136c3bc44f7981e2d3c4fa8c0317aa064c2458e7e859b0b344f084db13c506fe32e8bc4824348b409084f70ed61e4c6ad823310a62abc0df8a8485070ae48c58c3082e305c4141805e89ab144c26a91648a272ae45aa89fd182e2e7c60482a703260c0473644d586061a5c1a2c9d7166a2e741a28b90850719040c48bcd0eca26620b8c28303ee135415e8da522de114c18783ad18324ce40b884c90ff6382478a851306062a12289ce091e2a0c1c27e44d583ee0a0c15e8da522de114c18783ad18321354602869709fb2a545ce8303054e3bea26ad18322ee04741314453861e28445378a2913563ae45318345854e064c73642838c82017a0fbc05f0c8206220c1d1ed09fa178a02fc34503ee017c1e68d7d03060d742bd83ad06a20d4c120911e830706240c18f5908a60a0c2b585a909aa2c5457c89c1161e32a458c44d58b52301418e85130f2217ec26a456ba30e3052289c25b0b521c2226ac737132d0c4e1d6831288a70624592434580be08849b58345079a2c9422985771651114e1d68c19267238fc4ba838d068e3baa1c6c26f11664e421a3c25b230d0d160fb818884430f34617822104860eb41c641f780be0f3433486371eea07da166c4d709aa27aa0fbc347068a19a402f83cd22760b34229936b0a2607dc0c18f5913f215ac2bbc697161115ae18e8e0d080e3f942d291868a2727a45bd4453868e30121c3ca5514b622645354347870e2c74334805f079a44ec166834716262cca1c3c34526d50d1e709834580be0cfe1218864859b017c31b90d883ef300c53489f5181a2c7c1c98b948307060c58a86711645060e339867517f9017e0fb835d00be114c0c486f5156a07dc1ae845300be062437a936b061e0c8c15f81830cd2197c99083ad0dd604741a3827d267638b4378405f83ee0c8c0c1865d201a125c24a809d00be114c31a86690cbe4c847b3833f068a0e1a0c1c45303ee0d740c18189119246442b58f5d05060c045eb8233059a1a6a0c1c1f706ba114c191865d0cbe0ae4187936b075a144c37a8f5d0aee060c55a4577868e4e5400445138a26114c0fb835d11b9144e1d6845303ee4dac187832306ba0ae432f865d03060d1c9ca80091d09060e2c188190a26060c700805d270d114e0fb84530aee0d14851426384c61ac22bbc6392555) (ReplayFast.packedGroup 6 0xd246dd8d8e8b731a3c8a343c585b60482066c223056219a402f831f0cc2168c1db8819068e3e4c2e88cf504820de42dc80cd24c60fc4116805f0ce20f1482545b9848216e44678457078a121413045d19ee60934467804f240e09821a3c223068d112e9b5830f0afe002442142238cd2017c18f844b0ba2088c289444b889623822e8c44b0a620ac4334805f063e19842d1814f1b6e1744116866b0b6619bc67a83790ce319c41a2d0630de62fa430383448ce345143798be917f2171a337c5310d424a641bc81208cd7112c334805f063e19846db82b10a6217443358cf506f208b429ac5350c92450a335c05f063e1a8494c83790afd1746225866900be0c7c3308db70a620ac42d1814f222e455c1bc83cd0ba216cc090d16f0242178e83186f317d2181c2294121a2de45143798be91eb22fb439e845317f217146d587b702422a922e8c05f222e0de42258669063e19846db8531056215fe9b591450de639ec5f445138cd220f2273ca010d2a2842225c2b100be0c7c334855d1a360fc4273911706d2112a273c6691f26017412687a1270d112e96682b1029e455c1e6830f0ff605d420b905f0011105e507869714010f7e40f8fb0878b33140d2434780be0f6c8ab868f1ac10cb60ba82fb867e114a16dc7310d2e20aa168c2630ac50ac602f8669063e1984100c5ad1606190a0d3c0091211053e02f83d7029e017c18f83cd06ae086c160864100be0c7c0a7847b26d60f341ab821b04da080404d8241034e26fc32a865b05a235fc1ad866907b635f48b782cf253e354c06e926301be0ac4372883e85633be46fe8f231ea63a047268f551e9e040c17d84c51c9e1f2a100c05f063e053c1e6835705b6072e33487dc834f017c18f8669088d053e02f83d700be0c7c3348f6b057a4d4c0a7865b1a85053e8c5814f22ae1a3c04d8942829f462c02f91570d1e053c1ed862d0dfd053e3349353034e196c7b582b9003a00bc01984ef0a02464c02f864122de19a41ed855d08aa053c0438023000a328c0398daf081223aa0d3c6332316473a02fc1a700be0664190884d0cd20eb40e590c91fce187432141cb80be08041d683c7109a069c33485e3033204ac19091811e1e1dbc273865b045a0f140e081cb1faa04d408e8c3b07b242ac4a191050ff6008c7fd89370a6226bc8918ea70c823d0480b890d12a50806100819900be21340d385e302620ac43da83211faa19a440d90bd0a5d08060d3805f075a0802189c5ad0a2509860118451103d080619083c7109a19a47ca817900b2086c3da875d0cc23c3c2d69038833306640d3805f109a1dec19083c70cd20eb474583131f2a05e411d82410f6a376c09d818b22223ed20ccc199034e017c426877b06420f1c334857b076e139472b866107be16ac42741a780be0c841e3884d0402069c8c081a30b023ea43f789bf2219069e02f884d068e19ac1208201047626fc0d3832d064219a42bd82611d0615c45d38b6726d6105c1d6813b02f1105e02f884d0af626fc2b88e73031226246108023075a306480b4347865a017c19083c7068e0f7a204c30f02e90f7e1d690e2868b29bc5288a6914ae3dbc52e41a7865a080402f8321078e19a41ef91110c6e069c451840904820d12204ccb500fd0f7e100805f078e19a4451832d061e19ac75f8fd70c824dac204805f06420f1c1968641068e438c589832d26d60de420b43878d260e1a1a3c201065a2514335434580be0c841e3884d0cd24e644558e590c610cb6100805f078e19a4196857f20a50cb619681890cd6090c123805f109a08041e383211f4e453c334823f0f863f5c1a283ad16410d1618780bf13120eb488288051a8e29c453685f914910cb602f884d040219ac123823f11cd08867c58b9f1f160d12100c221065a0804334805f0f3a0f1c89d81891f35080602f83c70cd2088449e8587065a0c848c0822d109a0d1c1ef82db0476407431b82e3078a35a40c4818f006a080408e8135069a30647ac85d108964dac44f8f9f0fed17465378a5114d2295c78f8a62868f017c1e3866904420cb41909181109a3dcc2f1813510363e3c7c9432d80be0f1c19082212302178c1a683d904860c3c8d98fd7109a19a449e863303122c9440286e5010d088602f83c7044219a47b485d08443017c19083c70bc61744335834d068e19040c4832d0cde088460c805f07b244b4334832121aa213437280230ff6113c80b466f864221343348081025e3faa110c6690c76090c2d58221176231022e8c34700be0c841e385e3221e17441d9866ba55a017a2e8c05f0ba24ab22f1d0e700bd166e19083c70b3640da2e8c05f06420f1c33485ab047e1984320903722723d7a179c31505e516d65b787eb16f5166e89c8c26881310242bbc30f142226ac5288eb90142361220bc6930d2a384c86e9112881310244eb8b6f17322c2454a80a1104d102634b8ab916523054180825b1dbd0e365b78b9d09162e421a3c05f075a05e499d8321078e443c1c68f950332090c15a82d126d6062460c8f151c7e3bac4ff8975068e43ea0ccc05f075a3e5419083c702f2443c10d80590cd21d743ac85ad20b20664330405f881236e402f4415882e4dea066cf932189017e02f80cd082a2a7a18ec7ef23090336066831d0eca102218ec05f08120f3c3348637247d033620487650c82)) (q (ReplayFast.packedGroup 6 0xcb20a7c14f079a431c334805f063e00341ef83f9029e0f3409b82d5069a08ec43e896485ab19a402f831f001a0f7c1fc8137025e053c208878909be1a7c7a682691c8212846928e79079a0fc489f834505aa0ed44b08c0508ae1a5c4eb8a3d17220e340c9844a88af305c53889fd18122f6c0c9848b089723e473444118136025c0698cdc87e30f7c0068137025e017c18f86690a0621f45d343df829e0f343348f69001a053c02f83db0b06358433483cd227e18dc18f812f07b6055c2818cbf0f920d3438982b19b3e0bb20a7c14f00be0f6c15843b599a60cfc5924345998a4812184c409263d0b469db8799191d09860048175263d09763349078829f19a402f831f001a140c330830f026e04bc2ae814f0b6641745818feb057a09343fd8097034d053e006812f00be0f6c0ab8503063e19a465f834b029e3844321414f8cd20034281805f063e04bc1ed8157197e0d2c89f834d0aba06a499e86610a120c3c09b9395029e18fc00293531156069e0048e8510ad053e2d685d10b91003602f83d7001a069c02f80cd87b616146b04029805200b4277400d80be0c7c00683cd06ae08b467a837908f603341308641034e196c1ad8669076e0f6c8b782cf029e0b6c1a2414f879a0d5c11d82410cd20ccc2718feb0b0644fc04b80d300421454171820f1ef60974651830910061f7c18387e8801b0b4400681a7019a0edc1f8814f04c2190402f82d1001a445c1a3c37905b60d1a168c0cd04c21904006863f034e196c02f831f0cd2160c89f851505a20d2402e8ebb1a850b460d385830a2a02f402f8669019a196c1ed82cf061e00340a78261063e34947bd82d1076a10440698021041e002465187e2876b008c3fd800910da2aaa12ec25d190a1f6a006c26107be109c16d800c8613377c6c28e711c6a01040dc81650e19003675f81a7076e0c2406682610c82017c334865b07b60b3c0d380cf076a0a44006885e884f43348ab43df819a1384271880707be115c3cc43df834e02f40668427100e138c02f83b704c2053c320865b063e19a41688d251fd61fb41ac42d1861e088e54b822284c3017c18f8261079a0d5c1168cf506f211ec0d383b705a20b6c29a42d180be19a4066865b07b60b3c18f83cd06ae08ec12082c3034e0d6c2c18655227e498c28a901d01a600841718f7b041e482c65187530fbd09860d383b7019a098416883df07e33dcc79e43df85a209840d3805f076e053c88b8379017a112a1e2c3db076e196c94f86310d163582168c05f07b6069c158c5831ac1098602f80cd07b6069c1db814f04c20ac412382d1078a174437243c580be0c7c33490b50dda021c1ef42d1a53e4222158c0cd034e098402f830f0cd2196c1db916f029e0c7c88b91570d1a176c1f88f7b11620bec1b482db19a5098602f86690cb6160c28a8261047e174c1e28349227d098628785d6834f0ac40d3822d0a62017c18f826119ea11ec3208d7d06f235541688345868a45143798be917da2fe46ad42d180be09846be82b10c8235548b7831f08f619a4066865b07b60b3c0d384ff0a02157480e857e84c30ac40d380cd05a219ac13088e08ce31a5468587bd0f1e3a143498e231c2636ac51d42619ee6017c1ed865b0aba430413086c88cd7069c16886a11ee60ac4066805f0cd613bc3208d548cd7069c75f805f07b60b4435081a90cd2033432d82cf063e14042ae857f834a290401187fb0ce10b4615886410afe3774168457f8562190402f80cd034e14c475f8d550afe1a6c7e483790cd60c241dacd0b1d0a1ef458e8e23054e0ed234dc0cd034e0ac40a7864100be35542bf8ebf069219ac184830f0d361a8e34a869310be0e8451d469ba3ba3a122bfc4e30aba42e422bc0d309a10ac60d3822d0a6203340a7805f0cd215fc1588cf5079a35f41bc84571aaa14d41e686690a0226142ae913f01a60a5222bc65b0c6e3dd441242b18c8603342bf81a71ee61a843fe865b029e017c334845720ae0ac406384ee88af033432d805f07b60c7c22b8f5b237a3ada22bc1a71d7e15fc066865b26d6017c1ed86a103523dcc33482cf09de14042ae8457034a008c338d1931b5e328c3a4457f829e03340d3805f063e11ec1ed823f078a0d24851857f1aaa091c2e886550cdf1b942b1466ba0c60c222f1cca310be241a2e8c26506b115fe9db8d4d21121b2c90c448da76e03721e2c65b063e19a41368d42834f053c066805f22ae1a340d391cf079a445c1bc83c50ac614c432084c9068f35548b785e3068d0f1632d84e10aba0da486043479aaa04848a28be90b4e2fb20d3c0cd00be455c0d388e105630f6c347868d0a024b9c49b41a780be0f6c06691570d1a473c88b83790a62069c2b1857f237a1b920d3c05f22ae0f34066868d239e0c3c9b586690cb60f6c1679117029e14041b481a71fe20024111ce8522cd069e187936b2326102465180bd034d033602f831f0cd20ac4066822320ba0d1c1ed8d7d049a098600c89368447088c06682b10cd20d1c7c9848d1ee60934027805d0992098213aced31e163c8c77c82c504ea139a066c05f0cd20c7c06682b1068e088c40c822d0cc216cc2d183b7078a33d41bc82db0ce10f1602f82b1044603341a38669063e45440a78819119e0f6c350815720ba093402785d11f920de433085b3076e168c1e245d1863e) (q (ReplayFast.packedGroup 6 0x38aa040c05f00d6021c006831f160611ec320842705222afc06980d9041e207406c80d3041e00842078ca31c2d01ae03583cd0102017c18f80f101560d34745837681570034043805f00d6020411d82410c8203c41e68669063e3f9c1ed8d7d044e3554090809701a60c54179937f1ac2155c14a406b810200343bd82230d4229d4111800d010e190404092c90d421dec02f830f0cd20c7c7f383db035246240358c6107fe0de41688531019a35842968ebf030611340d280230a8a16746a78c950fe901ae006808104461a8402f83db03524624043864125921dec187814f0b7202ac2ab865b0b4606943fd825d17e600642298ce1126e0e7c035422380be0c7c0408087001a091c6e093b70cd21dec2d590591606139405590a304ca088a055c31f0cd20d242dc8fa306ed0206040805f001a021c05583cd22ae190420883cd216230c418f8669044e40cc0c587b500a60ac2055c081044a279c0558087001a017c32082bf04c22b0427290b106f209d2130c2250102003402f8087063e09841bc837702a204ec02980190faa0d444f380ab0c820afc18785b918da14c401187fb14190986130865b010e02ac32082250102279c15f827580be021c006831f0cd2053c0c583ff21610986006805f063e34fc130837906a20ddc29185b884c30894334805f010241640298087015634fc3208e7913ce0afc043805f061e00340a790b105a23f84298852d089a008c3fd885a844b017c006808701560c7c1ab911706f2053e560916f0b72190415e853105a1020602f8087001a0c7c3348c710b6e053c1e6808123de10447f5414f80be0034043831f18e216dc26e8edd0cd23f9c6a2814f026e389c06991a503ef3e240d6c021012e09820a7c05f001a0c7c6388357222e1a3c95983f706d63d82055c00d00be0c7c043835f0b5619a40559133231d02ae02f831f010e43341ab4087810e1eac0558087029e279c136414f80be021c1b491168157021c006805f063e31c426e82250a25021e043800d00be0c7c0a783cd03ee190c0a7805f08220f348588087001a2c1431b805f0cd20f341ed862b01ba416407f80aa829f021c006805f063e09d4321805f001a06b4043831f0cd218740a7828313ce0c7c334861d07b616e406683b705723584858849b0d1618ac3184283a6d60c3c0978137177e026c04b80d300123e2418441ad810e003402f831f035a09d61a781f7869a0ddc3bd8e8a835b190c02f8087001a0c7c334861d029e1dec0d640b181622a520d6c9e726d60c3c2ab82b9240a11442048d630276014c0048416829f003433481f704e9048601a81211781021e043805f19ea00341b58d7d07b60c7c1e683570476090433481ad1ac214b47c6868b1782190c04d8631029e3e820d6c3cd0cd2190c0a1c6370fb902c65578a85154a02c449a408780be03c404380cd00be050c006414f95822a4c1b58fc8828716e47e4828306d614ac1e28642810f03c402f8143010e053c7b986a1045a03c402f800d063e19a475f88cf035a4b441ed879b035215e20d6d36b0a620c3c4618b25214a155c7c588411e35053e043805f001a0c7c0a781ad0c85088e02f835912f604844ec41ada76e0c4a0a7c31f0cd20d241bb814f1f45021e043805f01e2050e1ed864318a224da043c05f22ae16e40a1936b00be00348ab8ac122de1a3488b830f063e19a42ab864306d61874228852f0cb645d405f80871fba178a0a1c143029f16b432141439112455a090ce0507b606b2078c77b001b017c1eb800c80d728bc51a890f145a01ac4d040b1a5f626d2006c00d00be0c7c334814f01e202c41a78059069a04ec745810f0f8e0dda058c12100be02c41ed82ee8163003402f8669063e053c07880b1225a3e3c3e340b1824203c4006814f13ce19041608143079a18f433f82f501620c520a1c14f05b603c402f831f001a0f6c400837706f2048411186390286053c4f3864105820b44177d1bd126d0b4618782d109aa114a168c0cf0ce1048602f82d102420f3416ac36921610486334805f063e03c41688f6b0c8200349ca814f225a04741ed8d5502863e3c3308b030886168c84081210a6220fc81f848482430c3c09082d508a61cf47ac8f9b0de62fb4303839b0b690b56067800909ce0e741d0892685a3017c006814f05aa0b441e690b106f203c408e8d55271e0b6c17790631f361bcc34b860714790bbe8a28f591f361bcc5f686970b690b5632080f085a3017c078800d029e0c7c32089e7057244b41ed8d5510023e3c1bb8b03068d03c60a7800d00be0c7c33480f1069e01641a6813b1d16043c65f40f1801a053c4f3826d0c8603c402f800d0c6a088e18f866907b63d9c400834b06ed03c602f8223079a00340a7831f0cd203c44f38d55058216f431d906481e3017c1e68411001a44b418f866901e109d62d69133191d03c631b83db1eea3e3c22380dd05de03c417a4223801a053c4f3826d001a4e5402f814f063e19a4168810f021232fc1bc935304ea0b5418782db04450b56085830f023a14c46e282fb09aa033c68586930d2a217c3de8b79251e2e1213ac669001a0b44087935317624e54187814f0b5a4dac004884309ce219c13a42d1801a4e540a7813b009a0b449b58409070e15da168c00d029e279c896813b00b60b4415f805f009a0c3c1ed8d550352) (ReplayFast.packedGroup 6 0x92c76686930d2a0a2c51d439f8cee16fc748439b9b9238fa1c6cd9f1ffd0dce23e8f3686a30d4470181f11ce90d460f681ef1c790d1617d8bbc864307ec72f419d8b1a125c0ce857485f700cc7234199868a24ec0cc4179878e05e20ccc6770332062417d86030be21a541a842fba2120e6418c8321031218d430c82fb1c921a4c34a8585071a199c8808e85046e29343d342fb87320c847248b1d0b0a0e3417d837310bd0e3634a869316f2060c29888968643021c1c6417982f24ecc190910e871b1a541a38677074e1a4c0c486411166442451d8c8b172d0e1e18d8af6868f02bc1a38e1286d723bc1e943478d460d1a1acc40709f50d1e77f8677001a0d641eb834686b31a541b5839906b20d1c1c385a720c602bc2c1877b071a0c6c8f0823513420e6c8fe878d0f2e1e4c39487c1204a047408f839f0cda255a1cfce0b0cfa134c7f6439b8ef60ff420180231ee2316c08e84d3204a1c7c705866d14610e362d389c31296047c36e8a22870f418c4e98b310ef6257c5c18373823e14f433687c486d71a541cc8359068e418c1b5831b06e6478411a89a1070e47f43cb872925e628ba1c3c407145d0dce5bb89d31aaa101c0928db317190dae59889c3165a169c20381250996288a1acc69506b10d7e33384f686b33c743498ad3046a2c7418d8a4d06a319045cb43478cee0d1c0cc893a868f1a5419f860b0cee0d1c1998235074e3b321a3c677001a2bba1a2c67703310cb6831857c863b25cc43b431381f213420c3c123030d0ac62df82b08613109452242fb8d2a0ee2109c5b704250bde9818bdc85e718ec66f42ef83de375a16dc18b200101b60368ccc80d3181403442d586522eda168cd2b07850a4e2358292858b00341d542c1846e1cea15fc49b01950ade11a8a788563100c011428f9996117c7644283a7763af2110c6931d1d02be12e85ab271a0974057818b00be021c1eb86770d261a5474283b91f622c7451d822115a508ae33b8695077214e47d840af810e19dc1ca825d24ee1a343458865231e017c2d5808700d6199433b830f075e3b3478a83d7057a3c1c16280af0a62210c73383db1ac22a6467140af80d609740578865231e0ff414740af815e19dc04383af04ba0c3c320805f07ae0af411585631d963a12115c08704ba190402f85ab0506176c346868b00d6199473383d707b608ac4b88c6710e63954907849d21b64b12141c3fd04ba01ac68587bd0ece19042d5805f0cca0a0c68587bd0ece1a4c3e692d121a639cc1b988ac851f342c3de87670506099440742838d261a544bc8fad170909d6332863324a509860a88cbe84bb2194321422b8d26392434a8b7903062b4a113c65b219e4dda112c58b003604cc0f0422397622302110c31b1f95084e1948d2483ef137488c8ef525ca04e20d6c57b23f5069e9a481a88317107c8c74183824a192c6da867c82d718ec93b414f8d3219f2098c12525524cda090c59f1d35046e1e482b5051d03c634782f681b7084c02b859681630adc1df811b006902be34984450a7e150c5d540878cee0032035c865019d017e4328188805302b47d9400d80be0f5c02f831f0cd200a46be806b048208ec8cc800d0052017c1ed887d10c101ae334800d0052021c02f83db0b0e0f3c18f819f06ae1044095813110c23d5c75b40298052021c02f83db001a0f3c03580b1015e033604c8936815f161c3f780af049a00ac06e40b180be00341e78669127a021c18f90bb06ae04ac09880cd237a1a7c05840cd80be00341ed83cf063e0d5c0958669127a021c014806b0c6a0af499192c5015e037404b8021034d01ae1e78669127a190431f4029810e00341e78669127a161c02f831f236613f42d5863b21462f3c06d823f0ba601ac07880291be6034c7c48a9109a100a631d8b0307b600a406640f1a37a1f0a014c0290dc9036e00683cf0cd224f4319805f0c760af4851831f2366021c2d58bcf160642ec1ab8d2501b61ea48c791bd07de0da424040db801a0f3c02f831f06ae19a449e86330c760af404385ab1a4a428c8d98bcf160613f4066887d1be503363b492c5005221cc83a4087810e190a035c0db224a01aa043c00d00be033404340db863a078402a816a819b0f3c18f86690b0e24f431b86330d420334098834d049a1b2412e802b06ee4a642918942819b0f6c2c38ce2810f017c1eb8643001a0f3c04386690c6e24f2055c2211d71021e043805f07b600341e78669127a0c7c1ab8131061e03340559120819b026c069920b03ed02ae33483cf127a0c7c1ab8131025642ec45580ab01632f1c7b6822a81570f6c1e7831f06ae04ac33481310b0e415c49e8fcf224e250a043c00d079e19a449e86330c85020604d81ac80d72cec5e3400d80be0f5c334805f063e003404380ab00d60904040834d079a1dec82c8e8b0cb6062a035c0ab079a017c16a806a8157017c006808700d60204055927f00d6021c006805f063e19a405885e725a102c602f806b05aa19a4006808700be01ac7b5808106961a3c078830f01560f6c6b085e7081e14c42ab9059240a1fec02980090b3e02c4753936081570c7c33485ab06be41648998247231d0206035805f01020da467a4081844a01ac04086c900ba0154350829100be021c006831f07b606a42f5840f06d214b4548835300461fec0a7859f01b6)))) (q (q (ReplayFast.packedGroup 6 0x12b442a413789f224ca07ac3dd01ae0c52039c02b075a01a40398fb914ca0f3c07a407f85c60c3a039c02b00d20f3c1ab832500fe161c0ee4069875a01a403981bf0b564cd409b41bf86823f5c15b413780e60d04334917d00e60d043348a4109fa01cc1a081a5069208b41d68531005601a43348e4b0cc23e4c2d980232672167c6cf8513026e3ad41ec889d126e448c0798db7048206fc0c782eb192a0a0416688f711fe25cc47e8f65120504de33480230fba16642988cf707ba12946d184bd03ca07ec6d7826f0502204c43487e1032101ce27f84fd219600ac03f8073064a13f432f80690cb2418455e8159064604dc01185310afa0784187864104d605d413783070942328c30282de860f115c52942df94c228ec2048a5483c300ac03f8d7d19ed01ce034802b09fa04dc011807f0a6219a41ab868f079a01cc4dd8579211a056402b85070ada19842d9859f061e31e455e89ad04d605d4250826f0f06328a039c02b00d213f409b80230f1619a41ab859f14820f3403f8137061e14c432083dd19ee035c0fd8073094205d4135801d016e36bc1ce407386ae0f34187868f0d1a01fc6518c7b00e615d42588daf03c2112c30689a083c3114c7c1860d135101ce187866924da1304039801d04d60adc0ba85a309660e3413741378b2a411c4dd826a825704ac5038a31060a296a095c3071dde2e12015c3ad00d219a41a1834d069648140158135025629940f0934305be19842ff8f8f147e33dc446813685bf19a432d921483c30adc0f0890a856f19a433085ff218104de842938304160f72015d205069a04dc015826b03c30b7c040413786964cec1a68343075a01a427e81e1056e47bc09b8cec856f402c2989205023a19a4618912d0046367c227859f0b321f742b686610b4616cc25f8d7d1b46166c135817504de12cc1c689151242246c30282b6871b08141c644b3943a288c51c8a01208a440a1c6cc8d09aa12cc34b838d14cd12fe3348c31225a113c2b686610b664814389863f00de0bb42b8934302ea0bae3fa826f05d612cc48a8913123e2464342891a89671fc4102824c85d728bc51a8a2d14721a14519426f859a26a44d189a51126269a126ce9d08ca32e20f0c34d09f6463a034c06901b221341ee406f9d7a1272034c4cb075a01a403781e100ba0bac897824d043e09bc7dc42eb868219a411d808d1089078603484cb00de0eb41e782eb06ae0c9432f807f1a3e19a43488d1f266a10b425f84b315420782175c669068604d446c406f80d20f3c26583ad00de06941a6852f232a299407ac59f01ea0bac78c40f5879e29942cf8f19097a4df2037c3ad00de03d401184e70a723ee2273c02301ea01bc1e7933b232a09c429540f5879e48147f8808909ee01fc1ab80d701ea16047844069899619a4273806900ba0d0427f908c84df14043664069899614bc14284e7259a15dc27f842d137609bc2bc81590afa328c03481751afa0c3a2bec07f22bd15e600d8d9680d3245448b891d123601a44904577875a402c7dc452f8996008a273c4cb0cd213f429787b9069206941a086ed00460a142cc859f116619a499c8ca30c86367c82b8e8d09ce128229fcebd093514be27e84ff099614bc03f853f0112151606b83dc850b0a1430986c70c1a302a29fc4cb09fa13fc29780230a7301fc138933922be14ac1e6830f02ea0a1429acca3094114be99d834b240a279c137852b8cd2008c2cf85991b3e190c0ba90570a1f1fd414287f109410a16363828514d513fe1d6855f09fb3ee41d644e7992a139c47844fb8cd20d2c84d8de689970eb42658fb889f31a5c49344f79fe249bc044439d994e0e721c9c9db17862c3459e839317710c1e183911c8997132c75744e79202304c47d44d5943a051c51844cb8cd209741a485d30fb90a0663d8ca3032221a414c828102be3242250c90f0d2e248223dcd8918d2117c6c343559bc631f422f8de082cf235c0b3845f1c710a3e1478ec6863f0be481d4261884a4dea110c22115c5091e77184c71dd108fe1238059047e09844ec4247863e19a41aa823f048e09845e04457946a246c4d28a2525f6297a229c45306022ac2229ca09060a299a225c9d11b5e2d7a221c4430866316a222c4451179111e1788a1284c3199432d85af125a098401a444584da0fc2221c63b0b6208f42ed44338cb633c432a44278cc602321cec9051b5e25ba1cbca17073a0e5c567442189be199c7e19092882f021413b440f881e3b040064411954a04944da440f9d820e52204d2fb144d0ade4888e89123d08ce11982b7141d08ce119823714310b2e3d5929882bb00040ae82cb1bb10fe61bc8894876b0ed41fc43ff8a46422a1fcc909046a24921fbc9b5023e24d21f8c32b25c50fbe75e84a0826704cc210937687bf04e400b43bf877e3fe21e2c82f06b10efe1df87948787015403943bf8eda13e21dcd0610a0e13021dac23724f5094602c825087430ddc0849298873f16fc428438d948e101452a422587b624da059c0b3044900b600c802d08664b9a145c09b1c35072e4e48b38816b02d429881990b1a225a05ac199051602d445f808c816b06640c4828b071a18d42cf80b507a216340e592810cce1f720e5c3d103950a2e1458677075a0e7c79b428b8cee0eb418781890c6a06642df84c92196330468292731e2a) (ReplayFast.packedGroup 6 0x43e09e8139021e1432049c07b1d0e3fc466c859f1dce05b40bd843d1ba501ee021807b19b2024c710815f1f3a374a0bbc0431f11024e03d8cd90126374c0bb81fd9dce120c0c0c0430111024e03d8cd900861e8a03dc1ff00e205cc0c08caf1ba63b9c08483b300f614941d082e280f701c40ff8caf03fa14e403881ff03023b9c1238ee307663ba40f581731ba632bc08480e700c2010c61c81570a2e148c7d182c91ade025c0298b3b061a024c90684b30aa63b848f2803f212a1d5435b807b068a105a049c0971dc630e485d8f931afe41e41708ba31dae3b6477091e50a26024a186c1731ba607fc0388caf03023b9c1d98539059235bc029902a859330e408481571f46148c7328ee901ce00e40db83c7061a0b242aa91b8861b399485d830d00423baa1e3c0390212010c2598ee1097e2e94772430d98723e4c5de8ba307f63b8425f8ee48593027c291810900e2010c61c83c7085e155409d8e8b00b223bc9a9830d0592320c4ce45558a123662217cee31dd20424259842f027204f4770805909e2154c2aa83e50d8627742528346878f0424707852318723e541e38f931d162e8c6cc453980e207fc657852f80860264848452180862e92289d013212910be08484b31dc200e4038845923ca1494830844f25963b948338e65036612fa1d9c07103fe32bc0fe8caf06e2144a083c1071c4108a66128e6483cb159490c40d383761bdc97f404381fe03cc07c8ed91ade3364114804319423742021c22901f2336407e8e8701e635bc06f80d31872010c22c852b01ca3b9c29c8dd3058e07942848f7d07d64d3c02d85e5085e148429742c799b23b8c104c4651dd5079677081c588d63baa072c46d1dd5010e07e8e870a561abc35d86ad0dce03e466c80fd1d0e03cc6b780ff1db2010c6e981bb038a31746978eab05863b5c8c5821b0762452c0ca8e648087039435786bb045203e466c80f31ade03fc76c80df0412079402184a5058e406466c806121ee18b476b824701250b1e07f80f9100a08a448840438f5a010c16182c71d5634a476b41e581ca03e407e80ff01a630e41f984cf20c244d434185e5100a2ec452481e50a4e13340118bbd015d082635786bb01f233640798d6f01fe3b64772856d1dc6082423888051dc2129c86f925b00860b0c16385bf1d560ecc76b42099dca15b47718c39041200c4086810f193115b60728ee70d5a1d2c98c83058a323ba2104cee501ca3b9c35986fd0d5e1aec11480f919b203f474380f31ade03fc76c80d71a66321c104811b1cca06cc18281ab21be434c9a78ee081cb037c07f80f31ade03f474380f9045214ac29c8dd301ca11dc40289108a731acc37e81bb040d0396771822901f2336403080f31ade03fc76c80d7048e1ab43a5901901ca3b5c29c85171dd207844008e208a73110484a931907c63b8477284ab261d08a607c8cd900c203cc6b7803901fa3a1c07f8ed901ae034c61c8181195e05cc2898ee71ba6200408485170a4a3b8c1238ee903d615b429c86ad20321d2c072909508823b5c77083e307fe08a402d80348adb03e466c80fd1d0e06047738caf01ae05cc6e988010a4a04242898c3908b2479402d850915be04ec6ca8a988a73037c650807a8a5f2ec45de452b83d63ba2289ce8719b232bc0b98fef1ba509ae659826a8007068c001450784960c3c76244ff8d2e2ffa27eccd115e91236246864289f7163483f4203a5e61c7c3bb873321f2080c87e44f989ae049468940d58b1604d406a44f78b961db432744e781ce3fca26ac9c1024a2c42265c561128512fe1f384a711221d1405244b38a122a6222bd1310cf6078a225c78102bb05746e543e1803a42b21c9c567166d0e262088a7a86ff0dfc9b74383a09209221bfc37f15da495c53d437f94d22bb45594301882a02ba144c697158906f634b811b837a3ec206dc4251a99031e31d85ad12da0ad4647811b018e036a12ac5ab1fae43020dec681037a2b641d18243a2da01ca0dec1bd20a21a020dec1bd07ae2cf211cc7210ece112a0deca47037a2c3411c8ad912de0dfc18d83b10046198c121871f0e560a245e1916d04820d2c12a922e84870dfc9458457175508e61d88a4716ca0e244ed81bd161a0e0c4b7820504722a6c18083e10e821d0c39a872f10623674380423996ca291c0118243047218ec2bd927707250e264548389095b161c2c9438996ca291c011834b037a3ff4586807326720e244b78a9b061e051c1808e2e88af47e48128a9b023e390c4ed41bd837a4cd45d541bd837a4a0c56c41bd92de103c18d81bd0ab23bcc1a541bd92de048c20783b716ca2ee40de89cf0a6e0d2a0dec77b23a60e8c56c855912de22a45d583b70b262ee42c381bd13b5114e1d1807286970d2c5ad429d8bf60c0c12d829d1e85112e19b86531e890d5e1808356881316fc01143cd86060d5a1c6c5ab20d2430c9dc842921824ccc217435784621c621a5c69717650d262298b93146a0c0c547434386c60ea21a0c245047a00d2192d1cb0ae5045e3308f93022e2d9a191d3650f8e0d9432c430780ce0254261874e85d7078c0ef810b26810b8e2928158859b0ebc76642b78ffe0d12139d02901690936126845d08d632ea137c6391a31090663a844e81cb039404941e584e624420f0c6d50e96147c263886f087507764b48f92837f)) (q (ReplayFast.packedGroup 6 0x3b9c2338eea81cb00e477080131dce010c072845908d24be466c40e59dd2039473280131dce01ec021851b07821b7c36d87750d66152427882e70177011403d80431ae235bc84380bb0e09039601c8013008a039438390d1226e027a072cee903e2004c773851b00a63b8c01c8ee1008a01ec0218e8701ca336401f809107421ab435986d50ee605342a4835b09e2062404f813b035e31fc02c834681cb0134850409f827a04ec02c8f94812300fc185405380a600e400984f11dc20f94773845b00f6234c7744053808a010c02980911ade421c04f8e21021202ee6be88cc813f014c0098ee700723b8422d851d013e13241a5409f8026051421c852c8123014c0098ee700723b8422d843909920244710851d0a5a0d2a029c043008a1c146b784390122388412380528123004c77380391dc2116c022807b0faa33646b886ad0e9610ba029c04500263b9c01c8ee108b601ec28e90950ea21b6c3b987851a6215347328347021621247748eeb03e2163c06785651a9a05e40d7403980263b9c022807b00723b8c8788d6f00a63b947bd8cd9060a06a2029c0391dc6004c7738f7b19b2118c0098f7b19b20fb42558c79013a01148788d6f00723b8c02d8ee700f635c435686b30daa1dcc02984f1086a2194048810902163884732851d1a6102463cc814080a7004c773807b060a152201cc039002601149a7847123a638c4282805327160eca029c4710086134201cc045007201268788d6e80730424710810b1cca004c773807b0072116423a8cd91ae200f635686d507823ba201cc1091c42042c73281ed0202004c773807b061a052c36c86db0df61acc6998e87200e33640728d708027011461c8053007a01240098ee100b614241f58e31209a45c408685850c720ee422885ab1acd004e024803900863e7466c807b1d46004a01cc2c3008601147ce8cd9007a35bc01c805300f630e42cf859908ee3a1c774829503d6326c3ee9101036e23bc7329061089e042c1fa89ac807b010c0228f9d19b201ec61c90870e0a18f40488eab007a167c25887dd1d0e3ba477282e505ba039c0f584c5012a3b6476b82f919b5024602180450e0a16148438c392039014e02480531dc201148788d6f0a12016c774859f1d0e166403d8de71bb604ec2558e6526f23b940db856711f9014e2cf8e871dd2010c7ce8cd901ce091c771807b08be00fc03c86ad0e96078484a8e210a2e403a024c0450ac21574006813c808b027c77080451ade073c74381c71cca079c0d9807b0092336407383d4809301146b78053008642840228d6f00a6010c77190bf013e3b841f28d511dce019c0228d6f039e3a1c0e38e6503ce024402981b3008602ec0a982e105a63aac76b8ee9009208546b5874d0d3a1e8c083415380f63b6407582070df6404c217409f808a35bc0e78e87038e39940f381d700a606cc02184b90882027c052cf7b19b1027e771807b1872039c10386fb0dfa406404f8eab19f2054c2318ed91dce30cc3ee409fa0be319416c8ed91dae091c6cd4045813e39940e4817d1d0e057c66c80451dc2010c61c80a51dce11f494b87dc814b06cc03d8043014a110477184631ae210f4359444188e21342052c03901c2129405286bf087b3ba437e9314813f05f4743815f19b200e407080451dc2027c2c381b300f6063c69981df0df61be41e790190d7635c40528459094a33540728ee682fb011477081b3038239940be8e211896462403d8f791dd23b942b387f910e505f603d81ed0b3e3ba477383c10dae1ba49ad85650ace3de4772415f808a3dec7704045808a0384071815f19b101160228ee7087a38846a881b300f633642cf8e8702fa317a21ec0451dce06cc03d80431dd21e8c66c859f1d0e07ac1eac20702fb0f5437d40458366010c0be8e21088210f47328531008a01ec23484171d6235c42528ee50d661bf46998e8718964e248c48fa10a5111060be8e210366010c0e08e870f46336445a8ee8887b1e8c66c42578a56081a0bec30d008a06cc03d843d0ea21afc21780a51dc612942538ee51f42159412b8e6503da05f212bc1b3008607047748e87116a095c268443d836601ec36d86fd1a62317c73281c11d0d10be6b58ee8882f35c407090a887f7336403d807d1ae2201413b87111add00463a586d5088200440a54177809a05da1e3c07b078d0f5680c83c78f0e3baa1d9c7fb1dd50e868b5830a868b3e14710430d8a363ba2173cf9d19b10b8e171899113250b8e2f8898c84af11e466c41d18ee2152a0d4c463011105b62308eea8127118c28e8089a75635c2009ceeb100a004a03dc07b1d0e022466c82e302da3b9c0bd8dd31896474c006807b1d0e0b8c0448cd902da3b9c0bd8dd3189606a402181f50212083c0e88c391efe095c0d9882d23123ba473280931ade00e40708e5515323b8425f8ee5037e126a12bc59d1b3212dc22441a980f63a1c0448cd905c605b4773817b1ba6416c08481f50086095c04c81c107aa06a212bc2e71db201ec743808919b20b8c0b681f50086229c76b82f91dd23b9c0bd8dd31896145c82d80931ade03840308c391cca46241778ee504ae25aa173c07b05ce3a1a171c07b0593167c7434089a196010c0448ee71ef63b841648dd309e63ba422c84791dd63b8c28c8d6b0ea21dcc33c8546859301ec0afcfd11d0d) (q (ReplayFast.packedGroup 6 0x10c0718ed7042a005484886fd0132025c9b9820681c7029471080d31db2026c00d8ee51dd2131401c8dd316ba07e473281b50725034e02182f91dae026c84840a580923b8401c8dd31dd24bfc0458cd9020e35bc8e880391ba6040c00d8ee5098a01ec22c8479008a3b8a045c6db0d66030c02483c71dc1012677480391ba601ec02480e31c42034c97f86d90df6022c0618c5e81173ba40718e2101a600e46e98103014a116400d8ee5098a07ac04a807b20061f3c0738ed901163362069c5170a3e034a071c0a51ef63364775846d08ca3b9c7718525269d034e9a78ee2814b01240528ee903d600e46e9807b0076039c84f40498072374c0d981bb009102f601c8dd31dce13cc00d8ee500f6388408191d11ade02462538846810b018423480e71fb60242029c1051cc900fe07180e71ade00f68e88cd88037006c0298ee8803702f46b780851d0e00e46e981bb007e3b84023801b00f60424252803d19b2479420b4053810a3a1c0f580bd1ade00e46e980e3003601ec02985170a4a034c71040bd89620214743801b021211dc9d440858b3e006a041c5650945014e00d848720c2020c0ca40458876147c36f8755212900fe00d803f1ade04ec0af814c807f006c02b8043096a02e452583ed0b0e41fc9c3401b8072006c6b78045009600fc0298ee1096a11d40bb405380a606cc01f83f3010a399477481ef0072374c082801b1ade3b9c03d90350d9e1b9c0cb85650962126a029c01b1ade0114025804300a500fe00d8d6f008a012c021803f00a712c405c403f9dd23b9c7718519048e00e46e980851cca041400d8d6f00f606cc01f8ee1096a079459b40459dd20214732801b1ade3b9c2438cd900a603a476c84b103520dec7718463017a06cc02240bd8a3200e46e9807b21e20d1c77084f303a235aa053c3d116e1021600d8d6f090e010c61c84b11dd202140d980ed017202f466c8053003e03a4073849d1db23a1c31b90b6810b02142b7801b1ade3ba42588ee70a42236c0f980ed21e23a1c66c88b51dc1021600d8d6f1dd212c477380391ba601ec90d8fa109363b8477183e309e6116c469401b80363a1c0db8ee88037121c00d81af1dd1006e00d805188f2060200dc03900360394770401b9dc63b9c053801b0372388200dcee70072374c03d804303ea021400d805102ae3b84288885c814f3b8c77380391ba601ec22c80e51dc23bac27981b91c423ba428c8d6b0e9a1d443688773014e152c7329063186d06e677180391ba63ba46b68f971ad506de24381af0072374c0208ee700f6010c07181eb0376423c10384a501ca1bec77090131ad63b8c23c84d0835f3364070805283533b9c01c8dd3096221fc7d09129275211c423c8ee11dd6353466c84f301d23b641bd8eab04f6170c5294083808611dc830859f1d0e039c0718cd91ade012c041419588ee11e4029c0531dc905f601c8dd303ea07e41148e8680a73b9c01c8dd319b201ec02984c90956396c770846900ef13cc4b340539dce00e46e98cd9007601ec02980770d5a1b546b68e21013a023e021909080a73364021817d04b2201413b847106f63b8c6b7808f00a639920becee70072374c01d807b1dc23d8c23484f300f21ab4359874b0ee635ac2a78ee31ce63bac6a68611173505e69d5807882ef0fb438e8fa082bf11cc83041538072374c03d85170a4a4ebc710413b8a2e00e46e9807b029a04ec2928ee91c4207c495886db0d6635c47ef8cd8829b12ac08482c8828b1b6c0a0c43b1dd104ee22c804304b104362cf8ee6820f07a401c8dd301c601ec069403d8072374c25881071ade1af435f86d90dfa0434732803d188a3324710851725fd043603d8d32807b3b8c01c8dd300f6010c77481eb007a4ac40a041098086042466c848309a104260848ee30072374c03d804300e2039c08686ad0d661bf409d81b3037635bc87891e51dd207840a0ce2103f22e9209dc07b04ad043607380391ba600ec771807b041201e2084cee303fe00e46e9807b1cca04140da81e70212336401d80e7021a1bec37c90190dd201e40cb80bb23c904360ff8ee30212336407380391ba639940f381b500f6081a084ce650072010c774859900a635bc02590090171041e01c8dd3094a12c44628d6e81cb0fb4028847f0fa102ee2b28f78811f010c0478bc91d0d023e01c8dd300f6010c0f580e30376081c37d8ba50db207e4710851f2561014e01c8dd30082023c263806700f604140f781b9008a3b9c2cf8e8701c634cc64d8ff30df20b0c3748197032a15941d882a309361b1476b40458072374c08284c700f6146459b85651ef23b8401fcd6b238640d201ec5170a3e4b2c710403980a63b8c01c8ee10026011461c80e5007a160c6cc850d0cbe333c5208cd908b200fc1fd403d807a388408480391dc2004c77380450faa336423480ba81cb014c771803d1c42042401c8ee100263b9c022807b18721acc3b980e5020e113c28b8d990a4e1f5466c84690a9a3bac0109063019e2ef40cc8d4d04ee290a083c045002600e40298ee307ea44f400f803d06890396021804509921c146b786b30dfa00f4710801300f603947438d331cca00f4710810903f24e040228013136d03960fa859d1ac100f601c8ee100263b9c022807b01ca042c732810702ee336401f803d07f5041e01c8ee10026) (ReplayFast.packedGroup 6 0x9b201ecff105222b84057855b01f23e2414d85d90bba48cc345880b009a1654187827d1246295c5088a1b024630b40ae4039844237aa00dc55b002b00341d74011807e004400a84711dc100560238ee7007e116401c8dd3007a336401d80151d0e006c772807b18720f9c2798eeb05263aac02086af1ae201f41fd8d6f100a074c82a837a808300e46e980471dce13cc03d803d19b2006c77283e7007e00ec22c8eeb05263aac00a8e8700861d1c368840b094a129c6b78e990366070c0299034807f00f466c803f1dc2071400a8e870b3e010401f8ee10072374c03d8ee70a2201da020c041007e3b8401e81c519b10106008844f003e00e46e9803d19b200ec00a8e8700f6010c61c80411ae235bc03081d507f5010600d8ee5008200fc77083e70072374c01e8cd900761abc3a3840908190106008844f003e00fc770801b1dca010c61c84a5094e01c46b7403f80220fac01f8517089d00fe01e8cd9002a3a1c0218c391dd6010471080451ade00fc236810c807f00e46e98103007a336403d8d710d5a1b5401f814a808b12e402b807080833bac010808e807f07c4774403d80a2004600a8e8700363b9401c8dd300f63b8c2618011007a00fc0d980411ef63b848658ee71fc613cc910874d1dd61a0c368897f206a418c0ed40419dc6336410480391ba600ec01f81b3007a006c7728ee307d2019c00a8e87012a01ec61c8089263203146b787550da2070c35b8e6500fa362c08280e90d3a049c76c822f03aa3aac02a8c32807f00547438043002207d4107403d802a3a1c2cf8ee3060a3b9a008cee31c424c2c01f80110072374c710810300363b9477183e90986019c00a8e87012a011498c803d0dae1d6c35d8d830922159430c8ee90ace399402481b3038635bc02080a90d3a0b0c10882a505763b5a024c0151d0e07cc22c8c9d035500f67718e210072374c081803c808b00e46e9810300f605143a8403f9c423b8c00d8ee50072374c03d8cd9007600fc1638049263100fe9868e20802300e46e98e210206006c7728ee3098601ec252803f1dc2129c6b7801123ca011477440498ea21d5436d86b701824ac2008c0391ba6040c00d8ee509860054743807b009603b40778f910366399477381ed08b6147481a80110d9d00fe7108ee3007e35bc77481f1002a3a1c0248cd91f0e3b9c28e80391ba6006c772807b25621b7c3aa816d2631012600d8ee500f6011c0498ee6808f0054164403f9c42006c7728ee30986005474380391ba601ec61c90f1038639940f6803f1db23dec66c803b01d20434231851d00f20044356403fa1e2015c61981d4807b01ec0a040159dd207ac00d8ee50072374c03d80491dc2011c00a8085007a1164241847719b23b8c073807920320c1a01ec0491dc23ba40f5801b1dca00e46e9807b007a030c6b7403d810a012401e8ee3007e1f9c8f2403d807a021400a801b1dca3ba426281eb012a010c61c80910a4a054c71086db00c6022c068403f802a00e46e980491dc2011c77481eb00363b9403d803f060e404c80c80792632029466c4091889e0fd400f803100c201c425d8691039a26b488080b680e3018405c8c3f1279018625e8295226100f6030801b1dca012477083e71dd200e46e98e650ace3574377875f1122129c2008d6f184a00f2030c0391ba6012477080471dd2006c772807b00c2399408281b50ace01c40944061810a01247708ee903d6006c77280391ba601ec61c80c31ade018407380eb19b23b640258c330fba0b9405e406180f600e46e9801b1dca3ba40f580491dc2030c6b78085012238843f380608187129c3f04061810a166400a80391ba60124770804700363b9477484c503d6025403d8cd900c2139c3a781b32032375403c90d30ae24794275844e812302142cc80150072374c0248ee1008e006c7728ee9098a07ac04a807b008630e40818dc90122400c0d98d6f0a2e147c771844f0062007c1fa89ad017233ac05b40bd839a1a92045c0e70079021600a801b1dca01247708ee9098a07ac04a80391ba63b9c0428cd90116399406180bd03f204440ff93810b41030e00d8ee5012a01247708ee9098a07ac00a808519b200e46e984f307ce01ec22c847911a63b8a045c105036a159c62c80718da6357200acee90086005428b807119b2022c0528dc71dc50296774851903f9022e23c84831dc614647734071818600e46e980491dc2011c774807b011601c422c80790d5a032477181e11c42034c0528eeb1db200845ae40c988b200e46e9804308ee3b9c7758d6d0042388405280dc80e3012477081c5009201c407180150a2e00e47708ee901923b8c22783f51a361a042b140c980f600e46e98047018601e4356801b1dca13140218edb03c2177c71080a5091a008a052c01b1dca07e4993817c802b030c01c8dd300923b84023801b1dca01ec0528e21002a336406480e301ca3b8c8f2817881cb14940e2834a81c7336477080391ba601ec77384f308d23d8c4b340c98072374c0248ee1008e006c7728ee9098a01ec22c80790d5a1acc3a58773212a3b8c23b915d1dcd005600d8ee500923b841f38ee90072374c03d801508b211e42418ee31e263b9a00ac0a51c4200e46e98015020a14bc7324015814a38840698ed91f023aac06480c300923b8477481eb00363b9401c8dd300f6))))) (q (q (q (ReplayFast.packedGroup 6 0x15ec9bc802b001a199c26f9123056e43b2015c0090c8200ac8de89371ea236dc1db85610af6164c331868100ce06840d1908506c60da452085ec80cf00241db8681005646f42bd8593126e19042b08d55016d014634b8c1e80570f6c1ec80f5076e15842bd81fb0aea4d2425783db005629948f1403999561174656402b80120edc32091bd0af6164c2b083db07b207ec99e8575269212bc9d48663037e1a046a08073205a0eec0544009805602445758561237a15ec2c988d10cc60024321803900a22d7416780dd126e03e4033808b0046029405c868d077a0f741b183690cc20a142b78ca30c621f6443384a0817300ac0488aeb014a15842bd8009237a164c321805120ee319c31186ff07ae02de03983a4814b1a04015408b8ac218cc83b83bd1b61019e01580910c8615ec2ba8623001246f4575856100a20374079933d01f224dc01c86630b260b3c22a88d103b2019c41b80231b5e022c651809f813e27dc4f8409f8be617e44f9408b9b5e07641ce405183f617049a4403991aa190a015c00d0122002457591bd00560f6c1128b5d1b6e1b9406e80f90072158c33384df0d52355c00b8f5b2116045c1a1836f02c6320c250403981220f6c8de86e5044a36dc1eb800915d615ec6d381ad18ce1a241ff402b84e200341d4840f0122002457591bd0af600ac06b8051004a11f424184771cae190c01c8d4d02c607ec04580a50a16027a045cdeb1bd231f46f08de31b7e0b8c74a4051909e07ec354402b801a0ea4048800915d646f42bd8b5d0dca037442780f912b6058c4028ce080130244575857b26f200243218bad0056014409e800d0ac21344941854480a315740d386a8805700242bd9379237a0f5c1ec86e500a2137c272802a80a3190c46a800906ba0144331866080a315ec32185710c4601440048091175a1c4c8de83d916ba3a7c37283d711aa4de4045813913ca006a051d067093900260488aeb1aa215ec8de80090ae24cf446d81c90dca24dc32191350932188c49e907719ce199400291710046308c629845f189d002604881b315d635442bd9379023a14c48de84d30cae196c32f84df09ca498c05b81c903f6071c0d1923f0dca24dc5ae80dd07ba190c80d80df081e18643198625207a008c2b1928308ae458c01b800902fe11ec14782ff01461ae438782ad1e0102de32f84e50cae498c26f865b09a602440d9857b26f22bac2ba86431096189c24b8623127a0f3c1e881d71d4602dc06b84cf0a8a406c20786191aa2047429882cf027e458c01b8c8f004602e4004c369050a219c0048a09140a1fd450583bf141d02e61a8894f02fe11ec14782ff209e326c35c81670e1e0ab467440b78cae15ec2ba86430c4624f41e780910af615d45d284df0cb62bac9bc84b322c64834190938307a2176c04fd1bd0af6190c0ce84d10996006a015c13d0056027a054c2ed07a502965718199102102560cc8e1281274224321409181fa46f45ab408f8c1e17f44ca408b95d615ec72a884f0c821272044cea51d42117c6614085a22a02ba03ec4df0ae6005c7e18e6080f724e434b894080f316146754077883e160c403855d00b2043a038c8f5266a1a048b686630b5601c41c68077231e411c7d5836522b501de87a8fd309de113c19190c080e323d4340916d0c7647c41b4904680cf137c88d40658cbe138c165406388ca37b2030d2b70bad01767e9902f1161014e0c98202807f0ed401f40518cd2490a026d041084a2034113404b83be205407980608093474417540478b5a032c11e8245065e126401a40459b262862020d1f124ee349c02e907c800716040014039986e0c9200dc01b0d2600e201fc931127e08c448d40398036384c1d78395007208cc1258ecc80733acc00dc30f0156092c1bf83951df900060208481007e006c2ad866508b20d6c20783f10022011411f804b0072418c802856b0bc201440268a1b008e35e46348d89208601247fa80350d5a00dc02c807d1ab24ec4000404d8072010420780110ab61204831856b0bc2011400d803f0cca0a1c026405180820fc401f8045090208fc01c90050682086c2228d4d1f49011e020803f008a006c20784810072418c2ad80110ad617843328047009b013467f40478072010420780110ab61204831856b0bc200fc022835b0cca11640238f03009b01242228eae809308748708f928073012c020840f00220d6c00d84591a0a00e40248d8d008e3c1a025c01b0082120401f8045047e0fc4332805516762eec7e98249125a3e4c1bb8fa30a4e417c24240498072006c2078d050082120401f8045047e16fc22c821b206211146c68f2724b6212c79940398072010400d8805008a03fc84840398082103c00d8805090200fc022823f07e2156c70c837717760ca416a82491f761a2c34680590706202c01c40479fd20a5a022c01b0082103c008809b00423c1c17e8d05012e363407080991cee027479980650a2e0bbc79c4041807e145c22c82190082177c2268a1506b6103c0228099013a00847998f2f1cee4d343a886db24220dd471f40458cca01042d5803f0432285400d8e67117a2a42020c7ab007f097493b855b15c202bc020803e80872cfc90a40418136025c01e863b1e6100f601080970136469400488568037006c01e403f8d16395a01ec291007a11fc2ec918f0b62) (ReplayFast.packedGroup 6 0x16ac2df847708f211c43418d05231e4d1c793937d1b1a496c2538805115e0c445ae4115822a2ec4157817c820305b42d5819d1bba103c2f681871e6e010c23e93471e4e3a8c9be84d923ba36340068fd3093a3ccc34984a71539022e207835b0202045408c8bb11c7e39dc6f581ed02c20522021c40f0b5617b41488d050196377422c86650c664edc6a6806101160b5402188bd178e045408c8bb1093645cc71f8e770fb20d4c6f58ad12062058416187bf1b19061e000896082db0004207847712c23cda094c407046a103c09486510ca6172c6fb8358820f041c0b681a9030d041e006818d00e2061c08381870342061c0d181ad030e116422a81a7035a01d40c385f908b210fc1298d16831b00348f14187830e2c5c4c5800d15ca43ac2ac855f17e24a8c5f14187931629840068ae5171e0634556823122da2fc40c3933517c506360068ae5131606b40b68c0114c201d420781970ef62f8c2a08123013a1b840c68ff7040a27b20cbc98b035a05b46008a6100ea00342078ae517e214ec0cb83d71695065e18d923d17c6390c4f68205023e1df419b416d832e0034572840f035a4cd45f1898b0a8205b46b241978d2e2e3c5199335001a2b340d68197046a25642078f2c816f01d4306846f016e1d5a0d6c1ad036a302447a811a836b1a545c741af899202ba0d6c1ad0d261a5c5c841ad91ea34da0d4c6971711069e34b8b7c83471a5c51941a18d2e2e2a033c61300cd05361e58bd2813b048c11c400b87e6027423884ab18f206840a68d3b001621920d0c4ab22e1067613780ae832f1a5c5b9419590e21ad43b0876a8303103c652417d92c61a5c4cd41798bea39f20bbcaf115ba26f45738ac31af629ea076c34d075d01f62c28177084a18e433284cd0fba03b4026807d0f6105de31c86650efe0d3c3484047808e1eca0b6c2350089059e09e866726b9057e3328f7681bb0f6406e415d8012127a0a9c40f066d02ce32d84e309be138409782bf016600d200cc0191c29054603d902501d105361f59010825f00cc31b85bb025d052e04d9172827318dc127821f025f0acc8b94031806204e2061c637272d00c627481511b5200c40618ffb25ba2204097858903ed030e274832b0cca030c1f88b0326c9030e33281510656030c09e8ea9084a3e3480d414794c6295c5148db3143505162118413125a199422685ab0196370a0a0c3f714f504ee56b8ba925462c2a094c235080e0ce439287270f2613da093c25b06fa004208bc407246a0d62088c4370c060cb2087c1110c06043c21b411182220cb40a38bf4822317c42fb832d021f051c5f0410d85c626544c781098c0615aa052c33715e10036052800c820f1a5c4ac41059f5a1ad44c041038c8a011207ec1750a6903d634b8a3481df0fe467e40cf95e2033c6ad40d590660352076c2e903ae421a073c42504c638dc02c80e681d715740e540e9929a1a5c4a540e7821e145205ec1370cc616146758427081e128434b8009046a252c479901f12b102462d58090816f08d497b40a9902211642018405063a277c08f8ada814b029434040898abe160c4a14069849a0222022ca3b017a02a450f80691432011418c916d074a248452d91d51de62952034c8f5015245b405b80690d01039676882f6808f4edc02340e386fa0a72070c38f06ad035e20f844281670f44059402987a200a2069cb1d1809034600492c4819716dc6fa4017901a005a064c39915e902c646580b081831a345e740b988b2405a054c0090172295499a80a8817302e450c80b71352298420780c1018b049463540b9816e26a400683d70746452449091d50a620b7a05bc0b70d0202a205bc0b9058a23d405c82c5107212b405b40b981722864061c3a3001902e605c8a5506f2425c5388921107212b452d923d01830f5c51340b9947602e41d180bd8d2a29c205cd335075d02a684b8a70814b0e8c47a8242814706f4515404184aa41a47e9863b25be0102048d0470bb1022e20991f080e716b400f842b19e222c48c58c8e80df08dc2d382a70c9a4082023c047018d019e1818231053e4392015c261015d005e2c488a08013019c004802b1aae12ac00b402b801246f4015933d03f624da015c02b076e13942b184c9001301bc0158009076e19048de8f5106be07ec03990d30cdd01ce00486411ea201bc6aa81fb07ba0ef40c4914d06be36dc1ae80670056003472c840f15c641b4614406f80ce00ac0048641076e46f42bd81a110e6491c037865f0ae24cf446d8c79210a24dc372801706e239cc626856280df019c8de8873248e01cc03782250962331a037c0730012019c32091bd1ea201bc0fd868918cd01ce1db90d31aae00ac8de857b0aea07ec3374067a37a15ec0338d570aea07ec49b86e500e5019e00480670cca19048de808b044a01bc739836f1159022e004809100ce19940158641076e1ce4051808a8123002403385ab005600341ae8f5b0279019e015800d00ce0244052813d09be022a052c09100ce00ac0048641076e1ce404586570147197c26f88e100dd0246033857b26f200ac0068d570aea04f40d19084811700ac00680090c8246f499e81fb07ba24dc88680a280cf46f41ed89370dca019c039c02b001a002432083b71caa158c24e90d280cf002432083db237a0f5c49b8f511372454c07983b701fe)) (q (ReplayFast.packedGroup 6 0x10949c58e370a2a138c1f08bae812b025407b8870812b3ee42ac810680f3008c03c404186b60252011c041081e02b406e8c49004211fc6218483188e367c61e8291186a1b9414685c30046199433186671149037633186650ff63122060c5ef021102b6020840f183a31246cf8c3d0532040a051c06b108101063318669075d008e343939f0b410046006801100463ec405180ac8047028c0608fb1004649dc8b680408147004405181bd16c1028e0118fb100e3002403840118146046c34b800d081e177c06e801115f503767d8811b0d2e00345628887081e45b4637834b07ae2cac91e808900cd004612d8271074a0042060c11b001a0a24346868b004618cc20782ab023606f45438b6301822cac1e680a281833ec419980bf87ae478a056cfb90ab2157c1a5813b18dd02768e892f91e3101fe03f866500d6021411e865525be2cfa027c16d17cd000e1e581890c3206cc33b800d058618dc4b68003056a19041cb809d05ea1eac9b683a710f60bec7838d8d00220bf410b87151a0a013c6498138813b025c05680dc80d701ac0c3800d07a2023c04e8043017e1ef40c589790ece3f0442f8123073102760c3806b013a161c0c480a70cee21d204ec5870312029c320907f0cee0034088809d15d20e041d6810d2672043c61540bf8a623cea047c58712e101ae349806b001206d2035c69300d602fc0c38979001a0e640c486410b0e135c047827502ed027601090ab0009023e0068677088e0e640c486411c3a0e1c29885570236027468591b5011d02763de809d10bd01ae05f81890012064c349897900d6055433285ad0182003433b84470c9206bc647885907fa053a0aac979017e0554709406b801a0e6405f81890c8205dc05f8189001219942d680c100d5064e05f897903261a4c0aac677001a0e642238e6f016a1a54742910916da3c5c8d881548327061c05f818904ea384a05fc3d7017d062e00480f78d2606d205fc00d073203dc0c580af80861ef4390840f017e02ba0c5c3db04ca24da07bc00d00861ef4831840f01ed00b62c284c90059061e0c380430f7a1c842078677001a25e41cc8e4925e60f5c06941878332384c00681890c8210c433b83a70d261a541cc9109008a049e0938b9683073f2c51a41779c261a4c34a8e8522120bc41608b9682db1a5c0334149874e049a02ec07300b9030600690f503ba030465e4145801a0a0c25140b78cee103c0a2407597021a5c5fd406780ea2de43498b7b07ae28bc47a806680eb25e40c68b7a80cf00345648b2d063625545ac8075081e222c0a484ad0a6602dc545806716f102de5ac800d1592109c7fe8b69016e2dd20a4c00916e62cb44aa8b5900ea003456489cb027a307c8b7819304a631ca05bc863016d051e69691be828b0eac79b411988ca117468641159de23bdc6724101801a424a07bc279073103067e990f509dd00061eb8961000218e42d5808b081e010c3de8721163a408411685db07fa03dc27d80c10ece0404349912b15450406118833e8003022c02187bd0e42103c00080af045a40845a040018116103c02187bd0e4202bc1169021018200043b38693168a2d247d7811a81ef0304045833300861ef4390840f020202bc116902101ed0406060800110d6030408082250d2622da080c6390b56040411685db08520ff4180808b00861ef43b39063081e060c2d5866509ea3eb42698817167d0406060808b081e010c3de872120420ccc07bc33d0d262712060c0430f7a1c8404585ab010a103c05fc22d20422c72000c08b00020ccc33b83ae811700341cc407f848a340c05740558b0a250a021c3d700861a543499063081e09940068d0b00120e642988b8f12c21dec79d8979018a3922021d063081e03a40218d0b01d21a542a18b2f0ef62cb2021c66d0a7a19f201ec665044500062d585bf0bbe103c1ad84590002418c01e8043268e17546a6868107ae4b2402a8011245e02ac03f8efb04ce1c2c39f861708f2201202ac5ab00861754000800d007a4d1c6a683d725921a048318ddd08b216fc207826905223f4c055807f04923c3477d8cf300aa2bcc6c0808b093a3c42045c4a724b64cbc5ec8bdb079a2d0a021c681082600040108423125a19942d580430196418c01e82911606174c7df847d0229010e01e8291082600040108423125a2c0c0a290630b5619942398683022a03dc6a1403d8002418c01085ab0cca1a048c78591271a21942098b3f007a11cc23a8115117a084c1eb82bc807b0004010918f24ee104c33285ab0b222cfc496868d10ca4e34249818b0d02418c6ee840f019617b445e8bc709b204645d880c107de40dc05f8177007a26d41c48aaf18d62a1201ec3fd081e2b8c6e78231028d00066ee85ab0cca103c0808149019617b402180010d02463c93b85910316124c9c684130d1a136401e88bd125a2cfc08c8bb1018213b481b8deb017e0fbc0bb92af0821000602181490002103c79781011bba11642ef82911a0a05b420f847d06e643a43418f33269a1d5435b808b012e231c45c8d8d0a6e35c2045c40f02923cbc22c85df00863774080816d21d23ccc9a687510db6108c20985ab052234140658665117a022c59f416d8b56103c9a38ea30d0202ac78a40438292010c43241498b56052431988348293103c0808ddd1ce63ccc2f58ddd08b2) (q (ReplayFast.packedGroup 6 0x8c7dc8ea30abe237c0168681005240b40c885590f16167c651810318f500a60118fb90abe002400688df005a1564340878b081e3a8c2cf85610a6201d402788650c8616ac048918f24ee0da41fe84b71f5605b418b802900f63ca44954029994631ec322802880eb00347dc855f0046237c01685590d021e2c2cf85610022002404a807100ea328c3068605008901d603d80e913de24aa038c00d017d013e0068931154e013c53b92a3247a29f41eb8a82805b432c7dc402995462aa453c92a314fd008e7dc80290ac2069401480090ab2157c2b08011058600342cf8599016e022404f813d004618ec1558061081e0b5c8b7818d07b601c4321848d211216b426681971ef201d41b18daf02c60d4423d894f1daa0d52011c55f001a00a42cf8599016e027c00485610ab2064c0118599001a10b42bc8183027218f401682250661027e1e89280804700a4340902d0ac2157c2ac8599011202dc00882c3001a008c408809f0c0a3a3a04fc00d0abe1fcc09e85590d021e2c2cf8561002204546518d21015a4d240548b5d1a1e391479f8d911e3609fc12f40238abe003409e80290ac215640448011004632246f8845f1bf1008e0108559001200a42b0855f0b3e166404480b7013e04e4112916f0045027e05b8681205a003409e802100224d245ae8191117601143fa81ab01cd02260068455269e113c2f2934705f501d62ac933907b6053a014c02901fe0c540144023801a157c09e85592672158400882c30012435c6d780230c8202f404f801080530a2c04480750052132c05084d080533ee4266859f018e157c2b0828b011201d42c982ed00120b4401482f3085a003409e801105da1a0491988290f1603f40ba80450fea039e3028d4f1349031e2b08252817b00342af813d00120254651807b01d202b44f78dff12ed02b603d855f102202f474740a1801a08948f14089801a0a2c079915323c501e62b093a680eb1a2c078405d926202f4499400f881e2e140078b7f00ea0044302800d159601745b58a31046a049403c812b0a0d01e603c8b2f091e19045c1407591ea05aa02ec17102d623d40078b7f002218142018009012a01742b48b8280bb2dfc00884030c0a0174546823724ba106c3cb8b2f0e523c5c1eb8afe80bb05ac5bf93450c6e273406380670b0601845978e511461003e03a8067146201745b5800d159605ac5c2800f1706057400480c711ea02544e6801109163ff4309830f02563c8203ac16b111e022202ec00d159605ac0078a3100ba273406380670b12157c073405d8c722e0c0b58b8509f6053454683cd165d003e0b8805d139a003c2d680751a0605ac0bc855f276a0c2203ac05d001e05ac19989cd111e031c056806680bb003c3198107001e13ec0b5841d111e125402e8acb08a62ada02ecb2f001e13ec54685ad02d60c6c02e90210e4e1db400480951f723534820853107fa019c19d810480bb08c4518400f80ea27340b59345001e05ac03a8865139a00342d68633001205340c982b91fa645ca007c07510ca27340068633272e003c004805c80eb21940d9800d159616b403a823d048a059c0508179818e019a050c16b111e195468340758c8206cc5b58a8d1836028403a8b8514620c3c09585fb1b0905c60068aca82d72e143498b86824b2dfc11a840f00ea04945c38a4d06322bfc02187bd0f1e05e2092cb7f024a4cd40334125846a103c4ab8f2d11ea0042063c12509e201ac0048b87012a03145978a31018e0cf4393876d1e4a3f02063c22d0012025411a823116fe2a340b580c700f20f5c5c2807517062dac0b88afe828b002404a402380460512080c023020106760118946832f008c29f40a78046029a0c9c02303b9062e0118240830f008c1f74183804645f20bbc02316e105b6011915a82ab008c82b414f80460b3a0a1c0231ecd04ee0118c928273008c675413580462362099c0230f8d046e01193528223008c929410f80462ec2086c023127904260118d38820f008c90940f780461f7205bc023203902c6011866080db008c348406180464402023c327008d00ee02f81a5008200340368087031218cc2d680610075021e83390828077008c01d858300820624319806d001a238c020805f010e06242d68633016e041c9db8633235e086c32a934902b602c467340b7804601b4020800d031216b49ae403b8cee0eb4115804103124edc043806d00be1a8c0068011048a08f4219877b0c2a00ec6a68509016d00ee2c193b709e2346c6918d051bd600ec9a490f10b3e056c74d8d5f0e360e6a043c04101b60622036c08700820624036805f001a03dc20c842b0492010402f86330b5a086c083c00922e503de0208d4d0311021e01181890b16029a036c04d0081017e02f80418d2a01ac02080110c1206640368135081e09cc07b86e30212442c33e87bd0e42041c201840f221619f43de878f010d04262a88dcd21e63c1207bc023008203dc0cc406d804601040cc81890cee0eb4139810900da0f3c0a1838a821300440208023235e442c0cc86090312251c2078f4704e619f43de878f0e42041c2018086820f2bf45638f171511021e1cf85cc80831a545808087159e0c64035801100822a3c3bd818316fd010601186951602010407bc94703110236011808c81d717e400840dd826603aa056c5850abe) (ReplayFast.packedGroup 6 0x222052c87d0ef6002472b80950b0a02f405280b70912327c0098641014d029643e85571e761dec2e18dad0182029405fc009012a135c00680c9088e02a40328db30262034c1eb803e817b01ac34b8070800300047cd40b78002221205ac001032902ce0008140815f000427f40ad800205f2055c00109a902a600084fc814f00042b540a580024e6a050c00120d5027e0008cd0813700044724093800202aa048c0011c75022e000836681130004476408580022082040c00111d101fe000889a80f700045ff407980022cd203bc001173d01d60008b0e80e700045e8407180022dba035c00117b501a600089aa80cb00044fe4063800226d2030c0011611017e0008ab880bb000454a405980022a12021c00115f101060008882807f0004594403b8002275a01bc00114f500ae0008a3c803b00040cd909d1f35004e0008e5c8007137c04a40018026000433b800d00d60074001801b0c6616b404280371fa640bc2109172800700740068677003601ac0018013000200dc6ba8072803b004c03580c30001000e009801d00560f5c001402b8002004c1e5800d0cee006c319810c802700fc000802b0b5a4edc009863700d601fc01d403f800200ac9db801301ae01aa009c00d0732003402c824b068e103c00e84c900261ef439080431366010454190252042047c01f4041801a092c1a384c907ae0102021c00d00b2092c1a384c90cee010c002833f081e08c41664059801a00042d6805910ca01ac82080af00ee00ea02cc3d7067e0004349800d008619dc1d384310d2a049c88440438c820006000802b803a384a000c06b000200ac116800d0732062420780430f7a1c8419e800d0d2a1a4c70f402b84c20d1a000c18900d600ac035858b001a19dc3bd80011fee0ebc0328fbd020100de026806a803b103c01b805d00d6018402f865b09c2137c034906300861ef43c78063068e08b42e683fd080600440388637003a45cc04d865500b23dc2038c06920c6010c3de878f00ba018c1a3822d0b8e1944390800d066a033a031c06900861ef43c7906300c201ac02f805d006e018c03885cd07fa100c06a8011019e49c408e8f7080e3017c32f806b045a067c01b805d09be018c0c3806920c60254030867700e2122c1d78f3280e3017c035803700ba388c031c4df09c2196c031406980d6017c26f84e10cb6017401b81890332018e31b814b0165017e01b805f001a010c3de87210f1e418c035805d00ea0d1c03c807b023a01a490e83fd23fa018c2e2406987ae01ac02e8075068e01ec09684b3023a01e403880430f7a1c843c7806101022bc46588068810308d48128695144501ee03c807100d6017403a834700861ef43c7906326ee0ff48fe8af1046a1a5451c407980d6017403a83470b16029c01b407580861ef43c7906300ea0182038c06120c6010c3de878f00e101d611680718b9a0ff4035840300d3316c008401d803a00bc097823b07bd018e32880a480c31a4c34a805d16d9017e0c4819d0331017601b863d00d61624030808b016a010c3de8721163a408411a833e80a318f40a1404f8ae2025201cc6a9012900de04585bf0cee0ccc00d402d88020042014c02f1a69008e0358bee8027010c02f40079f72158400885590abe008c004800d1d46001c6a8813d1caa06cc2278f8f00e2046c014835b081e00b408780b11532458c906813f06c60dbc01b847b02fe3c040098c830d8100b67dc80710052002400385590abe003472a8f8f201e35440118ea30b3e1584008865d005a3fec01c813304960204433822509421fd402287f10c0a03d201ccfb90ac2001c2af800d1caa00242ac8f8f00e200a40168ffb081e008c08d844f027a06cc8078d511d4616642cf80110c86186431085bb0c5203dc12881d70982134406f803908f60a3c0bf831f1e0100e6008836910ce143a016c65d040100a600480071f7215642af800d1caa3e3c2b0844f0046046c014865d005a04d47bc85cf1a4e024a016c00d027a16642cf8039021617a4016868d009500b62cc80f703ae00b201cc00d027a034490693830bd200b62608cf68053043c058813f003a0cc2003c02d00523ee42cf8561002215640118009012a003402884cd000e025c82f91d1275212f41128937212203dc0a681fb009e062c01c805d00f500e66518069007211ac0b9806280a300b47dc802900463a8c2cc859f0ac2157c004818d00f20c4c9a483d703c6076434681b101a245647d58197009e04dc0b18c7b06d20d2465182811406283a016c0291f72167c006802d00f601440c6840f07ae03a403c81d9031e405411884a080a33ee4014859f000e025c050404fa3e2190c8fa8c8e8073013c02885670071014608c8d14809f342422e8d10805b3ee4014859f0ac2003401684cd000e025c8e8822521220e940b1400783b2001c066402d9f7200a40118ea30b32167c2b08009001a01e418984d103c6076416883cb0362034487a844a8053008c7dc8ea30b3e15642af800d0d021e2c0168029009e328c63d80510206064414c828d205a31da028c64506d9013e7dc855f001a01ec02780511d1d013e006840f009e02fc0a8404f80123ee42af8561002214c404a87250e4e1a9c3b68fc112fa1284309864680533ee420780230abe14c4004800d11be00a4116804f00f63b3c497404f801a)))) (q (q (ReplayFast.packedGroup 6 0xc6c053819d028a031401a8181000202dc0a28003076200340438865107647d201ac697005500a631b817719ce00d2013c0030762003c00dc6330b5a05144328d4d01760d82007c00d0035000e00180d3017a024c207800d001e017c0648045046200a403280270e2e1c8c045833c80530514006830f0126103c0148046801f003434b8ad50d2e017404986970056003c0538145081e00341878641008f004c04a848b07223c42007c0e30d2e0f5c03040038092034c009800f00060f5c3bd800d019e0f2405e8025028a339c26d863b0002169c023869725120182023c03f00ee19d46894003801a000c02386970115011e00680cf0006029401d400f828a004c007863b000202f424585a70c3602dc3d284070141003e00183d7001a033c1e4801300da012c00780470e4e1e94245800d019e186c3288152808f0034067800307ae0f24036800f009602dc26b876d25b20ff402391f10c85003e00680a9001e02aa025c06b001e01d2024c00d0c6e034c06783c9009200d403640498c6e0342023c359000100f6018803d07ae00fc34b8060807b1dec01e83cb0666023c088868b081e02b405b8123008d00f61eb803d00621dec04f803f0666111c03b877b0046020402480050002011c851803880931dec01180810d1e011e0a28e57242e03b4056403d87ae00c4199877b0d2e02dc43e808900c205140078943081e14c490b400f8b0a003a019c06f002500be06a8044805309d4014400f801a033c02d835b001a161c3458319001e00040178047002601c404480670916135c01980a70b5600f404a8395074e3792019c5a90551003e05e805b016e135c0068587080e1a5c03f80330112004c96c92670b4e1db407380c10f5e36b400740478d2e00e6006858700d601940118447019202a402d8c6b09ae034c1eb803f02620ff401c8407000100e6345802f002647c405385a9018d00d6019802f0002161c34b8023013602fa019c00d005e00042c380710b0602240338129005500be2c1802f006200cc345800d0b5a161c01e803b011201c403c803518363edc02e4035801a011c320826b00c2029c0a4802a806700c4017800d0d1600cc0698697008e190401f826b014e0524022403380621a2c00685ad0b0e160c01e8c1b0d2e01ac032809f1f6e017a018c00d019d00be00680cf001a0e5402d85830b0e00bc0188697007500c602d858300a602da017c06500a6008a014c00d0006006a012c0af001d00860018635003900467e9841480171a5c02e400387ae0234017877b001a033c014840f0b0e0f6400083cb02b6000c008859f00150046286865f1d6a250a005c3ad015a009400580f90139002e0b180ef023a0ac4010807480070eb40088003001500be00683cb011e2ed41d680ad0b0e00341e5808f02220f6401486e5014610b4024804b186e03ba014c3cb02bd0086039801f8632051a00cc40f0132025c042801914b1004699a800d0b4a107c00f840f0756004200fc02101ca3b442e982da8023007c00840218042107c003936a8043001c01a80a6803f475401a80a70042007c0194021a3aa00842a8859f0a123dec0568163006a029c9a7802f0072000407385831ef602b40b192cb006200a49a48156807310947e2861e806b03ac07a8044806715442cf85091ef64754056816325964d3c280802f006610ac02b92e90002296407880688067167c0108035022602c42d58001270e039c018c4b914b20764032402f805e032c0ac4011881e3dec00580210062340407e80111e5500c62078f7b0016008407480f719fe00461f5934f20de13746a591af19ae04246de400ba3aa02b42c1840f1ef634140198f37002206140bd8f2f1bd64d3c66b8f390a0a0034018800b03823ccc02785671ced00ce2078f7b1a0a04848ea8509015a05cc6f54003899200cc00184e11076103c79980390066000c05680d925963a9c241816881b339dc2b38f388073082c01c803309c602b420781571bd638fc0b281611e6e120c68240398066138400184c90a06070462580ad081e441c41d8f390ace3cca019c0fb015a103c0198c4b1c7e157462d8f3708fe05bc6824033815a103c07d84c901fe4b2c400803901b23ce473b85671e6620ec01980dc81ff3a9c6a881688023118c00840fd88ca004207bc461002103d6300801081e3183400840ed8a820042074c46d0021039e3028010812b159424f405b8af60252018c05b0061012e346804a81bf103c24740d7881e0f3206ac40f23f1012e345804a81a30f2467340cf8192033634b8ad48173103c2648011084a18e42ee87d301da02e2063c67309f102d663580a5823e02b2050c7630951015633a86aa801321f44a14005814a0044050887d0ef6001400480b7002602d404a840510f202f4298805481430284002c0a5002216fc43e877b001a002432080b7012a029c002840524961e543b686b525b214c479d82208143029400880130ef6003400480b7012a101426b80b5017a02b494880a1011a02fa05ac0a500221dec05b84050012025443e80130916122405a86050a623cec05f40c3824602b2052c0a510fa1dec2ab800d00123cec72b80b7012a161426b80bd080e02fc34b8089078a045c00986410181029605287950eda21f43bd8557001a002479d8e57016e02542c284d7017a101c1ac80bf0d2e) (ReplayFast.packedGroup 4 0x84088400180620024000803d00490006006800b0012000c012836b000a428c000400b800602340058145015a103c06980b710fa38a479d401380660002005c13b0039002628b800b0ac6000c2c2800880171324001c003001a002c040806b01920514009877b004601dc22380391cae030c0164013804e002c03d802900be051400680c90006006c08e8077088e02b40158013006a0a84017803f070a1cb43908f171dda00041168c8f03ca4222017c00300160034064808122a60834017871f0e66408c0c780f303b100d6005800d0192000c6fd802f80160034014805f019200bc001402b80ee0384022401b801601ec014805f00060034064831b088e409438f873300364b3c009401b8056002c03d802900060ec400d402d805a36ca015c00b00f6003c014c00b028a000c00680c900d6111c013819d1fee004c000848b0052409431787248053002c013819d00263fdc00085a70b0e01dc0a284db00060034064831b0102047401d80ad00aa454c01f402780160034223814500060324032808b18d5002e00580270006004c01a8001001a1a5c56a8029005500ee1068c62806b3fdc0a2800d00060e540678697016a00ea014c60701bd002e013800b0026000c01480d7006900a600680cc804f103c320800d019e009c01480910006)) (q (ReplayFast.packedGroup 3 0x514001800f000a002400084250c721624008800b1306036c83480831c4900460008009084a18e42c48cef00220f0c26086410105002e000877b0012132422a800a801f00240008003101a18e42c4803101a61dec34b840f00f601b41e98f4b045a02b4810871f0e560e14112803e80130054004800f011a000a004c00d002602b42078009019e000c0a280510122047c635801f008208940214009806200341e9840f028a006400080030b1200240694019881e00dc02c8063016631aa00ac0010ef60092009c3d90002005400180050b1235842cf8003001a006449b400b81720002004c00300da055431c8012800b) (q (ReplayFast.packedGroup 1 0x21f40048001000a000c21293b5002e4dec219807d271500160068005001200040058071009a0004002800b00e2002474b801307a5002e2528002800b) (ReplayFast.packedGroup 0 0xe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33089 : (runProg 6 (evenMask 217) (s33089,get4 s33089 0) p33089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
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
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h64 h76 h84 h96 h104 h111 h112 h116 h120 h123 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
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
  have u119 := (R (R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127) u128 128)
  have u87 := (R u119 (R u95 (R u71 Z1175 71) 95) 119)
  have u31 := (R u95 Z1553 95)
  have u103 := (R u119 (R u104 (R u71 Z2013 71) 104) 119)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s33089 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4038 u76 76) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z759,(R (R Z5060 u84 84) u96 96),Z759,Z759⟩,⟨Z1723,(R Z5825 u120 120),Z1723,Z1723⟩,⟨Z2676,Z7176,Z2676,Z2676⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4412 u120 120),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z977,Z5220,Z977,Z977⟩,⟨Z1859,Z6741,Z1859,Z1859⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),(R Z7393 u116 116),(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z387,(R Z4746 u76 76),Z387,Z387⟩,⟨Z1193,(R Z5437 u96 96),Z1193,Z1193⟩,⟨Z2164,Z6844,Z2164,Z2164⟩,⟨Z3498,Z7644,Z3498,Z3498⟩⟩,⟨⟨Z564,(R Z4868 u76 76),Z564,Z564⟩,⟨Z1398,(R Z5620 u96 96),Z1398,Z1398⟩,⟨(R u126 Z2384 126),Z6982,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4116,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),(R Z5100 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1753,Z6014,Z1753,Z1753⟩,⟨(R u119 Z2746 119),Z7217,(R u119 Z2746 119),(R u119 Z2746 119)⟩⟩,⟨⟨Z267,Z4490,Z267,Z267⟩,⟨Z1023,Z5268,Z1023,Z1023⟩,⟨Z1922,(R Z6761 u111 111),Z1922,Z1922⟩,⟨Z3322,(R Z7466 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z453,(R (R (R Z4765 u76 76) u84 84) u120 120),Z453,Z453⟩,⟨(R u121 Z1268 121),(R Z5500 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2217,(R (R Z6881 u111 111) u116 116),Z2217,Z2217⟩,⟨Z3564,(R Z7721 u116 116),Z3564,Z3564⟩⟩,⟨⟨Z632,(R (R Z4908 u84 84) u96 96),Z632,Z632⟩,⟨Z1414,Z5655,Z1414,Z1414⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z7049,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4202 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z907,(R Z5128 u84 84),Z907,Z907⟩,⟨Z1787,Z6506,Z1787,Z1787⟩,⟨(R u127 (R u119 Z2862 119) 127),Z7265,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4604,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1075 u87 87),(R Z5337 u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z1975,(R Z6790 u111 111),Z1975,Z1975⟩,⟨Z3378,Z7516,Z3378,Z3378⟩⟩,⟨⟨Z491,(R (R Z4796 u76 76) u120 120),Z491,Z491⟩,⟨Z1316,(R Z5539 u120 120),Z1316,Z1316⟩,⟨Z2257,Z6905,Z2257,Z2257⟩,⟨Z3615,(R Z7806 u116 116),Z3615,Z3615⟩⟩,⟨⟨Z679,Z4964,Z679,Z679⟩,⟨(R u95 Z1485 95),Z5696,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2563,Z7074,Z2563,Z2563⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4274,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z938,(R (R Z5169 u84 84) u120 120),Z938,Z938⟩,⟨Z1826,Z6717,Z1826,Z1826⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7313,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4710 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1114,(R Z5379 u120 120),Z1114,Z1114⟩,⟨(R u121 Z2117 121),Z6814,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3433,Z7589,Z3433,Z3433⟩⟩,⟨⟨Z548,(R (R (R Z4835 u76 76) u96 96) u120 120),Z548,Z548⟩,⟨Z1365,(R Z5593 u96 96),Z1365,Z1365⟩,⟨(R u112 Z2285 112),Z6938,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3675⟩,⟨⟨Z703,Z5012,Z703,Z703⟩,⟨(R (R Z1627 u30 30) u31 31),Z5759,(R (R Z1627 u30 30) u31 31),(R (R Z1627 u30 30) u31 31)⟩,⟨Z2623,Z7129,Z2623,Z2623⟩,(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4058,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z783 u48 48),(R Z5067 u84 84),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1732,(R Z5835 u120 120),Z1732,Z1732⟩,⟨Z2680,(R Z7186 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4430 u96 96),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z981,(R Z5236 u96 96),Z981,Z981⟩,⟨Z1873,(R Z6746 u116 116),Z1873,Z1873⟩,⟨(R u126 Z3206 126),Z7416,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4751 u76 76) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1203,(R Z5441 u96 96),Z1203,Z1203⟩,⟨Z2177,Z6857,Z2177,Z2177⟩,⟨Z3505,(R Z7665 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z570,(R Z4874 u76 76),Z570,Z570⟩,⟨Z1402,(R Z5626 u96 96),Z1402,Z1402⟩,⟨(R u126 Z2391 126),Z6994,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4138 u84 84) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),(R Z5113 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1757,Z6130,Z1757,Z1757⟩,⟨(R u119 Z2757 119),Z7227,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨Z272,(R Z4504 u120 120),Z272,Z272⟩,⟨Z1038,(R Z5282 u120 120),Z1038,Z1038⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6767,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z3337,Z7490,Z3337,Z3337⟩⟩,⟨⟨Z462,(R Z4772 u76 76),Z462,Z462⟩,⟨(R u121 Z1276 121),(R Z5506 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2236 u111 111) u123 123),Z6887,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3570,Z7748,Z3570,Z3570⟩⟩,⟨⟨Z646,(R (R Z4918 u84 84) u120 120),Z646,Z646⟩,⟨(R (R Z1443 u76 76) u96 96),Z5667,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u57 Z2518 57),Z7055,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4218,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z911 u84 84),(R Z5136 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1791,(R Z6562 u116 116),Z1791,Z1791⟩,⟨(R u57 Z2939 57),(R Z7275 u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4644,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1082,(R Z5342 u96 96),Z1082,Z1082⟩,⟨(R u112 (R u104 Z2067 104) 112),Z6795,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨Z3386,Z7524,Z3386,Z3386⟩⟩,⟨⟨Z514,(R Z4811 u76 76),Z514,Z514⟩,⟨Z1325,(R Z5556 u120 120),Z1325,Z1325⟩,⟨(R Z2264 u48 48),Z6919,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3641,Z7819,Z3641,Z3641⟩⟩,⟨⟨Z684,(R Z4979 u96 96),Z684,Z684⟩,⟨(R u126 Z1535 126),(R Z5705 u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2584 u58 58),(R Z7080 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4294,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,(R Z5181 u84 84),Z958,Z958⟩,⟨Z1833,Z6721,Z1833,Z1833⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7326,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4724 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1119,Z5403,Z1119,Z1119⟩,⟨(R u121 Z2125 121),Z6819,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3443,(R Z7594 u111 111),Z3443,Z3443⟩⟩,⟨⟨Z552,(R Z4841 u76 76),Z552,Z552⟩,⟨(R u95 Z1372 95),(R Z5598 u96 96),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6955,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3710⟩,⟨⟨(R u7 Z710 7),Z5019,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),Z5777,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2655,(R Z7134 u111 111),Z2655,Z2655⟩,(R (R Z4000 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4082,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,(R Z5071 u84 84),Z811,Z811⟩,⟨Z1740,(R Z5860 u120 120),Z1740,Z1740⟩,⟨Z2684,Z7194,Z2684,Z2684⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4451 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z985,(R Z5243 u96 96),Z985,Z985⟩,⟨Z1894,Z6751,Z1894,Z1894⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7442 u116 116),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4756 u76 76) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5471,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2186,Z6863,Z2186,Z2186⟩,⟨Z3519,Z7691,Z3519,Z3519⟩⟩,⟨⟨Z602,(R (R Z4891 u76 76) u120 120),Z602,Z602⟩,⟨Z1406,(R Z5630 u96 96),Z1406,Z1406⟩,⟨(R (R Z2424 u48 48) u63 63),(R Z7014 u116 116),(R (R Z2424 u48 48) u63 63),(R (R Z2424 u48 48) u63 63)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4158 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,(R (R Z5118 u84 84) u96 96),Z875,Z875⟩,⟨Z1761,(R Z6286 u116 116),Z1761,Z1761⟩,⟨(R Z2770 u125 125),Z7241,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z289,Z4554,Z289,Z289⟩,⟨Z1054,(R Z5300 u120 120),Z1054,Z1054⟩,⟨(R u104 Z1954 104),Z6775,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3353,(R Z7499 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z483,(R Z4778 u76 76),Z483,Z483⟩,⟨Z1282,(R Z5517 u96 96),Z1282,Z1282⟩,⟨Z2242,Z6891,Z2242,Z2242⟩,⟨Z3579,Z7755,Z3579,Z3579⟩⟩,⟨⟨Z651,Z4927,Z651,Z651⟩,⟨Z1447,Z5676,Z1447,Z1447⟩,⟨(R u121 Z2542 121),Z7061,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4244 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z915,(R Z5146 u84 84),Z915,Z915⟩,⟨(R Z1814 u103 103),Z6638,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u57 Z2946 57),Z7293,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4682 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,(R Z5348 u96 96),Z1103,Z1103⟩,⟨(R (R u104 (R Z2079 u103 103) 104) u120 120),Z6800,(R (R u104 (R Z2079 u103 103) 104) u120 120),(R (R u104 (R Z2079 u103 103) 104) u120 120)⟩,⟨Z3413,(R Z7550 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z535,(R (R Z4826 u76 76) u96 96),Z535,Z535⟩,⟨Z1336,Z5579,Z1336,Z1336⟩,⟨(R u112 Z2269 112),Z6925,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3647,(R (R Z7830 u111 111) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z690,(R Z4985 u96 96),Z690,Z690⟩,⟨(R u126 Z1546 126),Z5723,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2596,Z7096,Z2596,Z2596⟩,Z3931⟩⟩,⟨⟨⟨Z141,(R Z4318 u96 96),Z141,Z141⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5190 u84 84) u120 120),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u104 Z1845 104),Z6731,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z3032 57),(R Z7351 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4736 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1125,(R Z5412 u120 120),Z1125,Z1125⟩,⟨Z2136,(R Z6827 u116 116),Z2136,Z2136⟩,⟨Z3451,(R Z7610 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z556,(R Z4847 u76 76),Z556,Z556⟩,⟨(R u95 Z1379 95),(R Z5608 u96 96),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R (R Z2342 u111 111) u125 125),Z6964,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3725⟩,⟨⟨(R u7 Z723 7),Z5042,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),(R Z5793 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2668,(R Z7150 u116 116),Z2668,Z2668⟩,(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4102,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R (R Z5085 u84 84) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,Z5958,Z1746,Z1746⟩,⟨Z2719,Z7202,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4462 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z989,Z5249,Z989,Z989⟩,⟨Z1914,Z6756,Z1914,Z1914⟩,⟨Z3317,(R Z7450 u111 111),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4760 u76 76) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),Z5486,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,Z6870,Z2194,Z2194⟩,⟨Z3531,Z7708,Z3531,Z3531⟩⟩,⟨⟨Z625,(R Z4899 u76 76),Z625,Z625⟩,⟨Z1410,(R Z5645 u96 96),Z1410,Z1410⟩,⟨(R u112 (R u104 Z2491 104) 112),Z7040,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4180 u84 84) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z887,(R (R Z5123 u84 84) u96 96),Z887,Z887⟩,⟨Z1765,Z6410,Z1765,Z1765⟩,⟨(R u126 Z2815 126),Z7250,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z295,Z4584,Z295,Z295⟩,⟨(R Z1070 u87 87),(R Z5310 u120 120),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u104 Z1963 104),Z6785,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3372,(R Z7510 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4786 u76 76) u96 96),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1312 u58 58),Z5524,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2250,Z6897,Z2250,Z2250⟩,⟨Z3594,(R (R Z7766 u111 111) u116 116),Z3594,Z3594⟩⟩,⟨⟨Z657,Z4946,Z657,Z657⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5684 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2550 121),Z7069,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4254,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z922,(R Z5159 u84 84),Z922,Z922⟩,⟨Z1818,Z6713,Z1818,Z1818⟩,⟨(R u121 Z2953 121),Z7297,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4699 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1108,(R Z5360 u120 120),Z1108,Z1108⟩,⟨(R u57 Z2093 57),Z6808,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3425,Z7578,Z3425,Z3425⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4830 u76 76) u96 96),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1340,(R Z5588 u96 96),Z1340,Z1340⟩,⟨(R u112 Z2274 112),Z6933,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3661⟩,⟨⟨Z699,Z4997,Z699,Z699⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5748,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R Z2610 u116 116),Z7107,(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨Z163,Z4362,Z163,Z163⟩,⟨Z973,(R Z5205 u120 120),Z973,Z973⟩,⟨(R u104 Z1851 104),Z6735,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u64 Z3088 64),Z7370,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4741 u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1132 7),Z5429,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2160 u58 58),Z6835,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3470,(R Z7628 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z560,(R Z4862 u76 76),Z560,Z560⟩,⟨Z1394,(R (R Z5614 u96 96) u120 120),Z1394,Z1394⟩,⟨(R (R Z2347 u111 111) u125 125),Z6972,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3737⟩,⟨⟨(R u71 Z742 71),Z5049,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z5805,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2672,(R Z7156 u116 116),Z2672,Z2672⟩,(R Z4020 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4040 u76 76) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z769,(R Z5061 u84 84),Z769,Z769⟩,⟨Z1724,Z5826,Z1724,Z1724⟩,⟨Z2677,Z7178,Z2677,Z2677⟩⟩,⟨⟨(R Z189 u76 76),Z4416,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z978,Z5229,Z978,Z978⟩,⟨(R u104 Z1862 104),Z6742,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z3120 u123 123) u128 128),Z7404,(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4747 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1195,(R Z5438 u96 96),Z1195,Z1195⟩,⟨Z2166,(R Z6845 u111 111),Z2166,Z2166⟩,⟨Z3500,Z7645,Z3500,Z3500⟩⟩,⟨⟨Z565,(R Z4871 u76 76),Z565,Z565⟩,⟨Z1399,(R Z5621 u96 96),Z1399,Z1399⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6988,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4124 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R (R Z5102 u84 84) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1754,(R Z6022 u116 116),Z1754,Z1754⟩,⟨(R u119 Z2748 119),Z7220,(R u119 Z2748 119),(R u119 Z2748 119)⟩⟩,⟨⟨Z268,Z4494,Z268,Z268⟩,⟨Z1025,(R Z5274 u120 120),Z1025,Z1025⟩,⟨(R Z1923 u103 103),(R Z6762 u116 116),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z3323,Z7468,Z3323,Z3323⟩⟩,⟨⟨Z456,(R (R Z4766 u76 76) u84 84),Z456,Z456⟩,⟨(R u121 Z1270 121),Z5501,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,Z6884,Z2219,Z2219⟩,⟨Z3566,(R Z7728 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z635,(R Z4911 u84 84),Z635,Z635⟩,⟨Z1424,(R Z5660 u120 120),Z1424,Z1424⟩,⟨Z2507,(R Z7051 u116 116),Z2507,Z2507⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4204 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z908,(R Z5132 u84 84),Z908,Z908⟩,⟨Z1788,Z6538,Z1788,Z1788⟩,⟨(R (R u119 (R (R Z2874 u87 87) u103 103) 119) u120 120),(R Z7269 u111 111),(R (R u119 (R (R Z2874 u87 87) u103 103) 119) u120 120),(R (R u119 (R (R Z2874 u87 87) u103 103) 119) u120 120)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4610 u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,Z5338,Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z6791 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3380,Z7518,Z3380,Z3380⟩⟩,⟨⟨(R Z492 u76 76),(R Z4797 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1317,Z5540,Z1317,Z1317⟩,⟨Z2258,Z6906,Z2258,Z2258⟩,⟨Z3616,(R Z7812 u111 111),Z3616,Z3616⟩⟩,⟨⟨Z680,(R Z4966 u96 96),Z680,Z680⟩,⟨(R u95 Z1487 95),(R Z5699 u120 120),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2576,Z7075,Z2576,Z2576⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4276,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z940,(R Z5170 u84 84),Z940,Z940⟩,⟨Z1827,Z6718,Z1827,Z1827⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7321,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4712 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1115,Z5380,Z1115,Z1115⟩,⟨(R u121 Z2119 121),(R Z6815 u111 111),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3437,Z7590,Z3437,Z3437⟩⟩,⟨⟨Z549,(R (R Z4836 u76 76) u96 96),Z549,Z549⟩,⟨(R u95 Z1368 95),(R Z5594 u96 96),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R Z2292 u76 76),Z6939,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3677⟩,⟨⟨Z704,Z5013,Z704,Z704⟩,⟨Z1659,(R Z5765 u120 120),Z1659,Z1659⟩,⟨(R Z2635 u55 55),Z7130,(R Z2635 u55 55),(R Z2635 u55 55)⟩,(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4060,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u112 Z788 112),(R Z5068 u84 84),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1734,(R Z5854 u120 120),Z1734,Z1734⟩,⟨Z2681,Z7189,Z2681,Z2681⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4432 u96 96),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z982,(R Z5237 u96 96),Z982,Z982⟩,⟨Z1879,Z6748,Z1879,Z1879⟩,⟨(R u126 Z3207 126),(R Z7421 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4752 u76 76) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1205,Z5449,Z1205,Z1205⟩,⟨Z2180,Z6859,Z2180,Z2180⟩,⟨Z3506,(R Z7683 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z571,(R (R Z4880 u76 76) u120 120),Z571,Z571⟩,⟨Z1403,(R Z5627 u96 96),Z1403,Z1403⟩,⟨(R u126 Z2393 126),Z6997,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4140 u84 84) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z859,(R (R Z5115 u84 84) u96 96),Z859,Z859⟩,⟨Z1758,Z6194,Z1758,Z1758⟩,⟨(R u119 Z2758 119),Z7228,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨Z285,Z4506,Z285,Z285⟩,⟨Z1044,Z5283,Z1044,Z1044⟩,⟨(R u104 Z1951 104),Z6771,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3339,Z7491,Z3339,Z3339⟩⟩,⟨⟨Z472,(R Z4774 u76 76),Z472,Z472⟩,⟨(R u121 Z1277 121),(R Z5509 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2238 u111 111) u123 123),Z6888,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z3572,Z7750,Z3572,Z3572⟩⟩,⟨⟨Z647,(R Z4919 u84 84),Z647,Z647⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5669 u120 120),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u121 Z2535 121),Z7056,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4230,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z912 u84 84),(R Z5138 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1794,Z6602,Z1794,Z1794⟩,⟨(R u57 Z2940 57),(R Z7276 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4674,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,(R Z5343 u96 96),Z1088,Z1088⟩,⟨(R u104 Z2069 104),Z6796,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3388,Z7527,Z3388,Z3388⟩⟩,⟨⟨Z515,(R (R Z4813 u76 76) u96 96),Z515,Z515⟩,⟨Z1326,(R Z5563 u120 120),Z1326,Z1326⟩,⟨Z2266,Z6920,Z2266,Z2266⟩,⟨Z3642,(R Z7821 u116 116),Z3642,Z3642⟩⟩,⟨⟨Z685,(R Z4981 u96 96),Z685,Z685⟩,⟨(R u126 Z1536 126),(R Z5714 u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7083,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4302 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5184 u84 84) u120 120),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1834,Z6724,Z1834,Z1834⟩,⟨(R u57 Z3020 57),(R Z7330 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4733 u76 76) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1121,(R Z5405 u120 120),Z1121,Z1121⟩,⟨(R u121 Z2126 121),Z6822,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3445,(R Z7595 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z553,(R Z4843 u76 76),Z553,Z553⟩,⟨(R u95 Z1373 95),(R Z5599 u96 96),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6957 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3712⟩,⟨⟨(R u7 Z714 7),Z5021,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),Z5781,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u119 Z2658 119),(R Z7135 u116 116),(R u119 Z2658 119),(R u119 Z2658 119)⟩,(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4084,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R Z5073 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1741,Z5864,Z1741,Z1741⟩,⟨Z2685,Z7195,Z2685,Z2685⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4454 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z986,(R (R Z5244 u96 96) u120 120),Z986,Z986⟩,⟨Z1897,Z6752,Z1897,Z1897⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7445,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4757 u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),Z5476,(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨Z2187,Z6865,Z2187,Z2187⟩,⟨Z3521,Z7693,Z3521,Z3521⟩⟩,⟨⟨Z609,(R Z4892 u76 76),Z609,Z609⟩,⟨Z1407,(R (R Z5640 u96 96) u120 120),Z1407,Z1407⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z7020 u116 116),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4168 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z877,(R (R Z5119 u84 84) u96 96),Z877,Z877⟩,⟨Z1762,Z6322,Z1762,Z1762⟩,⟨(R u126 Z2803 126),Z7244,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z290,Z4570,Z290,Z290⟩,⟨Z1056,Z5301,Z1056,Z1056⟩,⟨Z1956,Z6780,Z1956,Z1956⟩,⟨Z3355,Z7501,Z3355,Z3355⟩⟩,⟨⟨Z484,(R (R Z4781 u76 76) u120 120),Z484,Z484⟩,⟨Z1288,(R (R Z5518 u96 96) u120 120),Z1288,Z1288⟩,⟨Z2244,Z6893,Z2244,Z2244⟩,⟨Z3589,(R Z7757 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z652,Z4931,Z652,Z652⟩,⟨Z1464,(R Z5677 u120 120),Z1464,Z1464⟩,⟨(R u121 Z2544 121),Z7064,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4245,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z916 u84 84),(R Z5151 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1815,(R Z6646 u116 116),Z1815,Z1815⟩,⟨(R u57 Z2947 57),Z7294,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4684 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,(R (R Z5349 u96 96) u120 120),Z1105,Z1105⟩,⟨Z2083,Z6802,Z2083,Z2083⟩,⟨Z3415,(R Z7562 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z538,(R (R Z4827 u76 76) u96 96),Z538,Z538⟩,⟨Z1337,Z5582,Z1337,Z1337⟩,⟨Z2270,Z6926,Z2270,Z2270⟩,⟨Z3649,(R Z7838 u116 116),Z3649,Z3649⟩⟩,⟨⟨Z692,(R Z4987 u96 96),Z692,Z692⟩,⟨(R Z1547 u96 96),Z5730,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2605,Z7097,Z2605,Z2605⟩,Z3939⟩⟩,⟨⟨⟨Z160,Z4322,Z160,Z160⟩,⟨(R Z969 u87 87),(R Z5195 u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1846,Z6732,Z1846,Z1846⟩,⟨(R u57 Z3033 57),Z7355,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4738 u76 76) u96 96),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1126,Z5413,Z1126,Z1126⟩,⟨Z2151,Z6829,Z2151,Z2151⟩,⟨Z3454,Z7614,Z3454,Z3454⟩⟩,⟨⟨Z557,(R Z4849 u76 76),Z557,Z557⟩,⟨Z1381,(R Z5609 u96 96),Z1381,Z1381⟩,⟨(R (R Z2344 u111 111) u125 125),Z6967,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3729⟩,⟨⟨(R u71 Z733 71),(R Z5044 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),Z5794,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2669,Z7152,Z2669,Z2669⟩,(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4110 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R Z5086 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1749,Z5962,Z1749,Z1749⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z7203,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4464 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z990,(R Z5255 u120 120),Z990,Z990⟩,⟨(R Z1919 u103 103),Z6757,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z3318,(R Z7451 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z436,(R (R Z4762 u76 76) u84 84),Z436,Z436⟩,⟨(R u57 Z1242 57),Z5494,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,(R Z6871 u111 111),Z2196,Z2196⟩,⟨Z3534,(R Z7710 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z628,(R (R Z4901 u76 76) u120 120),Z628,Z628⟩,⟨Z1411,(R (R Z5647 u96 96) u120 120),Z1411,Z1411⟩,⟨(R u112 Z2493 112),Z7042,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4182 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z895,(R (R (R Z5124 u84 84) u96 96) u120 120),Z895,Z895⟩,⟨Z1767,Z6422,Z1767,Z1767⟩,⟨(R u126 Z2816 126),Z7253,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z296,Z4590,Z296,Z296⟩,⟨(R Z1072 u87 87),(R Z5314 u96 96),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u104 Z1965 104),Z6786,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3373,Z7512,Z3373,Z3373⟩⟩,⟨⟨(R Z488 u76 76),(R Z4787 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5527,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2251,(R Z6898 u111 111),Z2251,Z2251⟩,⟨Z3595,Z7799,Z3595,Z3595⟩⟩,⟨⟨Z663,(R Z4949 u120 120),Z663,Z663⟩,⟨(R u95 Z1475 95),Z5685,(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u121 Z2551 121),Z7070,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4262 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z926,(R (R Z5162 u84 84) u120 120),Z926,Z926⟩,⟨Z1820,Z6714,Z1820,Z1820⟩,⟨(R u121 Z2961 121),Z7299,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4700 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1109,Z5363,Z1109,Z1109⟩,⟨(R u57 Z2095 57),Z6810,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3427,Z7581,Z3427,Z3427⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4832 u76 76) u96 96),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1341,(R Z5589 u96 96),Z1341,Z1341⟩,⟨Z2276,Z6934,Z2276,Z2276⟩,Z3663⟩,⟨⟨Z700,(R Z4999 u120 120),Z700,Z700⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5750 u120 120),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2611,Z7120,Z2611,Z2611⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨Z164,Z4364,Z164,Z164⟩,⟨Z974,Z5206,Z974,Z974⟩,⟨Z1853,Z6737,Z1853,Z1853⟩,⟨(R u64 Z3089 64),(R Z7375 u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4742 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),(R Z5431 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6837 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3471,Z7633,Z3471,Z3471⟩⟩,⟨⟨Z561,(R Z4863 u76 76),Z561,Z561⟩,⟨Z1395,(R Z5615 u96 96),Z1395,Z1395⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6976,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3738⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z5052,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u65 Z1704 65),(R Z5808 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2673,(R Z7161 u116 116),Z2673,Z2673⟩,(R Z4026 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4042 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z770,(R Z5063 u84 84),Z770,Z770⟩,⟨Z1726,Z5830,Z1726,Z1726⟩,⟨Z2678,Z7181,Z2678,Z2678⟩⟩,⟨⟨(R Z190 u84 84),(R Z4422 u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z979,Z5233,Z979,Z979⟩,⟨(R Z1868 u116 116),Z6744,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u126 Z3204 126),Z7412,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4748 u76 76) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1197,(R Z5439 u96 96),Z1197,Z1197⟩,⟨Z2171,(R Z6846 u116 116),Z2171,Z2171⟩,⟨Z3501,Z7648,Z3501,Z3501⟩⟩,⟨⟨Z566,(R Z4872 u76 76),Z566,Z566⟩,⟨Z1400,(R (R Z5622 u96 96) u120 120),Z1400,Z1400⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z6990 u116 116),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4128 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R Z5109 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1755,Z6030,Z1755,Z1755⟩,⟨(R u119 Z2749 119),Z7223,(R u119 Z2749 119),(R u119 Z2749 119)⟩⟩,⟨⟨Z269,Z4496,Z269,Z269⟩,⟨Z1030,Z5275,Z1030,Z1030⟩,⟨Z1924,Z6764,Z1924,Z1924⟩,⟨Z3326,(R Z7472 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z459,(R Z4768 u76 76),Z459,Z459⟩,⟨(R u121 Z1271 121),(R Z5503 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2224,Z6885,Z2224,Z2224⟩,⟨Z3568,Z7741,Z3568,Z3568⟩⟩,⟨⟨Z641,(R Z4915 u84 84),Z641,Z641⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5661,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u57 Z2509 57),Z7053,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4206,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,(R Z5133 u84 84),Z909,Z909⟩,⟨Z1789,Z6542,Z1789,Z1789⟩,⟨(R u64 Z2896 64),(R Z7270 u116 116),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4614,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,(R Z5340 u96 96),Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z6793,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3382,(R Z7520 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z493,(R Z4801 u76 76),Z493,Z493⟩,⟨Z1319,(R Z5548 u120 120),Z1319,Z1319⟩,⟨Z2262,Z6907,Z2262,Z2262⟩,⟨Z3620,(R Z7813 u116 116),Z3620,Z3620⟩⟩,⟨⟨Z681,(R Z4976 u120 120),Z681,Z681⟩,⟨(R Z1498 u125 125),Z5700,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7076,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4278,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,(R Z5178 u84 84),Z942,Z942⟩,⟨Z1828,Z6719,Z1828,Z1828⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7322,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4716,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1116,(R Z5394 u120 120),Z1116,Z1116⟩,⟨(R u121 Z2121 121),(R Z6816 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3439,Z7591,Z3439,Z3439⟩⟩,⟨⟨Z550,(R Z4838 u76 76),Z550,Z550⟩,⟨Z1369,(R (R Z5595 u96 96) u120 120),Z1369,Z1369⟩,⟨Z2295,Z6940,Z2295,Z2295⟩,Z3707⟩,⟨⟨Z705,Z5015,Z705,Z705⟩,⟨(R u1 Z1663 1),Z5766,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u119 Z2651 119),Z7131,(R u119 Z2651 119),(R u119 Z2651 119)⟩,(R Z3988 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4072 u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u112 Z799 112),(R Z5069 u84 84),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1735,Z5855,Z1735,Z1735⟩,⟨Z2682,Z7191,Z2682,Z2682⟩⟩,⟨⟨Z194,(R Z4434 u96 96),Z194,Z194⟩,⟨Z983,(R Z5238 u96 96),Z983,Z983⟩,⟨Z1885,Z6749,Z1885,Z1885⟩,⟨(R u126 Z3208 126),Z7427,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4753 u76 76) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R Z5451 u120 120),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨Z2183,(R Z6860 u111 111),Z2183,Z2183⟩,⟨Z3512,Z7689,Z3512,Z3512⟩⟩,⟨⟨Z572,(R Z4881 u76 76),Z572,Z572⟩,⟨Z1404,(R Z5628 u96 96),Z1404,Z1404⟩,⟨(R u126 Z2394 126),(R Z6999 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4142 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,(R (R Z5116 u84 84) u96 96),Z864,Z864⟩,⟨Z1759,Z6202,Z1759,Z1759⟩,⟨(R u119 Z2761 119),(R Z7236 u116 116),(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨Z287,Z4518,Z287,Z287⟩,⟨Z1046,(R Z5289 u120 120),Z1046,Z1046⟩,⟨(R u104 Z1952 104),Z6772,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z3351,Z7494,Z3351,Z3351⟩⟩,⟨⟨Z473,(R Z4775 u76 76),Z473,Z473⟩,⟨(R u121 Z1279 121),(R Z5511 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2240 u111 111) u123 123),Z6889,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3574,(R Z7751 u111 111),Z3574,Z3574⟩⟩,⟨⟨Z649,Z4921,Z649,Z649⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5670,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u121 Z2538 121),Z7058,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4232,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z913 u84 84),(R Z5142 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1799,Z6614,Z1799,Z1799⟩,⟨(R u57 Z2941 57),(R Z7288 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4676,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5344 u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u112 (R u104 Z2071 104) 112),Z6798,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨Z3390,(R Z7529 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z518,(R (R Z4823 u76 76) u120 120),Z518,Z518⟩,⟨Z1328,Z5564,Z1328,Z1328⟩,⟨(R Z2267 u48 48),Z6922,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3644,(R Z7827 u111 111),Z3644,Z3644⟩⟩,⟨⟨Z686,(R Z4982 u96 96),Z686,Z686⟩,⟨(R u126 Z1544 126),Z5715,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7084,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4306,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5185 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1838,Z6725,Z1838,Z1838⟩,⟨(R u57 Z3021 57),Z7332,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4734 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1123,Z5406,Z1123,Z1123⟩,⟨(R u121 Z2128 121),Z6823,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3446,Z7605,Z3446,Z3446⟩⟩,⟨⟨Z554,(R Z4845 u76 76),Z554,Z554⟩,⟨Z1375,(R (R Z5605 u96 96) u120 120),Z1375,Z1375⟩,⟨Z2330,Z6960,Z2330,Z2330⟩,Z3713⟩,⟨⟨(R u7 Z716 7),(R Z5033 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z5784,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2663 u116 116) u123 123),Z7145,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4086,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R (R Z5075 u84 84) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,(R Z5866 u120 120),Z1743,Z1743⟩,⟨Z2686,Z7198,Z2686,Z2686⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4458 u96 96) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z987,(R Z5245 u96 96),Z987,Z987⟩,⟨Z1903,Z6753,Z1903,Z1903⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7446,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4758 u76 76) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R Z1233 u84 84) u87 87) u96 96) u120 120),Z5479,(R (R (R (R Z1233 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1233 u84 84) u87 87) u96 96) u120 120)⟩,⟨Z2188,(R Z6866 u111 111),Z2188,Z2188⟩,⟨Z3524,(R Z7695 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z620,(R (R Z4895 u76 76) u120 120),Z620,Z620⟩,⟨Z1408,(R Z5641 u96 96),Z1408,Z1408⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z7032 u116 116),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4172 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z879,(R (R Z5121 u84 84) u96 96),Z879,Z879⟩,⟨Z1763,Z6362,Z1763,Z1763⟩,⟨(R u126 Z2806 126),(R Z7246 u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z293,(R Z4578 u120 120),Z293,Z293⟩,⟨Z1058,Z5305,Z1058,Z1058⟩,⟨Z1957,Z6782,Z1957,Z1957⟩,⟨Z3357,Z7502,Z3357,Z3357⟩⟩,⟨⟨Z485,(R Z4782 u76 76),Z485,Z485⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5519 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2245,Z6894,Z2245,Z2245⟩,⟨Z3591,(R Z7763 u111 111),Z3591,Z3591⟩⟩,⟨⟨Z653,Z4935,Z653,Z653⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5681,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u121 Z2547 121),(R Z7066 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4246,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,(R (R Z5154 u84 84) u120 120),Z917,Z917⟩,⟨(R Z1816 u103 103),(R Z6666 u116 116),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7295,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),Z4686,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1106,(R Z5350 u96 96),Z1106,Z1106⟩,⟨(R u57 Z2086 57),(R Z6804 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3422,Z7567,Z3422,Z3422⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4828 u76 76) u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1338,(R Z5584 u120 120),Z1338,Z1338⟩,⟨Z2271,Z6928,Z2271,Z2271⟩,⟨Z3651,(R (R Z7849 u111 111) u116 116),Z3651,Z3651⟩⟩,⟨⟨Z693,(R (R Z4988 u96 96) u120 120),Z693,Z693⟩,⟨(R u95 Z1591 95),Z5741,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R Z2607 u116 116),Z7100,(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R Z3963 u120 120)⟩⟩,⟨⟨⟨Z161,Z4352,Z161,Z161⟩,⟨Z971,Z5198,Z971,Z971⟩,⟨Z1848,Z6733,Z1848,Z1848⟩,⟨(R u57 Z3034 57),(R Z7359 u111 111),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4739 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1127,(R Z5415 u120 120),Z1127,Z1127⟩,⟨(R (R Z2157 u46 46) u58 58),Z6832,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3458,(R Z7615 u111 111),Z3458,Z3458⟩⟩,⟨⟨Z558,(R Z4857 u76 76),Z558,Z558⟩,⟨(R u95 Z1384 95),(R Z5611 u96 96),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z6969 u116 116),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3732⟩,⟨⟨(R u71 Z736 71),Z5045,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),Z5802,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2670,Z7154,Z2670,Z2670⟩,(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4112 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R (R Z5089 u84 84) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1750,Z5990,Z1750,Z1750⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z7204,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4478,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z992,(R Z5265 u120 120),Z992,Z992⟩,⟨(R Z1920 u103 103),Z6758,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z3319,Z7461,Z3319,Z3319⟩⟩,⟨⟨Z440,(R (R Z4763 u76 76) u84 84),Z440,Z440⟩,⟨(R u57 Z1248 57),(R Z5496 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,(R Z6878 u111 111),Z2198,Z2198⟩,⟨Z3550,Z7714,Z3550,Z3550⟩⟩,⟨⟨Z629,(R Z4904 u84 84),Z629,Z629⟩,⟨Z1412,(R Z5648 u96 96),Z1412,Z1412⟩,⟨(R u112 (R u104 Z2495 104) 112),Z7043,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4184 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z897,(R (R Z5125 u84 84) u96 96),Z897,Z897⟩,⟨Z1770,Z6494,Z1770,Z1770⟩,⟨(R u126 Z2818 126),(R Z7254 u111 111),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z297,Z4598,Z297,Z297⟩,⟨(R Z1073 u87 87),Z5321,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u104 Z1966 104),Z6787,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3375,Z7514,Z3375,Z3375⟩⟩,⟨⟨(R Z489 u76 76),(R Z4790 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5529 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2252,(R Z6899 u116 116),Z2252,Z2252⟩,⟨Z3596,(R Z7800 u111 111),Z3596,Z3596⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4950,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u95 Z1476 95),Z5693,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨Z2556,Z7071,Z2556,Z2556⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4264 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z928,(R Z5163 u84 84),Z928,Z928⟩,⟨Z1821,Z6715,Z1821,Z1821⟩,⟨(R u121 Z2962 121),Z7300,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),Z4702,(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨Z1110,Z5371,Z1110,Z1110⟩,⟨(R u121 Z2112 121),Z6811,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3428,Z7584,Z3428,Z3428⟩⟩,⟨⟨Z545,(R (R Z4833 u76 76) u96 96),Z545,Z545⟩,⟨(R Z1363 u31 31),(R Z5590 u96 96),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u112 Z2279 112),Z6935,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3666⟩,⟨⟨Z701,Z5000,Z701,Z701⟩,⟨(R (R u95 (R Z1600 u87 87) 95) u96 96),Z5756,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R u95 (R Z1600 u87 87) 95) u96 96)⟩,⟨(R Z2612 u116 116),Z7121,(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨Z165,Z4400,Z165,Z165⟩,⟨Z975,Z5216,Z975,Z975⟩,⟨(R u104 Z1855 104),Z6738,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z3095 u58 58),Z7377,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4743 u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u7 Z1141 7),(R Z5432 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6840,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3472,Z7639,Z3472,Z3472⟩⟩,⟨⟨Z562,(R (R Z4865 u76 76) u120 120),Z562,Z562⟩,⟨Z1396,(R Z5617 u96 96),Z1396,Z1396⟩,⟨(R u126 Z2380 126),Z6978,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3739⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z5054 u120 120),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1712,Z5809,Z1712,Z1712⟩,⟨Z2674,(R Z7168 u116 116),Z2674,Z2674⟩,(R Z4030 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4052 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z780 u48 48),(R Z5064 u84 84),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1729,Z5833,Z1729,Z1729⟩,⟨Z2679,Z7182,Z2679,Z2679⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4424 u96 96),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z980,(R Z5235 u96 96),Z980,Z980⟩,⟨Z1871,(R Z6745 u111 111),Z1871,Z1871⟩,⟨(R u126 Z3205 126),Z7413,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4749 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1200,(R (R Z5440 u96 96) u120 120),Z1200,Z1200⟩,⟨Z2173,Z6856,Z2173,Z2173⟩,⟨Z3503,(R Z7650 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z569,(R (R Z4873 u76 76) u120 120),Z569,Z569⟩,⟨Z1401,(R Z5623 u96 96),Z1401,Z1401⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6993,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4136 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z854 65),(R (R Z5112 u84 84) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1756,Z6074,Z1756,Z1756⟩,⟨Z2755,(R Z7225 u116 116),Z2755,Z2755⟩⟩,⟨⟨Z270,(R Z4502 u120 120),Z270,Z270⟩,⟨Z1032,Z5279,Z1032,Z1032⟩,⟨Z1931,Z6766,Z1931,Z1931⟩,⟨Z3335,(R Z7484 u116 116),Z3335,Z3335⟩⟩,⟨⟨Z461,(R (R Z4771 u76 76) u96 96),Z461,Z461⟩,⟨(R u121 Z1274 121),Z5504,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2230,Z6886,Z2230,Z2230⟩,⟨Z3569,(R Z7746 u116 116),Z3569,Z3569⟩⟩,⟨⟨Z644,(R Z4917 u84 84),Z644,Z644⟩,⟨(R (R Z1442 u84 84) u96 96),Z5664,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u57 Z2512 57),Z7054,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4214,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z910,(R (R Z5135 u84 84) u120 120),Z910,Z910⟩,⟨Z1790,Z6554,Z1790,Z1790⟩,⟨(R (R (R Z2901 u40 40) u54 54) u55 55),Z7274,(R (R (R Z2901 u40 40) u54 54) u55 55),(R (R (R Z2901 u40 40) u54 54) u55 55)⟩⟩,⟨⟨(R u7 Z308 7),Z4616,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1079,(R Z5341 u96 96),Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z6794,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3385,Z7523,Z3385,Z3385⟩⟩,⟨⟨Z503,(R Z4804 u76 76),Z503,Z503⟩,⟨Z1322,Z5549,Z1322,Z1322⟩,⟨(R Z2263 u48 48),(R Z6915 u116 116),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3633,(R (R Z7815 u111 111) u116 116),Z3633,Z3633⟩⟩,⟨⟨Z683,Z4977,Z683,Z683⟩,⟨(R u126 Z1533 126),(R Z5702 u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7078,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4292,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,(R (R Z5180 u84 84) u120 120),Z943,Z943⟩,⟨Z1832,Z6720,Z1832,Z1832⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7325,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4722 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1118,Z5395,Z1118,Z1118⟩,⟨(R u121 Z2123 121),Z6818,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3441,Z7593,Z3441,Z3441⟩⟩,⟨⟨Z551,(R Z4839 u76 76),Z551,Z551⟩,⟨Z1370,(R Z5596 u96 96),Z1370,Z1370⟩,⟨Z2310,Z6942,Z2310,Z2310⟩,Z3708⟩,⟨⟨(R u7 Z707 7),(R Z5018 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),(R Z5776 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u119 Z2652 119),Z7133,(R u119 Z2652 119),(R u119 Z2652 119)⟩,(R (R Z3998 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4076,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R (R Z5070 u84 84) u120 120),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1736,Z5858,Z1736,Z1736⟩,⟨Z2683,Z7192,Z2683,Z2683⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4436 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z984,(R Z5241 u96 96),Z984,Z984⟩,⟨Z1893,Z6750,Z1893,Z1893⟩,⟨(R u126 Z3209 126),Z7437,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4755 u76 76) u84 84) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120),Z5462,(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120)⟩,⟨Z2185,(R Z6861 u116 116),Z2185,Z2185⟩,⟨Z3517,Z7690,Z3517,Z3517⟩⟩,⟨⟨Z599,(R Z4889 u76 76),Z599,Z599⟩,⟨Z1405,(R (R Z5629 u96 96) u120 120),Z1405,Z1405⟩,⟨(R Z2423 u48 48),Z7009,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4154 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z866,(R (R Z5117 u84 84) u96 96),Z866,Z866⟩,⟨Z1760,Z6266,Z1760,Z1760⟩,⟨Z2764,Z7238,Z2764,Z2764⟩⟩,⟨⟨Z288,Z4548,Z288,Z288⟩,⟨Z1049,Z5290,Z1049,Z1049⟩,⟨(R u104 Z1953 104),Z6773,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z3352,Z7497,Z3352,Z3352⟩⟩,⟨⟨Z476,(R Z4776 u76 76),Z476,Z476⟩,⟨(R u121 Z1280 121),(R Z5512 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2241 u111 111) u123 123),Z6890,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3575,(R Z7752 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z650,Z4926,Z650,Z650⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5672,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u121 Z2541 121),Z7060,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4242 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z914 u84 84),(R (R Z5145 u84 84) u120 120),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1813 u103 103),(R Z6622 u116 116),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u57 Z2945 57),(R (R Z7290 u111 111) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4680,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5346 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u112 (R u104 Z2074 104) 112),Z6799,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨Z3412,(R Z7549 u111 111),Z3412,Z3412⟩⟩,⟨⟨Z519,(R Z4824 u76 76),Z519,Z519⟩,⟨Z1331,Z5575,Z1331,Z1331⟩,⟨(R Z2268 u48 48),Z6924,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3645,(R Z7828 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z689,(R Z4983 u96 96),Z689,Z689⟩,⟨(R u126 Z1545 126),(R Z5722 u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2592,Z7085,Z2592,Z2592⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4308,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z967 u84 84),(R Z5188 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1844 u40 40),(R Z6729 u116 116),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u57 Z3022 57),Z7336,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4735 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1124,(R Z5409 u120 120),Z1124,Z1124⟩,⟨Z2131,(R Z6826 u111 111),Z2131,Z2131⟩,⟨Z3449,(R Z7609 u111 111),Z3449,Z3449⟩⟩,⟨⟨Z555,(R (R Z4846 u76 76) u120 120),Z555,Z555⟩,⟨(R u95 Z1378 95),(R Z5606 u96 96),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2339,Z6961,Z2339,Z2339⟩,Z3715⟩,⟨⟨(R u7 Z720 7),Z5034,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R Z5786 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2667,Z7148,Z2667,Z2667⟩,(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4088,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R Z5082 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,(R Z5869 u120 120),Z1744,Z1744⟩,⟨Z2690,(R Z7200 u116 116),Z2690,Z2690⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4460 u96 96) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z988,Z5248,Z988,Z988⟩,⟨Z1905,Z6754,Z1905,Z1905⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7449,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4759 u76 76) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R Z5485 u120 120),Z1235,Z1235⟩,⟨Z2189,(R Z6867 u116 116),Z2189,Z2189⟩,⟨Z3530,Z7705,Z3530,Z3530⟩⟩,⟨⟨Z621,(R Z4896 u76 76),Z621,Z621⟩,⟨Z1409,(R (R Z5644 u96 96) u120 120),Z1409,Z1409⟩,⟨(R Z2427 u63 63),Z7038,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3783⟩⟩,⟨⟨⟨Z35,(R Z4176 u84 84),Z35,Z35⟩,⟨Z882,(R (R Z5122 u84 84) u96 96),Z882,Z882⟩,⟨Z1764,Z6374,Z1764,Z1764⟩,⟨(R u126 Z2807 126),Z7249,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z294,(R Z4580 u120 120),Z294,Z294⟩,⟨Z1067,Z5308,Z1067,Z1067⟩,⟨(R u104 Z1962 104),Z6783,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3359,Z7508,Z3359,Z3359⟩⟩,⟨⟨Z486,(R Z4784 u76 76),Z486,Z486⟩,⟨(R (R Z1311 u30 30) u58 58),Z5523,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2246,Z6895,Z2246,Z2246⟩,⟨Z3593,(R Z7764 u116 116),Z3593,Z3593⟩⟩,⟨⟨Z654,(R Z4939 u96 96),Z654,Z654⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5682,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u121 Z2548 121),Z7068,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4248,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z919,(R Z5155 u84 84),Z919,Z919⟩,⟨(R Z1817 u103 103),(R (R Z6702 u111 111) u116 116),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z2952 121),Z7296,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4688,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1107,Z5358,Z1107,Z1107⟩,⟨(R u57 Z2089 57),Z6807,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3424,Z7568,Z3424,Z3424⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4829 u76 76) u96 96),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1339,(R Z5587 u96 96),Z1339,Z1339⟩,⟨(R u112 Z2273 112),Z6932,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3653⟩,⟨⟨Z695,(R Z4989 u96 96),Z695,Z695⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5745,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R Z2608 u116 116),(R Z7105 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3967⟩⟩,⟨⟨⟨Z162,(R Z4358 u120 120),Z162,Z162⟩,⟨Z972,Z5202,Z972,Z972⟩,⟨(R u104 Z1849 104),Z6734,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z3071,(R Z7360 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z366 71),(R Z4740 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1128,(R Z5428 u120 120),Z1128,Z1128⟩,⟨(R (R Z2159 u46 46) u58 58),Z6833,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3469,(R Z7616 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z559,(R Z4859 u76 76),Z559,Z559⟩,⟨(R Z1391 u123 123),(R Z5613 u96 96),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2346 u125 125),Z6971,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3733⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z5048 u120 120),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u65 Z1701 65),(R Z5804 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2671,(R Z7155 u111 111),Z2671,Z2671⟩,(R Z4016 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4114,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R (R Z5099 u84 84) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1752,Z6002,Z1752,Z1752⟩,⟨(R (R Z2744 u54 54) u61 61),Z7216,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z247,Z4480,Z247,Z247⟩,⟨Z996,Z5266,Z996,Z996⟩,⟨(R Z1921 u103 103),Z6760,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨Z3321,(R Z7465 u111 111),Z3321,Z3321⟩⟩,⟨⟨Z452,(R (R Z4764 u76 76) u84 84),Z452,Z452⟩,⟨(R u121 Z1265 121),Z5497,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2207,(R Z6879 u116 116),Z2207,Z2207⟩,⟨Z3563,(R Z7716 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z631,(R Z4906 u84 84),Z631,Z631⟩,⟨Z1413,(R (R Z5650 u96 96) u120 120),Z1413,Z1413⟩,⟨(R u112 (R u104 Z2498 104) 112),Z7046,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4192,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z899,(R Z5127 u84 84),Z899,Z899⟩,⟨Z1773,Z6502,Z1773,Z1773⟩,⟨(R Z2821 u120 120),(R Z7255 u116 116),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z298,Z4602,Z298,Z298⟩,⟨Z1074,(R Z5324 u120 120),Z1074,Z1074⟩,⟨Z1969,Z6789,Z1969,Z1969⟩,⟨Z3376,Z7515,Z3376,Z3376⟩⟩,⟨⟨(R Z490 u76 76),(R Z4793 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1315,Z5530,Z1315,Z1315⟩,⟨Z2256,Z6903,Z2256,Z2256⟩,⟨Z3613,(R Z7801 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4953 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1481,(R Z5695 u120 120),Z1481,Z1481⟩,⟨Z2560,Z7072,Z2560,Z2560⟩,Z3861⟩⟩,⟨⟨⟨Z88,Z4266,Z88,Z88⟩,⟨Z935,(R Z5166 u84 84),Z935,Z935⟩,⟨Z1822,Z6716,Z1822,Z1822⟩,⟨(R u121 Z2963 121),Z7303,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z334,Z4704,Z334,Z334⟩,⟨Z1113,Z5376,Z1113,Z1113⟩,⟨(R u121 Z2115 121),Z6812,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3430,(R Z7586 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z547,(R (R Z4834 u76 76) u96 96),Z547,Z547⟩,⟨(R Z1364 u31 31),(R Z5592 u96 96),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u112 Z2280 112),Z6936,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3670⟩,⟨⟨Z702,Z5002,Z702,Z702⟩,⟨Z1623,(R Z5758 u120 120),Z1623,Z1623⟩,⟨Z2613,(R Z7126 u116 116),Z2613,Z2613⟩,(R (R Z3980 u76 76) u84 84)⟩⟩,⟨⟨⟨Z166,Z4408,Z166,Z166⟩,⟨Z976,(R Z5219 u120 120),Z976,Z976⟩,⟨(R u104 Z1857 104),Z6740,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),(R Z7386 u116 116),(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4745 u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1182,(R Z5434 u96 96),Z1182,Z1182⟩,⟨Z2163,Z6841,Z2163,Z2163⟩,⟨Z3489,(R Z7641 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z563,(R Z4866 u76 76),Z563,Z563⟩,⟨Z1397,(R Z5619 u96 96),Z1397,Z1397⟩,⟨(R u126 Z2382 126),(R Z6980 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3750⟩,⟨⟨Z758,(R Z5058 u84 84),Z758,Z758⟩,⟨Z1714,(R Z5814 u120 120),Z1714,Z1714⟩,⟨Z2675,(R (R Z7170 u111 111) u116 116),Z2675,Z2675⟩,(R Z4032 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33089 ok33089)
