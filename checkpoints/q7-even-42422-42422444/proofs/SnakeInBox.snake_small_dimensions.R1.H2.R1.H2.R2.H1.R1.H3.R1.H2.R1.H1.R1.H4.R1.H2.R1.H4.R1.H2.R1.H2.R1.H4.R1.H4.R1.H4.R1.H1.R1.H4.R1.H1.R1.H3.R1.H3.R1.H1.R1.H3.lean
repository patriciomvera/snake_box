import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s30689 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10201530375) (lf 57349) (lf 57349)) (node (lf 12148056227) (lf 98964100399156) (lf 12148056227) (lf 12148056227)) (node (lf 116561924366468) (lf 7305586267904576503816) (lf 116561924366468) (lf 116561924366468)) (node (lf 131407344681134) (lf 792723700276658212) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 9731907717) (lf 112159515148364) (lf 9731907717) (lf 9731907717)) (node (lf 103915728511117) (lf 954868679756546112) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132676) (lf 6493929530858903093260) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3227907) (lf 936849883469054008) (lf 3227907) (lf 3227907))) (node (node (lf 12013707411) (lf 105563317796928) (lf 12013707411) (lf 12013707411)) (node (lf 103915996995733) (lf 8265105231896812109908) (lf 103915996995733) (lf 103915996995733)) (node (lf 1098999269653364932) (lf 7010456383720266088468) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3211569)) (node (node (lf 10537361555) (lf 819749698637578284) (lf 10537361555) (lf 10537361555)) (node (lf 864795044384964764) (lf 1103490770423824406) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101321423) (lf 882787996242837526) (lf 15101321423) (lf 15101321423)) (lf 3227993))) (node (node (node (lf 1204357) (lf 1008900883591462956) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 864791190724673590) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117661570228358) (lf 7231871349203642138632) (lf 117661570228358) (lf 117661570228358)) (node (lf 1666396739890462770) (lf 7453313359374526644262) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 9887797112474035109892) (lf 123154362826848) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 7449468971) (lf 963875881427320896) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 882782497342226444) (lf 7449862223) (lf 7449862223)) (node (lf 3326221) (lf 999910174259609674) (lf 3326221) (lf 3326221))) (node (node (lf 99516071190675) (lf 116558434123860) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957927) (lf 117656200708182) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068439) (lf 7231871355800711905300) (lf 135804653068439) (lf 135804653068439)) (lf 3440955)) (node (node (lf 990878240020267148) (lf 954857687056285740) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864796144030826654) (lf 1103489671985922086) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709958095056) (lf 6493992588950267789338) (lf 123709958095056) (lf 123709958095056)) (lf 3408231))) (node (node (node (lf 1409359877) (lf 100063611633675) (lf 1409359877) (lf 1409359877)) (node (lf 1515697) (lf 963870384271835190) (lf 1515697) (lf 1515697)) (node (lf 58829174317131) (lf 855758701897170952) (lf 58829174317131) (lf 58829174317131)) (node (lf 8121147479) (lf 7305703380186586021930) (lf 8121147479) (lf 8121147479))) (node (node (lf 385055) (lf 128650914381835) (lf 385055) (lf 385055)) (node (lf 167129056133164) (lf 1008922871206674504) (lf 167129056133164) (lf 167129056133164)) (node (lf 1513262256791076940) (lf 7674611223571009454092) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 3162395)) (node (node (lf 7822230220957683957892) (lf 7527091322972686172188) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076626847213796245654) (lf 128650914381926) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865737) (lf 882786896731209748) (lf 66526426865737) (lf 66526426865737)) (lf 3227975)) (node (node (lf 12819095707) (lf 819754095073476660) (lf 12819095707) (lf 12819095707)) (node (lf 106115624272048) (lf 1103490773510832196) (lf 106115624272048) (lf 106115624272048)) (node (lf 61029808136231) (lf 7453376403172240179226) (lf 61029808136231) (lf 61029808136231)) (lf 3375481))) (node (node (node (lf 13221666949) (lf 105562176995392) (lf 13221666949) (lf 13221666949)) (node (lf 1053936882281627786) (lf 8053653562) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535388921869) (lf 666609712812425228) (lf 44535388921869) (lf 44535388921869)) (node (lf 1810621) (lf 7305793455477668479024) (lf 1810621) (lf 1810621))) (node (node (lf 1695903) (lf 98966247637044) (lf 1695903) (lf 1695903)) (node (lf 3691421747) (lf 8456552520) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 8781532961585907662860) (lf 14295916739) (lf 14295916739)) (lf 3211559)) (node (node (lf 7896026202252887867526) (lf 954848891365916700) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 1103512759717183496) (lf 12416639129) (lf 12416639129)) (node (lf 1843421) (lf 6493992586751244533782) (lf 1843421) (lf 1843421)) (lf 3539277)) (node (node (lf 11208532131) (lf 1008905279020531764) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 6272523563778688778248) (lf 1613893) (lf 1613893)) (node (lf 1071986469458493610) (lf 891820483057057824) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 117656804573195)))) (node (node (node (node (lf 548869) (lf 10201653374) (lf 548869) (lf 548869)) (node (lf 12148056197) (lf 98964503199796) (lf 12148056197) (lf 12148056197)) (node (lf 56630151028807) (lf 6272586614173472079880) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040730801) (lf 882795692824231972) (lf 16040730801) (lf 16040730801))) (node (node (lf 1138699) (lf 116554944118795) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486564) (lf 105561169920064) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854107422429315212) (lf 6125012663782550487052) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3350935) (lf 8781532989073698357310) (lf 3350935) (lf 3350935))) (node (node (lf 14161207443) (lf 123155503644744) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 963886876946251860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653250196) (lf 765693303332274196) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3375413)) (node (node (lf 18143888236565) (lf 7896071249239915102252) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356211759) (lf 134703328296992) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967038111) (lf 8191246163922941165590) (lf 14967038111) (lf 14967038111)) (lf 3211615))) (node (node (node (lf 1204359) (lf 94566053412875) (lf 1204359) (lf 1204359)) (node (lf 1368229) (lf 954863182198407222) (lf 1368229) (lf 1368229)) (node (lf 40136939708425) (lf 7453250292487068925960) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007219) (lf 8781478932684030279718) (lf 2007219) (lf 2007219))) (node (node (lf 112711552868493) (lf 123154362990688) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702699) (lf 1008911878103760960) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 7231862344203410636812) (lf 16040730831) (lf 16040730831)) (lf 3260687)) (node (node (lf 99516339658901) (lf 123155503841376) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107859607) (lf 117656200872022) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951382) (lf 6494019607249497178132) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3244351)) (node (node (lf 1302559) (lf 1008900882584829996) (lf 1302559) (lf 1302559)) (node (lf 35738356228129) (lf 1103489672657010736) (lf 35738356228129) (lf 35738356228129)) (node (lf 6913040483) (lf 6494019610548032061466) (lf 6913040483) (lf 6913040483)) (lf 3441003))) (node (node (node (lf 2483134469) (lf 8053538827) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 100064014663734) (lf 1400875) (lf 1400875)) (node (lf 12175328513094792527882) (lf 8191237149027105013768) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8523800631) (lf 7305766430581369323562) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187979) (lf 9060728952) (lf 1187979) (lf 1187979)) (node (lf 11879702701) (lf 116556688949320) (lf 11879702701) (lf 11879702701)) (node (lf 15101206735) (lf 7231916387398939181068) (lf 15101206735) (lf 15101206735)) (lf 3326235)) (node (node (lf 10256632915856606773254) (lf 864776895194464284) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35737953558581) (lf 1103463281693196296) (lf 35737953558581) (lf 35737953558581)) (node (lf 14967087307) (lf 8191246162823429537812) (lf 14967087307) (lf 14967087307)) (lf 3408201)) (node (node (lf 14966841503) (lf 98964100038708) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 1103503967650562116) (lf 5033730115) (lf 5033730115)) (node (lf 1925227) (lf 828753594659684384) (lf 1925227) (lf 1925227)) (lf 3539321))) (node (node (node (lf 188423) (lf 116553870278663) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 116556688949306) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920104460) (lf 6493920523659648335884) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826438225983) (lf 909823887658270768) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879456909) (lf 98966248079412) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 954875279644983372) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 8191264172823892541452) (lf 14430134419) (lf 14430134419)) (lf 3326247)) (node (node (lf 101715094462613) (lf 1008892086491807772) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526425) (lf 1103490769752735756) (lf 12953526425) (lf 12953526425)) (node (lf 15101305045) (lf 7305658333195195957270) (lf 15101305045) (lf 15101305045)) (lf 3260753)) (node (node (lf 11476983971) (lf 918833288083767348) (lf 11476983971) (lf 11476983971)) (node (lf 55530505183301) (lf 7305541231908302716936) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906726093) (lf 936857579513495584) (lf 15906726093) (lf 15906726093)) (lf 94568201642028)))) (node (node (node (node (lf 286731) (lf 85769960259595) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 1008906378532044854) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 891787497707929608) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1712305) (lf 999889283538681892) (lf 1712305) (lf 1712305))) (node (node (lf 614411) (lf 116557561659476) (lf 614411) (lf 614411)) (node (lf 8707709976289488437388) (lf 918839885153534016) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465223) (lf 7231817308207136849932) (lf 5436465223) (lf 5436465223)) (node (lf 3260681) (lf 7674737355146901635140) (lf 3260681) (lf 3260681))) (node (node (lf 1220629) (lf 954875281389813836) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 116556286427220) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 882786895388737556) (lf 48934106488855) (lf 48934106488855)) (lf 3506485)) (node (node (lf 1279039888305635340) (lf 1008900880974020652) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 96111964126363120197550110) (lf 1103483074781839396) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690018337) (lf 765696601867157530) (lf 53332690018337) (lf 53332690018337)) (lf 3514795))) (node (node (node (lf 1335435) (lf 918833285130780683) (lf 1335435) (lf 1335435)) (node (lf 1515687) (lf 7822338321638029361206) (lf 1515687) (lf 1515687)) (node (lf 48933703852101) (lf 7231952413996934955016) (lf 48933703852101) (lf 48933703852101)) (node (lf 1859795) (lf 882796792335859750) (lf 1859795) (lf 1859795))) (node (node (lf 6346382602072256233604) (lf 123154631475296) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 105561572819008) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 738667310608580620) (lf 14966972615) (lf 14966972615)) (lf 3195157)) (node (node (lf 117110136316053) (lf 10201530470) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015642841239) (lf 123153758863456) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348821) (lf 792714904183635988) (lf 53332287348821) (lf 53332287348821)) (lf 3522881)) (node (node (lf 6375612447) (lf 94566053888044) (lf 6375612447) (lf 6375612447)) (node (lf 4362477601) (lf 1103486374658949176) (lf 4362477601) (lf 4362477601)) (node (lf 7181492323) (lf 7305703371390492999706) (lf 7181492323) (lf 7181492323)) (lf 3285391))) (node (node (node (lf 9463472261) (lf 105557948628999) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267570048622602) (lf 100064014827574) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129206375243971) (lf 8191246156226359771144) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121147449) (lf 7674755355251759988778) (lf 8121147449) (lf 8121147449))) (node (node (lf 1695889) (lf 85772108496924) (lf 1695889) (lf 1695889)) (node (lf 1450157) (lf 117655797940296) (lf 1450157) (lf 1450157)) (node (lf 15101206673) (lf 828739303156154380) (lf 15101206673) (lf 15101206673)) (lf 3211553)) (node (node (lf 100615582834835) (lf 864776898415689756) (lf 100615582834835) (lf 100615582834835)) (node (lf 1405189058262908980) (lf 1103473177297993736) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 14967005339) (lf 936830092259754004) (lf 14967005339) (lf 14967005339)) (lf 3195211)) (node (node (lf 1297089471455674396) (lf 7896071253637961613364) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 14161584323) (lf 1103503967784779846) (lf 14161584323) (lf 14161584323)) (node (lf 1630361895557480490) (lf 891809487940616224) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3383707))) (node (node (node (lf 1237127) (lf 123151745351691) (lf 1237127) (lf 1237127)) (node (lf 1351104630041640972) (lf 123153758814266) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121510062301387) (lf 7305577262904345001996) (lf 121510062301387) (lf 121510062301387)) (node (lf 1040449) (lf 7305766438277950718008) (lf 1040449) (lf 1040449))) (node (node (lf 14027202705) (lf 100065759658038) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 1008918474770874444) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 6272568606372032331796) (lf 48933972369477) (lf 48933972369477)) (lf 3309867)) (node (node (lf 101165338640532) (lf 85769960865820) (lf 101165338640532) (lf 101165338640532)) (node (lf 1414164371814629402) (lf 1103473178103300116) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832803997) (lf 7305703369191469744150) (lf 14832803997) (lf 14832803997)) (lf 3391829)) (node (node (lf 15235113123) (lf 954862085102796852) (lf 15235113123) (lf 15235113123)) (node (lf 97926681115943860034904068) (lf 7305577260705321746440) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15906480301) (lf 747687704002871332) (lf 15906480301) (lf 15906480301)) (lf 10201653320)))) (node (node (node (node (lf 548899) (lf 94561892663307) (lf 548899) (lf 548899)) (node (lf 10847144912193109417990) (lf 100064014319670) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 118211393151171) (lf 6493992579054663139336) (lf 118211393151171) (lf 118211393151171)) (node (lf 974899) (lf 792724799788285990) (lf 974899) (lf 974899))) (node (node (lf 1663115) (lf 117656804851798) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 954868680830386240) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 738667307118886924) (lf 6375989323) (lf 6375989323)) (node (lf 3195149) (lf 999906875724726340) (lf 3195149) (lf 3195149))) (node (node (lf 10182836931262867980292) (lf 963886878691082324) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 31339772698647) (lf 116556689244244) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976631447) (lf 6789140490831622602772) (lf 122609976631447) (lf 122609976631447)) (lf 3277113)) (node (node (lf 103914386186389) (lf 918828890037256236) (lf 103914386186389) (lf 103914386186389)) (node (lf 864796144030826654) (lf 134701180977188) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510223393) (lf 882790193923620890) (lf 6510223393) (lf 6510223393)) (lf 3457381))) (node (node (node (lf 1597603) (lf 98964099989515) (lf 1597603) (lf 1597603)) (node (lf 1450149) (lf 8265096208204882935862) (lf 1450149) (lf 1450149)) (node (lf 12101460473106039095364) (lf 8781478916191355863048) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2007253) (lf 8781541983078813581350) (lf 2007253) (lf 2007253))) (node (node (lf 7527046286980775231620) (lf 8456536075) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 1008918473160097864) (lf 16040452263) (lf 16040452263)) (node (lf 53331750412361) (lf 7453232280287582666764) (lf 53331750412361) (lf 53331750412361)) (lf 3227927)) (node (node (lf 6641530511650192507012) (lf 774704905868115996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968320663) (lf 8053899364) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769431) (lf 7231979442191768993812) (lf 66526963769431) (lf 66526963769431)) (lf 3227973)) (node (node (lf 4228112407) (lf 94566456688684) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 134702523154488) (lf 106115691389105) (lf 106115691389105)) (node (lf 195719848542276) (lf 7231979445490303877146) (lf 195719848542276) (lf 195719848542276)) (lf 3359091))) (node (node (node (lf 10000375941) (lf 105562445217856) (lf 10000375941) (lf 10000375941)) (node (lf 129204361715875) (lf 105559827677242) (lf 129204361715875) (lf 129204361715875)) (node (lf 15772246211) (lf 999873890375893000) (lf 15772246211) (lf 15772246211)) (node (lf 2007261) (lf 828759094365454384) (lf 2007261) (lf 2007261))) (node (node (lf 1302663) (lf 94568201519148) (lf 1302663) (lf 1302663)) (node (lf 12953460881) (lf 123153758814280) (lf 12953460881) (lf 12953460881)) (node (lf 5839151171) (lf 855760900920426508) (lf 5839151171) (lf 5839151171)) (lf 3326241)) (node (node (lf 118209782145171) (lf 85770363273244) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639157) (lf 1103490769484300296) (lf 12416639157) (lf 12416639157)) (node (lf 122060556353690) (lf 855766396733489174) (lf 122060556353690) (lf 122060556353690)) (lf 3375437)) (node (node (lf 1335331) (lf 864790092555223092) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 134706147213400) (lf 15235342531) (lf 15235342531)) (node (lf 131407411765419) (lf 101160975794208) (lf 131407411765419) (lf 131407411765419)) (lf 85771235328007))) (node (node (node (lf 145136138895364) (lf 9060728904) (lf 145136138895364) (lf 145136138895364)) (node (lf 103915460059301) (lf 8456552506) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323589) (lf 8191020978444014092300) (lf 130306155323589) (lf 130306155323589)) (node (lf 3162371) (lf 8781532985775163473976) (lf 3162371) (lf 3162371))) (node (node (lf 1812111379) (lf 10201579578) (lf 1812111379) (lf 1812111379)) (node (lf 1387139475112869908) (lf 112158239932492) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1531270608053633044) (lf 6051225691885624573972) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3457325)) (node (node (lf 1269787) (lf 810742498980167724) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 1103490770289606676) (lf 12953559197) (lf 12953559197)) (node (lf 12913153249393488019486) (lf 828744800714293270) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3539285)) (node (node (lf 55528894341157) (lf 1008905280631341108) (lf 55528894341157) (lf 55528894341157)) (node (lf 954875284410613892) (lf 6051207670890045292552) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13503584176538449985582) (lf 765702102512386084) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 123155503964256))))) (node (node (node (node (node (lf 90117) (lf 10201653368) (lf 90117) (lf 90117)) (node (lf 99517413499043) (lf 98964503052340) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 7674521149379438624776) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 828752497295687716) (lf 1958125) (lf 1958125))) (node (node (lf 10268778629) (lf 963886877550231636) (lf 10268778629) (lf 10268778629)) (node (lf 130304007577741) (lf 963875879145504832) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 7305586270103599759372) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3260675) (lf 7305793463174249873470) (lf 3260675) (lf 3260675))) (node (node (lf 14161191059) (lf 105563317846080) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 963886875201421396) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364884) (lf 7231817312605183361044) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3244337)) (node (node (lf 10671579283) (lf 94566053527596) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 134700241453078) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 7453376400973216923670) (lf 15101321375) (lf 15101321375)) (lf 3277145))) (node (node (node (lf 1335429) (lf 1008900880973791243) (lf 1335429) (lf 1335429)) (node (lf 11879637157) (lf 864791190858891318) (lf 11879637157) (lf 11879637157)) (node (lf 963883583311200390) (lf 7305658325498614562824) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2023669) (lf 7674674288259443916838) (lf 2023669) (lf 2023669))) (node (node (lf 9887797121270128132100) (lf 123152013983755) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4228243495) (lf 963875881829974080) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 891789696731185164) (lf 14027448523) (lf 14027448523)) (node (lf 3162383) (lf 1071967769371279434) (lf 3162383) (lf 3162383))) (node (node (lf 117108257235091) (lf 1008923974476496982) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107957911) (lf 117655798071382) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 7453232284685629177876) (lf 135804116066455) (lf 135804116066455)) (lf 3473723)) (node (node (lf 990895282651873428) (lf 954857687458938924) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 105015575691422) (lf 134701315194918) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101313232) (lf 7305649328194964455450) (lf 15101313232) (lf 15101313232)) (lf 3457383))) (node (node (node (lf 2483101701) (lf 100064887242806) (lf 2483101701) (lf 2483101701)) (node (lf 1450121) (lf 1008906380142968886) (lf 1450121) (lf 1450121)) (node (lf 12175202411205714526218) (lf 7305793433487435923464) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8121147447) (lf 7453277332776530870314) (lf 8121147447) (lf 8121147447))) (node (node (lf 647199) (lf 128652189565034) (lf 647199) (lf 647199)) (node (lf 1369129474381430828) (lf 116554944118856) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1513262256791076936) (lf 765688908372852748) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 3195163)) (node (node (lf 7822230220957885309060) (lf 819740902141902876) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651826838) (lf 8456700006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769417) (lf 8781532965983954173972) (lf 66526963769417) (lf 66526963769417)) (lf 3260743)) (node (node (lf 14966579355) (lf 819754096281436212) (lf 14966579355) (lf 14966579355)) (node (lf 106115490054320) (lf 1103492972534120516) (lf 106115490054320) (lf 106115490054320)) (node (lf 13208400242012121219142) (lf 7674737332057157451802) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408249))) (node (node (node (lf 13221798021) (lf 105561572507659) (lf 13221798021) (lf 13221798021)) (node (lf 1053937981793255562) (lf 8456306746) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 42336231399437) (lf 6051198665889813790732) (lf 42336231399437) (lf 42336231399437)) (node (lf 134156258083004) (lf 882802289893998640) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1695919) (lf 963869286505037876) (lf 1695919) (lf 1695919)) (node (lf 3959857203) (lf 128650914381896) (lf 3959857203) (lf 3959857203)) (node (lf 14295916691) (lf 7453376395475658784780) (lf 14295916691) (lf 14295916691)) (lf 3227943)) (node (node (lf 7896026205551489900678) (lf 8265105201110486532124) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953526453) (lf 1103463281961631756) (lf 12953526453) (lf 12953526453)) (node (lf 1810645) (lf 7305649325995941199894) (lf 1810645) (lf 1810645)) (lf 3178833)) (node (node (lf 11476967587) (lf 98964100153396) (lf 11476967587) (lf 11476967587)) (node (lf 46734143692867) (lf 6493884492663606050824) (lf 46734143692867) (lf 46734143692867)) (node (lf 1062978719843958954) (lf 936856480001851424) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 123154362793995)))) (node (node (node (node (lf 155655) (lf 10201579531) (lf 155655) (lf 155655)) (node (lf 810742502000967812) (lf 918834384642457654) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 56630687899719) (lf 7305604282303086018568) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941713) (lf 7674737337554715590692) (lf 1941713) (lf 1941713))) (node (node (lf 106507) (lf 1053958868151468043) (lf 106507) (lf 106507)) (node (lf 8707655931444491223180) (lf 105561572573248) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 6272586616372495335436) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3178761) (lf 7674737351848366751806) (lf 3178761) (lf 3178761))) (node (node (lf 12013756563) (lf 10201366600) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 1008922871475208276) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 792714901499150356) (lf 1761367) (lf 1761367)) (lf 3391797)) (node (node (lf 18143888236557) (lf 864785694508711980) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956087) (lf 16442392608) (lf 69823350956087) (lf 69823350956087)) (node (lf 1008928926440472734) (lf 936831191771381782) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3277151))) (node (node (node (lf 1335431) (lf 94567329103916) (lf 1335431) (lf 1335431)) (node (lf 12416589991) (lf 1008906378532159542) (lf 12416589991) (lf 12416589991)) (node (lf 48933703852103) (lf 7231916385199915925512) (lf 48933703852103) (lf 48933703852103)) (node (lf 2023651) (lf 7231979452087373643814) (lf 2023651) (lf 2023651))) (node (node (lf 95118293049477) (lf 123153356161035) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702695) (lf 105561170149440) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 7305649320498383061004) (lf 13893198023) (lf 13893198023)) (lf 3293455)) (node (node (lf 117108525703317) (lf 123155503890528) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669479) (lf 123153356193888) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108003719927611542) (lf 7231889370199221420052) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3277119)) (node (node (lf 2214846491) (lf 1008900882987483180) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 1103490772168654896) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 7231889373497756303386) (lf 7181475939) (lf 7181475939)) (lf 3457387))) (node (node (node (lf 4630618117) (lf 9329115194) (lf 4630618117) (lf 4630618117)) (node (lf 58827831877675) (lf 100063612026934) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893214411) (lf 8781532959386884407304) (lf 13893214411) (lf 13893214411)) (node (lf 7986798679) (lf 855777393594843178) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187975) (lf 8456699915) (lf 1187975) (lf 1187975)) (node (lf 1450159) (lf 1008923970718318664) (lf 1450159) (lf 1450159)) (node (lf 15101206733) (lf 7305703363693911605260) (lf 15101206733) (lf 15101206733)) (lf 3490077)) (node (node (lf 10256777031044682629126) (lf 7527136358968959959068) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 66524279136309) (lf 1103464381204840456) (lf 66524279136309) (lf 66524279136309)) (node (lf 14967087259) (lf 7674755343157132083220) (lf 14967087259) (lf 14967087259)) (lf 3457353)) (node (node (lf 35736342749213) (lf 98964502691892) (lf 35736342749213) (lf 35736342749213)) (node (lf 5033746499) (lf 1103512763743715396) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 891803990382395424) (lf 61030076604459) (lf 61030076604459)) (lf 3187075))) (node (node (node (lf 319495) (lf 117656804573256) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 117655797940282) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495237412451287052) (lf 6789068428839538032652) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 14093884494345342271550) (lf 936845485422542896) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 14026940557) (lf 100065759150134) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 963882478497087564) (lf 12148170899) (lf 12148170899)) (node (lf 1728707) (lf 8781559983183671934988) (lf 1728707) (lf 1728707)) (lf 3162411)) (node (node (lf 101715094462601) (lf 1008892086894460956) (lf 101715094462601) (lf 101715094462601)) (node (lf 864792845495992472) (lf 134699570364428) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101305037) (lf 747680007421476886) (lf 15101305037) (lf 15101305037)) (lf 3293521)) (node (node (lf 12013854883) (lf 918833288486420532) (lf 12013854883) (lf 12013854883)) (node (lf 55531042054213) (lf 630578720528236552) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906726061) (lf 108857557303328) (lf 15906726061) (lf 15906726061)) (lf 94568201674796)))) (node (node (node (node (lf 548875) (lf 85771236081692) (lf 548875) (lf 548875)) (node (lf 10846928735012479320070) (lf 100062269489206) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821732469624815622) (lf 936823494652723208) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130857723101360) (lf 6789167522324991524902) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1155211) (lf 116556688949259) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 918839885556187200) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 7305604284502109274124) (lf 6376005711) (lf 6376005711)) (node (lf 3293449) (lf 891820484265033796) (lf 3293449) (lf 3293449))) (node (node (lf 46732801122323) (lf 112160387399756) (lf 46732801122323) (lf 46732801122323)) (node (lf 1499191) (lf 116556689080404) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 909808493555613716) (lf 52232641372183) (lf 52232641372183)) (lf 3522869)) (node (node (lf 1279038238836817932) (lf 94566053642284) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 96114251527134608588390430) (lf 1103489671851704356) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332689952801) (lf 792718200034033690) (lf 53332689952801) (lf 53332689952801)) (lf 3375461))) (node (node (node (lf 1597579) (lf 954862082686615563) (lf 1597579) (lf 1597579)) (node (lf 1368201) (lf 8265060179407863906358) (lf 1368201) (lf 1368201)) (node (lf 44535120437257) (lf 7305739390291907379208) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859763) (lf 7453376409769309945894) (lf 1859763) (lf 1859763))) (node (node (lf 7526974222789667537028) (lf 128649974808587) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 1053947873974894656) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 6272640659568023879692) (lf 16040714439) (lf 16040714439)) (lf 3227925)) (node (node (lf 99516339626117) (lf 10201579622) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642742935) (lf 1053965466160939104) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603593) (lf 8781442893991406600212) (lf 48934106603593) (lf 48934106603593)) (lf 3547567)) (node (node (lf 2080595991) (lf 94566456541228) (lf 2080595991) (lf 2080595991)) (node (lf 11806208975238511067168) (lf 1103489673193881656) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15772442819) (lf 7231952423892539605018) (lf 15772442819) (lf 15772442819)) (lf 3309935))) (node (node (node (lf 10000343173) (lf 1008911876090232839) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 954868679756480570) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15772262603) (lf 909801897425715208) (lf 15772262603) (lf 15772262603)) (node (lf 8120901689) (lf 909820589123387434) (lf 8120901689) (lf 8120901689))) (node (node (lf 1302667) (lf 85772108546076) (lf 1302667) (lf 1302667)) (node (lf 106114751766673) (lf 117656200593480) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322190992) (lf 7231979437793722482700) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3244321)) (node (node (lf 100615985504407) (lf 864776898818342940) (lf 100615985504407) (lf 100615985504407)) (node (lf 1405189058732695606) (lf 1103478674856214536) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 14966939803) (lf 693636808134836246) (lf 14966939803) (lf 14966939803)) (lf 3244363)) (node (node (lf 10625756967207516225564) (lf 8265006135112823734324) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 15235326147) (lf 134703731114058) (lf 15235326147) (lf 15235326147)) (node (lf 131407546245291) (lf 96762929217568) (lf 131407546245291) (lf 131407546245291)) (lf 3408255))) (node (node (node (lf 1368199) (lf 6711476235) (lf 1368199) (lf 1368199)) (node (lf 1351106279510409228) (lf 8053882938) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912724082829) (lf 7453151215494289850380) (lf 114912724082829) (lf 114912724082829)) (node (lf 991329) (lf 855785090176237624) (lf 991329) (lf 991329))) (node (node (lf 936845489248239752) (lf 100065759707190) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 31339638579237) (lf 1008918475173527628) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972254741) (lf 7453160227091591118868) (lf 48933972254741) (lf 48933972254741)) (lf 3326251)) (node (node (lf 828746454143238280) (lf 85770363519004) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1414162721943142426) (lf 1103478675661520916) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832738461) (lf 792716003695263766) (lf 14832738461) (lf 14832738461)) (lf 3424597)) (node (node (lf 8338730055520019054755) (lf 954862085505450036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289283) (lf 7674512142180183867400) (lf 117111747289283) (lf 117111747289283)) (node (lf 1957999) (lf 7305676355290286866468) (lf 1957999) (lf 1957999)) (lf 116558434197588)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94562832187403) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 7822284278442500816950) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 963883583311200390) (lf 7305649318299359805448) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 811091) (lf 7010591501604692099110) (lf 811091) (lf 811091))) (node (node (lf 1155085) (lf 117657073287254) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 954868682172563520) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 765688905285763084) (lf 7449731147) (lf 7449731147)) (node (lf 3244301) (lf 936857580050448454) (lf 3244301) (lf 3244301))) (node (node (lf 10182981046450943836164) (lf 1008922874964869204) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 30239992635415) (lf 1008923972329013334) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 6272640663966070390804) (lf 118211661586583) (lf 118211661586583)) (lf 3309881)) (node (node (lf 103914386186381) (lf 918828890439909420) (lf 103914386186381) (lf 103914386186381)) (node (lf 105565935550638) (lf 1103503965503078436) (lf 105565935550638) (lf 105565935550638)) (node (lf 123710025212113) (lf 891797393312579610) (lf 123710025212113) (lf 123710025212113)) (lf 3506533))) (node (node (node (lf 7158066364012550996100) (lf 98965375615028) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1515685) (lf 954863184614424630) (lf 1515685) (lf 1515685)) (node (lf 12101460469257547055112) (lf 7231979435594699227144) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2007221) (lf 936839987864404006) (lf 2007221) (lf 2007221))) (node (node (lf 253963) (lf 8053899275) (lf 253963) (lf 253963)) (node (lf 16040583343) (lf 112158239719496) (lf 16040583343) (lf 16040583343)) (node (lf 53331750395977) (lf 7231889365801174908940) (lf 53331750395977) (lf 53331750395977)) (lf 3277079)) (node (node (lf 7822122132367603810436) (lf 774704906270769180) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7010591510958326464662) (lf 8456552548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882121) (lf 855765298966937620) (lf 66526426882121) (lf 66526426882121)) (lf 3342661)) (node (node (lf 6375596055) (lf 7822239241346715402292) (lf 6375596055) (lf 6375596055)) (node (lf 869299194305118384) (lf 1103512762938409016) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 195719848542244) (lf 855768597501820954) (lf 195719848542244) (lf 195719848542244)) (lf 3506547))) (node (node (node (lf 11074117765) (lf 105562176946240) (lf 11074117765) (lf 11074117765)) (node (lf 783720904639398026) (lf 105559961894970) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8634004080183119200394) (lf 1071931485487562760) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007229) (lf 7231979457584931782704) (lf 2007229) (lf 2007229))) (node (node (lf 1433735) (lf 94568201568300) (lf 1433735) (lf 1433735)) (node (lf 1581233) (lf 8053882952) (lf 1581233) (lf 1581233)) (node (lf 5839151123) (lf 7305793435686459179020) (lf 5839151123) (lf 5839151123)) (lf 3195173)) (node (node (lf 118209782210711) (lf 7896161312436369653788) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107974297) (lf 1103496267042521096) (lf 101717107974297) (lf 101717107974297)) (node (lf 122060556288154) (lf 891795194289324054) (lf 122060556288154) (lf 122060556288154)) (lf 3440973)) (node (node (lf 2617548835) (lf 864790092957876276) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 5460866824533992112136) (lf 14161633475) (lf 14161633475)) (node (lf 129207851638955) (lf 882809985133166624) (lf 129207851638955) (lf 129207851638955)) (lf 100064618266635))) (node (node (node (lf 1188989884648439812) (lf 1008918473160097799) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 95119232770189) (lf 128650914381882) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 8781316788803793485836) (lf 114912724033677) (lf 114912724033677)) (node (lf 3187075) (lf 7674737348549831868472) (lf 3187075) (lf 3187075))) (node (node (lf 1812127763) (lf 963875883574804544) (lf 1812127763) (lf 1812127763)) (node (lf 1387137825643986964) (lf 112158642585676) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522401300) (lf 6272586620770541846548) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3506477)) (node (node (lf 10404098780955983101962) (lf 810742499382820908) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12685058221) (lf 134700107235348) (lf 12685058221) (lf 12685058221)) (node (lf 12913288357932668928030) (lf 7305766419586253045782) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3359063)) (node (node (lf 55528894275589) (lf 1008905281033994292) (lf 55528894275589) (lf 55528894275589)) (node (lf 112163408068740) (lf 6493929528659879837704) (lf 112163408068740) (lf 112163408068740)) (node (lf 110621361574202983892762670) (lf 8191120070829955956772) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 123155503644683))))) (node (node (node (node (node (lf 155653) (lf 10201530379) (lf 155653) (lf 155653)) (node (lf 12148121765) (lf 1053941276905127988) (lf 12148121765) (lf 12148121765)) (node (lf 47833655337027) (lf 675614716802023432) (lf 47833655337027) (lf 47833655337027)) (node (lf 1958097) (lf 7231979450987862016036) (lf 1958097) (lf 1958097))) (node (node (lf 10268844169) (lf 1008922873824018516) (lf 10268844169) (lf 10268844169)) (node (lf 103915460010125) (lf 1008911876090298432) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 675616915825278988) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3285391) (lf 7674728344649111994430) (lf 3285391) (lf 3285391))) (node (node (lf 10403111059) (lf 116558433779784) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447573) (lf 8634040113371674230868) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098995421161226388) (lf 693635712381304852) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260721)) (node (node (lf 711654513434574986) (lf 94566456180780) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 35738356244535) (lf 1103489671180615706) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025162959) (lf 7674737329858134196246) (lf 123710025162959) (lf 123710025162959)) (lf 3342681))) (node (node (node (lf 1597573) (lf 1053936879865249836) (lf 1597573) (lf 1597573)) (node (lf 12416508069) (lf 864791192066850870) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453701) (lf 747672310840082440) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007267) (lf 828753596807315494) (lf 2007267) (lf 2007267))) (node (node (lf 95118293082253) (lf 123154362843232) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468967) (lf 1008911876358930496) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 76971719786508) (lf 14027448519) (lf 14027448519)) (lf 3211535)) (node (node (lf 99516339626131) (lf 117657945702486) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091751) (lf 117656200724566) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568553951430) (lf 747678907909849108) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3506491)) (node (node (lf 990895282651873420) (lf 963864886311043116) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581121) (lf 1103483075184492586) (lf 1581121) (lf 1581121)) (node (lf 15101296848) (lf 6789149501329412243482) (lf 15101296848) (lf 15101296848)) (lf 3359083))) (node (node (node (lf 4630585349) (lf 105562444922938) (lf 4630585349) (lf 4630585349)) (node (lf 1515657) (lf 1008906380545622070) (lf 1515657) (lf 1515657)) (node (lf 99740291179273090748661770) (lf 7674728314962298044424) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523800679) (lf 792726998811541546) (lf 8523800679) (lf 8523800679))) (node (node (lf 647215) (lf 128652189614186) (lf 647215) (lf 647215)) (node (lf 167130062790702) (lf 1053958868151468104) (lf 167130062790702) (lf 167130062790702)) (node (lf 123709085573325) (lf 8191120057635816423436) (lf 123709085573325) (lf 123709085573325)) (lf 3244315)) (node (node (lf 1237015) (lf 819740902544556060) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 128651317149802) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210438565960) (lf 7674737328758622568468) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3293511)) (node (node (lf 12819095703) (lf 819754096684089396) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 1103496271069052996) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219110) (lf 765702099425329184) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3449251))) (node (node (node (lf 1105927) (lf 105562445430848) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 116554944118842) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 6124985642184786214924) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735135) (lf 7453376415266868084784) (lf 8523735135) (lf 8523735135))) (node (node (lf 7600842271574581133446) (lf 98966247866420) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 8456699976) (lf 3959873587) (lf 3959873587)) (node (lf 1761491) (lf 7674737324360576057356) (lf 1761491) (lf 1761491)) (lf 3260711)) (node (node (lf 7896026205551422750854) (lf 963856090218020892) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288703129) (lf 1103483073171226636) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810637) (lf 738672808166719510) (lf 1810637) (lf 1810637)) (lf 3211601)) (node (node (lf 12013838499) (lf 98964502806580) (lf 12013838499) (lf 12013838499)) (node (lf 55531042021443) (lf 6789032397843495747592) (lf 55531042021443) (lf 55531042021443)) (node (lf 1071985919098699946) (lf 107758045659168) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 85772108619804)))) (node (node (node (node (lf 548871) (lf 1008892087498440732) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 954863182198292534) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 828737101985218568) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941681) (lf 891802892078989348) (lf 1941681) (lf 1941681))) (node (node (lf 221195) (lf 116557293224020) (lf 221195) (lf 221195)) (node (lf 8707709976289488486540) (lf 7822338327135587500096) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 6789095450437302304780) (lf 1695823) (lf 1695823)) (node (lf 3211529) (lf 891817185730150462) (lf 3211529) (lf 3211529))) (node (node (lf 14161240211) (lf 10201530440) (lf 14161240211) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 1008922872817385556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775721031) (lf 828743699054985236) (lf 52232775721031) (lf 52232775721031)) (lf 3424565)) (node (node (lf 15944730714125) (lf 864785694911365164) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956079) (lf 1103473179177041956) (lf 69823350956079) (lf 69823350956079)) (node (lf 1843297) (lf 738675003700281370) (lf 1843297) (lf 1843297)) (lf 3318163))) (node (node (node (lf 1597575) (lf 94566456066059) (lf 1597575) (lf 1597575)) (node (lf 11879637129) (lf 100063611781174) (lf 11879637129) (lf 11879637129)) (node (lf 44535120453641) (lf 7305703361494888349704) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023635) (lf 855775194571587622) (lf 2023635) (lf 2023635))) (node (node (lf 112710479093893) (lf 123154631426144) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819243183) (lf 105561572802624) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 7453223273088327909388) (lf 14966972619) (lf 14966972619)) (lf 3326223)) (node (node (lf 99516071190661) (lf 10201530468) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669463) (lf 123153758847072) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553853078) (lf 7231916391796985692180) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3309887)) (node (node (lf 2214846487) (lf 94566053871660) (lf 2214846487) (lf 2214846487)) (node (lf 35737953509409) (lf 134701986283568) (lf 35737953509409) (lf 35737953509409)) (node (lf 6778806339) (lf 7305676349792728727578) (lf 6778806339) (lf 6778806339)) (lf 3539307))) (node (node (node (lf 2483200005) (lf 8456192011) (lf 2483200005) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 100064014680118) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206509478091) (lf 7674737322161552801800) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577650871) (lf 882798991359115306) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302673) (lf 9329164408) (lf 1302673) (lf 1302673)) (node (lf 12953460911) (lf 117654455763016) (lf 12953460911) (lf 12953460911)) (node (lf 123709085556881) (lf 792710506137124876) (lf 123709085556881) (lf 123709085556881)) (lf 3522845)) (node (node (lf 10256777044239291965446) (lf 7896071240443822080028) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 66524816023607) (lf 134699301470216) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832722075) (lf 909808494495481876) (lf 14832722075) (lf 14832722075)) (lf 3490121)) (node (node (lf 53330676293663) (lf 864790089333997620) (lf 53330676293663) (lf 53330676293663)) (node (lf 13356277955) (lf 1103496271203270726) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545429098570) (lf 91265370996768) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3219847))) (node (node (node (lf 581639) (lf 123151745351687) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 117656200593466) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495239061920055308) (lf 7010429357724455305228) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1040505) (lf 1071953475720118320) (lf 1040505) (lf 1040505))) (node (node (lf 11879456905) (lf 864791194214334518) (lf 11879456905) (lf 11879456905)) (node (lf 12282388643) (lf 963882478899740748) (lf 12282388643) (lf 12282388643)) (node (lf 1728659) (lf 999876089399148556) (lf 1728659) (lf 1728659)) (lf 3195179)) (node (node (lf 828746454143238280) (lf 85769960849436) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638576050203) (lf 1103503963892465676) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101304989) (lf 6494019608349008805910) (lf 15101304989) (lf 15101304989)) (lf 3342673)) (node (node (lf 15235080355) (lf 7896161325630509187124) (lf 15235080355) (lf 15235080355)) (node (lf 55531042086981) (lf 5534689829625983565832) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941709) (lf 6789149506826970382372) (lf 1941709) (lf 1941709)) (lf 98966248185908)))) (node (node (node (node (lf 286739) (lf 85770362912779) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 100062403706934) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768226848774) (lf 74772696530952) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 974947) (lf 6789194543922755797030) (lf 974947) (lf 974947))) (node (node (lf 1269899) (lf 1008923973335646294) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 7896161332227578953792) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 693631314334793740) (lf 7449747535) (lf 7449747535)) (node (lf 3326217) (lf 8191246189211708604484) (lf 3326217) (lf 3326217))) (node (node (lf 46732801187861) (lf 112160387563596) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638441930791) (lf 116556286443604) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215151174) (lf 81369766297620) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3424567)) (node (node (lf 1279039888305586188) (lf 94566456295468) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691372719) (lf 1103490771363348516) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510338081) (lf 828746997589868570) (lf 6510338081) (lf 6510338081)) (lf 3391845))) (node (node (node (lf 1335443) (lf 98962757812235) (lf 1335443) (lf 1335443)) (node (lf 12416589989) (lf 918834386387435574) (lf 12416589989) (lf 12416589989)) (node (lf 48933166948361) (lf 7674674271766769500168) (lf 48933166948361) (lf 48933166948361)) (node (lf 1728691) (lf 7674737338654227218470) (lf 1728691) (lf 1728691))) (node (node (lf 7527046280383705464964) (lf 8053882891) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 1053947874377547840) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 6789149493632830849036) (lf 16040845519) (lf 16040845519)) (lf 3162391)) (node (node (lf 117110136348821) (lf 128653061980266) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505322663) (lf 1053965466563592288) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426882133) (lf 7231952420594004721684) (lf 66526426882133) (lf 66526426882133)) (lf 3178821)) (node (node (lf 4228112411) (lf 1053936878858616876) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421881) (lf 1103490772705525816) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772442787) (lf 7305739400187512029210) (lf 15772442787) (lf 15772442787)) (lf 3342703))) (node (node (node (lf 11074084997) (lf 1008911878707740736) (lf 11074084997) (lf 11074084997)) (node (lf 129204361732267) (lf 963875879145439290) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893198019) (lf 936823495189987336) (lf 13893198019) (lf 13893198019)) (node (lf 1693419988264353848) (lf 8191264189316566958122) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1433739) (lf 94568201125932) (lf 1433739) (lf 1433739)) (node (lf 12953460909) (lf 123152013983816) (lf 12953460909) (lf 12953460909)) (node (lf 1728595) (lf 7305766414088694906892) (lf 1728595) (lf 1728595)) (lf 3277089)) (node (node (lf 118208171548823) (lf 954848888547246108) (lf 118208171548823) (lf 118208171548823)) (node (lf 1405189058732695604) (lf 1103483072902791176) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 14161633435) (lf 7010456384819777716246) (lf 14161633435) (lf 14161633435)) (lf 3293515)) (node (node (lf 1297089473536073758) (lf 864790091213045812) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 13624729795) (lf 134704133767248) (lf 13624729795) (lf 13624729795)) (node (lf 131407411962059) (lf 891813885987192864) (lf 131407411962059) (lf 131407411962059)) (lf 3473791))) (node (node (node (lf 1630343) (lf 9060679752) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 8456536122) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 7674512144379207122956) (lf 112713566560397) (lf 112713566560397)) (node (lf 991297) (lf 7305793459875714990136) (lf 991297) (lf 991297))) (node (node (lf 1204243) (lf 105563317338170) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 112158239916108) (lf 31339638464533) (lf 31339638464533)) (node (lf 1531272257522516036) (lf 675621313871790100) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3375405)) (node (node (lf 101165338640520) (lf 1053928082765594652) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953559221) (lf 1103483073708097556) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 7305739397988488773654) (lf 1826911) (lf 1826911)) (lf 3473749)) (node (node (lf 1351717) (lf 963869284357554228) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 666607517547266056) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826438324327) (lf 7453250307880231714852) (lf 69826438324327) (lf 69826438324327)) (lf 117657945825366)))) (node (node (node (node (lf 1106053) (lf 918828887084204043) (lf 1106053) (lf 1106053)) (node (lf 12282290339) (lf 7896071254737473241142) (lf 12282290339) (lf 12282290339)) (node (lf 113263053914246) (lf 738665111585325064) (lf 113263053914246) (lf 113263053914246)) (node (lf 811059) (lf 7231952430489609371686) (lf 811059) (lf 811059))) (node (node (lf 42334217805837) (lf 117656200593419) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 954868682575216704) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 828739301008474124) (lf 6375989319) (lf 6375989319)) (node (lf 3260685) (lf 8191291226307494019142) (lf 3260685) (lf 3260685))) (node (node (lf 10182981059645083369476) (lf 116558433910868) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638307581975) (lf 1008923972731666518) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068487) (lf 6494001592850987663380) (lf 135804653068487) (lf 135804653068487)) (lf 3359035)) (node (node (lf 103914386137229) (lf 8265096202707324796972) (lf 103914386137229) (lf 103914386137229)) (node (lf 105565935550622) (lf 1103512761596231716) (lf 105565935550622) (lf 105565935550622)) (node (lf 123709958095056) (lf 84668301180954) (lf 123709958095056) (lf 123709958095056)) (lf 3539301))) (node (node (node (lf 1089541) (lf 98964502642699) (lf 1089541) (lf 1089541)) (node (lf 1351817) (lf 954863185017077814) (lf 1351817) (lf 1351817)) (node (lf 12101460473106039078920) (lf 7305766411889671651336) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 8523817079) (lf 999890383050309670) (lf 8523817079) (lf 8523817079))) (node (node (lf 385035) (lf 9329115238) (lf 385035) (lf 385035)) (node (lf 1450033) (lf 112158642372680) (lf 1450033) (lf 1450033)) (node (lf 12396644407632502292552) (lf 7305676342096147333132) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 3293463)) (node (node (lf 7822230220957885309074) (lf 810733702887145500) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361651925158) (lf 128650914381924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 7305793440084505690132) (lf 53332287332425) (lf 53332287332425)) (lf 3162439)) (node (node (lf 6375858207) (lf 7896026217641687826484) (lf 6375858207) (lf 6375858207)) (node (lf 106115624304824) (lf 1103489673596534846) (lf 106115624304824) (lf 106115624304824)) (node (lf 1603336999258325028) (lf 7305793443383040573466) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539315))) (node (node (node (lf 13221601413) (lf 105561169854475) (lf 13221601413) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 105561169854522) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 5534689831825006821388) (lf 1679437) (lf 1679437)) (node (lf 1941725) (lf 7305766433879904206896) (lf 1941725) (lf 1941725))) (node (node (lf 1695879) (lf 819754098428919860) (lf 1695879) (lf 1695879)) (node (lf 1450129) (lf 8456536136) (lf 1450129) (lf 1450129)) (node (lf 14430150867) (lf 882782498684698636) (lf 14430150867) (lf 14430150867)) (lf 3227941)) (node (node (lf 6715326495144419672198) (lf 8265096193911231774748) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526455) (lf 134699301928968) (lf 12953526455) (lf 12953526455)) (node (lf 120960373571738) (lf 82469277925398) (lf 120960373571738) (lf 120960373571738)) (lf 3457357)) (node (node (lf 2885984291) (lf 954862082686779444) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 5534653800828964536328) (lf 15235375299) (lf 15235375299)) (node (lf 1071986469458690250) (lf 891817184522125344) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 9060286475))) (node (node (node (lf 1188989884648439812) (lf 112156897542155) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 103915460059277) (lf 8456699962) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301325) (lf 6051207673089068548108) (lf 121510062301325) (lf 121510062301325)) (node (lf 3195139) (lf 891813887195267128) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 105563317633088) (lf 10134659219) (lf 10134659219)) (node (lf 1387139475112755220) (lf 1053954471044661324) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 117112149942421) (lf 6493947549655459119124) (lf 117112149942421) (lf 117112149942421)) (lf 3522861)) (node (node (lf 10404224882845061103626) (lf 819749694074175532) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12685058205) (lf 1103483073842315286) (lf 12685058205) (lf 12685058205)) (node (lf 105785658228184424395685918) (lf 855766398478565398) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3178841)) (node (node (lf 10773132750418740527108) (lf 98964100382772) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 116561454579844) (lf 6789077433839769534472) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040943823) (lf 7305703376888051138596) (lf 16040943823) (lf 16040943823)) (lf 10201686116))))) (node (node (node (node (node (lf 286725) (lf 10201686136) (lf 286725) (lf 286725)) (node (lf 11611185285) (lf 1053941277307781172) (lf 11611185285) (lf 11611185285)) (node (lf 47834058006599) (lf 8191029983444245594120) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958065) (lf 855774095059959844) (lf 1958065) (lf 1958065))) (node (node (lf 684626317392527492) (lf 1008922871206674443) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 6936768500368374268044) (lf 105559827742784) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132620) (lf 6051225687487578062860) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3318163) (lf 882809986475393086) (lf 3318163) (lf 3318163))) (node (node (lf 12013723795) (lf 117657945423944) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 963886876543598676) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 738671705165398036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3309873)) (node (node (lf 1286173) (lf 7822284272944942678060) (lf 1286173) (lf 1286173)) (node (lf 69823350956091) (lf 134701180551200) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025162911) (lf 891795195497594902) (lf 123710025162911) (lf 123710025162911)) (lf 3162463))) (node (node (node (lf 1138823) (lf 1053936877918584843) (lf 1138823) (lf 1138823)) (node (lf 11208532105) (lf 864791192469504054) (lf 11208532105) (lf 11208532105)) (node (lf 48933166964805) (lf 6494019600652427411464) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007251) (lf 8191183122324250886182) (lf 2007251) (lf 2007251))) (node (node (lf 112710479126669) (lf 123153356161031) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449600047) (lf 1008911877701107776) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 6272631652368769122316) (lf 14966989007) (lf 14966989007)) (lf 3244303)) (node (node (lf 117110136283283) (lf 117657945751638) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091735) (lf 1053959968602800214) (lf 105015777091735) (lf 105015777091735)) (node (lf 999917328870719638) (lf 8781397857995132813332) (lf 999917328870719638) (lf 999917328870719638)) (lf 3522875)) (node (node (lf 990895282651824268) (lf 963864886713696300) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 35738356228145) (lf 1103483075587145776) (lf 35738356228145) (lf 35738356228145)) (node (lf 1859683) (lf 7305658335394219212826) (lf 1859683) (lf 1859683)) (lf 3391851))) (node (node (node (lf 1409392645) (lf 6711361547) (lf 1409392645) (lf 1409392645)) (node (lf 828759099600830600) (lf 100063612010550) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12175328513094859710474) (lf 882780299661443080) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 8523800663) (lf 7231979454286396899370) (lf 8523800663) (lf 8523800663))) (node (node (lf 9961593105864873558022) (lf 8456699911) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 106114751783085) (lf 116556286296136) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027448525) (lf 8781415867995595816972) (lf 14027448525) (lf 14027448525)) (lf 3277083)) (node (node (lf 47832447049751) (lf 85769960505372) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 1103458883646619656) (lf 1515577) (lf 1515577)) (node (lf 12691900407449987498056) (lf 891794095985967124) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3342663)) (node (node (lf 14966579351) (lf 864790088797077556) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 134703328460868) (lf 4765294659) (lf 4765294659)) (node (lf 13208400238163494748198) (lf 891802890870751264) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3473785))) (node (node (node (lf 73735) (lf 112155286896647) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 116556286296122) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920104516) (lf 6272559594774731063308) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8523735103) (lf 891809489148756016) (lf 8523735103) (lf 8523735103))) (node (node (lf 9731940489) (lf 98966248030260) (lf 9731940489) (lf 9731940489)) (node (lf 12282405043) (lf 954875279242330188) (lf 12282405043) (lf 12282405043)) (node (lf 14430134467) (lf 891789697939456012) (lf 14430134467) (lf 14430134467)) (lf 3309863)) (node (node (lf 84122774184073) (lf 963856090620674076) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 1103489670241091596) (lf 12416622745) (lf 12416622745)) (node (lf 1810589) (lf 6789149499130388987926) (lf 1810589) (lf 1810589)) (lf 3244369)) (node (node (lf 15235063971) (lf 7822338320538517733428) (lf 15235063971) (lf 15235063971)) (node (lf 46734412161093) (lf 7231754255613330292744) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941739) (lf 909835981346619424) (lf 1941739) (lf 1941739)) (lf 85772108652572)))) (node (node (node (node (lf 155659) (lf 85770967482396) (lf 155659) (lf 155659)) (node (lf 30239724199971) (lf 963870381587251254) (lf 30239724199971) (lf 30239724199971)) (node (lf 98530627489893313900199942) (lf 882780298318970888) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906513073) (lf 936838888352776228) (lf 15906513073) (lf 15906513073))) (node (node (lf 352267) (lf 116556286296075) (lf 352267) (lf 352267)) (node (lf 8707709974640019669132) (lf 918839883811356736) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465227) (lf 7010456379322219577356) (lf 5436465227) (lf 5436465227)) (node (lf 3227913) (lf 936853182003937342) (lf 3227913) (lf 3227913))) (node (node (lf 7748434236364146507923) (lf 10201579592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 1008922873220038740) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232775720983) (lf 855765297221861396) (lf 52232775720983) (lf 52232775720983)) (lf 3473717)) (node (node (lf 18143888187405) (lf 954857684640268332) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705591) (lf 1103478676735262756) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018385) (lf 747682203089240090) (lf 53332690018385) (lf 53332690018385)) (lf 3342687))) (node (node (node (lf 1204363) (lf 94567329153068) (lf 1204363) (lf 1204363)) (node (lf 1450151) (lf 100064014434358) (lf 1450151) (lf 1450151)) (node (lf 48933166964745) (lf 792708307113869320) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023603) (lf 7305793449980110340134) (lf 2023603) (lf 2023603))) (node (node (lf 112711552966797) (lf 123154363039840) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040468655) (lf 105561170165824) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 7674584201973245181964) (lf 16040714443) (lf 16040714443)) (lf 3178773)) (node (node (lf 117108257235077) (lf 10201579620) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642841255) (lf 123153356210272) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798001593970114710) (lf 7453277320681902964756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3350935)) (node (node (lf 4228128799) (lf 94566456524844) (lf 4228128799) (lf 4228128799)) (node (lf 4362543153) (lf 1103503966308384816) (lf 4362543153) (lf 4362543153)) (node (lf 6778806307) (lf 7674611231267590848538) (lf 6778806307) (lf 6778806307)) (lf 3162479))) (node (node (node (lf 4630683653) (lf 9329164346) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 1053942376416755766) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758980291) (lf 891787498916200456) (lf 13758980291) (lf 13758980291)) (node (lf 16577642678) (lf 7674737340853250474026) (lf 16577642678) (lf 16577642678))) (node (node (lf 1433745) (lf 85772108333084) (lf 1433745) (lf 1433745)) (node (lf 12953460909) (lf 1053959967663112264) (lf 12953460909) (lf 12953460909)) (node (lf 14027432081) (lf 7305739392490930634764) (lf 14027432081) (lf 14027432081)) (lf 3178785)) (node (node (lf 84023517546408279781031942) (lf 864776897073512476) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 66524816023605) (lf 1103472077786349576) (lf 66524816023605) (lf 66524816023605)) (node (lf 14967005387) (lf 8781559987581718446100) (lf 14967005387) (lf 14967005387)) (lf 3162443)) (node (node (lf 1297071879269629980) (lf 7822284277342989189172) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 13624713411) (lf 134703462678598) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545429098538) (lf 909820588183601184) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3416479))) (node (node (node (lf 1122439) (lf 123154362794056) (lf 1122439) (lf 1122439)) (node (lf 1351106279510458404) (lf 123153356161082) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724082885) (lf 7231790286609372577804) (lf 114912724082885) (lf 114912724082885)) (node (lf 1040481) (lf 7231979461982978293816) (lf 1040481) (lf 1040481))) (node (node (lf 14026940553) (lf 100065759494198) (lf 14026940553) (lf 14026940553)) (node (lf 12282388627) (lf 1008918473562914892) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 6124994653782087483412) (lf 1744981) (lf 1744981)) (lf 3244331)) (node (node (lf 84122707067016) (lf 85770363502620) (lf 84122707067016) (lf 84122707067016)) (node (lf 1414164371814629418) (lf 1103472078591655956) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832804045) (lf 7305676347593705472022) (lf 14832804045) (lf 14832804045)) (lf 3375445)) (node (node (lf 12013887651) (lf 8265096207105371308084) (lf 12013887651) (lf 12013887651)) (node (lf 97926090784102505085681668) (lf 7231790284410349322248) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941677) (lf 7305658340891777351716) (lf 1941677) (lf 1941677)) (lf 10201686074)))) (node (node (node (node (lf 548883) (lf 85771236130844) (lf 548883) (lf 548883)) (node (lf 10847144912192639614982) (lf 100063611666486) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821735768159698950) (lf 6272631650169745866760) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974931) (lf 7305703377987562766374) (lf 974931) (lf 974931))) (node (node (lf 1400971) (lf 117656804704342) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 8265096213702441074752) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 8781343810401557757964) (lf 5302214727) (lf 5302214727)) (node (lf 3178765) (lf 936856480538820676) (lf 3178765) (lf 3178765))) (node (node (lf 46732801122309) (lf 112160387612748) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638441930775) (lf 1053958869091172436) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609976631495) (lf 1071938082556870676) (lf 122609976631495) (lf 122609976631495)) (lf 3178809)) (node (node (lf 86322065875085) (lf 7822338316140471222316) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372703) (lf 1103496268921569316) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332287299617) (lf 855768595756744730) (lf 53332287299617) (lf 53332287299617)) (lf 3424613))) (node (node (node (lf 1597587) (lf 1053941275965161483) (lf 1597587) (lf 1597587)) (node (lf 11879620745) (lf 918834387998048310) (lf 11879620745) (lf 11879620745)) (node (lf 48933703852041) (lf 828737104132898824) (lf 48933703852041) (lf 48933703852041)) (node (lf 1108019663920054450) (lf 891803991590617126) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7527046286980976582794) (lf 9329115236) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226791) (lf 105561572966464) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 7305658327697637818380) (lf 1712209) (lf 1712209)) (lf 3211543)) (node (node (lf 117110136283269) (lf 10201579640) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322647) (lf 123153759010912) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348809) (lf 828743701202665492) (lf 53332287348809) (lf 53332287348809)) (lf 3195205)) (node (node (lf 6375596059) (lf 1053936879261270060) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421873) (lf 1103496270263746616) (lf 106115691421873) (lf 106115691421873)) (node (lf 128658095751330) (lf 828746999737548826) (lf 128658095751330) (lf 128658095751330)) (lf 3482023))) (node (node (node (lf 13221568645) (lf 1008911876090232843) (lf 13221568645) (lf 13221568645)) (node (lf 129204227498147) (lf 1008911876090232890) (lf 129204227498147) (lf 129204227498147)) (node (lf 15772278987) (lf 8191291192222633558024) (lf 15772278987) (lf 15772278987)) (node (lf 2007277) (lf 7305739412282139934768) (lf 2007277) (lf 2007277))) (node (node (lf 1695883) (lf 954857689203769388) (lf 1695883) (lf 1695883)) (node (lf 11879686289) (lf 123153356161096) (lf 11879686289) (lf 11879686289)) (node (lf 5839167571) (lf 7453340366678639755276) (lf 5839167571) (lf 5839167571)) (lf 3293473)) (node (node (lf 118209782161559) (lf 85769960620060) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719541) (lf 1103489669972656136) (lf 106115288719541) (lf 106115288719541)) (node (lf 122060556353738) (lf 7305604289999667413014) (lf 122060556353738) (lf 122060556353738)) (lf 3342667)) (node (node (lf 1297089473536073756) (lf 864790091347263540) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 14161600707) (lf 134705073340504) (lf 14161600707) (lf 14161600707)) (node (lf 131407411962027) (lf 936849882931986464) (lf 131407411962027) (lf 131407411962027)) (lf 10201653259))) (node (node (node (lf 1122313) (lf 9329115208) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 8053899322) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 666609716570521612) (lf 121510062301381) (lf 121510062301381)) (node (lf 794689) (lf 882806687940509752) (lf 794689) (lf 794689))) (node (node (lf 1543675923) (lf 10201530426) (lf 1543675923) (lf 1543675923)) (node (lf 1387139475112869924) (lf 112158642569292) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1531272257522515988) (lf 8781325800401094754324) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3440941)) (node (node (lf 101165338624136) (lf 85770363666460) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953559213) (lf 1103489670777962516) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701911) (lf 7674674279463350894614) (lf 69825498701911) (lf 69825498701911)) (lf 3490133)) (node (node (lf 55528894275619) (lf 963869284760207412) (lf 55528894275619) (lf 55528894275619)) (node (lf 116561924366530) (lf 675614713043927048) (lf 116561924366530) (lf 116561924366530)) (node (lf 13503516619794991923246) (lf 7674611236765148987428) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 123155503644679)))) (node (node (node (node (lf 1138821) (lf 954857684640038923) (lf 1138821) (lf 1138821)) (node (lf 12282355879) (lf 8265006136212335362102) (lf 12282355879) (lf 12282355879)) (node (lf 117661100425350) (lf 6789149491433807593480) (lf 117661100425350) (lf 117661100425350)) (node (lf 679987) (lf 7305739406784581795878) (lf 679987) (lf 679987))) (node (node (lf 9887652997285959254020) (lf 123152013983751) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4228243499) (lf 963875880085143616) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 855760899175350284) (lf 7449731143) (lf 7449731143)) (node (lf 3293453) (lf 999907975236354118) (lf 3293453) (lf 3293453))) (node (node (lf 86321931657363) (lf 116558434074708) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 117655798054998) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976533143) (lf 6789149498030877360148) (lf 122609976533143) (lf 122609976533143)) (lf 3391803)) (node (node (lf 846763051944411276) (lf 954857685714108460) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105565935485086) (lf 1103483074916057126) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101313244) (lf 6272631660065350516762) (lf 15101313244) (lf 15101313244)) (lf 3359079))) (node (node (node (lf 872488965) (lf 1053942377691824182) (lf 872488965) (lf 872488965)) (node (lf 12416589961) (lf 963870383869182006) (lf 12416589961) (lf 12416589961)) (node (lf 1663051) (lf 7674701293364533772296) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 1071947978161979430) (lf 8121147495) (lf 8121147495))) (node (node (lf 385031) (lf 8456552459) (lf 385031) (lf 385031)) (node (lf 1369129474381430828) (lf 963886874261880904) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1513254010252525640) (lf 7453250294686092181516) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 3326231)) (node (node (lf 7822230218758660702340) (lf 810733703289798684) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925142) (lf 8456700004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 7453367392674450538516) (lf 66526963769429) (lf 66526963769429)) (lf 3211591)) (node (node (lf 10671579287) (lf 8264961099116549947444) (lf 10671579287) (lf 10671579287)) (node (lf 106115624304816) (lf 134702925807678) (lf 106115624304816) (lf 106115624304816)) (node (lf 195719848296484) (lf 882790195266093082) (lf 195719848296484) (lf 195719848296484)) (lf 3252619))) (node (node (node (lf 11074183301) (lf 105562445381696) (lf 11074183301) (lf 11074183301)) (node (lf 1053937981860438154) (lf 105561572507706) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 44535388921925) (lf 5682263784414951669772) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941693) (lf 855780692129726512) (lf 1941693) (lf 1941693))) (node (node (lf 1433759) (lf 864790094702706740) (lf 1433759) (lf 1433759)) (node (lf 12953460881) (lf 8053899336) (lf 12953460881) (lf 12953460881)) (node (lf 1745107) (lf 8191237151226128269324) (lf 1745107) (lf 1745107)) (lf 3162407)) (node (node (lf 7895918115861830975622) (lf 954848890963263516) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288719513) (lf 1103503963624030216) (lf 106115288719513) (lf 106115288719513)) (node (lf 122059885199514) (lf 6272631657866327261206) (lf 122059885199514) (lf 122059885199514)) (lf 3490125)) (node (node (lf 2886000675) (lf 963869282075738164) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 6051162634893771505672) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071986469458690218) (lf 104459510726688) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 112159246352395))) (node (node (node (lf 145140366778374) (lf 1053954470104891403) (lf 145140366778374) (lf 145140366778374)) (node (lf 97318390243469) (lf 918839882200711232) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 6272568601973985820684) (lf 130306155323533) (lf 130306155323533)) (node (lf 3219847) (lf 909828285704781880) (lf 3219847) (lf 3219847))) (node (node (lf 10403094675) (lf 105563317649472) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995749) (lf 112158642733132) (lf 103915996995749) (lf 103915996995749)) (node (lf 121510330671253) (lf 6789095454835348815892) (lf 121510330671253) (lf 121510330671253)) (lf 3178801)) (node (node (lf 10671595675) (lf 819749698234925100) (lf 10671595675) (lf 10671595675)) (node (lf 12684992669) (lf 1103489670912180246) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 7305793441184017317910) (lf 15101321431) (lf 15101321431)) (lf 3211609)) (node (node (lf 10773348927598900822020) (lf 98964503035956) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 954875284410613892) (lf 7231799291609604079624) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040943791) (lf 7674638258362913259556) (lf 16040943791) (lf 16040943791)) (lf 10201653350))))))
set_option maxRecDepth 524288 in
private def p30689 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c40b1416580e20592059c093016502c604980b0816f024c05b416180e205820afc07102bd142631c85088a0b18e428245018c721402283c6390a0d0c2e31d830a862318ec18843098c760c220c2c0950309107e03a841e884301d42104f9782d23e5a20dc3d508353a9e0398ea69fe70aec7b846eb8dd6093a7cac1ab07623fca03ccf9500f101fe2cb843700fd3fd62d9803a9fe706247ca8f569fe317a433146f98f6e1be20d0c3770511067e0d08661033d3cf614c83ab057d1bb679e86ec9fdf17c42404f91836a01ac18e8f909fdb0f341fd4fad8072082a211c07508451cb63c6872c8dc70a8c03581b50dc63eb27f5c3191e2d1d5e39787568d831f2c3604fe9811609b4024809e829303dc0a44fe780720ffa7f2c151021d19fe33f82529fc7015c75e4fe1875a0b1210ac06b0429021e03780869fbf01ac18e80c69fbb03c425280e49fb703c47ecc4a701c93d2e7a580a28e530b2c07246e38dc61ca27ebc3ab039d3f5639e868a9fa701cc2104f8d800a3e7a79acf8d03a9031e79a80c69e070a747814fd181e23f327e7c73f0ea31f343a84fcd812e0aa40724fbf80ce3efa79bc0c71e6e052a7e5c2bb0c013efe7df840e9f9301cc15580e49f8f10cc25e407f80fe3d9c0ea4fc58b1a130a4a4c3ab12913f0e18e8f169f830ad43004fbf801201ea7dec31307453eee01f80a29f7308bc3094f63891e019c1e5842d08211b7e7b186de8d5b1ab40634fb780ce052a7dac5cb08913b162c98ec49f671a3c3b34fb184ce0afa351c6a3018d3ebe16d83be9f0f09941604f079e0e0852373cf870dcd3c960338f249f5b0db41c84fab94be19b452e4fa98d1e1c0a7d3cf2700fd3e96033807e9f470a5c78b4fa18d163e7e03380789f3b0eac1624f438b26130a78bc0670d7a1e343738213002a001c78b46bd80ce1a4c35e8f429e6b3cd410c472b8f621caa78cc0c71e3207527b1c7cb1ec53e6e35c86c48de31e343784f99838a0cf239cc7bf0e713e5e07e8f6e8e8f1cbc3a34f4b9e96031a762c0c709863b143514f959ece073a7c9c68f0d353e4607d81489f1f19cc56c47cf855a0e7a126c08f04991c7e3e7871e9f1b1ae43694f8b8eda1cbc3504f898de23e1e3c6869e8d0f1a1c3b64f85966a2d12780c0c71e0201ea355c6ab018d1dc63e787709f070b8c17c4f8185c60dc276bc23b05211bae3758ed7057d1b8e3df86e31e053dfe26586129e733ce40a646a98d52031a7bec2e305ed3dee3368a049ef307041d14f7785b60f0a59ac67316693dd616d83ba9ee70b941c783708d631ac43e6868c9ee312a4072468981ce1a227b7c071038a0c9c0ae4f6185c63d827b6c7cb0dd53dae33a898c9ed31efc3714f678da61a3e3df868e9eaf01ac7ab4f6580d2031c79b814e9ec71bfc1624f6185ee07b41b8471d8fa21c727afc35d07453d7607083a29eb72acc3368ab49eb31bb479e82c09eaf010403c46998f9a1a627aac6710cea2d127a9c5bb1e1f188478787928cf7031c351867b0dfe0b027a8c6e11e9f1f343764f359e6a1b8a7a2c06b1e893d360d5818b018e02847a5c6a30f961a5a797c26d05811a26049805101611a1e06386890d5901f636f86e70cf61a1c34587451e5e01f2353c0c708221a9c3a0c7bf0e813d26373878d0e893d1e38382c09e8b077c10a4f4380f200140a44f41813e0afc79fc6991e7b1f343804f3b8132128c0724f399e6e031a799cf33018d1ae63df86b89e6f1ae479ac7bf0d4d3cce3548ed102913cc616187078d0e1c1a797c00908211ad63e586b49e5b01a4795c0431e5301e4793c0c71e033c0434546c78f621b1a33fc67f0dd93c9602180789e273c4c36f4f2383660522790c3ad057d3c7e3e586de8d871f34361473d8f961cf278ec6cf03a13c6e0e780c71e333c0436746858daa1a1438282c48d771aec3d886e49e2f052403c8f158d6a3c4e3e5868a9e231f343584f0f8fa21ee2782c0971e093c3635380c69e1701a40a4404d85ea01340fe4f098d0e1b9a3d3c7cf0f4d3c1e37380c70d0e1aaa782c2b304bd3c0e0ef82129e031f2c351467f8cfe1a9635280c69de3033406783a2873b12c42ce439b873a037c1cd41ed9de21c720f5c1eb03da18da774c3791dd13bfe04281749dfb055c1a0470b8f9e1c2a77cc63b1df13bee325840b0a293be6173830a9def07241cf80e30b153bd60f3803a9de718e426e85710256140a778c7d10e113bbe2b286629ddb133c30947738f8a1dca3bdc7d10ef51c363e2870c859b0b7c16680e49dd700d401b85b69dd315cc05381a49dcf0de43314ee58566096a771c2b104b93b862f4856508a6120276fc5331dbb135c27a4edb804200dc1fc427983c609e412d4ed98a3e145c0874ed78f961bfa76ac3770cc5107603a841c9da71d0c768c7b10d753b3e06b80dd0075079e0f281e70c6d149e29380750956107220dc0750956106a766c4b501c93b2e24784c08f0f1f2c3c34ec981fa04ea763c56b09153b163e5876284070484101803a8a5b14b431685269d87166c3314ec1894a3afe03a83cd08393af603780ef010d3aee252841a9d7315cc1bf86629d6f189c1bc8eb58ae6198a2e9c5d3056a097a759c1e904b53ac63e187958f9e1e52757c6270be23ab62b586629d5718d431681bf03820cfa754c4e109c600ea753c1e905620882752c40b0871) (ReplayFast.packedGroup 6 0xa6c69351098b963d62883c05f027d44162e58444a2073eec34d51019f26027a808c04f202117e62e585f8a1ff025c15980e48d6310d427986b100f543f607b80fb18bd43ee15683a08d631ac408d50f98cfa1a3279bc0691e6d43de031803aa1eb0b4c1bb85f101520a32376c3c9078e3992126c295057e1bb412650f3852a0774133824ea1e306fc0828164a1df12c421050ed8956434279cc1ad1e7143ae173837d061543a60e082b307310a0e14180e90169439e2b980af034d43961e190490b49438e71283171ad543862d485baa1bf1e7c3c94f538b523d4a86ec56d0b3d436e094830aa1b315a433150d78ad2140245fc4e50ab1050e07f8184827b050c010813c917722fc45d50d589be1402869c5e70cc543461ea841c88031e443d443f787ee009420050cf81d602d2866c05d08ea0f3c1fc50cb8e260bda864c57f0b3d431e2b184df0a0543163b887950b72186c27a50c38c9a0cfa860c4dd0a0942fe26e8502a17b0b9c18646f58f4a1bd285dc1ed1f0542e63268157067d42de2b284530aad42d6159839ea167137c2ab430f826a0c3a858c12b0a0542be08a8192a15b1bf41384279856609e2855c2d50c2542a61718372a14f078c12e50a58122023c84f50a3859e0eea45fc66d117d428625384d101c9427e2d585d0a13b0acc7bc474580d61d143a08f091e1a004410a509b8122126c35150998cbe198424050978aca157284ac05d0165424e8468410a123063c04f508f8ada069a846cfd500f5422e8448e67086a3982844c429085e398a843cceb0b82338a842c0510165420e0df81050309420618b8f0aa077027c81d81d0a0ff042c0c2507d86c2059283dc4e50ac215fc2ab507982ee057283bc3cd0a3e40aa83ac185021a155a7acc26703ba3d627fac5b51fe941ce2b88662a0e30f641eb8636a0df0df4184467f811e0a7c1b6867ea0db15ac240506b894a1072834c13f0ae20692833c4dd0a0141960ed8f251e26084a831c2e70611418624986a2a0bf01c40e280e4a0bb00fc219846520b701ec7c980a0a0b31a543b684c2a0af071c0ae50558bd2178a829cfbd1e053c7635a8f1c8c1f183c33150518b5216f2827c03f1f3d41361508f0ca097038c2695049855a07247ed504783923b32822c13b0286040418450438b2e12f2820c3c7081d40fe2fe80e4a07b03f40b24ff3838a01c47f9503b8d321b4281cc3d107f940de18c8f229d9b0aec76650358962147c2104119813e0464819c6b30d3540c62f385e2a05f10dc2cb8fa5205b3d9c0e8502b8962108a751cea309423a827a1c68f0d661ae47a1807a9e97063c0238f4aa0530b8c1b7502788ca0282812c56f0a053d2e1348f4aa047147c21150218b2e074200dc14b1da2006a80fc4a509a540763058662a037033c066839ea03300e41fd50179ec2046280ac513029d404e3518f1ca02313cc08d500f86d20e827cdc14b1f3605ea806c3cd0845402e13280b4a0130c4c1cc50078ade198a802c1e70415400e347807aa003039c0288086851703f40ae42878516197c1434f59852a3d641274fff8ec612f27fec2bb07313fee1d283989ff33e7c7eec6930e0e0b127ddc68f1f3d3ede075847b01693ed61e683fc9f5b0ec403c4f898bd60a327a5c09f1f12093a375c08f04ce07743754f43823614cc0a543d39e2a3e7a1e8c3d307a218da7a0cf9f1e2a3c8a796c495097d3c1e14b87cb809209b43e5434382be193419e433b867618bc1a147d19e92104203fc06700fd1bae14a86ea8f9b00947d647cb81163d023e2c08b1e951efe0358f06818f01ac063407d80da01f23dec1ad1e59080e09682028f77124c7a147b785323e723dac0911f6905260d681488f6701d47ee47b1835a3eda3d7c1ad1f451e5e0458fba80f7019c03d421380d6084a051c08b0145093e047824e82f702340bd417d811a05f2209c06d082510460368410813f022c04f444581221112207c06d081d105e0368416882b01b420a421780d6085a10dc06b043508660358218829f01a40a7414b80d2052a0a6c0690299110e0488442888f024422340a181160282129c08f04a51126048844884a3023c12847158f8a1c523c8c7c50f2d1a063df86808f031efc3c046dd8f7e1b72359c7bf0d651a8e3e586a28cf31f2c33c474f8f961eba399c7cb0e9d1cc639987308e4f1ccc39347138e661c4a37ec7330df91b3639986cc8eef1e443bb475f8f221d7a3a6c7910e991b2e3c886ca8f571edc3d547a38f6e1e8a3aec7b70eb91d2e3db874a8f331edc3cc46838fa21a0a3d2c7d10f491e7e3e8879e8e5f1cbc3da478f8e5e1e3a3c2c72f0f091db6397876c8e771cbc39d478d8f1a1eca38dc78d0e351e2e3d8878a8f071ec43c147198f621c6236ac7b10da919f63e6867c8e6f1f3439b46db8f9a1b6a310c7bd0c411ee63dd86208d071ee4310401b8d06006a340c681003519f633e801a8cf319e400d407980ce01e21c8c36d036a0a7c1c84ff780ce06ac020818900f13c0e0358f029e4703ec0348f229fa712947e94ee3812e3b8a772c0971dc909e604b82789d7701d475d40b9812602e205ac09301690c3631d830c861f18ec187445b8132116a110c0730441098e04b826284b7025c12d425d812e097212fc09704bd3ace04b8eb284c3025c13045038c72140a2e9c0970ba50576038815c82c7)) (q (ReplayFast.packedGroup 6 0x11c60398d210c2234b46a182a508ba036c015847108e64074637808b19e6096c69582691e8a1b9c3cb482588ba1844237847b08ee40744128d4d0122125c6788cf381b20194014826506fe06146798d0b18d234cc67e803f054a3d32679c07100ca0a5c33d82c10e021a643cb8cef98c206b462e482581b201cc0388065005234746778d2318ca442c24b803f104a09941bf87c5030a06cc0d68d8e904b01cc6938d2301b600ac12d85e11a3609a42e5882499e301c40328cf119ee34cc68b8d4f18f60a5c0d68091092e00fc7944cf180e2019424f8cf11a2633cc6978c73035a022c01f91c899e31704152849f01b601c4032802b01220f2c3aa85c90b9609746788c671a52342401f81ad23933e7c347918aa38f440c0505033831e40ca6cdd1c71b36063465151c7831e062464951bd8d6a3c2a3edd1bd086e1f6c03a85991bd54716038806f02dd470e22985dca3830c741518f38a37f0e8474651bd8fb601d403791bd0b2e30428dec7db00de01d4627519b83b6466a3edc425085a10ac03787db188d46ae1e58442a25f06cc89747db805a00743ed83fca34b036c06c91ba8fb746d4216842b097201bc8d58c3700e601bc6128071180a18e406e80db01b246942c5864d0a16158c3318c150fb631048ddc3b507411f6e032831d05461f6c79c51b98ce619dc42d51b783f216fa8dac02d003a17b41fd5033814240cc08d50938032001c84951b38b5216e28d8c4d71df546be1bb82d5078546b6016801d07f946ae03a806f18b210b474f486f80ea01cc037842b086e308a435c86f0a6214f4435486f90de14cc44a483f907e43828d4c07500de316c2e08c4ea34b037406c807500e246942c551a789ba14aa603c07500e201bc62c8c070a2231428d2c4e50a55053e10d86bb029d468e06e80cb09a63bbc8d0c0dd019617b426950e786fe439a75ac37d1d69467e2b386628fe31ffc3f8840b0fe946763488743085a3efa8cdc2970f7d01f603e8214a3330f1c213840ea32f076c8cac2a50429464e2b88500a32312f4801d0030ecd1416012802d006600e475485049d9f3b3c20e518f896610728c6c0d1019e180278dc1af07523c6a8c5c29b1e191d5622285f70f1a1d528c4c1b301f6053a8c3c4e7230b0f7431b5183819603241e780610075460631b917f895e17541ee845aa2fb1e94384517b8e261f2432a48cf91ca233c08a891ca2f300b400e85a509960fea8bbc4dd22eb193431b517389c20fea8b8c3eb22df16ac2dc51578c9a14a230bc6170c32455a8b6c56d0b4145ae1ad90eaa2d30fa42dc516787d643128adc4530911119e2d485b908ce454e3af879aa19719342924cff86fe17c4057828c919b017405c484f9c2638842e58e28908716ac2dd883fa1961e723f5c7eb109e212a3f5c8431b4220fc3f5882b1026205c440809d116e220406a80d3012600cc00f915511220ffc1d188cd07da0e3c66948438fd6454a41fc7eb1085205e2b5915a8fd745543f5882f22ca33fc40b87eb01aa034c04c802f003e025c04a855d074618c41de865f06ea178c0a0883e916319b44584cff8cc233fa8b2c3791eed1ee63dc84f58eee13d28b1c7770f7134362b9848699ff1fac06a80d305b60e8c1dd47ed9a1a33fc0c58c6a8fd71fb48a883690fd520be336882ea2b717b48ad51618b7645763cc870ea2a30ddc049809705aa45426c9c2e105f11fb63f68d929b430de48a1484f8cda213a6c9c3690fdd327e2b490be8fdb0da41b187ed06f236823f6c3690fce00bc1b4801f06c604e41328093006202544628c9f22ba364c3f6820b0ffa07e46434c9f86d20d8c017801f0272231406a80d30126327a8afcd070316318a64fc36d0746327a6c9c26904d6063c6c982351b194576049809518be09a41358cfd046a33e28adc0990126132c243513f8b5616ea41fc8c50496035406983a3107e44fa462c097118a456c0c5818d1a11456e4628093012e319c0c48c9aa2b316ac12585cea2ab026404a856322a9455e27b82f920d31c4c3bc4da1812600bc00f809520d2067a6cfc093012e02546438d9f04d236828aac4df0ab9454e456866f1199217e42f8671119945462f7828ca29f1eac3914cfb8f3216e2462c093012e02546458d91031e33ea41fc83f071e2312647cc9f191d44fe0498c9f229d343e69d818d19b1327e89f8d0f031a327a8a7c093012a323a40bc66d102d323e6478d968e371c6c3494fbb9f761b4a8a6c02f003e18ec31c8140a29736ec6ef818b19b1452604c8095228f13942ae4f939f261e5a8a2c3790779450e04980950ada0692432c6750cda21928a0c6610785340616d83c0991f34040c78c8ea27f06240c58c6c994b06346524db79a6e36dc0c68cd0a27b3c54785513b80ba02d228ac6150c36145289cc15709ba1404294852b09623afa0f7c1ef03e218da89bd0cf06fe02ca89ac06b03b619e2899c49b0796170420b51318b821052897c0fb1e6d376e6ed818b1b7144b622d8565117d44ae04884990d4544a62c8859718ad07f60ed81fca24f04b418851258b1e15f2891c0e904ee02d2890c1c10309447e73b84331d0144762598420a2370aa413a911983c6096a88bc055010d4456273851d07b218da887c071221d444e2d585bca223423420747858a8e1e1434a510f80ea14b2886c491085a423420a510b852e) (ReplayFast.packedGroup 6 0x1b9e0ff8575185a1f1437387e10fc6167423847e38fc215d4887806f085614342ce8c1311291f8603a806f0aea443c0388c4d189e30042c7850f0b3a2252373c5f70aea443c03a80710fc21b9c21b8d850a1e22642d1854311291b9e03a886f0aea01c474d8e671b0e124c14b823b0dce16746f585930fc61ef23f0c575221e01cc038842f085a38ec6c58c351cd51f1644b81ff185a2f9c5f88575221e036c06c807500e601c45f787c51cce2f3c6c38e37052e40740dd8deb0f5e3f0c18991bb1d191f163028575221e2fbc06e80cb09a630ac3e2849d0aea443c03980711ad638fc6e6851304760a6c3f087bd1be11f16214845d0aea443c0388065186a35746c081b1047611ec6b28c8500861f1261ac49d00ca06ec28987e1182130ae2148dd3047633da608c2970d463cdc3458f8c97df2fbc5f9c5370a7622a25f3c89700ea07fc5f38c2b1cf92f9e03a81ff0aea443c038806f085e2f9a44bc1ff0aea443c5f98897182214345f74c1180ea01c40378c10912f15d4887807500e201bc6278c050a2601bc0398c250c0a46a444b4bf383fe2fc62ba859e97df22542a188988fe701d45f88bef0fe52fc603a806f17e62fc2609c591182530466008c110a1e164444a4c2d83fe15d4887807500e201bc1208c2d18662ff461b81751a2d30b62ba910f00ea01c40378c2b1cfa2f9e6ba850f17cd30ae2ba910f00e201bc2178d790a262f9e0ba87f48bef01d42fb8be7085e10b47404be79cfa10dc73d48a5979e10d45e04809979a10cc5e044718aea443c038806f182a315460285930a262252182c575221e01d4038806f1822313c8948c010a1e22520ffc471114a0c140ff842d085210bc4048be70c2209047404c1b848239da404c8091d32166c74b4be7914a0c140ff8be7085e10a403980711836379473b8d811c6242240d687af052e3f0c18991a51d0d308e0ef87be983745e44524c0f83f20bf45f4d15d0b7d2f9e214842f087240742d2443998a22f1a0ffc471114a0c1403a81ff087210d421b8be71d2110e603a8e9b08662f9c749431b853a3d120ffc30500ea2fa473e831b03fe3a4c0228f9f00e201d46c38deb035a01cc71b80db01b21a4436a81d5074a090473387af07560c4c8df41ff80e201d45f48d87060a37ac0398e371cfa12dc1f0823b087238343a487950e1609040ff8e6697d322941828075086a2fa473a84cb1a512fa61828435114a11c45f4859b181e45e460d4c218c9a44e260dc59b00ea01cc0388de11afe38bc5e087af063a407418991a51d05303e308807522f2422a605c53b0a6622325f5c07500e637bc65b8797808609b4881879697d301d474f8435086e3a546918e9c860b2294238807500de0c145f48c4f189a10c45f38c4297d301bc5f48c55084a2f9c6234be980de10ac2138c4517cf1694404c02d003a13fc397c56b07f117de03a806f186630dc2158c34860b01c4037830502ea2022182c8a508e2312418d8c570bee166c03a806f060a34a462c87f117d2109c5f343058bee01d4039806f005a00741828c23084e0fec61043058bee34a418247018db61c0233dc26d0cf50c162cd807500de31643088605203a2fac182872f18861704625472f80ea01bc213872f18592fae62c859b00ea01bc3088605203a0c145f58c2b084e30b25f5c08b00ea01c40378065052e1cbc6218bff181e312c28881ad093e3cdc6898017082d1cbe037807500e2109c0258c01182206b4397903b04da08ec60d472f80ea01bc014801d030e062c0a08c0b0aa2435a2fbc0dd0b3601d4039807100de01940168c4f16ba30146128c15035a1fc45f5808b1a52311c1e386110c0a30bc8d48c5b052e127c35286ad0ea21cbc2fb85c908b6314c23184429a5300b400e83fa8fe3032c00e87f09a4f17bc33147c5852e076c13687c50146102434d8f690429316603a806f16ba2d642138b5698af132c4524c51805a007431c83fc989301d40378c5918a210ac2138c571892348e2cf8d21805a007423b84ff07f13476014801d0c7618e409f45158a2a170a68dcde1085a378a5f6d02d1e4922be33a88a8914b0c6c450c8a90cda22ba437c07500e638dc4378e348dcf383421b8e0a88e311c403a806f17e21b9c3f9cd45086e351a373c06f00ea11c46a480710dce351c0b7857f0fea14cc86387f28fe344dc80e46e7863611c425b806f00ea2fc406e80cb1152134c45088a50dce10d42a0853b1a7a221444a8477217d1b9e454863f0caa1f1c3e0874b0ef610e41f083eb110a15bc28384d509ba3bec44a447197da10bc21487f117de1b9c2384bef885e10b46a847f197da10a42178bef00e201bc0b787f097df327c8d68d4097db0c6c5f691c500de346c2138bef0ff2327c8d64d1b80de2fd25f6d1c500de01c45f68bf51a2f14443fa4bf397ea10ac5f94d138e861d047688f0d001e052a685c6310c5614aa684c63b1d6933f61b491b899e302347a6431b8ce633c20ffc1db052e010c3d78f9f06361a2c34682f91e3e1b6c0ff91b3042933de03980711c32398c7368d731c0211bc24f82a51cd202443de4cf385463f0a678c66f11912026401866d101120961b381408eab15bc85f46e7805a007431c83fd16ed11c606e80cb09a618148d0882500e634846a185c1054a127c22e80db005611c469f83cb0eaa17242e582631a55))) (q (q (ReplayFast.packedGroup 6 0x7423d84d3226e1cbc331414983fe01047cf814908f9083e105824682931a2c35a868d03fe01040cd842f022201cc038806f00ca05b43eb84051bb235e471283e3029206b407b8e7f092e0f2c107440580de07fc088807102da1f5c34586b50d1a066c216804100e601946eb8d771c4605240d680f702961014203820f841e19f236ec1bb0b37144c0a5420f841e1a8a23ec19b085210bc73b43e3805a00741b5c46f050b431c1fc41d784da076c14b87cb03ae0e9434d86dd1ed207f410982f106260daa0ebc26d013d066e03a819b1baa075c1208dd083af07fc03a819b1baa225406c802903ae061c60581ff112a066c03a8dd503ae061c0398dcb1eae1a4c3838297019600747c380b083af01d40388d5b01ee01cc6e58f570d161a3478886990082046c27781d71bd20a146f083e707c60284651823b1b8e44d404887df08e6379a142c075005a00741fc845d08f6028465141d780ea00b400e84b708660ff468d419b83fe225403a807300e20a140cd847d0b3606b46b48d851ae21f6c7ab86910daa0ec40eb459b912a07fc020807500e601c42cd8e351b0a03dc7ab868b0fc61ad42c687b117e63a6a2cdc89503fe01043ed87e288fb066c44a81ff008201d4038847d0fb609042cd8d748fb716343ed46ed835a01e223ec28500ea090473d419b850a07fc06c80750052061c0c4819b030a370a0cdc1ff031e061c44a8075019601cc0388065003a10cc23e819b1aea35a46418d7f016602c423a82650482360c6b886ed0122123c7ab868b0d261a8c38381cb83960afa0cdc28510de06b40ff818700522254219847d031e01d40cd8ccf04821bb47e1912119a9066e0cd8285112a1fc4065801d016602c42f8856500ea11d440486628fe3032c00e80b3016217c42b2848118a2198a376c07500520a5c15191211cb911f60c4818700ea032c039807100ca00746cd8da71b6a355c6de80b3035a11d46e082410122123c6d883999eae0a5c793419b850a19842d282850fe2066c44a81ff0082036c06c807500e601c40328f9f0d161ad423e8e351b0a370c0a48ff71f220c4c1d283991d1511f63ed87f906d222bc42a419b912a01d4039819b08fa06b43768ce5196e1f6c3fc824119961ebc1898369101a0a5c7e18cd4901b036c06c83988fe30a140ff811100ea01c40378e7b02da1f6c3fc46ed83fe063c0cd847d112a010406c80290b361f6c0c2807300ea38d40d680db01b200ac1bf837904b6393c14e8fc31e2e4024745459b835a1f8a23ec1ff00ea01c46ba8d8519061f6c23e419b81b200a40cd818488fb036c03a80710056063c406837f04b620846b7826904d635c411a8d62850b036c06c807500e20a140d681af1aea35ec23e83b5073d11f614281ad00e201d40d88d89170207fc037811108fa3b0c2cd8c0102de1fc40d387e488fb01c403a8b8123450a1644a81ff00820374065886b09a6468422e828508fa3bbc088807500e219646288b8117822da40d380f7031e40cc1f5880e88fb037406591a109a601d423d847d114a198a142c0dd019621ac269845d112a07fc03a8073050a18443768e1f1c2e08ec5f546ed8c22010406d80d900ea01c40328f9f0d161a3434986b50d321c1c5f88c83199605243db8297058a0c4c7fd8cd4850b0374065886b09a622540ff8041003a00ac23d847317ce3e7c34586910d261b5438381cf0dda0a14058837d04151bb6308804100ea01cc03286050dda304c7198e390536426a609c0db01960074015829705820994058819b04b6304a376c0751cca02443764c13874a01d41d582970582304c14b80db01b201d4133906520123922609cf951b451bb603a807300e2385c6b88e611bfa03dc376913490d722540ff80411f76163444a81ff01b201d401481d1030e21ac605c1851b35300603a81ff112a21ac2b0818f180246d466d843519cd300603a8b690cc521ae0c3807501960074059856b08f611cc5f38c01178221aa600c075086a2f3c065801d016615ac4354be78196061c00e80b10312010406c807500e601c4032802904fa0a140c28dc11b4636b46de8da71aae0f2479280f717ce1a3244ac07500de07fc44a8883189d1f6e2c987da97e3063c0504be7811e077c33e4883910614f4037807500e204440b787f50ff222362bf852c9107044403a8071218e220c296857f110b22142a1888c91331694397c02d003a15a43974897808e40ca44ac1ff022201bc03a8071189e05bc29d880290d7198c3f8c47f0fe120960c387e28fe70c743d747e3a05a3e7a3f0c26d01451b9e18980c688ef1a1c260447183b6084a182c7790e260bf20ffc0dd019600b400e86e7060a07fc23887e108ee0fe42b484d28fc301d403787c5186610d473a47c5885e109c618447183fe0c14373807500de34dc61b8e7d1a4210a473b41ff8dce07fc2ba910f005a00a400e84710ad615b42b483f90fc21f140a0836702751f8660588830a8222623e2c07500de2fd46a384291a8111c637383050cb219848d143058dce07fc2ba910f00ea00b4014801d0bee1fcc2d18471060a1f1474d8deb0866164c74987f909fe0fe42b988248f8b01d4038886b086a10dc7488d8509fe143c44144718aea168c887806f08e221ac217842b0a1a109c44184ff188911c62ba910f00e601c4238842d1c76362c61a82411cd5) (ReplayFast.packedGroup 6 0x22c048860d011e32fc2f7881f05060ec430685d30bde022c048808f197e33a44188039004a0974772820b056a335c6568ceb0cd222e40fc882c8ba7022c04885d3083a338a2e9c08b011e024465f85ef0f8a100c06d80910116174c84388ba8ba717bc0458091011e174c65f46f588b6137c1e785068c1b20c414185ef07621bd422e865d0022000c045808f1036183425184af095633046638cbd1046329c11e8be1085a01ec3458f1f00ca08a465948238116023c6608cc5193616842c9882303f2228a306c3b1011e022c32e88310dea11742f7881b0cbe195c22d8039004a0f3c1ea820b197632f4653901d0116023c3068cc09037206c40fc0e304bd206e22d803904c120661fd85008c1b109443981f9103501f62e0807c876320c4141860d103203ac32e85a1076217bc048808b011e21f472a8e511b9e164c411881d114520662f786f508ba02d402880b7030e000c05d8091011e211c72a8c291b9e3e7c37dc6910daa16562ca81d08c1b20c414186f508ba197437d80d101d6116c01c8025079e0f6c2ac85ef0c1a02e40cb85071062082c40c46fb8dea117432e85ef227602d4011802500b61bec22d80e30946097440cc6f50cba023c40c881f1bf637dc2d08dc50b26228c1f68886903f207c43983e71111207e0fc881e90330244045846b0eb21d8438e86fd104e20621d8c6f50cba0244045808f0761209e046808f21511bee02c85088c1b033c068825d0072116a141c8310dea1974048808b011e0a0c1d8c827116607e413886fb0ebe11ac1f083ed21aa222a141c8310dea117400180bb0122022c04785ef106e20d465f83b100b602d414180b901ce390c0c388a4876318342f783b0914b373c7d68c28876302440478e43011632fc05d88a501d6039c7288dcf1852394c1d8807e914b023c0488df5011632fc37a845d000602ec05b80b5030e01446e78c2917da19dc03c48358bde20d443ec0cf04bd20d641885ef106e21f441a487f896a0ad40724835811602440478603117633ac2d885f50ba21eb437e883490fb1bd4423c45d016a008c130483790621bd42f7845d000602f4046808b011e12b422d8039004a0f3c1ea8553106e322c6d58dad016a433c14180e71b5e36a46c88c09084a01ec349870707620b1241bc08d01161f1412e80cf056a02d464b8c931912170445d48278bde209a40fc3ed103d20d6045808f105a20cc45c48198116023c4238819106707e413846f58dea17b443e46f58bda1bd240ed0a503f242b43d646f58bde022c047881d0bce07e443f82710dea4292418c8350bce20dc85287a90f2216ac2f688310b7219741f083ed21aa20ca08ec4f30239228618c8470913318d41a0489582c640f40bb488581d602da161c2671e7901f6849807c839b1d9c14d8f0d098612fc0e6845d20160b0a441c05f028122066878dba90df20ec45b8813110204541f68b76881310246528d9c90d715a428148558c9619043238b42904b193428f834090432b841f48afa901f2c541f68af88cfb00fc33e480d80de039c7664809886e165c26147ff8d7605323fcc1db0546084a3fac0e721091fc602980fd02ce04ea3f4c4df0ab11f960e181428fc70f3475d47df91e623a41a589368fb70f2422f84428faf176489647c583d23b8a397c2a3062a031a33ed1011f3d17de193909c88fb04147b744398bd216cc22885dc880f15b41bf8d26880b01047cf41ff83c208820cdc277028f017405840cb80ae021a032c5c1232900b6038807300ca066c0ff80cb005a10bc6b5806f085a362c2148d81048235cc0a38c85008204440b78d5d0476063c0eb8d64805b01c40378111180a10ac2138c0317fe46d40a3824117ba2fec016872f0b3e01c40378b4b02223b0c0b78bf70476063c5fc87e504da0dfc3f4402d805a2fba1f1c56f0a0d0e660c39120843306b479b4149862643a20a3cc510809036e0458091197101960a4819b01b610b4217842900ca226474b4065829207fc06d819b01ee0444038806f02de11f41f180650afe1fd2032c1ff01b6066c037811100e205bc3eb8429085e01cc0328407028e38c460d8de5211206b41cc41478336101c205814903fe036c037811100e205bc3eb842f085210e4065807300ca10142fb8dcd0482374c7ab82970d163c7c3518147043117de2c680410bee06b406c8029104a06122fbc06f022201c40b7819f0fca10260c7818919290f8e0cd842f085210e40ff81111d320f8c202840888fb15d4289910f0fe910260cd81ff008210bc06580731c7a33b4750808b07963d5c3459135047638420a4c1491152032c67e8802829319cc450402d805a0074204828481b707fc06d8149033510263aa88850a7a150445441498a22220a06dc1ff03360444038806f02de036c20487fe81b701bc0ff811100e205bc3eb8c1500e63094065819b02920c4c18e8c41035a01cc0378c2501ee037406c8065048230bc14b86a91e6e1b542858513180e162c06d80d90b1a3fec0ea41498fae06b407b80651e6601cc0378c25052e090461740cb8bee01bc0a4819b01961f1461b40cb819611740ff806f02922d542028be5008e01c45fe80f7181a11f40d68bf10a161a6c35c814a819707fc08880dd019600b400e84d307f2327c23ec06f00e205245fe819b03fe04440b68d17186d10168da80dd0196)) (q (ReplayFast.packedGroup 6 0x17ac2b68ed49cc324844878533124d2c3e545853b15452c16730891e959f132c2d248d7961e0d2c4dd48d591ae150446a4ac5958a150429a8ace958b2b1429d8b049cc72a0429d8a949cc32434299892497d32fa417b4e558a56415c2924e538b5645a2728c6451645393e06780cd074139264d881f91401390e22f91909c7f0f3420f45cd8b56173243ac02d10e938f63e1865486c70d8c7bb4e3b85c2373271cce0b061113361f684cc9c6f262c33889b89c6b2b94719c6711511360e2b685a4899b0fac55d44c5899a131407248e59b0623926f5cdeb05ed38c60fc8cd5222538be16683c29c330fcc2834e178eda1b62708c35d1ee9382e1008209007516662cc8b969bf719341b08efc9beb17b42454df18e661a5a642cc851bc537be0fc89a490630d9c4184d7189aa35c26f5d15d222537a68b184f89bcf1aa43c585789bc716ac2e74dd783f246dc1388dcf8dfa1e726e6c1f9108530c627c8c3122dd372e0fc8d369b8f41c42114dc5986216fa6d7c023006a36ba6e1c059027d37063258dbd89ae1ee248cc9191209248e49189089b77038426944e789ce18da6dac43f07c212026d8cf110e7d248e2998922923314dc48c4daf827e068a6d4c4ad08b5369e1f38ede9b47078c6d14b0f869e286a4e9c53f0a8224224dfc9d3069a26fa570cb0f0a862b22521ca430a7a28b254bcda7152d27be4f789e313f214f44f849ef93de2b842a189dc93df27842a089ee9b4f150c5404a39947215045154d9b9252237e486853d123d23766d488dd11be0d344734beb95462a2c77d8ab0960312b42c549bb93e2273c1a689ba9583366c6d34abf95822fac55f8dae95832b046da8db095832c04586853b158136d629a8541159536ae487866d121936a66d48dab120136c656b8533163536be5838537158d36b631e86430c7e29326d5c34f069223c26d4c34b069e23b26d3ca4306922a9a6d1c2a904b936761e7845a9b370d2c1a78a1e9b2312cc2114d8f80b202c26c5c2cb048d36262b190d49b0f187417d4d858ad216826c1c34b11dd3606386879105f635ac2de4d7f8cda24fa6bdceb10ca935de2b184df0a02431c6bac3cf00c20fea6b9ca93013a26326b8c3e10a0135be1a4897e9a6734cc8894d6b87c204442834d698ac6137c031805f0a0d35962f790aa9ac70b4414844f589ae0fac8b884f50f3535161f68d449abb08841234b2d8ce62cb26adcae51aaf19bc56b4ca797ba329a6a8cb3f0ce22aaa6a7c06307f935361f690c49a9319d45494b339f0a19b45994d4787d6351608a8ccf22253306660879a9a870b6c69fc369078534f64f5866d13d134de17082f69a67457417e4d2f89ca432a656c96b195934b607b82189a5716ac8b04d29a2e22732394c2dd0e51349e23591530b79348e235915322dd348625b85f30c25346e02d80b89a2f0b6c3094d1385c20d2c17b4d0f927e19b449e4cfd89ae13da1edc3db230933de4dc866f135133b62d885f50b9933ae04e846a97bb19cc5ee4ce98cda27fa673c1f9013a09c24b5c67312d533961f6916e95e32bc43378afe99c72cfc3378b2a99af016c0594469896e11a266ad15d05f532de65b8c2b8cea30aa667c79b0f3a1c4c3bb861f8c3e0bea663c2d10511187e30f84f8998b03ac0594cc18eee13ea65fc64115452f9e5f3866f0ce62c6265dc3ed0b7132e61ee85b6966719bc5994cb792ee19c44a84cb3952219c457f4cad92ee19bc4b44ca7941219bc4fc4c1589463052652c4a308b5328e1f68edc99370f54255845a992f3a3c74684251d0d258e29a8962992b0aec3094c938ade11bc86a4c8b85a2184a61bc377186d32261e78500990b1ea43c8916e980b16a46024bf9990a19c45fc4c85953a19d458c4c018ad63002641cf551eb5316662c8c5b8ce619d43368aa898b331643388677166d316655b866f154d314e6298c578cea22ba629ca090ce22762628c1c1073d312601b8025027d30de1678290986b139c01d4c3389f230c63bb879a85f31f0c385877105f2187c27b4c2f822a234a55fc5390a862afa616c4e90c6d10062d5840122e130ae33689529853447c61b4c258c46198a60dc4c7182b12bc3094c13912a05d2606c2d30521302e02f8290954b2a94338867716592a96556866f15493026338867514f907b685481ed1ef9100620085d0980f301c3388677161d301e54b866f1539301620585c296d32da44fd867113a5300e1f58ede9803132c2d04a079ef6281a5ffca710cda29ba5fec0691e712fee29e853f15b50c1618284fa97f319b454d4bf793e619b44f84bf38cda2ab25f7c2d517dd2fc60f482b104c52fbe1bb83be97db03fc0a04beb8a7a14fc2988ad0920f14f4298890692c32584336895e97cf2c343368b0e92d719b44b54be593f22f7633689fa970319b44744b698cee22ca570c53d0a7e278a45dcb890b262f22459c9d9115f19b44ed48a9838e41e233fc1b50cfd0476027811c8faf12bc3eb48a58116462a451c3e908cd222e249912491130a547a5480d812620323f0c0490fc1221e0db817c90fb15948ad48738c7245da0fec04303f9211e24f9130906f011c8484835837242023dac49b0f691f6e24787da90630df486d419b81d2066a411c04717e1207e0e48ffc903703ac89b460d825245aa2e9c2b11d650a0e2f382828763016c10542838762) (ReplayFast.packedGroup 6 0x48b607f81030ab1418e1ac9062a0db132c836522b831e3232914c63b0c6d3d2633689029d3318b474c431b9e920c6a52dcab114b60e3c511407d893e01f2913c511234136660d786ac9a230ad41314d05894a1082650c56f0a113246648818d03123282648cc91031e3662681cc771a0a062c68a4c9d9a06062c6884c8d993a062464647d183be127c3e85225916e20ac0fc883aa447010c03d52218daa1c1290fc03307f5182e30585a4a43b00fc04f521b8cda24ba90cc0fb0295485e1e783faa42b11bc6ba521386f20692908c1ef04b5483e2b4859e9f533ea415f4d55835e3552906c03f00f5482e7b381d49b3b128c6ce5209830a47fe01091fea40f0b941b85205838606120b1c1c702c5480e19983290781480636186d0849b0774133824c8dd731a463186eb18cd47fe01b83fa9e6b06b479a8f0aa3fb0a5416251fb8ad22b3a39dc73b0d4142060829080a3f3004c3dfc0190f7d410e21590429b530f3c6d445fb894217ea851c377214547de8008246834317bc0d051f588a6425a8f9c0fd02c147c608a8d92a3cb055c0ba4999a3ca26627f3c0631fce082a8f7c3791a8547b624784bea3d7018c10551e99e9a00ec090830aa3cf04d487551e58cda266a1eec6310ab215741ee8da8a3c718d43178528a3c315e40bd86c30f11477e12490288bfb30542fe85dca3bb198428151db872e0f028ebc37523ad47661af83c0a3af0d5c83151d580c633328e9ca4b155e0d2450051d180ce3c028e7c04101f206240bd8e6100f537960dd850f1bc9466624e9198a39b124428891989fb303bc03781c91fb1472e04b82b101c9472624b83cb081d471607c81ab02f5097e21a846320b507c612f825b03e2177280ac59103620742358c0410d61083e0dd901480570f1c21384f307dd0076039806f003a00ac16d820e8fd3158c3f451c1863a39ca8dfc5d908b546ee0e78f679ece01ea773c5711dcd036606c80290cc646e61bc8184a36b0b8c34150f9a1f201ea8d6c2b5235307bc13151a586f60b9c1ad830aa3470a6c1624fa386323e8a74ec37d1d390d8e1ba8362a16315c4858480d8392203243ec5e910f942462b090908303159c0c041cd8e060732799c06b238112160348f328907121432e84828fa317043e88064a34306b46f2519d88664656022807aa22346742168ed10f62005c0029110a25f0234897519180aa3bd2163c2d3058e03928c2c5690b4945e60298086a2ef0dec1028308a2eb04547c1516b86f6198a1fcc06107f139660ab8172981b02946064e039cb2380c6688f071c49458e04980990911456e04a80990ab944e6876906b090144de0ac852b1ffa14a2616cefb1859443e8878a270696276a89ac151068144c610f8c50a25318b4317810e94a3294455b83491411447e07380b49bbf447c6294dd39ba6397c1d68ddea24b19b454b511f8cda19d41a58a26937f2b044df4a2993de2a141a48a28a21f0d341a789c491af235c4dd510b98a20cea881cab10b622ad2880c6330c560cfa730c6c30d192c16582866d1cc1394631e8e50a1b7150429a8ad2a1ab0de48474df98ce237e45fc48eb870e23aa865c1c9073d43163388ae0a15b02140794a4382aa05d2514ca29148542ae0d381a501fe441a7dbcfb7156d139e32684e6964b215459242c9851e0a441648262a12704ac2cf819f0aa2140a6fcca890a662a82092c37d034e06940928df884df092c1374e639cc614d42a08a82a12315fc45f4ff78cda19d44814e458256431a700c40b165137e604a803a999b02647fb4cc399863914666826b1c01330e6fc826704da330a6fcccb104d237e24bec38b070e25f273ac4a70b1506060c08e74a1170aa412f508989ca45d2843c2a904b54216125836e9b7703346dd5081837e057a813c04b204d41e60f18260a0af06fc082815c9fef0f3c01d4de581ee052a6dfcde5188e35047fb8dbea07b0b5414483bf20670acc131502d8cda2b82805ca0512f140262e5824e94730d0419e81c502bd28a651c85431451394642a8e5096032c042ae4ffd896210727bdcf7b13713eee289912e9f6f29f41c28a509f5b14b455f4ecd85ce45d21a1c343067528ae6d4855c82ff05fc2ac4a29945228ac29f8a2c9d033a047664f95879a3b3a7c6ca5f04962ad27c3c8a902d93e161a081090c6d28164e4824b14093dee5a2824b14f930b63268c2c9eb7178c2ff825a9eaf049401d4f55932214fc4c74f4d85d20bac01d4efb85da3bea7a5c05d1f6d3d164c989a90a7a268279cc1c702e939ee2728e7a9df70bbc01d4eef894e134a771c9050a7e2422608c06b18213b3652e838f14493ad61a0833d056607141cf4eb394f617d453b4e95826a0c42747c64d09d20bbc31b4ae19d2a3a3c5704eb18cc615b462c4ea18c9a3bf2686c0af1a193a7e0ab833a9d3b04a41884e998c6a0cf254bc903126e0d3c4744a0f870e0e2c5074a43948628ea542ca8515122a6c29e8aa6950b2a5c2a0853f15093a565728b190a7a2cda747c5410a7e2b626ecce731cb20eac6ec4dd3874e0ea46e94919870a23e2483c9071231286e529838f14353a061c58387142d39fe08081030c6d39f62f586629cf7159c2ab4a1185c60b84508467f83be19fa73bc0a5034939d627685589cdb161c0ad852e964b18fc5924e6b8bd60dfc734c56d0cc5399e7b686ce9ccb)))) (q (q (q (ReplayFast.packedGroup 6 0x4236634829b085a01f463284910452318c021807b0d261a54383876d245e0b1282bc42b18ed403e0b58fbf97b63ede2178c768bef31840d481ab036206bc62f8c7918da415c878816b0a16147c5ed8c7718e210bc2fb87d18e821a3c7df45f7a0ae1c0c2fb8c65056e403a2fbd0f10a3e17dc6338c7120ae05ac5ed8c77085e142c3e88c7b103e0e941dc82c518d11f463e8884700124232771c06518e13a5e85d8f809b370dfc7724c8d892a41647d24c5586fe02940d34c478256050a53cc5032162050a53aca75188e10b474b4a75884a10a462a49d39b363b8c4e985431235296e1848ef900be04ea08bc5ef05a2045a510cca7022a32b23f6cc8d0fd90e1652d8a79070a293250aca49155a0e1453a4a13942628841c78a5894270e2c1c38a1292fb296c1c58387142924664be8981070a2612481c5170a3a07aa479c8eb1232240a475c8eb11e53a067408fb6a2af33dc6b0c66d190319cc4d54c7d98fa09ac1338c8098fb31f41348d60a1f30f548c750cd9536254408a89d8985f30bc490507d8a4618da801c15b22ad05fe2b3817e9bb3374c6ec4d4ba006352c2318c74a007119422f8c7284a70db41294f89a0060a3a77ec1ad0a22053275cc4910b2e10ac2614dcfa4ea2f526c6c0590281343622f828f0b961d943a884449a0f01840a0428f88be47b2092c125051d340e21b8cf9a006130a25fcf8b097d326602e925491db0f3c1fe45f9854217e2475c8eb11d930be61788e8984f03bc8bc4a69947a29a41c28a9c94db29b4520838515453066705830c982f05dc83e816e97c3135c29a84f68813102468148b18ce622c2092c01f00622f82013d155004e024c019802f003e00c409d813f0ace04925f1c093012e3e225f0c2d104152f7e2b2855a978b18c42f148c5812602540cf88c4972f17c475c4b87813a11b23f5c3770fd5231646287e6952b457c67c4a89993236340c68d06900b20145448bdf04ce2f8a544c26904d6306250fc5610ab9253604c8097206122ee0c581d0900b2f8460b826d184d19e601b84eb212e16be90285568b5b04ac8734599889616042ab43b1851e03a4059411786f608141444113822e196c0888347078619e42cc834f1006044c17a834b0b5a253431c8a95153e2a0c1f58b99178e196c32c81a700b618e431d83f707fa439c01c83b08b5b196c1a383c30b5e16b43398a1e8b3319e417a8113068e044432c865b0c72195c31d8805022e0f0c5508aab153616bc08a8aa712a2069c54483eb0b5a166402d88bb178a43341fe8039076234341fb48bb8cb619640d3805b0c720f0c54d8aab15120fac31d84bb1522439c1d8823d006a00e40b688a907fa22ea2ccc599170d045e0898117068e04445cb4117822e19e2402c679022e2014088834702262e5e11b8176900b200c94348018c722ea47da8baa8cf316bc31d8ca68b5f19642d245ad8c4618a477e8157046605b21f2c66d13c909fe13b86888227044c1a3865b04fe0f0c93f427fa4ee49ec089411785ea200c5cc4113900618ec47382f5251209fc08b811304722e5a13fc2371731045e11c8b4e822718ec47382f52512196c08886590c76239c92681a70c72247c089811710022014496880304fe10cc1f283ed21f224540ec90e707622e6213fc63b11ce18e448f81171f3e1a2c15e865b0222196492681a70136044c4008805125a16b433c85af1b9e2364873827f07ee2e4a2d6c2bd0cb619640d3809b125a18e41e285ad1b9e2364873827f01560ffc5c94dcf84e6373c2de52898cb60d1c40183c312024a1e5c583ad17594936926811511a14a1648092838ce224da940c20d048d49fe31d9124a4fb45443f5527b8cda18ec47452798cda2a8a93bc80305ea08e45cc5275885a2f3a8a9d15316352e3e5cb8611171d085e0ed8216a4e719b458951538cee2a827eac46d22a616fa4ddc61d05ed237e39e877c900749cc4dd84f3100619b493989bb09e6200c2a0890e900718e446f880292533f548e44803924a196449488030b4a18e426583f70c0a2f2a401c937100649463388900900717cc93188030cb2189432b82db0c26167c92884d10b0e43fc49885df0bea24d2939c9bb0c72248431c866d123d49c678785b8a4df07e441f526d822205da935c435086e2f12934c6991045496623d83f69bf311ec84a49bb8cb6350c92c86591bf2167a46bc8d7137628ec1a48a9aa4cf1964932c5870b3d498e32c858509921672930c6050b4937e692c857f1bf1497e08a8956a1b719d47314df9a1b619b431c8df8a1b718e459490db161149760e4859ea4b705bc1228170a4b3316432d8d4297f718ec31c89ef1e8a07e4595cb1117f62caa585c541161539661b08e5895ab2b545fd8ac29617150c585525780ae3ed292ac6391f69494e494866f126d494632d8faea49f239c0fc892ca49b18e448f524b8ce22ca2924c66f1685491e1fb8b568057013c015494d8c7218ec54a89d1022a2532922c2e32487092c1b950738c720dfc83952418c720cf41a081c51f0a21cc0af523fa12e48f63f28556a4770e0c1b750198046406291cc059017130b6616803a8f970eac14c87ca9f533ea4792523789ba48d632681570a5548ce31c85630cc5447e028911ea19f016c8675231993e15a4915c0610a0136561c782e506dd32369158c8d031a3652917c6770985) (ReplayFast.packedGroup 6 0x5561088bdb18c2166c6388fb118ca0384066841d084243b401283d70a1631cc043809102aa31747998c6d038207242af42118fae3ec463282a3042231b478a92bc8faf166c63880e10fae2b2e75f8c6e8faf011496746e580f6002420846dd884a41022cdc25318ea166c62e8c61038e31e42c98c770b4610ac286890902aa2b2a2cdcc7718c2094c63a859b0d7e1aee3b68eb88b373ec46328efd0b361f5a11fc23f18d5094e1298bdb1f6231941218c69052e3ec46328f9118f243e4372808d001e317c0df81c118ba31b436e831d0d753e467c881c718b93e460e18c5f039231b47d88c65063a3e4435dc6bb259943e624e90f918e14b366368fb118ca094c5ed823d0ff2318a372c25317b608f46318fb118ca01ac0d486a90d563b4478492cd0dca3172966cfb118ca0714636824518d60c5423846e584a62f6c11e8c631f62319403581a90dba43f40e08c6d0dca4b0a36ec25317b63ec463281a91e160c6496142539f62319403581a904a631b40e281c10392318462e8c5f21fa31e404686dd18e243e49668ed1206e1ec4635850b04821f8c6348c6f052e011479452cd84a631b40e48c7903821b7463890f918be02347d88c6500d606a43488f2518c64b3435450f98942126463d90f918e54b367d88c65052e4b6236ec25318da070462f808d039231e40e28c5d21fa3ec463281a9093a144c36e8c111da231a43488f2525b9094e7d88c6503520a8c96d8c5d037e071c62f8c7918c202341298c6925a64b7c36792cca5bf3ec4632806b035244ac3518c730942127463d90f918e14b4e1d4824118d5094e96d8c5d18c2071c63c81a907564b3496d8c5d037e317c04681c718f23ec463282a300d606a436886cf1e9e1a8c969849d18f6094c63852db9f62319418e82a318c21fcc83292daa5bb08e463152db98c64b6611c8c689e2b3c547d252cf9f62319403581a91e52023462f81bf03824b3a96bcfb118ca06a40e381c918ba4b566798c6ca5a703147d88c650352128463c81c703924b3e7e18c6c8faf0c746364253818a3ec463281a901c215d424c8c7307aa106c7e181bf18be44b43eb85c918ce077c1294fb19f624ac2966d2cd03a93ec69658fb1075a31827d8cfb10e061a3c96752cd8b2231da7d8d2cd0452318c7538c67052a3ec22cdc1a9038a07040e48c5d21fa166c63c52cfa59e4a52968c29504ce3c82967c2291e4a318a966c22918c64ac41198bdb00860c4c7cf868b0d6a4af463692c9259708c463552bd838a070495e8c5ca5930e9c14c8fa904ca099c2e98c66a58f08a463152c58086318a961c24518d54b061188c64a57f15a428352bd9e46317a95dc22b18d544be89792b98a1e31da7e2c2951f8a31a295bc1c502c94ad61118c62a5670f2422252b1845e31a2372c31703b60a8c10986e51ed23b44786800f1e15086e1b6817c829f06e4034831d029e3c347b28f69002a086a0a7c00f0022053a957c1ad035e31741998c6ca447077414e82149e273c4c03d4fc581da2f6c0218c6101e231d406781ad255e31947e2848f09224ac46398c710442106c189850b1f3e3c540a64fc581da2f6c0788c7518c24abc63281ad0086023c06880cf16c63f1463892b304420c4c7cf87bd0d160a7c35a8c6d029a0cbc19a850b1b8d3f1663080ed17b603c463a80d1019a10b488885132446142c63c86950eda3f142c552b38072034420e52b196c6123c248849318e631c463c890308354abe04781ad053a41943de8feb19e60c4c249849518d631b463c8c7b103f0ee440f4ffb852a099c7fd8fa8a52f142c28992969d8b124c76252ad8b92098a955c06f01da039260bc15702a201dc0668c16a54f061c0c24f1b835e0a64351472b875206bc047829f0d523c6c395818707223f460c28c5e865b023c14f8f0c86470cb419146e3852e0a746348fd118cd0cb60ab8b63065a31d43718c6d06620cdc9548c71093e481415d8c7a865b055c248848f18e2106c639432382ae12345b18177065a0c8c1938c6d0dc631d4248927e8dc7055c0a881530dc603bc60b46e382ae054c038831318ee2d8c3718bdb02ee0ca4196832318ca4a9c63892a9a0e23aea953c0c5091a10bc24b849f18e631ec04c80e5056a319c0ef915f84263c4c7d246e398c2055c0a98071062612340b58c6b075234146388497093a127c6398c7918f6026407282b9056a319463386e322bd43de1ea8eba83c30f4487b403d80e62d8c7928f9f18c600f40f0804500760f446374fe1a0ae090c6348fe10ece3ae463b52a586663192951c1c702bd3f8694f87412392142c7b48fe1035e06b40d58c6d18ba317c87883130666319423892a1847a318a7f0d29f00da024424786a30dfe4a7c1228fe118d54a7e14b9290a5330a5c248806d096a12bc63c8c73012231840d88f0d0e82415c94c529d875a075294dd057008601ec345873d211a31ec25a84af18f231cc94cd28723914a5e0b28c5ca40b12749028c78a52b08cc5ed5293848631a2948c23318c94a3e2888c76a51b4a1c63c528b856a12bc2ec845b0072098a944c26705814a1e2868c76a4ff371c6384c23811e308a874cc6721d2317a93dc01900c949de9269275847a2f6a926c2a5245f10b403e4d9d88de3672902c497092231cc63a80991fb147b60de81b522f3457c63c4fc39f8631728afc55318bd)) (q (ReplayFast.packedGroup 6 0x123401b80210892111c1e4845d07f631ba19cc48d006a12cc2578c7118e60f2c785421b845a3194035810518be023416980f5006a06d419c83930d8e086c24684b3096a12bc3568c7118f231cc3ab888707960db41c88448843700bc01480bd01ca0e4c3638339020a317c0da822d18ca042408380f5006e00d42bd840d18e617ec131821b18cd103601b83390cee1034638810518be023416981b5045a31940358107021200bc01480bd01ca15ec3568757079618042e484488cef0ce40828c5f011a0b4c0da822d18ca01ac01b8107021200bc01480bd01ca15ec356875707261b1c07a803516c631e433b8c73110e0db463382630bae172431b8449079631c42918d908cef317c2fd845b0aca15622fdc06b0b92176433f8c668af72d8c2bd8c79093a12646388c731b223e4483e457b817a2d8c2068c71092231d42bd849718e515ee26784d122fe18dc290858a881b147c6c843938672041462f81b5045a3194035808d05a600dc354839318f21034248848f18e231cc28f841a881b00dc19c810518be06d404682d3045a319403586a9005e00a405e839318f21c1463a8fdb18c23e746344393893a463c63843918b92098c633433998f6041462f81b5045a3194035808d05a60ce43548f0d0f161d041c8850b072631c42e087bf082d0e4e285810518be06d401b851f18f231dc334888b20d631d21c8c10518be023416981b5045a319403583390d561e3401b839318f20e442e0841f18e10e4633482d30bf617241c84393845a31940828c5f011a06d419c8037205631c42e083930e5e31aa1c9c22d18ca1704035810518be023416981b51e1a1a3c3a0839302c605ac80786e517b50e4e1168c650b82041462f808d05a606d43734391820a317c0da822d18ca0b4c01a826318ce308c19cc107020a00dc2508495093e31e463a8c711db23aea116cfdf18e201b40828c5f1f620ccc63681b5065231ac083810916c60ce431b8313011a0b4c1c98c7b081a31d424886ab0e5a0e441d38c69044608b482b8c6317b6010c8e84391806a0e4463385d71a2110360828c5f1f620c4c1998c6d065231ac7ef8c71072631ec03681b502a2056404682d3005200bc05e84a918c203941d480f101de480c5ed88ff11f610342058fa6872701b40da808d05a600a40178035017a127c35586a90e5a1c1c3c58f3518ea0e4c07280f118c231a479083a904ca0e4412d8c66872731d424f81b505a6129c63c8669072619dc2bd4f3584663cd45ed4fdf820a3ec40848159006e106c21184b10abd3ec601a82209e6b08bc8464f0ba55a11225feced31e511b8e0d58c6085a70a4c01a82d304420bbc1898bfd18f61b8c1698b63045e31a414a829918ce31b42eb8333066a18dc62e810d18be4a547a08ed380864b1a1e9c04307a63c2a5fecbfd05a51b8e16986e318f62ff614d92b08dc70b4c14980f5006a1b8c25484b3096a12bc63a8c7118f231cc110831320ae2ff462e8513041e3b4c8e44bfd806a0b4c149822116c6042419c833318da46b45fe46e385261802169cc65052e31a405e802f05261b8c1518c6d0052039414e8c67006a3b9416990b48dc700a463286e318ea0a74633829718d20a8c63682a518f60a4c07a8035017a2d8c25a8c7907460e7c131831305de31841d283b90bae164c7c283371e6a3172371c2a518f602f425486e29f2312bc2ea912c9ee306c46304ec583623b12799c06900d64a9462e4efd892a127c24d8c7518e231cc04c87b29a9706b407a800521fa4a9c03c4bfd853e319a433cc6118d606b441a8f0b18da0c4c72747d7837201a4345800f0d460a8c14c92b118c91e3e02192b48b3712541538f0c882b31940ed8c7100ca1ba47b48747082a4a340d48c7518ee319463881db00ca1ba43b68eb918c1105624f82a50b8201ac20b84150026166c63c81a920ae31d22cdcc6103623c3225cc2af1ee1120e150900884a708bc63241a9a52608f4631814f18e24a7c119824518ca31ac0d4823f8c0a31ea0d4cc61075a076c36f8064829f3ff4012814f048a3af40b8851f1a09053e1218c69253e31841ea8c7301220f346378c750906352c2478c770b2e10c425e88670ec61a8c0d6903518b902f60d48fb118ca094c63a80bd0fae2f6c630823f18f2071c0e481c318ba31b462f90fd05460c7404684850972053a11fc25318ea1f5c5ed8c610b26124c7d88c6500d606a411f8c5d038a06fc6368c5f0546023435486d51e6508fe1298c75092631842cd8c711f623194070823f038231b4151831d084243b42858c7301222ff211fc7d717b63ec46328efd052e31a411f8fb118ca317c1298c7518c2164c249859b18e206a407090370d7e1e3c210850b0af13bf662f825318ea124c89747d7817a094c63a8155886e31da05ec25318ea02f42498c7902aa4b5c5ed415598ee3ec4632825318ea02f42498c79039231b40e38c5d063a31840e190fd0b2e053e77e8f34817b094c63a81a918c202f463681c50382072462e90fd18f231dc287814b04221afa05ec25318ea05543eb8bdb017a31847d88c6500d606a415186a90daa053c62e81c718f2164c799c1d51dfb0eac1d4823f18d1053e7d88c65017a06a41518fde817b3ec4632808d017a317c0df81c1038631746368c792572053a3ebcc6104a631d496b8c791f4a1a54108c76d0f75) (ReplayFast.packedGroup 6 0x176e1128c630d261c1c2ed8c6d0cfe317419486768cff1a2c2ed8c6d044a318c34987070d6a03445b181b90cee0c4c1958321029a142c288927e8cef3a9c63382c318c1176e067822518c602f41928ea709733fec63344858d1e3e92223cc6f008a10dc7c48417a1da31ca1c8cc5d03723f0a196c42f086a31c47608c6e80fb010c14d807d00f6319434580731eda02f414d90f300fa319c8e58c6482fb06bc0be42d3879a463a116c239258907fe0338ea703fe319c631808f053e3caa107cf6d045a083c633422d89364ac40f482b7012200a415e82291d4e0ccc7998c5d0d4606cc62f91211dca366c13185eb0521083e2e592b121e64b1a0bec3ab03a9042e07884b8821331845ed80c3018a042c039810918ca31a47f58c6b02fa31b440f83131e2d05f6061807302df33cc632410b821a02f408582af1fb504360148031003e00cc04c8c73092e3b3c6384109821202f40398c650f5e1fcc18983a318d9042e6308bdb18d2042405e90a1028a31dc0b790c713a5042615c82bb18ca1fcc6364029872231c40148c5f0212127424b857b18f104261c88c710212317463081ad251e042c63c802918be042462e82d301ea3cdc048857a821700a462f820f02160c4c84e8c67011e05f2085c41718ca083c15b810918ba06ec1c88c710a2600a462f810d02160b4c07a803516c63d94047809118ce31cc5f882210bb60cd431b420f98da12141c88c7101ea042462e8447041e1ae420b8c650376144c0148c5f021601a416980351eca0cb463382b1045a088463d90c30cd22272242c4172581111e20b867718c908b601a808f0122319c1168c72882f042462e81bb072231c428982d3006a031c2e08c7b02fa023c0488c6718e6103615a822d8bb2098a0bec10918ba0b4c0dd839118e2144c07a8f36818f1d148fc8416805305f40638c7b0cfe31940848c5d036602341c88c7105a603d4014802f017a0abc11680e5255603c45ed8c751fd612446358fbb090a31e4189831d103e31b2116c0c718f6042462e81b3011a0e44638806905a6123425784b509521ab46398c7918ea1d1c1e5851320ae103a0bec10918ba19fc632822d063a31b4189817d017a0e8a116cc6902fa19fc632839118e2042462e822d18da1aa49028bdb0f5e3182116c17d0cfe3194354839118e2042462e8029005e02f4246849101ca31d40778bdb0fe631820bec0c718f619fc632810918ba06cc16980f505760ad46368c6706da08b40be40c7872231c424f867f18ca042462e81b3011a01a416986ab1e12031c634844700ca10345ed40c78212317433f8c65018e0c64635839118e2127c0d982d3011a01a43558f090b8208d48cb8c62818f0e44638849f021231740d982d3011a19fc63285c1018d19fe0bc86c70212317433f82b718da17ec354467f811a042462e81b305a605e4363839118e203d401a8221062619fa363c39118e2042401a849f18f60ae411082ef09da043a354c39118e2042462e808d036603d4169867fa51e3d9233bc10918ba17ee18b92ca872300dc1c8841c8baf01147c4857b8aa631ca208cf1502950e460848c5d05a603d424684b1095631e463981bb01223cdc0848c5d09624ae463c42ab80f6001c10942a9835a3182126c22108460c4c2859188845b1b147b481df04370c7410941098212086c63d82b918ca08b415a8c67055e31a415d8c6d1e060c546358313020a317c1b6823b18c60a1c1338919049908b6084821b18f6041462f82bb18da0ad4633836d072203d420886e0843715ec3708109045a31a41558c650552319c0ef821b1dc515ee0828c5f021208b463482ad18da0aa4633836d072203d4208c6c302f908b61168c65020a317c08482b718da0ac4633836d08220eac6304411849a4b1a116c3910212038c0828c5f011a00dc1168c79094210445ed8447083a31c2223c5c123364a82208c39100d6041462f808d05a61aac784821b18e20194206c0071e51086e08480e304350e4e8e88045159508b601b8393092a127c63a822d18e10e4e03583910212041462f808d05a600dc35587071e120e4c63687b718c10e4e07182b318ce077c032902318e10e4608286e318bd0ce67db807c845b147c75d410986720424638821b806e1072084c10918f602f410d8c6d045a31940828c5f011a0b4c2e0849f18c206ac2064109805e00a405e833901ca086c636822d18ca04140848107006e2d8c208844718e60e442bd86370bae0e8c633831302b23c0c370875107250e4605e821b072231b2223c5d5072218da208c33904363f2c636440d9f7a031a1c9c5c9089236441e58c7087230cdc1d14339845a319419c8c67091a01ac0828c5f011a0b4c1c98c71096212ac2598c7918e631ec0db85cb0d5a1d5c1c84393872631d41168c650672319c246821b18da01ac0828c5f011a0b4c05e840d18f612d463c81b70d563c24829440d83be12340828c5f05a601942e086e918461d1c0db840d18f20f2c2568c7287270ce4633848d01a2086c636822d18ca041462f82d3005e12947f984a718e231ec63c85c1036e308a19cc10518be1b8c246822d18ca01ac0828c5f011a0b4c3558f0d0d5a3c243a08757067231ec1c984ab094631c463a85c124f61036246905708210e4e0828c5f045a319401a826318e6123404682d300d61ab43ab85c90723))) (q (q (ReplayFast.packedGroup 6 0x19463884a507260cb463b415580ca04368768c7080eb0194638807518f6126c20b407582d631e4035807d18ca0a5c0098bdb02aa0e44636806518e201d4086904682d701ac03e8c65052e004c5ed8155072231b40328c7100ea02f424984a1093231d463d8c7305763cea0aac06518e200a405e816b02aa057a0b5c06518e200a405e832302ca055628f90f918f101c62e0823e80cb019463a823f00262f6c035807d18ca0a5c19c4065880601ac03e8c65052e004c5ed80bd249a0194216849118f605546338097056a03940388c5d05521f740b5415580fa31940098bdb00d61244216924d18f6100c032815518da0aec0d482a918ba417c04c8c7307963f2c24285c90ea611220d4c07d18ca023c248801317b610b4035829702d7019c7d3415580fa31940ef808f0922004c5ed842d00d60a5c0338fa70922004c5ed842d00d601f4632829722be06e462e806b00fa319414b8313062a0aaa03ec06b057a004c5ed807d057231ec0b58c7502aa4234638415582d6055463a416b80fa0ac463382b718da0ae463d806b02d631c487681a918e505ae03e82b118ce023c15b8c6d057231ec149806b00262f6c033849f02d6083c6398d9d079e11bc2e483fb23da018c3558c630de243ca107c07d056e31b41588c67057231ec03581a9857a172c118822918d60e9c375416b80fa0adc63682b118ce0a4c035801317b631bc022842900262f6c118822900f631ac6318693074e099c798407d80e602f40b58c751e7631cc0d4807d18e106a60b58c7500e602f425280e5006641aa03ec16b18ea01cc05e81a918f2129c8e58c670c0a31ec2e5860518f6129c035801317b63edc03e92c68353004c5ed8fb7092e02440b58c7500d6004c5ed860518f60a6c0d48ed323a106a60098bdb037a31b4107868b1f4905ae0aa8c7100d608a4631801317b6010c12686930e0e06a40b58c6683530a54944416b80e601ac15e801317b602f494d91ca82ab004c5ed8229039e318c63c8043092606a2035c25318ea31a4035807502d602f411c822f18c631940aa868b1e3e488c8cb8c6718f612cc7e6415580262f6c021815500f5094e634822f18ca01ac252860518f602f403a8fcd18ce0a840b581df00262f6c11c821518c63c7c0218fa080d7184403540dd80263efa035c06b18e202f463a825318ce025c7e480dd18c90aae2fb8c6a84a70aac6398c7118ea094c0b5801317b60c6c7b142ab80d602f404c8fc918ca31d463880dd8c0e31ec15280dc80d731c40b5806a81bb004c9178bda80d7038c06e80d700262f6c05e8239045e318c632804300d631ec8cb86e91e3e1d1c345824d18ea3f6c2518c7918e64a1c899424d885a01ea035c01317b6010c01480bd0c0a12d463a8c79221a10b494b831300d5085e3038c7a842711741fb416b845e319410980e302d631d4246801317b608e463180430c0e31ec2e08c71096231e40d4c1a918ed084e1178c65017a181c1658c7b029e170463841a9886e163c67c414f80ea053c072416b817a181463d85c118e212943d9814f80661072035c21700863c4a009cc61002631741218233047a09146348c6518c631ac94f83ad06321b7c238401398ee004c63a860518f601ac077824518d606a463c84a102d608f4631850b18c201bc05e8591029e12941218c69253a1b5c36787070f0e4b442be8c670cd243fc636414f8026053c63a416b98c206c40d48c78802701ac6308013036206ac63c8c5f0a3e31c47f0857a80d73184035816b18e231d47f08c73002631840d881ab22f105ae035814f847a18146318c7b04661052035cc61029e31e40d880131a0a31d2009d29304264a7c15e8c61096e00a405e801318e2091463583ad02d6053c0ea8c790b461b3c249806b08360594639912b1e660f04429406b98c2091463583ad03aa1b3c94f82bd02ae0934351806b25210936047808d10ae319c62f909d078105ae63084b7005202f40af851f18f2168c24987fb0fee3c62009d2c320ae31841d6849100da084c94f816b00263c62109cc610b2e31da0b5cc61075a3f84639802902d631bc0378057199a0764248929f017a09343a08f69081e142c0b283130466084c632424d8da607520b5c3c7084a3184248929f18ee165c0b58c6b075a1a140ea416b80da318401480bd02d6057c7b7850b18da103c1d587430e821b5478681d3011a061c7e8406598e231941268c6303b64a6463d924d00ca2f6c7b4870318c2468c1d692c2849b0a5c036848d005202f493b8c7b095e12d46398c7901220f2c82b8f710d561a8c7868f090d161d04207929706260aac93a41cf98ee10dc258806716c6073c211851f120631747d2868b0d1e1ad4190824d18be175c5654321856e0ac415c8c6d18ce31ec0dc808f0b35073e1e68c6f008a0f546398c77086e3e2201ecc67255e0c4c6348029017a0c9463683ab065e073c194832b0642317401e8d4b2279073e634832518da0eac957831300ce01dc01480bd18d60f04395867711ea0db462f8185030e073c36b87070cfd0cbe6368c67012a317c1b687ef23b22112192c325065d0cd6634821d043e31ac1d6832f18da0a6412d82651f524b1a197cc6b075a4abc189807700520ccc19a832f18ba05b435e87070cfe231401e868b0d221ad436a8f23039e0e6462f467fa5a24b1a33bc32302d9) (ReplayFast.packedGroup 6 0x12e602583ef0e760282255c1f90f2a1c2c6c385ba890b07e43ca870b08e326ec2dd444980e218c48fa4417859a004a1e9cff52061036625a82bb0ace07241e9841706f2036404a8f5f1c5d111e1af83c288730b641e140d9857607242b383d3082e0de40d384b50872162c1d184470c060362223c0730c5234741af8ea08873159c93044178576432a20ac4912221104e0d681d087a7484c1cf43b98b52192c31043a185c62fa21c9c64b0ef61e7c28a43919a7634c467a8bf51a2a1fcc6924011893600421c6c09b18fa357c1368d6c8047008c01a813a86db018481c4305822a0c1219cc05d20710cd62b2848a866715143be87810e7a1b4c20780c303a10cbe24e85910a1a103c46f8544865b12642c88578865710d47b39014865303e43584327834a01640d1432580ce0a5c7944323820630d2190c361043e0e5474f431b8b0a168c252852c861f0d9c2b481310a0618d427084e318310b2e2e7914f06dd0ac61bb85ef24650aae91e914685530164662425380b202ca11fd071083d08d63398af2845b283c50e422b937e2b044fc42258b0605fa111c5e92385088601c825b04c20ad421c421786ce3a7210ac5ed1d59083e2f782071ac507fe2ff903e83d70fd41f141e985ce0d6c096830c839f0b9c1ad90b8837b0dfc0d141a98cc249920b7c2e706b63a820b5c37b040a418a0aec037004a04e20a4ca750866313a08dc2e303f249141258833031a0bea086c63b22d5042638e91de81e70df418740dd8d66046a062c0fb1f35030629a8ca2817b05e485440bb80ee10f203ec1c90b1501c6229905480d71224032c0eb016100f6319862b067900a647588f307160e3c47a4019831e1f2a009c379077d00461e49104801f11d489d400780323174003800f18ca00f40088c6d05320c5c95d8c688023003c632801918ba004c5ed800700ca00a4035822318c6010c7e28f9f18ce1a2c0f486b5002208ac16c90fd10cd01ae009800700d6019201ec013000e019401e806b98d203cc14d823e807b003c632800700323174032803d18ce3f1495a403d807a31b40078c65003231740098bdb00ca00a40f4801118be1e3c7a0403d801e319400c8c5d00262f6c00380c501821e3c7cf868b0fae46f2008d1211dca159c62a400f800e01940678029017a0a5c1518c6918da003c62f91210ace069c1db839e801f006462e800f18d60c64003829718d2004c5ed822d1e81003e0038297048231a2003c007002600f403280f3001e31cc008810c801f006462e801309361264007403d807a001c061801918ba0194067801317b602f40788efd18ea31ec249806b18f231947f58c6b103e4b5201ec007062600f463280c3003231740098f1717b500f6189801118e2030c00c8c5d00262f6c01e8c6300d631d4792868b0d6a05342858fd280d70044638801317b6124c0e78c78807b088c1128c6100262f6c19a803c8023006462e80130922127c24e8c75001f31ec0848c78800f006462e82a9001e001c632801100262f6c0338bfc80230194014808f012202346338c7318be07a48908ee50a9a3152003c01118d201ac1d28fdd00262f6c7cf80710006001a035c00f0032317403582a9000d01c600c8cee800f0044634801918ba0194068801317b6019c3518f0d1e5230443458f69000e142c7d2821508161084638406b803231740098bdb011e023405d8c6718be052478b4011801e006462e801317b631840d68feb1e2e31ac18983b90022023c04690e88023006462e806518c206b40788c7500262f6c03386a30d1601c2007c01918ba004c5ed8c6d037205bc0098bdb1da6006462e8c6d0372004c5ed80671e5231b400c8c5d0006003c008806b18c601f434586b51e3e086c6328225106a31aa03ec0131f3e2f6a035c01918da004c5ed806b07223192035cc6d00262f6c007801918ba06e42fd83d28033019400c82d901ba319403e8f1f00d60c4c7818c6700ca006488d8c630ff2406c63641558b2615f206ec22f003101ae03580dd18c901ae05e802902ba01f43c38065003231840788c7500d6142c067801317b60554638851f18ee05dc63c81b111160da411a83a100fe318c636838d071641920aac07d0e7a019400c80f118ea01ac285801317b610b4423821681bb02f4014815d00260064115817680fb1a2c032801901e231d40098bdb00e331dc21b8fa4803331dc0098bdb003210dc1968c748033004c5ed84850da601ac00c8c710a3e31e463b8c6900ca31840d88591253a075463583a5075631b41938e4e803331a403e8c65052e01ac28581550d161cf478f80dd02d601c410a8019082505ae00980f300c905560098bdb18ee10bc7d2407d98d201f405e802902ba0ca4635833318da08a4631801325922f6a03ec06b00ca033c5b1815700fa31c428d852303d6088203ecc6900ca004c5ed807d044a31dc63185db1e4901f6035815700fa31e40098bdb18d2019406780bd02aa31b41148ea70972318a0aac49d00ca033c0098bdb037a07fa03ec013005222a2035c01317b600a405e815f02ca305c032c01317b60194638806b18ea01f425884b318f231ec63b84370b1e323203ec06b18ea0194638801317b631dc75f844680eb12ac75f406b80ca31c4682806b00ea3dc463c40758a3e33ba035c06b00fa319414b815518e602440098bdb00ea)) (q (ReplayFast.packedGroup 6 0x19b45174d978cda2b72334cda10cd243720f7c1ef04c10b7e16f8eec88d310fc23445d18b561c8439187910df21eac2de883308c6174233fc43f0cfd361e170883e9adb18e47734d6386d20f026afc24b213d04d609a8a14805b15c409a802d165a21ac03191729ab335dc3c64d5593c607e44c94c4f8382068a382c5710e0a42c40958b2d0b4a167c02e847b0aa2313a611c0e9016d30662de861d1845007600e8c1890ff007443f4c17803a305a608c01d1821139e00e84e696c700745b14907803a241a481c01d12051b9600e86e4825f007409746df803a1b7a334c01d0cd11ca600e872887a700741e9430f803a0c3a191c01d0645105e00e841683ff00740ff4d53803a3cea0f0c01d03c1353600e91d48217007408542c7803a0b1a6a5c01d23d1333600e8ccc9a7700747a644c5803a1312698c01d1df5349600e8e2e9a4300747054d1d803a43fa68ac01d2141344600e904699f7007482442cd803a0b32101c01d0405039600e80e48077007401d4cf9803a3aa2086c5f102192a0e26b864b0b521ee253fc885016e03a430940c1818229fa4dfcabb15a22b7c4ab864b0b5226fa060c0c1150533d683a855a99e707d485e4cef9a9a38f2675c56b159d30b689f8c2d0f3933161c18370919b02e446680590a0d32be56384cd15b5325621f8cea991b18dc643c01d1fe931fe2b0859e98fb497c5634c7b803a38e263cc5651fe131de1f68a8098eb00741008e0b0b66305a639c56508a617a485b855b1d6e13b40c24c718262431a637c5ed1d8d31b61f9852298d700740998f5698d303f40af46ed80861bb243cc3c707dd21d61b283750779216e2f68b2481e70de41e1402d826a03cc31a8502803b00b41a3801c8cef0fac2d48676803b216c8d78363003900b601688750cda21e2633c63510d531962b090d298c7158c2844c6181f605ea62fc491081d317631a8506989f068c40d819e989b0dfc0578c458be20a42464c7750b5233ea42dc8c910b521862f7810c90b7216c33688608bc70fac6de411b8f261e7438e86fd0e26046a15ac5dd0bc60ad49084515a1e21452596c5710a112a563368b2c95132a2454a4c438fea1a242b58fee95132a240c78189190d30d632d83c2985b1bf41374c238b9e04544334a9b9cc62a842998a9a9837153c31b439f81a60e7a0e6c495039920d632088348147123c23084bd1f16028a60ccea90a0d139e2738c2c8d4f01b424f86a6982f18dc608c4ed182106f62b681bc982313ac01d4119808e0462606c49509852ff61bb83c297eb040c44145b593f2146c537429d89a2184a0efc1df053a093a12bc7b71cc21012063c5c1093e031a0dcc5eb0b6a095c2ef41b5836a06cc0d681b91b2d06d65fa81ab036a35625facd551aa51ffe2e98f0506790c7625791be843706e418e87ff043521fe04b887e97d3070483f4bdb9bee32bc1348dfe96c716cc2da812e964b18e48034345868a0d7c95149918a8214fc4c84acb89ca14a20c6c4df09da04ea08cc0f9031a0462560c37b040a0c4253ac08f052a3c32528c7dd1f9e472250ac35921d5284e1f68cc11975152e2a887e50a96140a0a3c487028e12024dfc11509ae0fb46f449bb924616a478749238b5245a22ebc40b0c96197c3c9879b0f3e1d342eb8d211d49176e1f585db09f5246e8bd8f8292331f8479f8f2e920f137485f9237025e0f3428049039df600ec2da887291ff007c90f48c98ce219d446448fb8b0e400a47ac39f055a32521cec661094a0e72479c037004a050245fc8bf0da523ae33085a491bf018c7da48c5944e19b451242bf857e48840ea48bf8d721b8a45dcedb1a0d22762048cb6913319c40ea488b89ba435a443c3831d2d21f648f88d1022a239a293c52706fe4244841857f20f643b4296452786ee31621b9c71f06e50a8e27285270aad0a7e151829f1c25149e27288bf2106149a437c4fb20d2146a433d06905f5215e5098a1490a718bc31486352351211e08392b68b5f16bc2ae48358c8618f4520481f8cde2ca2097c123025e00ea3fdc1ab117515f6322857c8ff306ac8e747f786d23bfa195c0450655086e151821a8cf306b40a645f9893617e2227c44f0cf117f62f385fc8fe70de460647ef8ada43223eec49723551b1e31286c68dbb124436e47d78ade38622ccc5610b311f2e2f6906c83430b540d047bf8a1a46623dbc189238901ce03991ca8f5f0d7c8ed478f8bde30da3c6c56321651e2e26e92308ea703ac6fc47478ad21422037c06f23211d162f7903c8e7718ec437472f81ee3d0a396c2ef1f091cae2f38f5a8e0b15b484946f18c763b32375c63d16491ba63268e6c8dcf17b460d46e580be3bd2371c1b324311b86134921c8dbf070487f46d78c5a22620a4c14914ea10bc2158427188905260a486d7086a10c462646d79d2210dc621414982923a4a363c62b0c6608fa35ec5a90a6a1a12358c131217d1ab62f790728d530de421c46858bb63b7233fc1790ab919de2ed8c028cd315b41bc90e52289188609581768c070fdc6a045fb8bde3b522fbc63921b1176e67d87748baf16a42e1414982923a6a2e7c11509f5166e2dd915d0a3516168878a508afb16c42fa85c48af72a7408a89528af3114c91f84ed0276018402c887c8a9b241c491891a8a4715bc280438d871a31f463f451b85c60bea28ad11f02d9) (ReplayFast.packedGroup 6 0x316c6ce85690c86271c27a811110d6142426a83e106e513d64e385690c861f0427a87c9153e275429d891b14b11f262d585b91ae21a0a27ac6430f3a1e6438987c709e91f0632187090f8213d66c986550a7627421b9cbf3025316ac93840c19fee316c2b680c1068e0dcc094837d034643c40b843739bbe03020d3c53b09e9030662d8643034e13bc1b98e630caa1f0c3ca877101820df431d85ed1cd10dce7fb8c5b034e0dcc32184ef1cc619543e187950ee20304600857521ce262426b87c10ef619b45f540c189de2a1c8b880c086e713bc32181110252398c32a87c30f2a1c2c6c98d2913a9069e62d856d1fee190c3e489cf06fa068c0bc81a71502398c32a8a53130e1f0c172837295030df48a1830e939f3fdc62d89cf0e0a398a4e7c6430f92069c32a87c30e161c147aa41a7a1ce02ac7318d7b139d02ae2b6837f034e02ac87390b122e62cb24e7ca8115311f263218111025604a44e78d930e261f247318654950f2a6454f8a871b4e2a3a540ca8d1ca62a02515c4df14561fa24c4c9d1131238ec54f44f189e245ba4e3c2e1138d3d7e1248d949eb70bdc30c865490a7027466842d78bde033c16b88530511261e529824b130d271e17289c69eaf19b45494f559532261c6e589ce9e8b0b442f7828905223a9c8fb4f3b80ee4a0274ec6351e7539de2b08e9c842f183410b42df8bda0b7a686c3771ced338e2b090c882ab124c0aa4c6f952a338a53cc4cb18dd113e2b2844e908f0cc442347d789c21f5a4e0c48f1a19075e01f81d68af315942bc425f8096097a0dbc1b723c11d161bb87448e77453439d472f80821cba196c1b106590aae27282aa933b06c48304155836205524c8c4df14f125762b2923e92b7124482145439382474a29fcf451eaa26442a1899c8a73257429f853912b539b670c845b01c2050c736491187d60fa44884f4d958245dc09b863518da34ea7a1c0e11c71138e31a84e309c234841864f418a82248233dc08b0cf53a561be8e949e7f19b4584439f81aa0e7a584cb0915a614d45644b098a7615045844f3b85d228bc0f58d3a9e6b16942a64d4b86ce34ec6a54f3389c231ea798ccf910d52f8654f8be115313cae17292429a97352c01a8c7a82c305848f984e310d53ca60ba897d256d288e08a8be093af0ddc1678d3e92fb05dc07e8174841f0dfc055820e870b25f41c249c193820d2c1a689d69383288c1a789c098d73e344c64133826608241008c6a9cab18d41758e549e43291429f8a3c82670df48378311026634ea635c37d18d634ec1854417819e033406883a3082d3c7e02f803a9e2f186c2de4f158cea49e2789c6750cda289a787c57f241d3c2e70c90c69e13327c0ae8d2e9dfb17c459245158ae20de4779812b034e14540d145878b0e483a47ec34d11f93bee2688d109deb05e404d9212860b0f9c1824eed970e25ea773c9451dc70b8c1ad4b038ac216ba418c66d0ce629121b2c53b0a822c0a10bc3670c7620c41be812906ca085a23cc47907ed3b661a5834d13a93b4e88f81a69cff39fc09d4ecd8152121a1a2c34506793ade2748e9a9d5b0d743344eab859e03ca754c3c3077a167c67d85a49ae719d46b98c2a9d3f15a425a859c9d3b160c2d0496389a2132482f4409a10210224aec96312b93a6e3269136898f133c26380e497e719d45f94a5b85ce296c747ceeb1d1d3a4e2b086629d2319b43398b309cdb1fa42568e1883e307c42f04e6189a603c41e04e3998c648243f44e1989be158c6fcc5af01fe15726d9c96f135e027457b4d9b9d56156a6abc0530a0d28be09b8a2e825f15bc6ab85030a020fcc0974d578ade138467c812f07ea1422566c58b0386157219cc4810672121a561cacd0a6a2b0a6aad22b0a0534be3c583fb111534964938535124128b626f8a2c994707240724c7d86ae479a531c57f1a5d28be093803a85df0bbc89a45998b02155c2cc916d08aa115c6524a2d8c7235a480249bf93fe0d3c55648758cda25ba204c0fd08111cb63968a3890cf0e5c072435b89ae045443384f683d308240f4420386f60b9c8d2835b04060c221dcc3690cd10dd618d8ae5145a1c5443a8d5714c22b9456d854b12ae0b941c78ac706ea278c63e83b91326355417d87090e3a3dcc81481790492092c8488ae3089226fa1dcc3b910c30d1c8d743b986ea278c17291f10e121c4c38e8f7302f2424456884d707722b7a1bac5610c760dd410a886121a62aec4c98ae3049616ac6ca87210f2232ea486c71d205121d618d871506f2350c4864715863638d21b2c2eb1bf10c6e18d83651b360d2c336836313c90d9618d866d145e0d34545431b8cda0c6a18fc38317dd0c6e6cd8d9d24fa3864531831b0a963e3a18dcf8f1592256456e8643194614d44878ad319d60fdc55e83ed06360e0c43a8bef13ca265408a8c0e863738e417292070e421c3438a91f1063e27940a2837510ea0d9418d8d25038236ca651cca307060b6c6b1890e99472b244ac8643194638f2565c57f1595328e385871f0ee247c490389e51c7218ec1ba8ad31946085455e4e3982f24242717c66d1f1d38666ce866d23de243a705c2db002537fe22c85dc9bf315b48478407042a433c88f8df79f0e16826cec66d1b39331e2f7837f198d367633a8a8a8a97158c26f920f0a9616942ae8c931aed04362b5810c9b37))))) (q (q (q (q (ReplayFast.packedGroup 6 0x205c1874385805204c401386610a1223fc1c2450982621422014c02903df33ac6bc4029805207bc013866111fe0fdc1c2c4e30a050a2e31d81e1061900a61458363004e0e6c1bd837d0e2a3164014838509961f2c8768132870b00a462c85db0d120e6c11e8243070a3a1c6698e051cb61bd613688d48bb71c54014839b091643b41ce841d007228346be458789961f2c87684248717308c44280b90c261094012918e870b1c547fb8310851707bc01386610a1107be013837d03de0e1401381ef1af20c041bd8363051633ac80c428b824e018431d8ccd0516193c1e883fb102e00ea145c58705162fac315872b1af90e164ea8a5883df009c1be8d8900460c1c088836307360dec330865f0e2a0e2c344805303de021c067825b070a3fdc37a438b86c6009c38a8d7906fa362401189d502220e6c1c28363060e1c541bd837d0cc2197c1c580c104c2176c212918f2272184c61186f48bb7132c26880b70de90e2e6a5848a870b0e141c589cf10ae16a42ed46f591b224b448a83e9155d141e37a850704020824185448b91de122c6204215a07208541fb48ef9d0630ec2178e868cef3ce46094117955e045a116c857070a0e2c33b822c8deb3174186448b886a109c61e43099bba39741d68e70842f29cc12589ac842b0ff43158220840b0c2c28341ef8d12309c2454133992e04cc742842b1d0504ce21384311d1500b66d48f430de9009e6bc8ceb1af2009c2b6863b21a604cc102821703de41e41b1839b01823a0401688ee83df35e43f7802682670d8c1cd80271af215b431d90d30182085c1848e950c6a18bc203821503de3a0409988ef87ee1c5458288ee8267009c6bc83090c5e18d40994aaf9c8e38141358cd294db309c2d241338ada456c83d857f02660f542924a69962e2c542fa8b1894ab3acc53e4a0f8b52170c86f85ba930f2c5c4c38a6688a316cc110c22108a128362d9872a845b29b4116838f141e29524cfcad516162caa3f3c9df19b919f65578671168504a63368e32822f30ec6698ddb0cf9009e4cf8d79021a35e44cf917705d2081401382d1025217bc08b829104aa1fd46ae43b187620a22188c3110fce2c424cfcd790c7608541b18027133e35e44e3871507ee02e41cd8c1d018229a4740831119a6319c83c8a0c98cf0c4431d83090c6a18bc0f78a0c983b35e431d8c6494d303046a84a1b8ce22cfa506ce471ef6277e65b86711316027454842a38afe0a8a4e7ce810a820e2e5348a1b070e0e2c50649c78262319a4cfc209224d23be74388ef1c9523f68709113168123be4ef8311133e1f9e1f383eb15e90c461f483eb15cd0c2e318894d19f102066ec8e0719b238b472f914b1e0d009e0138c1d01020c2c11e89ce861735e40138c1d01de4612013c30b06c60e6c01387e6861735c44e38d790c760c2c10a83f686170d8c64783110e2a0c2c1048d3b0402271c1cd8d790c76085401488fd160a3a1c739891111dd23f647e8d7d81824a12647c9c713aa29646478d790ac218ec80e4c8f86c61c540a489c713aa35e47fe85a2938f35e44e38c6798ce0c2a4e3cd790ad2049c6478501138e35ea647c6351e65271e1f989c68fcf024c04a8029191e1f9a6bdcd771c3127b64f68a249af30d8c62c4d71840a3d126a5c41d231e43b407181f091fb00dc2d9813b061618bc39583d51ca923be49688fd11dd1cae2f3872b0bb934a601b856318f711642d74c41988210a4746492b8ce624aa63bc94d09cd1146228905495e32bc43368234987f19bc5974b019602156260ed117010e014c188499787d20fac4cb4c03806e3ada5f5c63b1116049c8d383d11d9d2f8644583cd1a5d2cb612589468b1316241514b2783920e8a519c6731465183e30785a4884b2c9c212842908663a2a593ce85187610b47414acb9a22184a55cc45f1571235646a88d8958b00dc1fe4ac382e24002560cd9715b5109661e8425187d179620d85e4953f15bc2444a998ad23b52547c09908a2352a2f2d11d0bc92a1e2ef85e10132321a540c0611cfd299660e8e0f085a383252cc06107f9294e2b085a4945738bc6ad4a1d9bda32d41358e1293db27b450e91c11af1287618c83151af927b68718e2c93bf2c5c1f38afc93bb2b145938b170a662b8a4eac037004a04ea4e7d045062109d613a8da2939b129c2cf49c79d3a31ea4cfca650496267a4c4c3eb198245c24c3c24b134101e601f807890b3038c7ae484586120c2c02f8ec88f930fac6e28c028f4f19340ab8aca8b9b1e543d3916f1b6a1732055c12b01551f0626f8a2b079e1572060c0c11e251dc61a78a1c84df0e9c13746b187d61af22dcc7950ee216e430dc61b09f103060608c828a6b33ac62d44f58ade1ac21b9c4dd0a450a366758c58818303046718c5a824b17bc04b8093024a0a321b2c3e918ed030633a80c082530d9c09442d785ae150429d89ec85af277c29a89dc825b0d9456140c181822fca094c63b06f617bc560820505a245dc10a812d05220b5c05940c18cda030455181a71b3903065fc80c118b6190c7fb85690262140c28484d507c20dcc172812910b20c3a1b9c845061d03061b980c106963b6446b89d1034e2732060c37301821f044ea894f153213d408a87110eee2f823e0c3730c86398c6ce86550f86459c5fc44f593aa253c8f88a9886e70dcc1a58c5286e7) (ReplayFast.packedGroup 6 0xbac01e85e7036a08e428481fd1df21984116820106c6082417f823d068608040fe8ef921d6346c582866104120bfc2f38363061e08542ef90eb05ce18ac1a090831139085668d8ee5067637648418409129e36fc1b2894a840b3be43308204807b07f41b1803d042a3162087c15105de442c894403d821e06d406981fd041208041b1822906160c1c0908a8f04421cac1cf803c8617179c77c8661073a08840a882ef22520cec315901b03823b9412cc1ff0bbd043e0da810f01a6082410081fd04b204c41858358870b0fec8ff8ccd1419043e1738363039e05bc0ab838b043e04842748c51021d09661b180d30402082417f8259075e0e1212cc2590242034c10482010bce057a1d7cd910836283212cc0d3041208042f3836304b20bfc2848385847a0d0e302838482071834104820106c608b4608836d02050bfe76d83ff1a9a2832175c22901a509660da81fd01a608242f3822904b22a1c2ef862b05dd09660da80d3041207f477c82290cc2183410080971dca040e19d8151061d034e2f381b505ce07f431d90bd20c641bc33083af0206034c3268259026e049c1758903012e024c04c8a870c0a121a12cc64d05ce41bc83190bd0c76008c18082ff06861814011864d0cc2096404c85d509ce2a0402c8df48687087c2f385df0bc23ee42678d530a12056c68540d3875e06d40fe90bd06c60d0c09380d303e50d0e08183af036a0b9c0fe906f0af242f212cc6610bce121c84c80592071040e0da81fd217a0b9c1b1810304b204dc093887310ca321a12cc1b50206193483182e703fa41bc1b1825906030b9c83783411f320c0212cc66109ca087c1b690c32106424462c41f3a17a049c09b8c8720c61984173906f06c6137c6948a2f043a07cc12c8342820706d40fe90bd0206049c09b8363075e034c64382e720c619842128039043a4904316881886870db41a1833b038e420c3f44425836a07f485e8103024e04dc1b183af01a6321c8318661061600ec644872a82070ebc0da90630cc20b9c0fe906f217a179c1b1802313aa0bfc1fc81030042014c22b821f084a18142ef863106da440484192a30ab1115e2f38a39048e18ac30385de884b179c7dc8d91070b05246ce4103836a07f485e82e720de0ebc09d80fd0206008c17f90630cc2179c1b183850c0a177c31591010682087c1b64385836a418c330836307090ebe0da90630cc207f485e82e720de0d8c31d81e9026204841bd439d80660ff48b14221990e088401d438b83d20b9c1b1863b039e05bc1cf821d190e139a1c2c5a518b50bfe2e98ee5210e0bfc19d437b845a321c186862d1bf2116422b803b043a07cc12c836d06761fc40a98729048d0db662890cb0ab108b6116894c86cf00ec22c83d282bf2a1c04b8c871bfe00ea069c0d3073e25340af910086b3477477c430185ce0cf41b190bd0f9e0c021aac44f0b6e4222187c201182231ec690430d982e087475a81f286030d0417fc7f1048d0a2e330865f05d616dc01d863709fa458a00ec4e3003a48a4775828a85d7197c1f983db153e019484c42b589be114c4ae90c6854716a42e2422d8c62456a10ac9c7061e04c432f809701322f1443541fd86b206d60fe802706ce24dc33881b483fb19d40dac02706ce0d8c480802706ce0d8c7a4413393a604666bb8f0a818f463414e40818a5a2c12026c3ed186632ea014c6c70bc9009e01380291af2197c330837d06f60e1406386890106021402684cb1d8e23b40a3404d818e090c119823d004e0dec1be868901020d8c33083851af208b438a839b07ee046406083110bb639bc6698e051c56396c69c81db052e09b402687011e5d04661c283f7018e090c11e80290106009c1bd837d0d1235e4040864f06c6198411687150736197c1788509026618140da830d0c660ba417585df04b6037c0c281190e2a0c440fe8675153507f61cd8881196d06d6330865f0c760c040908a870b3e025c6438c1b0bb904ce1cd8132818f35e4040864f06c6009c330837d06f60e1411687150736197c06384cb03fa161c0da8613231a051c60a83cf0c020ff415c82091b1506d60138385005235e4040864f06c60e6c38a866106fa08b40638587036a132c11c830d05d637da0fec37b0cbe18ec2848425036a0ad410482ff042906d631d830106d9031e1b180270cc20df41bd83851af208b438a839b0cbe0bc41fb838b018e03041888e6f19a630ec827868d0d221b6c38c8355036a0ebc72d41b5847208bc8458e051c562abc0fe40c7804e0df41b1839b06f619841c28d79045a197c38a83f70a12122a040c02706fa0d8c1cd837b0cbe00a46bc81a919d619841c2822d073a1a2404183f70e2a08f41198243010203041888cd31c0a396c13682a281031a241fb871507360bc428481330c0a031c186907f01021f2c08cccd31c0a396c6dc8d3904da0462063c3f70e2a0e6c09986890a1604840b38143150e14b40da8081012e345414987cb1c563a0c0638e888f971c54188854117f10e7638a865f07ee0e2c2458509073a030420e8311007200cc6698c3b04c21ca48278e471cb61a4c14a82691e8d176e675859f06220fdc3f28cd31d0e376c4b2853312bd0a8e4ef89b8845b1c5474080c1045a41ec22c82a2856b18ec18686350c5e18cc22982b48a1343b46a5803914190e1601483851af2)) (q (ReplayFast.packedGroup 6 0xb3c1ae8bfc836b04540c6c61705f219520c2c15d1cd905ae4fd834b1489057e6db8e0282b73e4c827415985320eac15f415181c206142af41378386039209ac4a9028d049e1d88253019e098a090c66d022f3d04487410f8bfa0392081cf031ea2077a069c8850b4902e63398aee8067269404e8aea804f25a44af853112c900761b1828d0039008e7008ae4803b18ec1b18033004607f4013816b05ce00741be860d026a2854088906303ea080483c80b905d6316205cc3f7160a09c47268987031a330447e402386c6316400e837d0c7615b4869401d83fa009c173863b0172007406981031d1e008c750821d043e073a011c2e70c76008c18681ee820707f4013816b0172034c27283630bce316428490910dd2050a069c63b004e0b9c84484e51df242f4330820101a63a3c65c85ae81a7009c77c8661229242f410482010c9a0b9c1b1863b042a31d410f815901a6430a00ec1fd004e1934173863b22aa04c400e8127026e07cc0ad401d83fa009c110801c817300cc0fe802702d60d8c17f81e9017231c413881030242043c08b81f5040241e40a8815f160608a413c415f84e22afc0da8aa4822f043c17f8103024204440198c7103fa009c13883f702d607a405c82e706c618ec17890630cc2057c10e821f0f8a034c180823f067e0c8c84187f107ba045c60b86370516224426a8c3086031f1410f821d041a198432f811101720c4c3168df922b610fc20d803b064611543008fb9046612dc13883f7061629a42dc87a10cfa320c659857d0621057e0fe802720c6198401982ff18e209c4087810302d607a405c8363060218b46fc915b087e106c0af833b21061fc40a98559048e0ab6256872882bf198432f836d05660aec15683230c2612dc33e84671965043e17f8103024200cc0fe802702d607a408781f50402179c0af85f30bfe44641b3889b10ee22f445b82dd90aa08162058a0e821f0bfc081812103fa009c63881e906c60b9c31d90630cc20dea081c03303fa009c0b582ff18e209c40f480b906c63be485e866103ea080408190790452054413c855d0aae16bc841810f0676038c03e823d040909e6608839f1d31054621f841b064623f43c987a50cfa0b746414103804e42f41008ef90cc207a41738363045a0c3c6088fe502a2040c315910122620bba081c0271df2198411690bd03d20c3c0a882290cc2197c0138103067617fc13c85de85ff00cc1b181fd004e05ac17f8b0507ee09c449b833924721f9a19cc36305fe07f4013816b006624dc13883f7160a42f468d87e685ff35ec17f432395ea25b44d68b1f1672063456d809d081632f2188c8a315c907ce8aa8563004e0c3c0f942ffa2aa07f417f8026805b00b48ff8b02803b0b9c77c90bd0cc20804104801c861739e46258ce106a21c6c82742dd99da3dec84f428b968a2acc1c38a7a84e30c44657424d847a05da110c1fd004e05ac77c90bd0cc2080410483850a0d085e04e8fd4836b23f43cd8c070eee3b748a9418d842e2cf20adce6d07b63862035c9a115ce02744af406599223274003404d8b520132019c03302d606d201ec043049900ce01e81b505ce07f40c6822100d6019401880330b6e21ca032c4f523ce15bc32685ed05ce18ec1388137024e056c613806505160fcc8c38488851700ec690821d05b9056e1388127026e15bc8f3864d0bda0b9c1b1815b00720fcc1458df520c602c4114901b0679056e32682e706c600ec10e833d02b60d02138c7d7061501ae0c685ed1a1208840c685ed007a06d40fe8271061a0aac035430d8c76198452d406b8c9a0b9c31d8323217a0c2c1868209230e0f44035432380460d52186c64d05ce18ec185918706710c2e31d90bd1d1e3482155c01f073909c6110803d036a07f40b7821d043e0aac85e8121039d08860c682210ade2b3c13842ff89c60d62145c63b026e049c14542dd8c22091a063c2dd018d09c61b18c5a82b7056c47a418d807a0d8c0da81fd031a479c5f9866d0cea320c6b98c6b22062a4c4c68a8b22d20fa43ce8d230dfa10fc1388e1919e504c626e813106b10bae8448cb920f506360da8221007a06340fe83631fee0aae100863b02de055c10f822702da3a3c0e74221807a0d8c6ce8bf30cda19d40d3cbf91906069c5514205840a18b4581815102e50816173833d05de0e7c6088b02831b06d4831866103fa42f408882e720de00f41b1863b031a19347478301043a087c0e789d50b6e1bc410289d30b3e432c28c90c2840b36745f98bf91312320a0e7c64d05ce0d8c31d81e9039e055c1cf90cb09ce0c8c01d83d90a5d07be8448cb9055506361fb803d036a418c33081fd217a0b9c837836318b608144ea841f1b3a07bc21f8df90c5a0634180801f00a6087c0a484d1099203942c18d9a840b0d8c86d81b503fa42f409081e905ce41bc91c90630cc200f41b1863b1b3a07bc21f85af0c5a18c418087ff061a08bc661882e83df19b45f9867517f2320c635840081a70e7c608836c807b07bc0698201041200f40da81fd0bce0d8c1c28205060e17dc62d403d83fa06d406982eb007a0856104820105ce0d8c31d864d18ee0d0419e85b302b20e7c690403d807a07f40da80d305d6080410482ff042a179c18383630c7608f475885e70a120b9c422833b06823b9431585df0c0a05246d5421581a6) (ReplayFast.packedGroup 6 0xa9425b807720ca36148778a6486a319d433681ef0ca6007400382ff97f22ac42d482ff14250d3633681ef000e007454b433987da13e218fcbe1246d07ce8da84d510d507be0f781f285f319d47ab41ef803a07ba159c3e91b3907be33a800703de0acc18f866d14be2ad41718dcd131a17bc17c431f8cea19b452f8953153a2ad4672915d22e90ace33a8007115d07be33a800703de17ac15982f98cda31642fb82d10a4e36745878aa315620fa42eb89228567001c3368a9d05f20a8e2a08d9c83df001c336838105460acc4ed82e303dd0ace3398a570bce17da151c0070cda276c4c68a9d05fe0fb460740df800e037c62d425984b20d2c3b8425993a20d344de42359282045451840df800e00746ef80de83e719b40038d4883df2ac4937898c81bf001c3368d49000e0c6c00e8c571b5a037c33a82e31562248c4dd879d09aa1c4c7c1811110d615ea06fcc0914bd02062f380df05660962003c007152a02041bb866d000e350c4954081800e19b411a866d000e02041d28673195a26ac0fc809d15b20fa48db8dd70f261e6c3ce879f0ebe1bf4389846b04e6344c8fe87030dfe3da43a78b311e0617e431f82a282c719cc4fd41218ce632b45f3816b0369020600e8ca7000f048404091d713ae350c16d811907ee06340b181f303de19b4590896f15ee36cc59d8add1626102c08a83e719b6001c479841e83df0fdc33681ef15d22bb455e86b115f507be584835103de0aa44d989a70d7a268a154c1f9013a32a20f9c9d724721fd40f941ef92ce24ec4ac89730bae46da0b1c2a919d104860408121068e46bc8eb82db03de0c7c1ac921b068e058c336890f11b6234c48b8933124e102c0fc83e9013a32a471f8caa82c7058c470853b11c5058e375866d13ca27ac4fb816314060fa420587930f3616a43cf874d0b8e3cec21d431f8102475c0f7813d07ee2c1418f88cf1a82244c48e83e712150c7e1fb8b050cda04f4617890f12223502154c66d06d907be04081a9a0f643b453141218102475c0e78121023206a4336835483530634375866d06f62c2471e418d86ba07bc8f28c0301060502090d21b0102475c0908f09039e1bac336813386160dec71e4121a43602040e7835d23ae04841fb813d0cda30bc08b8d191a6a06340fc8997131d048604091d7170102ee08a81f9199e46da040c0bb10c2020205dc2db0176020400e8339024102ee16d80810266350c32f8a7f053a184c25b865305b6358c42c801d010202ec90781c90cda3474661897b0696260205dc2db1ac6350c00e80810cda02ec524834b13fd02ee00e885906ea0d1c1548749063e06a41d18d1d056e330c6c5899701750c7e1b6834b063e26021b6c9f713d6280c4f983510d790c7e1a581f9143228f47738a4085531e548b3836d069628f2099c01d0102048633687de810304cc0d0878f13ae020430282a90b4a15a409042a99b5a275c1bb8655063e1f0c38f870b0f2a09242f7801d0cda24bc1b690290bee30bc6c98a188103275c800837722a217bc16d8d65053a132415487530166009420e839d17de0acc68e89630bee0724040439d874a17dc1df909d06ea36fc488921a8723140c6aa850123fe04e21c5c5630f810e162708c6c830b0f244e0415f83f21742099c01d030a04cc16d815f0673358c69f86610fd6169477d859e82bf0ce400e815e86f71e541bd4339867200741c28a94867304cc6d686550f861e5416d801d0716358c15d831b06720e8a1c5d21b070b36b432a87c30f2a19b41bdc163090a0dea099c01d02660616637866d0ce6329c41889ab030a2cc21bdc9b306f6265219cc1c9241e19b419c836d22ce12144d1437b9246266a1b6c01d02c7058c501415f82423c24186413385b604cc6d6856102be0da469f925d05b6197c30984b70636158400e811907460adc6c5807706da167c2bf8f3e86db19543e187c70e9610f419c899707d60fa424289e6867319b419c8b1282bf1584099925d02be0db46ac812086db15fc186415f82be0db42b0860a86db00749198e93027a19b46178b7a82bf04cc16d801d074a197c1da811914fe184c1d1813d056e362c75e80212372057a0b1c01d13d6248c4f2413382c604ca1b3c66d13d5058e16d8163077e197c6dd861282c715842c1859e8267046416d813302c60efc32f866106d9058e16d801d06f604f41e08231048a31fc2bf8163160a0d9a1bec429178d0dee16d8d6286db184c77784d3182a33d2099c2db1b5a00740688faf0cbe184c14e8e6106d219b43398ca7026630bc48d8a7086cf0e4410ac66d185d06160fc8d86805b15a426f8185005a08521b2c6390bd62a621acc88523090d564b789ff162606d42a08adc86a30fb41f48ac886870fb42df433b927e02744f5433992de06d44ff4323803a4492188c9cd0b49049e02c8126861f15a461081fc861b19b4185c9270a76243a180c66d1ed50bfe2bd89da85f3314c5fc81b518550b5e731834f05ad0bae0a08176857f0d74851428b9e16431c6c483cf1cd909e61cb83bc83bf137c2b181de847f197430742218cda24aa10ac18518c508262b18c208403162c73a84b50c25057626e90bf1aaa05720fecc9f0f1613740aec15d1d3604e20b9c15702e648d402b8f9483e70d74123920302d907be0ab817083d319cc717853b1639077e4c88b00839f))) (q (q (ReplayFast.packedGroup 6 0x23e20afc66d00e6049405681a711b60d1c328916503fa249c0eb88e90ad2137c0af87a1121e077c10580350272431a0efc0df03e624cc2f98c0483af137c6b480df099617b41fa81eb00b20cd20d3c66d1256049600e8347015a05b4092854b0ac2167c2d285810b060b348ec8395098a3f6406f81ef02ed0496329866d024a05b40568073068e069c098832104b619cc6538be712d626ac538811503f221bc2cd83ed0b4e16ac57980711665069e092816d00e619cc6538be712d626ac58e8a7103f23b8a0c1c5f5190904961a38073015a049416d87af03bd05b6056834722c902b600e80ad2249057e3ca84ab1ad646da056c0ad0f4e316a098c2ed043a3a82092c1251de604c43268a2d01bd047e31e8cbe815b14d400e815f1b3a19d408f866d015a2fe435e8aa282bf007462d8073068e057c0b680df05f236220b6c56902563b4c310415f80e6316c382838082b7092c0af9244829f055c75086d723c648d47fe8419029d02b633680ac82a718a45cb41258ade3082039c34700e604940a991af0645054e16885ef0a4e00740ab8c031dfe056c187815301be0a247578183180223ec43f415b84fa47941198ea082a717bc293801d040e08a411e8ea11cb209f40a04125868e46bc62d40ad94060d3c558407383ae0d1c755801d224a075c1a38eab00e6075c2d6801d05ae02b4057845d04ca2e5c5b5815b16b902b6121823d189901ce0eb80ad00e5047e1f583e9151901ce0eb837f003a17bc168820f0442316c0d382290466087c10e828905220294131837f0bde39a4312862704fa15b461283f7024a0d1c2fe842100e6054c0b6833f023e072401d85a307be12dc21f866d0cea367454988a31561069e1bf820f003a04941a38223034d09f63148e68834f19b433a81a71b39088e1bf856d0bde309417790d3190e18a41a0833d02a623d4268808112c508860eb870518b5075e430828d03ad05b60a9816c83af00740eb82d70cda19d417f8a9283af0a3408c414999d604ce62d80a7803a029c1a391650151029e0548133014e0de442d40ad859e058a053c0a90266029c057857324260b545f7909d19fd029e09985ed014e02a4056857306f20e940c382db23de3ddc81683bf10b205247e58d170476091480e8b8316ba2e643768b8a815b04cc05380a90ae60de486983a5030e0b6c8f7902d17722eb411d8231048a2e645d18b5d0086075c14b8b6b058a02b4381868f00f617a42288d4b07fa05ae1be8bce814f02a40998c01099617b46d082db1a2e004c68880a701b1058e1bc8d3e82933e5c23e81a28267052415880a9029204cc31c83790ae2434c0b1413381520524356866d029202a48f78f0f106a04ca0a4c223015247bc4e983f702d6083c1108379024a0c6c20b808704fa35946148149047612cc7e081a084fb105c269885917dd088e110816b01520b54009916523de0de4092841710b208ec16a80130ada0de40d087450dbe36ba110c0a906f205ac09291ef044247bc2f782d506f215b400984070c4a17f411187f3014a42aa111c56d0102497407241638cda058c64082df166505ae6d680a923de19b41bd81171c79048600e858481530074054866d054a19cc0b540b986ee088a054c01d0242316416480b9024202a406041838996322a054c817099615ac2f4845304463b84243805d01520a0413e861308920f4c0c181fe8243007405c82b3024217c41bb8b25017104860908351069a0b7c6b043518cda058c1a6c0b923f60ace152812105662f9c3368351069a25aa1aac5f30b990d3617086430b5647c40da870f0e121e64278868285bf37343398a10824302e416485f1024215bc31c8ed482430b24336834d02420a9459a41218cda02e416f8ae102410d464a28f21036a28f2111c5f10aca114c63c86270c4a155c84b8223038617fc0ff84c71d990d361648a070172329c16fc4cb1aca17fc5f78b2718010b2615282b30cda32040fc834c85672f74152cceb017108d63998ffe83e7132c73b88170ad617b416f8613028e112c16640b9803a07cc15982a501be07d411a82e1069620fc05c423583e60a94519411b823644fa0f9c2b3054a037c0fa82c9069628d4505863f0b5243842cd8793022207cc11a42c985660a9406f81f505920b8441f866d15f50b263368a3685670d9c152c675054a377c152866d0566037c0fa8f1305c220fc55842b3915e0a9633682a505660b241a587df1062037c0fa834b13ae260404e837507d216fc7ea879b0ca612dc3bb85cf230a28f2164cbdd05b6037c0fa89c50fbe275c6b18d1b12f6272c1c1809d05ca27941f485bf1faa1e4c3cd8653096e1c743bb918506e227cc7f38179192213ea159c66d05920aca1a6c67310620b8418fc83f16610be680c91ea8593037c0fa82c9149a34dc3878799104216fa164c83f05c60b8450c42b38cda0a940b18a0301be07d415990e10f361d7c4f283e9051615a41b285a5096e3bb2159c63f01be07d487087990f8e19544f2854113e50a966bf866d054a35fc33680df03ea251417082f701be07d438787990b7e0fa44ac42a5869625120f7c97d1105037e00380df17e5049e09382c881bf001c17c80df000e316a06fc66d03de037c0038351069a1944329831f056619d41898d9d15462ac42d4892308161e4c3cd879f0e9a171c2e18ea50876) (ReplayFast.packedGroup 6 0x14e401342d7867625ea164c0fd07a21b9215ac0a701810ace00388dc854b001c2a1428183c60074105427d8836341471f848084d707e41354279899615ac2f683550c2509ce0fc905084df07e4171824b222637ac3c9879d0e3a1bf4137836e84d700744e142638a3214840f3425b891e117c7e342298a3e43c2010c02115890886067904a843b493c46c41258c5a049210ac0350042082a0fece1f093a389a0c6c37906ba3dda096c35d1a01013604380cb1aad001e00e8007025a219442f4007831a07f44eb812d1b42007c018804d116e082c40b8006831b04b402687fc825b0074096415f842a21f2096c15f009a04b40f7415f809a04b4098caab0ce204c2096c861025904c64df8b3e825b0874096804d17e504b612d81fd068e04b4334813104420632096c1fd04b60874026834702be04b48b282db1eee083c330822909a20a742d085f30aea19b4589896f15ba2c844ff8b3b1446102c1c9876e84b70874026921a8453476c22391d90cc20e5407284c915961682111d0ef0836107c1eb8556844315a4483421d809a35441a381fd0442057c1a3804d043a24b2110c04d14e60d1c0fe916512da2c7c4d689fd05b6476c56d8b390c96088458884d7022a14cc27b87750ede1d743bd91b5236216c42ba8b3d0ac231cc67a8af504e23252110c34702be07f2104cadf16462c546d38af883071a240c141fd809a31ba0f7c66d137d075e1358e40830748e40bb4157999e16fa087c975022a2c5a084cb15022a25c2056c9a1022a24e2039c093003e00c404a922504162a22026c073015a013440340ad809a007403983470212043c8b2818310fa18e42b485fb068e0134084810f22ca0074039818310fa075c0fe80ad05ea23640f7815683fb0d1c680810883df24d40efc11b11a1075e16d91db1a020e5410f84d12309060e1a38109235e013400e807303ae239a056c2db23b645942b48395003a25e416d89e3030627a41f480ac83af0d1c084810f009a01cc0eb898303f2077c53d9165128e29840ab8d4714cd055e5308a7d02ae29ac7288a55040a29da0efc98314fa0b6c8ed85e71a0229dc1c183950c8a087c255843909a20a743e986610be616842ba866a83af0d1c084810f05b6476c026807303ae34041c1839503de077c28d870f0e121e6438e9029130e459416d88fd099a15ac0c141ef872a0b6c8ed856922ca0b6c00e81830059077e0fc8993134226d446a898883af0d1c084810f05b606a68ed8d01072a087c21c84d111d5069e38787090df21c741398ef51f01043e084834722ca04241a391af03fa0134039810f003a21f46538cf703f207bc33781d6821f07f4084804d00e60d1c0879165003a04f443e81a713a608220d3c01d10fa04f44e98c0316f6139463c8565089e16248dc91f4826b0344226813503e1043e0848347034e0de42b382db1eea434c35481a9072a189408741a783fa0134084854d003a01cc1a3887d124a247c26b84f70ef21c4c8d782212492069c0ef420984e2180a0fec1fd021201cc1a39165003a46bc0eb8ca7166632b467b866f023629ba0fec1fd056a0822110c9f9135207e42da421f8bce03940ff8c1503e1083e32f83c2841304640fec1090c7215c41bc90d282af00740ab41d793722d144bb8a09023629f20d4c37904f1055e33481fc824b18c431a872c82130134039801d24a22a5a026c04d0132024c017801f0062025400e8073024a04246d089d7102648941058a891c320502084c073062604941d283530e2e1ad40268093003e025c018801d117a454416d9225041620ac6cf88771e4604240ab838c824b0134039885e8213226c456883b0a6e192c2d4884b05c645542f18890809b04240928073068e075c4eb821d23de350c16d865f23b21ebc1ca81a919d60074138820913c62b4456f8abb12ae045426b804c8413083c8d9879b0f3a1ddc3898edf13ea259408a820883530b6c00e8ac713e22684533895f023606a458b85f303e2345c14e8d52843b0074334818c823707e408d420f964639243e441a9962a27c44d081a9160d082627c861f09ae37ba0ebc1d70f4e04220ebc0731c6a01cc0928bf9003a0fac33e8c5303d6075c2d482f3040f14cc6e041d783d6075c3e4812883d7492c550410980e63164092801d068e47bc16d8be703d60ddc2f790a30706329c65681151ab60fac1038b2f14de07bc8d981f50f260424144420787d619bc29e8b43119213ea0f5cca7195a33dc08a81f903de19bc57283eb03d507be5978a6f0b52166a0f5c66f0a7a21bc53e41df93c629844c9895703f2045428d41d795ca1f2459441a787d6069a0d4c1f905b9069e2d4868482bf19a42a54125824a33ac0af417389923a7c309415f824a1c1408c41259c8a31640af82db0f5e050c10485630249057e62c8e45068e057c0b991af0ade0b6c3d78183072a087c0d341838bda131c0c1918d1a2d069e74c9024830717b426380e50dce051a0b9c1730cbe350a0afcc591c8a0d1c2f3817305b6179c3d7815f040231ca0b9c2db0f5e057c1008e3882db30fc5a1402380462d0a0afc13109ba43046018172824b137c58040ad9412281c5008a05030501ce0af8073024a02b400f8031003a082c6d0881701bd057e4588125803a194c0d381a902da057c0928073170219b446d88d31242249c0fc835b05c6)) (q (ReplayFast.packedGroup 6 0x388c6e480e91c2a12440368263051e38842a98da5011a06ac8c58a751c52079c709400181e2388c71380010b1e3892000ce270002387c0018cb51b92022c03680f11c46124c13181b1001a26747868763007a12f460f845d08c211947108e1d00ae485a006c00d01e2388c249830f183e03b470a82951c26028c3b287510d32078c71083cb08c2110a0f1c0f11c4609ec3f08ded03c6103213dc45d08ca0c741e78e1c801b38a40068e1501da307c6e4826301e2388c3dd8767007b098c347920c801b022c03680f11c46098c14d8ec51b91000e0008e1f1c4e000c71080e7183e03c47118e2704c600f40068e1c807b124c0228e42801b38841e58dc9036203a470a806d01e2388c2498263001a384c53a8741081e00e62868e24801b017407380f11c46003401c827b050100e660f803d1bd9000e001800d8d2a1db4006400381e2388c24982630006130a006c26301e2388c24984c2800737240738c1f01e2388c131800301d23854068829b052a38a470985d9001a116c01c840c801b039c60f80f1057e388a000c0f11c46389c2498001001a38841ea831b196a039c0748c1f1c2a0a6c14a80a31c52384c3b3831d0d1e0afe23a82be8637389c0788e2309260c6c350876d01450c6e7138001001a38841ea80c9061e307c0768e151b920a6c14a8e291c260c7422e87e1104615946f68d1f245a078c78f430f81e2388c249826320b200fc131807a801b03c47118493001a1d943a880f11c461f6c70e830b81a23afa15fd19d1c39003613180f11c4612f4230845f196a38740748e1505360032000c0f11c46389c2498001196a039c0518c1f1b9203c471182630007019c3b387630d1e2674001807a8147098c07884c31c4500060008dc8801b0b4c7144001811603c47118e270926098c06782bf0a160c2c399899d00ce00040068c1f01da385420d8e2108c2028c222826504da09a42e48ded214e384a185c26301e2388c3b184bd08c20bfe20d8e20857f389c0d8808b01e2388c2498de704c603c42d1886c84c703c471180d11c4a10c42158e1d1d7e387a12fc16d1c4108260c78f1d2341079e2ec918c83c344846d241cb886a10bc70e819385a6387a0b6c18b0233154c6d240f181e204163028e2881e3389408c8e1d01e2385414d80ef183e019c0758cb5007e022c6e4843500f61a2c0828e27094206c4351410581e203bc0758cb51b92046470e8c1f007e10d403d868f00ce385406881051b4a062c0d5825f114a388424f90d11c3d041634686990d16046470e80f11c2a0a6c0778c1f00ce03ac65a803f011637240b68f1b0d46386c0d68d67020a064c231814683270e64050416d8936051e2a98e20823303c470a829b01de307c03380eb196a00fc0458dc9173e3b0470f849f1c4a10bc03d868b0d1a1a4c39e8f1b0d461a643838e1b036206ac0d68e271b4a359c08c8ded1fd209b40e54119820a03bc064811902ee22a4840864d0662098c0f04119820a032408c850b0a42146420783c50dc9046608280ef019a032444a8847066e07842a881e682130b8c0fc913f049630b44218793057a0d1c38e923b077502f612480bc8173071c73a40718cfa01c44eb893080e305b400e8b391c9201c45258a0105c202e46758af90232117458a8109101e0bec66787110b7a1ddc30d40b9a3de24c2038cb43187e3ab453b897100e22be400e8a0105c60afc0c987090e3a1c4436580b9028e26c404e81790eee1c3c3ae8b430cde2cbc8488af90412137c8c28469143d0afe00e8a01022204245a1866f165e09d626f886a8327051c4d88a77003a2804171800704ea0bda0a3c37705aa111c49840b9998a064a038c01d00e2051c45e80b880e329dc50082e31672051c0038e491efa1c2438e80710492174c0f6836f02f20e0c2b2845323ea451c2ad862d0c6a13b41a24071828e29dc003844900e205e48418f6107060d748804147800e29dc5a0801d028e280415f82ff167226c41258a011c92378c8be8f7c85ff051c5f742bf96820bfc15f89b085ff2d0c53b8007049609d47be87090cce243213ac1f91671051e1ca839704ea22f42f684c705fe345c8c68fcb095e15940a342ff872e22f41ca84c7070629dc00390f50342359407281f51a2212bc1858f6105fd0c2e0bc8bde84eb2d0453b88bd049209d4500830b07060e5c1ca8f052052131c3918d650f5617cc6f18b3886170c2c1af89308617428c84583c084eb0d5c8eb81e304ea40cc1e04193832602745f789b085ff007450042f38aea126475142ef800e235a12cc943022a28ea11fc11502ad08b6003825913ea28fc1a48aa083e337c405041a9894e328a096c08f2099036640680d880e7090c61c85c1045e307a018c0f9036d007e16d835d235e0d740d4812d003a00c400f802f1b4204e416d81f10416205c06f8073102507c61bb8be2825b0d7409682db228208b2096c9d7025a0e5c1ca835d05de08fc10791410b4a07c425484d101c908fe17789d7025a0e5c1ca83b705e6042c0f88657047d0bce0968397059a0bbc4eb839505e607c425a85a285e70d7409683b70cba3aa2177c35d05de45042d282f3025a0e544b142f3825a0e5c177835d22820e542d287f71aa50bbe0968397072a0b641668d53095a168a056c0ad12f10b7e1c782ca85bb2b4c3368ad0822f0c2c4458116804f) (ReplayFast.packedGroup 6 0x3aea015cd891b923894277847b08de32d471083cb0056029460f842f00de0cbc28580b91c4d02960b38fe280df10bc037402b88de388424b847b01b632d40368e2508ba00046b3851101460294217802a814b37246b38123025605d411e82431bda38543f0869b0d2e1ae478d86e303c2386a051c51114a101be494920c8057032c60f400d897e0282004c4650971000e00e813e800300240068da5000232d40c58dc88003000c0008635001a15642b286610cba1fa42af8da50012061c0648dc90312347c0808059247236341818d3b05d21164093400d8012061c00080cd20fd00266e480031c4e002480a8e248013000c71380f11c46098c10886d88007000413180f11c4600246e48107005638740378c1f232a0114345868d0d821a640518da50006409c8dd80a51969000e06c8cb51b92028c6d281891a3e0164000810100563874037800304c603c460f91950d161ccc0068e2301921f6c71083d51a7636246c640a38056387413180f100de307c8ca868b0e66388c2a980a281b300ac70e826301e201bc60f91950d161ccc6e48e2302da028a037c00d1b92000406680e7196a051c0158e1d01e2388c0738cb5001a00040048dc9020e409c34b86c100de211c5f48d6718c23692037c0ed001a098c037400d8056387400080091b92041c13180f11c46061c00680ed01ce385465a8465204e1a7435086d50eda3cb471480d91c360eac0e985971c4900360068da5030e00ac70e800100123724083826301e2388c60f9195008a417434591bb196a1b04052c0e91c2a0eac70d884702f603ec6b3400d830e00ac70e800100123724083862f0c6a098c0788e23019e2e7c0068c1f00ce465482e868f196a03a40528e152422154c7098e21091e29d2006c187005638746e4826301e2388c07680e71c2a32d42329027001a1a7c35087070eda3cb471480d91e7a386a015c02b1c4901be70a8dc91c360f044a4402b8056307c0738cb500023724066806f030e051e0c5907f1b4901be0158c1f01ce32d400080091b92041c0788e2320421b643b6814700de0f341e78e1f1c4211844ad414781e2388c6e480010012041c2cb802b183e039c65a80ed1c2a003481d4107835e06b470d88471acd01be0738cb5000218bc31a80c9173e01240238ded1a3e0404037402b9b9200240788e2301a200ac6b38e25020e403470f41078a221052015c0770012000408392a3005605da03fce2101223c6a015c00100120334083816505ce0bb44238e1b1b92460c712802b030e3c2c683402b835e03c48178e22801b00043178635019e2e7c1328269005500260788e230a16002470e800d183e467434586950e7a1ad43b686dd1c3e147c7128d670dc6369403f8dc881471f6c710407f8b2e096c0a3400d80123874285800101e2388c06680e7001a32d46e48e1f0a3e38946b38597035a082468f807f0d361a7435c86d50dc6104c6d2818720fd01fe0788e23204e061c0c587e51b4900360048e1d01ce32d402580f11c46119428586dd0e7e1d4434c800c801303c47118009092a12440c98e288057484470940099c4a00ac00480010c5e18d4064805700fe14ac1e68d311de101fe03f8000801300ac0008c1f0012359c03fc3311de101f600e8140801303c47118dc900121afc3b68808801337240d6850b04c603c471186790f620c4c002839b074a0022015cdc91c3601f460f80ed0782389403e8c1f01da38541d58299035e00ac65a826301e2388c2cb808b10a23c6203ec1af005632d4045850b04c603c47118067007e38942cb800900f61a2c34886b50d461b541c487fb03a205346d281870087420c6b3402b81e2388c07380e9183e38546e483ab035e01fc71240098b2e482a000c0f11c4600040158cb50146387403e8009173e1254248848f1c52387c71085170a3a11d48c040099c4a002460f8dc901e2388c2cb8d0300fa142c0518e1d1b92002460f800101e2388c0648b9f000a01040218d1f1bda05f470f84151ace148428c82c882fb01f42858dc90012307c00082630a3e359c0d6841080fb002460f82631f4a03c4711802b196a38946e4859701d2385400086910daa01f40be8e1a80fb0344529807c814738940048c1f005632d46e480f11c46165c0748e150002098c00191950d221a5436a876d04b638841ea80a3018607541d283ab1c36393c412902a807b123c710402b9b92002460f803f1c4a000413180f11c46165c03d868d0d221a5434c86d50eda1fec6d2802b08c2051a015c26301e2388c05084bd091e097a004ce250002098c0788e2301ce32d46e4859700123874232802b02da388424782350fb500ae0738cb501e2388c0048e1d08ca38946e4859704c6409c34e86a10daa1db425e80c320410026004830b1c3d00260738cb51b92389400080f11c4603245cf802b1c3a015c004845d08c238842a78da90aa636940c581ab007a1edc0bd8d1f01ea03ec6468d670a42059c951403d8d761b22004c0f11c4612446e480e7196a38940008263019a256c3b387650e821d4434c88231a3e0034004840f0a1614446b3816718d100360738cb5001a3722015cdc901ce32d413180f11c461194025895b0ece1d943a087390d32473443c802b0142359c2778d1f030e1fc2006c0a10fba097a001c0e7183e387c131804500f61a54347876d01e2)))) (q (q (q (ReplayFast.packedGroup 6 0x32d40248e2108c601846b387f1183e483434587330fb901860248e21000200141298cb5005e38742318e25084e028a024c001000a094c65a84031c4a00ac2c680611ace144402481fd1b92046445f87fa80c338940178e1d084e00143f88c1f241a1a2c39e87bf1c4e154c0764049800a38940178e1d084e00ac2c6851120821d0c76887830dc6151c6d280df01fe039a017c02b005e15ac27f8005003a22ea017ce25000a00ac2c6802f1c3e01847118753196a01d47108049014a307c906806f0d22143428886d51c4e359c0e38dc90ff6050c6d240a5809200bc70f807500c2388c712802b014a359c288907b05b901260178e1f000a01847118753196a3894015858d085e307c052823d0486359c6e48ded1c2a06b4024826d02b240ec70d818b1b4a07040a1407580c248547114061896e03ea026c01d11e500be0308e25000a00ac00083cd005e01d460f80870192059c6b380d91d82388c2d1804d0afe0b7203ac0751d82388a03ac101196a03a423080751c4103a67128437241a1a543b686910daa00ac2c684bd0926123c7138e210aa603a46d24101800a1d4c07dc5a5005500be1e680611c4a00140008035005e03d407e80ff1ace36940d980fb196a094c06c814b0d7e1db40808c1f010e04bc1fe4101800a1d4c711800104a63894015858d086e00f207dc3cd01fa359c07f8da5036603d4712802b0b1a03640a586b90da603a2025c00500561634065919d1f663f1a002c02b1b06012c70e8005196a37240cb8da5035600ac0c3858d01f6307c02281d10da61a3c03d84351c4903ee0028cb5032e36940ce8059030e00ac0008b9f1c4a021c0b38d67020203ec2c68b9f08e611fc7108ec31c4e143c24c81b68203101c05a404b800a32d40158b9f0202101c7a5403d88ba11d401e84bc800b00ac6c181251b4a37240028c1f009638740158e25012a061c2c680011d82387c217920d0d1a1a4434c86d503a240540d78e271c36129c36f8cfb1c261b8470a41259b92001460f804b1c3a00ac2c687fb0da61a3c9068d831c4a10bc083cec11c3d001600281019b0600aa002c04b1c3a3f8c09580050172387a002c04b1c3a02946b38187005616346e484130da21a6436986b9035a3f8c0958e250a22052c002821301410316714829b1c29012e71283e1005615b45cf80c51ace012c0768c1f0006059c4458161024a1402076cda50056163421a920d0d221b54074c7fb1b91012e0628d6707c2061c0158dc901d2387c21383c70096118c71080ed183e0cac078c5531c4d03b6001816711164202025c04b20b612e460f84ef000503a66e480c51ace012c0c3802b0b1a2e7c074845d01421a7436a81d1036206bc7138e1b0a3e12c41148847066e371a074cdc9012a012c0c3802b0b1a000407480a10d2e1a7439986d503a2030c0d881af1c4e386c25885530dbe3444710884f256503a623181011c410316062850b0a22387c015804b030e163407480a101da1a72074c46305fd0316015804b030e03c43a1869d01d2028470f845d08c638840808da503660312080cc9b00562e7c0cc8c6481e3061c015858d01db1b542098dc881d30f1c213804b0b1a473420791c91c46030c24f8e211c523724209903b0da21a6430480a11c2a1174134928b1c25039e00e888281b70a4c072400381fa014c0b380028197000422e846504a632d2015c0cb1c3a38940158c1f086a28aa015ca2b01b6388c000802b019638944e981671b92039c2538eef003a27bc55f8e1d173e109c70f823d083a37b44cf911511e6054c0fc853e81cf38944e98abf1c3a00047138fad23c6164480f8ea1133e052456b83eb1619036e712802b0196372470e84310b2e2b843368ad6819b16443c2807a819700ac0658abf1c49032e28580cb1c3e38940668c1f01b611740738e231b921244217895b0fa21d9a073c47b08de32d40378e2081b7032c70f842f005600041fc83cf1c4201bc8e48cb50e8642540cb86d51b92061c6d290150356389c8108eef1c4503360308001010e018401580cd003a050471291ef218a2a12066c02b0041032e030802b1f69032600e8d06817301847da402b8056388c71280c91c3e032c6b3804d019a02e40ba890881b3142c28784230962389a05cc02b1c4602e471240cd8056388c71280c91c3e032c6b3804d00d237242cb81ad10e2036470e80cd07aa0e1455c8e2081b300ac7118e250192387c0658d67009a37242cb8871035a01a41e680cd8486463c70a8e29181a125414d8686809b01a40008431086e387460f84fd09fe08f412182d3009a37b470a8e290256372424a829b0b2e06b433d8cb5212a117423a847701223882065ce250056388c00080cb086210dc70e8c1f09fa13fc0b3804c819738940158e230192387c0668e270b1e24240b3878d183e032c20d40cda0ee3622065ce250056388c21b80c91c3e13bc285851f1c4e163c2a2877d0f0237243c386d3036222640aa40c99c4a00ac711842b145502e62cb8dc88057000401580b91c3a032471083c9203e3bbc7138e1f09de3894213832f1b91032601580010946134a05cc02b0002407c70f806d1c4a13fc0308b9f1b7608842698eef1aa612342548e271c4238a4286901d0c22206c70a8cb5053601bc60f80a5047a37246b38ded035a19ea015c02b1c3e3b041c2852309ba) (ReplayFast.packedGroup 6 0x5c8848e20809b389c0e480010096129c68e8e131c4a005c7108091000a347c026842f0396387c71487e320ee0a842858d2d1acd01360028d1f0082389c0e480010096129c68e8e1300f61a3434c804d196a063c04f86e1143a08e470a404d8d1a3c443458f6d0d1e001468f804100ce072400084a71a3a384c1c180171c42024c7a587531a2206a467d8265030e38a442782931c2a120c096825121e600540d59016809738940028d1f1c46165c0258c1f0082340a025c243001232d47138e231c4a165c021804b1c3e01b402880010126344471480171c42024470a8c0d053607343b587410e0e4724162850b074a294c77b404b8002024c6888e290392005c71084b11a3a384c0c28ebf1c39010e7128005086210ac8008e1d1c3e00ee83b81708013001468f818f0011009e3fa8407223d005e0028017196a013402880271c3a11d405040278096005c65a804d00a2010c713803b1b4a38940028d1f000202cc23984751942388c70e84310b1e13cc02d85450a16294c029802680b7001468f80f90efe3c440299010809b010c713843f00c5010e0218017196a013405780051a3e389423a8e1d09e611cc7118431194200ec6d28955000a347c029c1891b9101360028d1f002e32d402184751c3a11cc7118ca108ba00ec6d280f90002013402580b0809b001468f8e2509e6013c218805100b6307c6f6919d0d1a1cdc78883f1023a07e44c74043800a347c0218e1d0076369400b8cb51c4a01340288c1f086a1fe46e4404d8086387400b8cb5000202cc025c1871b92001468f8e250076369407c90110d660132021c017196a00045cf913b0a9236a484a837f1cf900ee078803b1c4638942c780431b9206c40e886d90eda01fc3dd4043802e32d421f803b1c46018c712858f0926001468f81870fea117423a8e1d086212f43b386b91bca010a01dc017196a10fc23985531c4e00ec0c387f500c500ee2aa8017196a154c71384731c4a00ec0bf87f50ea6372460f832b1c3900ee00290c70002005c65a84731c4a347c6a9803b0ea6335c70e80df09e6257a01dc017196a154c71384730946389404c843f030237240d8804b08b6018c2e4829300a2447c01d826504aa07640dc8e13049e399c030404b8b22001468f83c5079e0f5470e8e1f09e6109c2868332802f372400b8e27023237240028d1f031e002407c81ab009a1acc02586d10d8605ea00bc43f00c6001468f8e250362063c2c8800903a2014c3698e1d0e821efc00b40c984863852031ce251c42001468f8c1f0082018c711858f0926340a031ce25183e0004251806309a6001468f804108ba11cc2378cb51c3a10d4065905a80c7163471280051a3e307c0208f9f0d161a4439e878300c6387421a84f30f7e151470f850b083502960028d1f0082128c2528e211c3e10bc286892900f5018e60f80631bda000430884cb0c0a3854714829b1e4a1a4c3838f2f058232d4132913a80c7018c00280c907ee23fc05240c9800a347c22e847b196a0324065c18f1b9103260028d1f0082471a052d0191e61028e6f6826d1c2a184400440a1879e0a1203fc42b002f43b470f400d88623892004ce23000a347c0238e25001a387421884f3204e002434d801701b900367128e23000a347c023800d079a01fc7108461091e0284350876d0982163c7fe8e2680ff43b4006ce251c46387c6e48491000a347c023842b001a118471085971d721da436a81d10ff606c40788da480fb10ac7124075835a001468f818f0002468410486b70d72163434c86d31046117477785951c4d01be00284051a3d012e0028d1f031203e4712804b2022307c0298e1c809b001468f80f903560132030c2af057638547eb8e1a80a70f3c02b836a8097001468f81ab2042388c02590150652389c70e90771c3e10bc3fc404b8356001468f80f91ace012c60f872f009b1b140bd404b800a05c46b38d1f01f23f8c70e90110d5e1ad491386e31c3e142c87b40498f7e36c480840198002025c6888e27000a347c2548dc90dbe06c46d2818903a248043db400f800a347c00080190756056465a81d504ca003c03f86ce805f001468f81c70386359c6e48da50312104a015d19d1f66096a002c001005600140178e1d0092387c0298d6701fa013471180cb230a1fc460f80e9009632d4249848f012601646c78d8d1c4e388409d851f07aa080c33b404d8092387c252804d0092107470f404d8092387c017800500560f5c86b804c80a7014c03080491c3e00ac2d180371ff901860298037009241ac70f40538092387c0178e1d1c4a00140158061086210d47118c1f00a600740a08569111614042708eba80c305140248e1f005e00140158b9f00c236940378c1f00a600740a0856911161404316863525524612037cdc9005e3874002802b0b1a000403b919502ea1a4436a87fb196a024c02c8d8f04a604ec7a6813880c3018471381bb1c4a143c0a2802f1c3a0014015858d1b9201bc60f8175008a4654066868b0d221ad436a8783029a07542a28313074a13bc060813b0af2017c06f406f80a60b74445807c80c300143f24049809200bc6c44049800a00ac000804900c232d46c7806f1ace03f40868d8c80df38940178e1d084e144416e8145080622340154061809200ac017809b14f10126712802f1c3a109c002800104a6)) (q (ReplayFast.packedGroup 6 0x2c0078e1d012212640d880110096307c2798591079200045cf8019065a15143c484270ea2006a00cc50b0a1a0062012c0171c4202440078e1d001612640d880110096307c1e48001173e1cf439987bf0037110c70f845d08c6407c0138cb48023004428580150033341470f40158072002a008c00f0022307c70e800b000a347c71281770b2213cc21a89090e8e2412008c0111ace005470a8293001e38740058575002e001468f801901f2369404a81bf0f66420c70f8e7b05ba109c71240198022359c00a8e150032384c15086091c5100660088d67002a3854149800f1c3a002c0028d1f012e182471482a71c3607143d98e1f003201247124019800a347c0c3818f04fe32d200ac00105320a5414d8e1b1c2638a404b8ff2802302fc14980171c42003c70e83c9000a347c027800b093206c404880f72342006c35b87510022307c03a8cb50032005470a401980a2076400b8e21046e37b40ee8e1304ee448c12e845d0b92111200ac00b05320a5414d8e1b1c2638a400c85911c490046768869100dd003e0078d67000a347c005801523421ae43698011004a104c2c6800100ea32d423d8f4b09a60b4425480c4804b002c0078d67002a001468f80f7002e388424c81b101223cda00ac50b0a260052007c011001e307c0128da5012a06fc7128067002e38840058499036202440008591014a036c8094025983e001412b8d1e801f004400b8e21001612640028d1f1c4a1644012800f00623692007c095020e002c71285910022005c710849903620244000806d047a090c6f68e15001e404c70d829b1fe638a2012c50b0a1a00563f18e1e8023001468f8187031e1d4c65a400b802e38840028d1f1c4e389400584970936387c71480150022307c020807b0d161ad40128e1d20ee0f346b380d92341009671380171c42002c24b8e1f091e388c24d8e29002a38940028d1f0022307c020807b0d221b5434687370d163db4061848d000213cc1e483ef08ba118c2208cb50ff2024c6d281c310fe03940858e1300c238540c390f319ae37b2008ce27002e388400584971c3e123c711849b1c5200140088e1d004a147c88e4025800a347c71284f3002e38846b3817101ee40040298cb4802b389400280010396307c88e918f0a3e00940b88086802300ec7f1400b9c4a389c0058e29002a072c60f80111c4600240218cb48023002c7148e25002a072c60f80111c3606bc71380171c4202440028001005e38747f18171038e41dc43f8e1f1c260a7c03686ab0e0e08f41218ded05863852017c00b1c52389400a81cb183e389c2138e1f009a447465a850b0a3e01d46b34015801638a40088e1b035e389471380171c4202440028d1f0002005460f804100f647443488299053e1b5470a887f007a00bc0e18cb50b2e369413b8e2303120ca47a58e1c802b004470d8015008e0a6406440159c4a389c00b8e21000a347c0368e1f00ae388c0048cb5002a3874279845f00b5015e0368e1f00d2359c28f8e25000a347c83b8ebb1c3a14142798868808f389c0058e29096a004470d81af002e388404880051a3e000435586a30e0e1b3c01e8cb5012601440238187031202c46d28265038603941578f3d1c29011e0d780171c42024435186cf1fae032201ec1af000a347c0c780091fae182470a400b8022386c0d78e27002e388404880051a3e17cc153800b1c3a00f465a8047031e002402b91d1183e3f8c0b890771c3e01b41e586a7213601cc3678fd71c29015e0028d1f007a32d40c7800b1c3a004470d82a7035e389471380171c42024402b8c1f00ce10bc7868e1f0e5e41dc6b34057807a32d40028d1f031e002c70e80111c360a9c0d78e27002e3884048800100ae021c0b890771c3e01b43528699047a028c41b403d801638747128e2700022e7c01e807f183e010c031407f886e10bc0838e22807b004470d82a7035e005c7108091000a347c01e8c1f00ce0104780403d801638740088e1b054e3894713800500022e7c00a8e1f00da00f4031ce23094e3d2c3a9847b06fe17bc76184d2807b06bc00b8e21012200042cb8d9920261db40c3803d2129005683b8ac28017004470d82a7035e389400b8e210122001468f84f30096307c00a800b00da387c029804d1969016e00b8e210792001468f804f07de1cd4399844280a7118c44b4015802e38840488e250022386c0d782a70096307c0028d1f002a109c70f804d196a118c93486a4809b389c0029001206a496a00ace250022386c00b8e21012206bc153804b183e0f240028d1f09e6013c78686a521361acc39c8f4f0d9e0fbc22e8463196a01443fa911f030e09947eb90111c2a005489184831c25012e03384351e4e4652008ce251c4e005c71080051a3e00040e4804b094e3474709804d1c3a013c27983c90022307c21a91950d161a34399873707de118c65a80931a221ed47144011800a347c712804d1c3a13cc71380171c4200040088e29101a344465a809508c6225c07c8da48023001468f804d1c3a013c71381c90002012c2538d1d1c26005c71082a1002233ec04a80931b4a067c3f68cb50fb2118c6784011802e388470985cb1c3a001468f8001173e385411e8ded03ba43cc44486f3196a1d5c008845d004e134a026ce270096013460f81c90002129c68e8e13047a090c6f68e15020a) (ReplayFast.packedGroup 6 0x27da065c1f90145032600f806e818b19b459086410caa14ec56040c38c7e2ac201dc03b064902fe01d8218816700ec34040b180761ef2044c089177102966008d110129026e003837481230b84718408f93ae003a046c26904da37ca044c80316e9015e0c781b10df61012029c631206100c604983eb05dd00b600e82db0549009e2538136801f494c00780312506240400e8561004e087415885fb10fa04f41fb827116ed009e496801d004e003c4688031122a022449a8d45005a247a007c00f011a0444496928312020de40188915011224d400e8027100e137c9198053044a023c0bc805702b62364163809100260d1c443408f801e137c01880890716464a007c92d0062245448f83ed003a02346248111011224d42d58027126e015c171800f124a15fc83d8ca522d902360448935125a16ac94189010062245486a809b011a023c48f83ed00ae24dc6718031122a247c00e802705c615b449284d70c8e1ee48da8f350eb212dc236408fa5060ac4480408da50624041bc856d034605e40448935125a00c448a801d004e23640ad8056806300c49418901011224d400e8027011e0de405288d9011a24b2052c2cf1899023e02b808f11b223444968089126a007408d8026811f029401892831202022400e826506ee17c4047813d1d262dbc1678c3705122dcc5f88b71052e3ea48008b48811f4a0c0478900814b23449418901011224d400e802710fa24b402b811b11b2023e1bb8efc80634a0c480808f0062044405280b1015e4352058c01d250624040478377014a17c4018923310f90296018808f03ea4a0c4808089003a009c052879d0e26015c7be83471d5600b443e40a5925a07d4044913f126900c60448935125a07d400e80271a5600c2047c05711b224b404489352506240400e802703be0de4046c10900ad02269298ceb125a4a0c480801d122a24dc038801f1b5623c449187930e3a02240fa821d03423d7c02b4089925a245400e9283120215840388dab12461e7438989370c8a16a4013801f11e20b841f4927109aa015c7be859b068e45941c8887c80a301440d4404193d224f404e8978807700ec33a803b014a19b400e883d000e0104046808f05b6213441381ed10161c840b1870d102a45d4044889303f20ac441640a5807601040538089811200ea045c01f140d022633688b8808300ec3368862807700ec42e8671119500ee45a80a50076230485287ad0e4e010404488288083030c059403b816600ec414808b011e212441387230df220cc45a403b80820ddc1b285eb111e00ec392808990920ddc0208827011100ee01d88110082023404586cb215e022641c863b1d2500ee05f8041018a23047328625003a20e470583830ada0de404491af05aa0d1c2fe8849016200ec0888051189e0392062c01d107222d485287ad0e4e209c42440bf905202fc460801d107222d4061c08b011e207205fc829008215b41bc80890116023c45a801d003e20e442088330dee1c346e583471d5102ce00e8838816342ec41340a5803a0a0a020c8cb0cde22aa017c01d0ce60102015c66d0056001c053804c805702c40158149005e316c63e80b31d2100be052896a80570294656866d016209940158347000e00bc28a804c80573a4405880b300563162059cbdd03f220fc33982e317fd02c600e866d0266001c5ee81f9090a1f0c57080a2814b19cc33681870152001c00e8be503f22ffc171831e8147001c32a8f5b0c2a4582050c0a71529027e31c89d31771025e1ca8866812b17b47bf409383de04c2048c2c7041d021e2f78527246502062f5907280ff0bdc5f2407d827a13fc00e815d027901ee72b8e710756375202ec3f707fa0174622407588de1772039c53319f901be034830d1e7e019c036c3b9230a012c649828a80d33c5429d8d9c80cf19b40f4406380e2001c05382a480c33e040c48f8280b744fc503405791ee19b447c40538ac21662028c0d50101013e0038584802f18fc00b404d800e0482025c3b91e1501260038a28808f179c2844043800e08aa020c007014e08aa01ec2e303f23df438787090f561c748ac8667210900ee62a8d0d022205e474b40398cda2922019c03312c90046008897e80630bf417d800705c223c2017c007014e002a015cc7d014d009e5c088e6801b00340054025860e2fd200dca070bea282200cc2591385005e322864b165100564c189b9070e262a008c26b148d003e32384d71bd1003600380a711c9002e00e82b28013321c040400584960b9416f40019b92000400581b1001e388c0048593196a001470e800d08ba42540c381d10da600440078009196a001470e800d08ba01747f6400d801e002465a80051c3a002c71185930aea0004006806700da307c70f9001079a168c43d841d01c603844538e3f029e052444f400d8016003c7118593002e388424c81b1012211dc0078009196a001470e800b1c46164c00b8e21093206c4006801105a638a414d82a11c2a384c0cd81870982385c0e84011801e388c70f807d002e38841e58741001e388c00a8c5e801b003c0058e230b26005c71087671d9500160078009196a002c7118593002e388424c81b1000a347c1e4845f0056307c006801d009e0f8425e87670ed21ce436a83ef03a204540c38c4313c1003e71280250efa001468f80171c42))) (q (q (ReplayFast.packedGroup 6 0x147c5bc80e902d201245da403f804218e431d803f008a2d2c065809f099603c45a480e902d201245aa409f808a2d2c010803d007618e41fb8b57084e40d45ac4045804200f401d8145008a2d5c2138b5921de00ec2bf8021007a05140228b570c72267c1f58be680f3050424d80f5017d0176008865b0cae3b5a02cc0110cb6195c02c8c0a808b00fc01086230c72189c1fb84cb157e03c429580b9169100fe010803d0022195c3098b5b085610c45ac82d316ad00865ae80110c72008401f8bad178e0fdc64c83cd08ba2dac6a78797173100fe0088bad004243b401e843317aa18145ec829b008a00fc1d28ff8807f00ec010803d08662f543028bd917a6126c01f851f17060a6c0188bb904762e640588b8a807f43bc01d4021807a18e4010803e80af00f431c803f87ee015a010c03d00ae2f3c31c8021007a10b422e86590c4e2f54237847b17a62dac01f85af0fba061c0f840438b8201c201dc6590c72189c06d8043007a00ec02b83f708de155a02bc16b086a10bc5e0403b8cb2167c06180db0086015c302807900ba2f1c022809f094a10741ea82f304622e8c01d81b11715017601e86230c72189c21a89d3157e03c4294816916ed015e04f804301b6004432d863907ee11ec1e68a591a9e017406e809b16d62dec02b8b8a81bb2e640788b6e818700f402180db096e004432d8639175a10bc0618bab07ee0f3446f8b8f0996017404d409f97ae00445d7803d0086036c31c8435085e2f245e883f708f6237c22e8b6d0f2e2e6a03cc03d00f2010c32c86391772167c21a842f013e2ecc5da80b902ed01e6016863901da01e41fb80dc81ef14cc40140dd8cb218e431d859f00922f1a03cc0db002218e431d84cb00922eb431c863b01b6132c024804301ba03b407b80fd178e2f5c5c5847b1a0e06c41d68b6b030e01e207bc177019103b601680310079037631186270a520372018c6390c7600c206ec0dd17ae037402180db01ee2f443f180ed179103de217803c81bb03745be8175019103b621a803c81bb010c06d801103760374287851317722eb45e78fa31fa62e8a06ec04301b618e406e8abf002218ec5dc8c3504590376008865b0786037431d822d1771037631c84cb07ee00f4008865b0c7610d41e1822d1765010e32c86230c72189c0218b5d0a52167c55f404380862d74065c01116a6196c31c86570c76032c2858803169203f46e19107168e0a4437a8b4e819718e458240438086196431c816916ba167c0768b4880872d7c32c863b16aa03245ae80cb0a16200c5a480e9169a167c2c8804281972d540648b5f0cb203745a480e90b3e032a06ecb5524da032206dc0db16ba036c5ea803d0022195c30980f701b6188c313843301ba2f1a07bc0db16ba004432b8613223a373c01e40db8cb2188c31c86270b3a036c0a28529157d036e06d8b5b0cb2167400886570c26188c31c8627007a2afc93580dd85a6149206dc6590b3a18e406c8b5f169603743b486d501b603c45a480e913a503c631c80ed9006142c55f40e9802205a461a40db8c72163c5f3863b00862da45a58b5501b605a45a68b490362045481040dd8b1e124c31c84c3098210dc218845d248d036e31c89d281b310dc01e40c380222d4c21a8ba8813700f431c807f17f500b661a80118c0e08bc12180db0022189432b80dd01b2177420d80c3005a026a06cc0db01b209045aa40dd81b6004432c865700e2037413e80c281bb036c31c83f704e22d5a06dc01101b6196411140db8c22036c06e803c81b7036c01e40e7976611ec5b240dd979a10dc5e740db885a10bc3088bd481b3001c16d80c0809b19b402640cb8c76032c02140cd862e2892065c63b045a15dc02740c98c760036006800e818b18ec4bc8d6f1315004612180108147142c31c80030111004600882db0016026e1208b550c222edc01e84371771004616d82bd045e184401e82410472181c2858639014601c40088b91169e2e345c78b9d022617042198b6f172a02e45c940118136028c168822f048218ec912801114861ca487d926317f62efc5dc83151745030e5a88b590b822d82051c09b0482181c3128657018225342ee90ed0c46189c52182ad0a49026e11786291bf500de876841f09d600da01ecac1007a026c0538d9c813700f404d866d1b3a26541bb82d5088e36aa04dc0550f8600740038ac1090a0f9201ec37515ca00f40518992807b298400e89e301360dd45608ae5145604a401e801f15c5028e0e7812880ff15045f3407b8ad60aaa037c67300fd01a64be82ea80bb353c02e4067861201ec1d383a91ba100de20f90ef084200dc0a840558cda19d433980551552015400380670cea047c034865480cf015433a866d00ce01bc1518a9c80df2ab40038087193e222c4c6811107c2303c00e89da80cf001c33680550cea030c32a4055839e001c336806700de031402a835d0cd233ac06f8d1b19a2007406f81f50cda0b5c051892e818b0d7467580550cd2037c00e82f9022d01561af8ceb23ca19a406f822700aa05bc75081e5041501be339866d00de26ac0158c6e80df019c33980070cda01bc32a863f166101be0438ae080cf19cc003866d00de2c7432080670ca901be33680c506ee0b5422380c900de0d9469240c9800e1bac32a40c5800e031433680c90caa19044d380cb003a) (ReplayFast.packedGroup 6 0x137c044804700aa037c356800080ab07d402d8001011202040fa8089015201543e187950b7e0f8486b80a900aa1f0c3ca85bb0c3a1c2c00e806e80b7007415a80550f861e54385805a8113000404482b50266000e00180a8811302245fc80550f861e5404581f501120d0c33a80471ead022e000804701be01361bf804c8113073c000404799d6316c00081cf029100ae30987af03fd000633680930112029c02a87c3000e0074000802b090a022a000c01d0112029c1ae809300aa1f1c3d187c30e3e1c2c003897b130a26dc46d8f7d23de07d44d9893b01be18fc2d49175000200f402389a3041a48dc2e3840b134d024e336809300563202049c08905b6029c1ae80550f861e5489f81f504f203cc06f4001800e0c4c0008103215240a40bc83831d3247d2044c301003a02240188007090a315a044c7c300aa00c202dc47100b5021600e89fe80ff02b44c3900b022a2cb408740638716318a02bc53300790036178800d000e016402b8379009e01fc52e8a2505c6192401e80630e0a0de417785a900ea1fbc116407f85e201ce338804e80af0bc41a380070cd201647408347000e0034334839b0e0a15b42d2859f00ae0d1c334857f05de08b401e853307d611e4743405980b2286c042405998de158450d8aab00b201cc6718b1e80e726b44b6807f01122c4408a8a1b155631bc53982e305e22cfc45b8093000e003452382db007a358c29980731de20d6c3b780a50e3a2bd413883f7016e365404e82671991024e4b6807f01122c4408a8a7322ea1c443bb8073007902262a58c6e808717b40214085955647bc496407f803a27f2026c5ef009901ee5278a7b071e2d1203cc1f905f901d61f585331b79017693c8aa08007000c7354059800617ea02bc0031d250136001919e8093000c869404580064072021c0030cc500c633a8043015200c40228e451e910116018804d007a010c0188bf90a8201140a48cef1ead011631e8643144d010e5f98031814e00c490d403f81c604d2018c03119d60282018d1ef008600c401e80a1008a14ec33683630086037c3e681f50062029c01e803f1a5e2c82022c0df1a36029c1b48045069619b44b789af10a62bda022c0a70071010e0538c6f00060ddc2f78e92807f29244b78b1315ee0d2c2a0830480630d8c0538ce8805b0fa401e4027847e00861f5803c80230fb478b8338800700fc01380110cae184c03c800700ea00f400180210c7218ec0778043008a1294016804900ae00c4177854101ee14cc02e8b77045a2e240b39267075a2dfc02c80e5144a0c6415b8ba0808701e401e8011008601ec61a80308087008411e809f0c720fdc00180270022196c32b82910086025404d4043807a000c0138021002218e45ce8b95046602545c6807f008501ee03c80270042004432d863b17820f0c1198ba1054a17045e54079807a000c0138021002218e45dd8ba7053601e45db807b176a109c5d9823d07ee2e4422e891901cd01ee0108079176e03bc03a803d008a12945d9823d1a0a00445d38b91004208cc00081db004e189431186290cb618e432b86270a163a840518b7d0a52086c61a8bb1039234742ef8289174a030413389ad07d6268203cc03d000610ac2188bb5008a2eca03ac0030042196431c80c913a62c142858a6d0111000e01380110cae0084309803d00f2091431c8003047a189431d8bad17722e645bd800705ea2e2c61a83ad0062024c4ec8bc7056a01d41fb4079807a009c5ec8011175a0a6c5c180210cae184c11e8b99048a08cc5dc8ba311423da43818f2f16d6027c5e3802d0061015e0088ba900622e9a013c027007f091401040278022196c01f83c3009a00fc06480210c76196c008805707860214041863905de00f401880070cb2188c313805d00f201ec0b385a50b3e344402c8fb5013e14ac0d2822d004e14cc15c8dd313d9027e31c925880f7015c01f80c900f2196432d81a3000e167c0b8857f21e101e601f865b00220f0c03c8ceb00ad01e60108639007a00c41fb87f516ce2e240088ba90042032431d80830c720eb4866895116ee062c5f68b8480bb196c31c865700f6450c47f873a80b3001c0088ba917122dfc5de83ad0199015e01f80110c7218ec02b8c350091015e01f80070c76015c099802d0125015e01f80070c760164016809300ba015c0628b9903f22da202ec0210192020c01e86390c7600c45e383f707fa3264057847b179e23cc5bd8113081601c202cc0110042196c32b8b6b00b208f4148405980222eb401f800700ae2e641368c350189015e11e8020808b008431c9256807f18145db8bb9007e00ec5da403f85a62ecc218803c807710ac01e402180760114010803d007e10bc21b805709962f3201dc03b21de01142bf803a808b008401e803f085e00ec00886230c72195c3138abf008a14ac02c861305a649aa02cc623004218e455f8627007600f401f842f008a14ac078899f0c7627bc4e9843500b2407c0ba80eb068e303c02e853e80b3008401e803f0c4618e455f8627007610bc022852b094e03c421a80591d7e2dda02cc021007a00fc31c803b085e01144e9843500b20d1c0ba40598c0a188c31c8abf0c4e14ac28580f1133e18ec4f78011181e14fc02c880124aa2dfc5e58bb3053601745c48473015e01e45e1404581e218e44e98abf0c76)) (q (ReplayFast.packedGroup 6 0x7401880e900b201140008bf7013e02e403d800d00e100060228001157e00ea000c031000601148f782db1a86358c33080370b3e197c018800100b2008400e8583003200cc68b8d1102ae030a019c059004200c407484cb110a0fdc7048ca900ae00ca01bc0310006350c33082db1ac6000402c802123de007407480c519d60c442d28037096e134404b8f2900ee16e40388749236600f43cd80570ebe00cc23640458062000c8f7804f0096011402c8021003a00c407489ef0a7e02ec656404f806201145f3404b8062000c01d80459a861984864403b8062000c02c802123de0074510801d0062329c01c8cad199e3062018c045006200746298bf90ce200ec027876f0ef21c743898c0918b201648ba8f831efa32dc08881f503f2037c66380bd03790116018801d17f2024c4598fab00ea037426b864700b200ec3b791b50b5201c201dc07501ba015c76e403197f2008402c4025803a01ba00dc07501d201d400d80590062012c01d801b00060b6c1b487cd2282009201dc0750036015425b8059230a00e40018369008a000c77980e90d12015425b91850036016403282db0106329c5789157195a00b404e82a91962375c1fd803b04920f34046404580aa12dc001918501d23bcc00d803105b6091c7538065030601148ab406580b200c4025c37300961d5202ac01b00aa000c779805900ea021c787805fa2ae2bc401c8cad005a085a02ac56f00b201d40188373217e012e1f0811101d233ac8ab8ca7007246dc0408cd4808f329c04088428073329c0fc80e922ad006e1b18074800b003c051803900de029c00d8004808b330c40280d917b500c600e856300623bcc0014031a17e419c610807c804b13746aa88188013000c8f7800900060da412640098392002400cc00306d20b6410780cf0746007c06340098392006404c84ad059a002200cc0190096000a00cc01d00be000c1b4823d00d100260018d6300be34fc0e48369228200742c08019013203940128123001201b2012c215110500660a1855d00960092000c06501ce011400e815f13ae011c01880a70032003c00082db00b2358c2d58383002215d402a8de305961eac30c87d50cd5015600e801b00e10066022801d01ce007c00c838f05ca00442bf80b100b201c402b8021150500c6022801d00ca039c0af89d7015a0da408a805505b601648a08071001a4324018404780de0454023406585b60074073804502be0da41078d6300ca3bc414e801f23190196022801d01ce057c4eb80ad17ee01640fc8d631a7e25840608111014a01ac05b83f701b6019465481c1042a46e2022c56d06f201146c140e7822209d205ac0e7016903be1b4800280f30444863404180f24574139401181de168c00884b70072343c26580591a7a0104442802d170e1d843668195032204440bc80f307ee0192079c1790fd100462d1805901de30040208d3d01e622cc03780391a1e030c25b84c9110a13440168b870eb61d643c887730e3a1e949078bf707ee334c66f80970cca029c0518ce122b23dcc6ca8609031233247ac801081e70e94629403d887a00f206ac40b007900fe2f4803e8013033c06a800881e347bc00140ef81d2314a050c70500150236050808d197a099c665408d811a075a076c79302f21c74854402f80b2046c01780590b6207e417184df0ac6360439087a91e5619fc6af408185c60b8404040a19be632ac1348dfc810b01c402c803d114612dc645407599c6316201bcd3d03f22662006c5a903f2099417182f10c9603b401b803d040a43842f9879d00ea1c4c7be800d03e60bba01bc1f901da142c2d482e3007a036c1fb90e10816081c3c983a10b361c74003800d0142258401b80851ee606246f040ed8c9607e41718be709ae3d4a031c45d087e386403140eb897600f2074c9d7000501fe049866f015d003e0078c828003000403f400d8002003202cc00100b1039e000881e80830004020406b800201aa00cc001003100ce00080328037000400d401580020052056c001015901c600080708047000401140df800238da06ec00103d5036e0008270819b000465940cb80022952064c0011d01031600092248187000441d40c18002224205fc001118d02e60008b06816b000458d40b1800227d2057c001154d02a60008a90814f00044e440a38002270a050c0011475027e00089a0813700044c54095800226e2049c001156d023e0008afe8117000453e408980022cda042c001163102060008a1680f70004533406f8002282202dc00112a101560008946808f00044bb4039800225e2018c00112c900be0008942801f0004047800114f626d400e8a0700b207e40078f7d0e1e1e64870807080271e448db400f8002016400e8a7b136a281c0fc800f16660b6c01e88c3068e0f040038ef1014a2bf41f48ce305162c5c08789dd10dd003e5998001001e0de400e8a07136a01640fc8a7b118615b40068f7d1ec2069c0bc82bd034a0c9c0798013005e02d41ae8ef0805f004c77480a4801f00041bc83831c2201ea001c00f0003011c01c8001230a132c018801f06ba19a41458001800249cc0188003031a011a001c055005e000400181b510e901562a0803c808f00045f94039800231ba001c003069600be000866d0109000e0038039000300040238007005e000c15a40478112) (q (ReplayFast.packedGroup 5 0x1400a8007001e19c40048011000e008c02c808f011600b41374009800a0074629800d0012001400087050016001c0118059019a19c4016801300320e82009c04d001b0074003801f18120074003800500e6001400e80010ad2001c0118059019a19c4016800d07020254024826f001d003600380050ce202fc02c8023019a00b465b800100360374171800d0b9201c442a85a9074246cc93881f703f61e4c3ce84db09b21c7439887130166018481486ef21e60eca006c5ef00b2008c00280cd005a0004171800f0b5637ac0fa800d0be601c404291b300c6172c076400d85a217bc165824909be0a1c0638253212a4afa004cc09000f000c00280070126008c000866f015e15a4004886b0a0235d4091800c8013137c00040078002001c00480ab00050026002807e800f001462c8007000a008c05480590002028400e88b3005a0082003c01d00b2001401180a90136016c459802d000e092467380130ded001e0118059000a02a4004809b116600042b4805b013a00b406981f9002e006c0128007118a009c007802919560be466d402780b2000403c8090804b000402c802d03f2009400780791a650096000802d03f201c42d480411a4e044421f805310d5008e002828c804300147d5809b03f20e8200fc00518a5005e00280010036007c00b805c803f000400d86710045006604a805903f2009200bc0d500e10046002801d00de22cc1c380a680133164002c0f1003a01c400880190002007c02c801b002e003c01c80050bea01640048070800b0064044800500322bc402c80e9003a03ac02f40058002006400d80b5000647bc00080e90022006c00e8059003201c400b800f0b6203540108007000a455c0fc802f0196283a010c07101aa000c000801b0ade17b413e8019003a004407482db008600843d7820109be1fa43c68c4723720f8c01a821508ea098404691568043004400e80590032003c01c804680330044000806d000500462f3801119d6004400080e90ade35b401f8018803f000400d80b4803315bc00d84df08a62b34229878c8023000c16d80010022007c8c2920f04ea358c93e84d116c60142008c2db01d2004406b80e301a2038410f401180b2004416d8001003600642c5878c803300046b181c90f1900460008d6d05b603a404c8c150ac6137c46680111a2e17fc85680e50056358c7bc81c90fd1004600e84b700bd00362b185ae801303545074001800203bc0184001806203a400082db000600341e18d630cc200242cf400d80b200040fa800d00222f9c0138cac80234594018400d803a000401880e905b6000c65391ef1ac60e0c00480108003) (ReplayFast.packedGroup 1 0x518b2000400580090bde00140648383000e005c00d82d102e61084001836100cd002e002801d000215a4005804907021c14001400b8012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30689 : (runProg 6 (evenMask 217) (s30689,get4 s30689 0) p30689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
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
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h8 h12 h64 h80 h84 h93 h108 h109 h116 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u56 := (R u120 Z2878 120)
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
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s30689 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4041 u12 12) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z892 84),(R (R Z5410 u115 115) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6757,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2877 u115 115) u127 127),(R Z7518 u108 108),(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4548 u124 124),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1116,(R Z5588 u100 100),Z1116,Z1116⟩,⟨Z1971,Z6906,Z1971,Z1971⟩,⟨Z3321,(R Z7759 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4836 u12 12) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1320,Z5754,Z1320,Z1320⟩,⟨(R Z2183 u108 108),Z7059,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3546⟩,⟨⟨(R u109 Z632 109),(R Z5221 u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1547 u93 93),Z6206,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u109 Z2429 109),(R Z7268 u108 108),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z21 65),Z4226,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u115 115),(R Z5437 u114 114),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R (R Z1816 u100 100) u115 115),Z6810,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7591,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4650 u114 114),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u7 Z1145 7),(R Z5623 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),(R Z6938 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3380,(R Z7837 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z469,(R (R Z4867 u12 12) u127 127),Z469,Z469⟩,⟨Z1369,(R (R Z5806 u114 114) u127 127),Z1369,Z1369⟩,⟨Z2234,Z7099,Z2234,Z2234⟩,Z3593⟩,⟨⟨(R Z700 u80 80),(R Z5275 u124 124),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1604 u127 127),Z6418,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2504 u80 80) u128 128),Z7309,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4363 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5480 u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1874,(R Z6852 u108 108),Z1874,Z1874⟩,⟨(R u57 Z3021 57),Z7636,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4715 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u56 56),(R Z5665 u100 100),(R (R (R Z1205 u8 8) u20 20) u56 56),(R (R (R Z1205 u8 8) u20 20) u56 56)⟩,⟨(R (R Z2054 u8 8) u56 56),Z6977,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,Z3441⟩,⟨⟨Z491,Z4955,Z491,Z491⟩,⟨Z1391,(R (R Z5864 u115 115) u124 124),Z1391,Z1391⟩,⟨Z2256,(R Z7148 u108 108),Z2256,Z2256⟩,Z3645⟩,⟨⟨(R u71 Z745 71),(R Z5322 u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6602,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2632,Z7377,Z2632,Z2632⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4466 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1074 u93 93),(R (R (R Z5530 u93 93) u100 100) u124 124),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1928,(R Z6886 u80 80),Z1928,Z1928⟩,⟨(R u126 Z3209 126),Z7705,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4787 u12 12) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5701 u100 100) u115 115) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),Z7015,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3500⟩,⟨⟨Z543,(R Z5020 u127 127),Z543,Z543⟩,⟨(R u84 Z1428 84),Z6026,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7204,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3679⟩,⟨⟨(R u65 Z840 65),(R Z5356 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z6719,Z1712,Z1712⟩,⟨(R Z2769 u125 125),(R Z7461 u80 80),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4046 u12 12) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z904 84),(R (R Z5417 u124 124) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1771,Z6767,Z1771,Z1771⟩,⟨(R u120 Z2914 120),(R Z7542 u108 108),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z194,(R Z4567 u114 114),Z194,Z194⟩,⟨Z1124,(R (R Z5596 u100 100) u124 124),Z1124,Z1124⟩,⟨Z1975,Z6919,Z1975,Z1975⟩,⟨Z3328,Z7775,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4842 u12 12) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1336,(R Z5760 u127 127),Z1336,Z1336⟩,⟨(R Z2188 u108 108),(R Z7070 u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3563⟩,⟨⟨Z653,Z5238,Z653,Z653⟩,⟨Z1558,(R Z6318 u80 80),Z1558,Z1558⟩,⟨(R u109 Z2440 109),Z7275,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4247 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5444 u100 100),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1822,Z6823,Z1822,Z1822⟩,⟨(R u121 Z2953 121),Z7596,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z289,(R Z4666 u124 124),Z289,Z289⟩,⟨(R u71 Z1158 71),(R Z5637 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),Z6951,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3386⟩,⟨⟨Z478,(R (R Z4887 u12 12) u124 124),Z478,Z478⟩,⟨Z1375,(R (R Z5816 u124 124) u127 127),Z1375,Z1375⟩,⟨(R Z2238 u108 108),Z7107,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3609⟩,⟨⟨Z705,(R Z5296 u124 124),Z705,Z705⟩,⟨Z1612,Z6502,Z1612,Z1612⟩,⟨(R u57 Z2509 57),Z7332,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4415 u93 93) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R (R Z5498 u114 114) u127 127),Z1023,Z1023⟩,⟨(R Z1897 u45 45),Z6860,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z3031 57),Z7653,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4730 u124 124) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1212 120),(R (R Z5671 u100 100) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2064 120),Z6984,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3449⟩,⟨⟨(R Z514 u12 12),(R Z4979 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1395,Z5958,Z1395,Z1395⟩,⟨(R u109 Z2323 109),Z7155,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3653⟩,⟨⟨(R u71 Z751 71),(R (R Z5338 u93 93) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),Z6618,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2719,(R Z7413 u80 80),Z2719,Z2719⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4473 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R (R Z5550 u93 93) u127 127),Z1079,Z1079⟩,⟨(R (R Z1948 u46 46) u54 54),Z6890,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3231,(R Z7719 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4798 u12 12) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1270 121),(R Z5716 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),Z7024,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3506⟩,⟨⟨Z575,(R Z5040 u124 124),Z575,Z575⟩,⟨(R u84 Z1437 84),Z6074,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2386 126),Z7220,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3692⟩,⟨⟨(R u65 Z849 65),(R Z5371 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1724,Z6724,Z1724,Z1724⟩,⟨(R u126 Z2806 126),(R Z7469 u80 80),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z3982 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4115 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,(R Z5424 u93 93),Z935,Z935⟩,⟨Z1788,(R Z6786 u80 80),Z1788,Z1788⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7561 u108 108),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4584 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1128,(R Z5606 u124 124),Z1128,Z1128⟩,⟨(R u7 Z1984 7),Z6924,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3355,Z7798,Z3355,Z3355⟩⟩,⟨⟨Z440,(R Z4849 u12 12),Z440,Z440⟩,⟨Z1340,(R (R Z5777 u114 114) u124 124),Z1340,Z1340⟩,⟨Z2198,(R Z7074 u80 80),Z2198,Z2198⟩,Z3569⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5251 u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1574,Z6362,Z1574,Z1574⟩,⟨Z2461,(R Z7295 u80 80),Z2461,Z2461⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4271,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5454,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1829,Z6840,Z1829,Z1829⟩,⟨(R u121 Z2961 121),(R Z7608 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z294,(R Z4672 u127 127),Z294,Z294⟩,⟨(R u71 Z1167 71),(R (R Z5646 u115 115) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),(R Z6955 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3413⟩,⟨⟨Z482,(R (R (R Z4896 u12 12) u115 115) u124 124),Z482,Z482⟩,⟨Z1379,(R (R Z5846 u115 115) u127 127),Z1379,Z1379⟩,⟨Z2243,(R Z7124 u108 108),Z2243,Z2243⟩,Z3619⟩,⟨⟨(R u7 Z714 7),(R (R Z5305 u115 115) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u64 Z1626 64),Z6534,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u57 Z2518 57),Z7346,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4421 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1047,(R (R Z5508 u124 124) u127 127),Z1047,Z1047⟩,⟨Z1903,Z6866,Z1903,Z1903⟩,⟨(R u64 Z3078 64),Z7673,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4749 u12 12) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z5678 u100 100) u124 124),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u120 Z2076 120),(R Z6997 u108 108),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3470⟩,⟨⟨Z522,(R Z4989 u124 124),Z522,Z522⟩,⟨(R (R Z1418 u12 12) u20 20),Z5978,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u109 Z2334 109),(R Z7163 u108 108),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3663⟩,⟨⟨(R (R Z780 u8 8) u12 12),Z5343,(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨(R u65 Z1694 65),Z6642,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7437 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4487 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5571 u93 93) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1952,Z6894,Z1952,Z1952⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7734,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4811 u12 12) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1288,(R Z5736 u124 124),Z1288,Z1288⟩,⟨Z2138,Z7041,Z2138,Z2138⟩,Z3524⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z5049 u115 115) u124 124),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6118,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),Z7241,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3708⟩,⟨⟨(R u65 Z856 65),(R Z5380 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1738,Z6741,Z1738,Z1738⟩,⟨(R u126 Z2818 126),(R Z7497 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4002 u12 12) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4199 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z942 u20 20),(R (R Z5430 u93 93) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1802,Z6795,Z1802,Z1802⟩,⟨(R u57 Z2941 57),(R Z7584 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4614 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5611 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),(R Z6932 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3373,(R Z7812 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z461 u12 12),(R Z4859 u12 12),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1349,(R (R Z5788 u124 124) u127 127),Z1349,Z1349⟩,⟨Z2228,Z7085,Z2228,Z2228⟩,Z3585⟩,⟨⟨Z684,(R Z5266 u124 124),Z684,Z684⟩,⟨(R Z1600 u93 93),(R Z6386 u108 108),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u64 Z2474 64),(R Z7299 u80 80),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4307 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5466,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1839 u52 52),Z6847,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7617,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z298,(R (R Z4691 u114 114) u127 127),Z298,Z298⟩,⟨(R u71 Z1174 71),(R Z5656 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2035,Z6965,Z2035,Z2035⟩,Z3425⟩,⟨⟨Z487,(R Z4935 u124 124),Z487,Z487⟩,⟨Z1387,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1387,Z1387⟩,⟨Z2248,Z7137,Z2248,Z2248⟩,Z3635⟩,⟨⟨(R u7 Z722 7),(R (R Z5312 u124 124) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,(R Z6554 u108 108),Z1637,Z1637⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7362,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4448 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1062,(R (R Z5515 u93 93) u114 114),Z1062,Z1062⟩,⟨(R u109 Z1914 109),(R Z6878 u108 108),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u126 Z3205 126),(R Z7693 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4782 u12 12) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1225 84),(R (R Z5692 u100 100) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2097 57),(R Z7005 u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3475⟩,⟨⟨Z535,(R (R Z5001 u100 100) u127 127),Z535,Z535⟩,⟨(R u84 Z1422 84),Z6002,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7193 u80 80),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3671⟩,⟨⟨Z811,(R Z5350 u124 124),Z811,Z811⟩,⟨(R u65 Z1701 65),(R Z6698 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2761,(R (R Z7449 u80 80) u108 108),Z2761,Z2761⟩,Z3898⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R (R Z4510 u100 100) u127 127),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1107,(R (R (R Z5580 u93 93) u115 115) u127 127),Z1107,Z1107⟩,⟨Z1962,Z6898,Z1962,Z1962⟩,⟨Z3317,Z7747,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4825 u12 12) u93 93) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5745 u115 115) u124 124),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7054,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3531⟩,⟨⟨Z599,(R Z5206 u124 124),Z599,Z599⟩,⟨(R u126 Z1542 126),Z6142,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2423 u45 45),(R Z7253 u108 108),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3715⟩,⟨⟨Z882,(R Z5401 u124 124),Z882,Z882⟩,⟨(R Z1760 u100 100),Z6750,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2849 u56 56),(R Z7508 u108 108),(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R Z4022 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4042 u12 12) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z895,(R (R Z5411 u115 115) u127 127),Z895,Z895⟩,⟨Z1765,Z6759,Z1765,Z1765⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7527 u108 108),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u84 Z181 84),Z4554,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1118,(R Z5589 u100 100),Z1118,Z1118⟩,⟨Z1972,Z6910,Z1972,Z1972⟩,⟨Z3323,Z7769,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4837 u12 12) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,(R Z5755 u114 114),Z1322,Z1322⟩,⟨(R Z2185 u108 108),Z7060,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3547⟩,⟨⟨(R u109 Z638 109),(R (R Z5233 u93 93) u124 124),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1553,(R Z6218 u108 108),Z1553,Z1553⟩,⟨(R u109 Z2431 109),Z7272,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4227,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z997 84),(R Z5438 u115 115),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1817 u115 115),Z6811,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u121 Z2949 121),Z7592,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4651 u114 114),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u7 Z1146 7),(R Z5624 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R Z6939 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3382,(R Z7839 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z470,(R Z4869 u12 12),Z470,Z470⟩,⟨Z1370,(R (R Z5809 u115 115) u124 124),Z1370,Z1370⟩,⟨Z2235,Z7101,Z2235,Z2235⟩,Z3594⟩,⟨⟨(R Z701 u80 80),(R Z5276 u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6434 u108 108),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),Z7313,(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4364 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5492 u124 124),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1893 u45 45),Z6856,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u57 Z3022 57),Z7637,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4716 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1206 u8 8) u56 56),(R (R Z5666 u100 100) u114 114),(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z6978 u108 108),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,Z3443⟩,⟨⟨Z492,(R Z4964 u124 124),Z492,Z492⟩,⟨Z1392,(R (R (R Z5868 u115 115) u124 124) u127 127),Z1392,Z1392⟩,⟨Z2259,Z7151,Z2259,Z2259⟩,Z3647⟩,⟨⟨(R u71 Z746 71),(R Z5325 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6606,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2634 u52 52),Z7378,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4467 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1075 u93 93),(R (R (R Z5531 u93 93) u100 100) u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1931,Z6887,Z1931,Z1931⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7708 u108 108),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4790 u12 12),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1242 57),(R (R Z5703 u100 100) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2119 121),Z7016,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3501⟩,⟨⟨Z544,Z5022,Z544,Z544⟩,⟨(R u84 Z1431 84),Z6030,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7208,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3689⟩,⟨⟨(R u65 Z843 65),(R (R Z5361 u100 100) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1714,Z6720,Z1714,Z1714⟩,⟨(R Z2770 u125 125),(R Z7463 u80 80),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4047 u12 12) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z915 u114 114),(R Z5420 u93 93),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1773,Z6772,Z1773,Z1773⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7547,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4575,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1125,(R (R Z5597 u100 100) u127 127),Z1125,Z1125⟩,⟨Z1976,Z6920,Z1976,Z1976⟩,⟨Z3351,Z7777,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4843 u12 12) u100 100) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1337,(R Z5768 u114 114),Z1337,Z1337⟩,⟨Z2189,(R Z7071 u80 80),Z2189,Z2189⟩,Z3564⟩,⟨⟨Z654,(R Z5245 u124 124),Z654,Z654⟩,⟨Z1560,(R (R Z6334 u80 80) u108 108),Z1560,Z1560⟩,⟨(R Z2452 u127 127),(R Z7283 u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4248 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1001 84),(R Z5447 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1823,Z6831,Z1823,Z1823⟩,⟨(R u121 Z2955 121),Z7597,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z290,(R Z4667 u124 124),Z290,Z290⟩,⟨(R u71 Z1161 71),(R (R Z5641 u114 114) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),Z6952,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3388⟩,⟨⟨Z479,(R (R Z4888 u12 12) u127 127),Z479,Z479⟩,⟨Z1376,(R (R Z5841 u114 114) u124 124),Z1376,Z1376⟩,⟨(R Z2239 u108 108),Z7110,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3610⟩,⟨⟨(R u7 Z707 7),(R Z5297 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,Z6506,Z1614,Z1614⟩,⟨(R u57 Z2512 57),Z7335,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4416 u93 93) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1032,(R (R Z5501 u115 115) u124 124),Z1032,Z1032⟩,⟨(R u109 Z1899 109),Z6862,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u57 Z3032 57),(R Z7656 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4731 u124 124) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5673 u100 100),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u120 Z2070 120),Z6985,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3456⟩,⟨⟨(R Z515 u12 12),Z4980,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1398,Z5962,Z1398,Z1398⟩,⟨(R u109 Z2325 109),Z7158,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3656⟩,⟨⟨Z761,(R (R Z5339 u93 93) u127 127),Z761,Z761⟩,⟨(R u1 Z1672 1),Z6626,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,(R Z7416 u80 80),Z2735,Z2735⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4478 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R (R Z5557 u93 93) u124 124),Z1082,Z1082⟩,⟨(R (R Z1949 u46 46) u54 54),Z6891,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z3237 u61 61),(R Z7723 u108 108),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4799 u12 12) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1271 121),(R Z5723 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7026,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3517⟩,⟨⟨Z580,(R Z5041 u127 127),Z580,Z580⟩,⟨(R Z1443 u124 124),(R Z6086 u108 108),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R u126 Z2388 126),(R Z7223 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3694⟩,⟨⟨(R u65 Z851 65),(R Z5372 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1726,(R Z6727 u108 108),Z1726,Z1726⟩,⟨(R u126 Z2807 126),(R (R Z7470 u80 80) u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z3984 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4116 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z938 u20 20),(R (R Z5425 u93 93) u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1789,(R Z6788 u80 80),Z1789,Z1789⟩,⟨(R (R u120 Z2928 120) u128 128),Z7568,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4587 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R Z5607 u127 127),Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z6925,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3357,(R Z7799 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z450,(R (R Z4853 u12 12) u114 114),Z450,Z450⟩,⟨Z1341,(R (R Z5778 u114 114) u127 127),Z1341,Z1341⟩,⟨Z2207,(R Z7076 u80 80),Z2207,Z2207⟩,Z3570⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5256 u100 100) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1578,Z6370,Z1578,Z1578⟩,⟨Z2463,(R Z7296 u80 80),Z2463,Z2463⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4275,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5457,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1831,Z6841,Z1831,Z1831⟩,⟨(R u121 Z2962 121),Z7612,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z295,(R Z4679 u114 114),Z295,Z295⟩,⟨(R u71 Z1169 71),(R Z5648 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),Z6959,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3415⟩,⟨⟨Z483,(R (R (R Z4897 u12 12) u115 115) u127 127),Z483,Z483⟩,⟨Z1384,(R Z5848 u124 124),Z1384,Z1384⟩,⟨Z2244,Z7127,Z2244,Z2244⟩,Z3620⟩,⟨⟨(R u7 Z716 7),(R (R Z5306 u115 115) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1627 u30 30),Z6538,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u121 Z2550 121),Z7354,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4441,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1049,(R Z5511 u93 93),Z1049,Z1049⟩,⟨(R u109 Z1905 109),(R Z6870 u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u64 Z3090 64),(R Z7674 u108 108),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4750 u12 12) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1222,(R (R Z5679 u100 100) u127 127),Z1222,Z1222⟩,⟨(R Z2078 u100 100),Z7001,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3471⟩,⟨⟨Z525,(R Z4990 u127 127),Z525,Z525⟩,⟨(R (R Z1419 u12 12) u20 20),Z5986,(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R u109 Z2336 109),(R Z7173 u80 80),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3665⟩,⟨⟨(R Z782 u8 8),Z5345,(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R u65 Z1695 65),(R Z6658 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2749,(R (R Z7440 u80 80) u108 108),Z2749,Z2749⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4491 u100 100) u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5575 u93 93) u114 114) u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1954,Z6895,Z1954,Z1954⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7737 u108 108),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4812 u12 12) u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1290,(R Z5737 u127 127),Z1290,Z1290⟩,⟨Z2151,Z7047,Z2151,Z2151⟩,Z3525⟩,⟨⟨(R Z596 u108 108),(R (R Z5050 u115 115) u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6126,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),(R Z7244 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3710⟩,⟨⟨Z859,(R Z5381 u127 127),Z859,Z859⟩,⟨Z1743,Z6743,Z1743,Z1743⟩,⟨Z2825,Z7505,Z2825,Z2825⟩,(R Z4010 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4207 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,Z5433,Z943,Z943⟩,⟨(R Z1813 u100 100),Z6799,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u57 Z2945 57),Z7588,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z247,(R Z4616 u124 124),Z247,Z247⟩,⟨(R u7 Z1139 7),(R Z5615 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),(R Z6934 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3375,(R Z7823 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R Z462 u12 12),(R Z4861 u12 12),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1355,(R Z5800 u124 124),Z1355,Z1355⟩,⟨Z2230,Z7095,Z2230,Z2230⟩,Z3586⟩,⟨⟨Z686,(R Z5267 u127 127),Z686,Z686⟩,⟨(R (R Z1601 u93 93) u127 127),Z6390,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2482,(R Z7300 u80 80),Z2482,Z2482⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4308 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5471 u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1842 u52 52),Z6848,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7623 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4703 u115 115) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),(R (R Z5661 u100 100) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2041,Z6974,Z2041,Z2041⟩,Z3427⟩,⟨⟨Z488,(R Z4936 u127 127),Z488,Z488⟩,⟨Z1388,(R (R (R Z5856 u114 114) u115 115) u127 127),Z1388,Z1388⟩,⟨Z2250,(R Z7141 u108 108),Z2250,Z2250⟩,Z3641⟩,⟨⟨(R u7 Z723 7),Z5317,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1654 u128 128),Z6566,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7366 u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4462 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1070 u93 93),(R (R Z5516 u93 93) u115 115),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1920,(R Z6880 u108 108),Z1920,Z1920⟩,⟨(R u126 Z3206 126),Z7697,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4783 u12 12) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u57 Z2099 57),Z7009,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3489⟩,⟨⟨Z538,Z5012,Z538,Z538⟩,⟨Z1423,Z6010,Z1423,Z1423⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7195 u80 80),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3674⟩,⟨⟨(R u1 Z814 1),(R Z5351 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),Z6713,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2764,(R Z7453 u80 80),Z2764,Z2764⟩,Z3915⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4525,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1108,(R (R Z5582 u93 93) u124 124),Z1108,Z1108⟩,⟨Z1963,Z6900,Z1963,Z1963⟩,⟨Z3318,Z7749,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z398 1),(R Z4829 u12 12),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5746 u115 115) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7056,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3533⟩,⟨⟨(R Z621 u45 45),(R Z5207 u127 127),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u126 Z1544 126),(R Z6154 u108 108),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2425 u45 45),Z7258,(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3716⟩,⟨⟨Z884,(R Z5402 u127 127),Z884,Z884⟩,⟨(R (R Z1761 u100 100) u114 114),Z6753,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2851,Z7509,Z2851,Z2851⟩,(R Z4023 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4043 u12 12) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z901 84),(R Z5413 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1767,(R Z6760 u108 108),Z1767,Z1767⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7531,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u84 Z184 84),Z4562,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1119,(R Z5591 u100 100),Z1119,Z1119⟩,⟨Z1973,(R Z6913 u108 108),Z1973,Z1973⟩,⟨Z3324,Z7771,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4839 u12 12) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1326,Z5757,Z1326,Z1326⟩,⟨(R Z2186 u108 108),(R Z7064 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3548⟩,⟨⟨(R Z646 u93 93),(R (R Z5234 u93 93) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1554,Z6262,Z1554,Z1554⟩,⟨Z2432,Z7273,Z2432,Z2432⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4238,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z998 84),(R Z5441 u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1819,(R Z6814 u108 108),Z1819,Z1819⟩,⟨(R u121 Z2951 121),(R Z7593 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z287,(R Z4654 u115 115),Z287,Z287⟩,⟨(R u7 Z1148 7),(R Z5632 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),(R (R Z6942 u80 80) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3384⟩,⟨⟨Z472,(R (R Z4874 u12 12) u124 124),Z472,Z472⟩,⟨Z1372,(R (R Z5810 u115 115) u127 127),Z1372,Z1372⟩,⟨(R Z2236 u108 108),(R Z7103 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3595⟩,⟨⟨(R Z702 u80 80),(R Z5283 u124 124),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1606,Z6454,Z1606,Z1606⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),Z7322,(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4372 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5493 u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1894,Z6858,Z1894,Z1894⟩,⟨(R u57 Z3029 57),(R Z7639 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4720 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u56 56),(R Z5668 u100 100),(R (R (R Z1207 u8 8) u20 20) u56 56),(R (R (R Z1207 u8 8) u20 20) u56 56)⟩,⟨Z2058,Z6979,Z2058,Z2058⟩,Z3445⟩,⟨⟨Z493,(R Z4965 u127 127),Z493,Z493⟩,⟨Z1393,(R (R Z5871 u124 124) u127 127),Z1393,Z1393⟩,⟨(R Z2264 u12 12),Z7153,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3649⟩,⟨⟨(R u71 Z748 71),(R Z5326 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,Z6610,Z1659,Z1659⟩,⟨(R Z2635 u52 52),(R Z7399 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3861⟩⟩,⟨⟨⟨Z88,(R Z4468 u127 127),Z88,Z88⟩,⟨Z1076,(R (R Z5545 u93 93) u114 114),Z1076,Z1076⟩,⟨Z1937,Z6888,Z1937,Z1937⟩,⟨(R u64 Z3219 64),Z7712,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4793 u12 12) u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5707 u100 100) u124 124) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7017,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3503⟩,⟨⟨Z545,(R Z5027 u124 124),Z545,Z545⟩,⟨Z1432,Z6062,Z1432,Z1432⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z7211 u108 108),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3690⟩,⟨⟨(R u65 Z845 65),(R (R Z5362 u100 100) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1720,Z6721,Z1720,Z1720⟩,⟨(R Z2771 u125 125),(R (R Z7464 u80 80) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z3974 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4094,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z917,(R Z5421 u93 93),Z917,Z917⟩,⟨Z1782,(R Z6783 u80 80),Z1782,Z1782⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7548 u108 108),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4582 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1126,Z5598,Z1126,Z1126⟩,⟨Z1977,Z6922,Z1977,Z1977⟩,⟨Z3352,(R Z7778 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4847 u12 12) u100 100) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1338,(R Z5772 u124 124),Z1338,Z1338⟩,⟨Z2194,(R Z7072 u80 80),Z2194,Z2194⟩,Z3566⟩,⟨⟨Z657,(R Z5246 u127 127),Z657,Z657⟩,⟨Z1562,Z6350,Z1562,Z1562⟩,⟨Z2454,(R Z7293 u80 80),Z2454,Z2454⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4251 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1002 84),(R (R Z5452 u100 100) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1825,Z6832,Z1825,Z1825⟩,⟨(R u121 Z2956 121),(R Z7601 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z291,(R Z4668 u124 124),Z291,Z291⟩,⟨(R u71 Z1163 71),(R (R Z5642 u114 114) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),Z6953,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3390⟩,⟨⟨Z480,(R (R (R Z4892 u12 12) u114 114) u124 124),Z480,Z480⟩,⟨Z1377,(R (R Z5842 u114 114) u127 127),Z1377,Z1377⟩,⟨(R Z2240 u108 108),Z7120,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3611⟩,⟨⟨(R u7 Z710 7),(R (R Z5301 u114 114) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1623,(R Z6518 u108 108),Z1623,Z1623⟩,⟨(R u57 Z2515 57),Z7336,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4419 u93 93) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1044,(R (R Z5502 u115 115) u127 127),Z1044,Z1044⟩,⟨Z1900,Z6864,Z1900,Z1900⟩,⟨(R u121 Z3060 121),(R Z7663 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4732 u124 124) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1217 120),(R (R Z5674 u100 100) u114 114),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2071,(R Z6988 u108 108),Z2071,Z2071⟩,Z3458⟩,⟨⟨(R Z518 u12 12),Z4982,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1401,(R Z5970 u80 80),Z1401,Z1401⟩,⟨(R u109 Z2330 109),(R Z7159 u108 108),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3658⟩,⟨⟨Z768,(R Z5340 u100 100),Z768,Z768⟩,⟨(R u65 Z1689 65),Z6634,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7419 u80 80) u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4485 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R (R Z5558 u93 93) u127 127),Z1088,Z1088⟩,⟨(R (R Z1950 u46 46) u54 54),Z6892,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7729 u108 108),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4800 u12 12),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),(R Z5724 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z7031 u108 108),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3519⟩,⟨⟨(R Z593 u80 80),(R (R Z5045 u114 114) u124 124),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1461,Z6090,Z1461,Z1461⟩,⟨(R u126 Z2390 126),Z7227,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3696⟩,⟨⟨(R u65 Z853 65),Z5373,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1729,Z6731,Z1729,Z1729⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7491,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R Z3988 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4119 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),(R (R Z5426 u93 93) u115 115),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1790,(R (R Z6789 u80 80) u108 108),Z1790,Z1790⟩,⟨(R u57 Z2939 57),Z7578,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4594,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),Z5608,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),(R Z6928 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3359,Z7800,Z3359,Z3359⟩⟩,⟨⟨Z459,(R (R Z4857 u12 12) u124 124),Z459,Z459⟩,⟨Z1346,(R (R Z5781 u115 115) u124 124),Z1346,Z1346⟩,⟨Z2210,(R (R Z7078 u80 80) u108 108),Z2210,Z2210⟩,Z3575⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5257 u100 100) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1584,Z6374,Z1584,Z1584⟩,⟨(R u64 Z2464 64),(R Z7297 u80 80),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4291 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1007 84),(R Z5459 u115 115),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1833,Z6843,Z1833,Z1833⟩,⟨(R u121 Z2963 121),Z7613,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z296,(R (R Z4687 u114 114) u124 124),Z296,Z296⟩,⟨(R u71 Z1171 71),(R Z5649 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),Z6961,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3422⟩,⟨⟨Z485,(R (R Z4899 u12 12) u124 124),Z485,Z485⟩,⟨Z1385,(R Z5849 u127 127),Z1385,Z1385⟩,⟨Z2245,Z7129,Z2245,Z2245⟩,Z3632⟩,⟨⟨(R u7 Z719 7),(R Z5308 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1633,Z6542,Z1633,Z1633⟩,⟨(R u121 Z2551 121),Z7355,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4442,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1053,(R Z5512 u93 93),Z1053,Z1053⟩,⟨(R u109 Z1908 109),(R Z6874 u108 108),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R (R Z3095 u52 52) u58 58),Z7675,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4772 u12 12) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1223 120),(R (R Z5687 u100 100) u114 114),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2083,Z7002,Z2083,Z2083⟩,Z3472⟩,⟨⟨Z526,(R Z4992 u100 100),Z526,Z526⟩,⟨(R (R Z1420 u12 12) u20 20),Z5990,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R u109 Z2339 109),Z7179,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3668⟩,⟨⟨(R (R Z783 u8 8) u12 12),(R Z5346 u114 114),(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨(R u65 Z1698 65),(R Z6674 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2757,(R Z7446 u80 80),Z2757,Z2757⟩,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4506 u100 100) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,(R (R (R Z5576 u93 93) u114 114) u127 127),Z1103,Z1103⟩,⟨Z1957,Z6896,Z1957,Z1957⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7741,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z387,(R (R Z4813 u12 12) u93 93),Z387,Z387⟩,⟨Z1302,(R (R Z5741 u114 114) u124 124),Z1302,Z1302⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7049 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3527⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z5052 u124 124),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u126 Z1539 126),Z6130,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2401,Z7250,Z2401,Z2401⟩,Z3712⟩,⟨⟨Z864,(R Z5388 u124 124),Z864,Z864⟩,⟨Z1756,(R Z6744 u108 108),Z1756,Z1756⟩,⟨Z2836,Z7506,Z2836,Z2836⟩,(R Z4014 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4211,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z945 84),Z5434,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z6802 u108 108),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u57 Z2946 57),Z7589,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z267,(R Z4619 u127 127),Z267,Z267⟩,⟨(R u7 Z1141 7),(R Z5616 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),(R Z6936 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3376,Z7824,Z3376,Z3376⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4862 u12 12) u114 114),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1358,(R Z5801 u127 127),Z1358,Z1358⟩,⟨Z2232,Z7096,Z2232,Z2232⟩,Z3589⟩,⟨⟨Z695,Z5270,Z695,Z695⟩,⟨(R (R Z1602 u93 93) u127 127),Z6398,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2501 u108 108) u128 128),(R (R Z7303 u80 80) u108 108),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3783⟩⟩,⟨⟨⟨Z35,(R Z4311 u127 127),Z35,Z35⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5472 u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1844 u52 52),Z6849,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z3019 57),(R Z7627 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4704 u115 115) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1182,(R (R Z5662 u100 100) u127 127),Z1182,Z1182⟩,⟨(R Z2052 u8 8),Z6975,(R Z2052 u8 8),(R Z2052 u8 8)⟩,Z3428⟩,⟨⟨Z489,(R Z4950 u124 124),Z489,Z489⟩,⟨Z1389,(R (R Z5858 u114 114) u124 124),Z1389,Z1389⟩,⟨Z2253,Z7145,Z2253,Z2253⟩,Z3642⟩,⟨⟨(R u7 Z725 7),Z5318,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6570,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7370,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4463 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1072,(R (R Z5519 u93 93) u124 124),Z1072,Z1072⟩,⟨Z1924,Z6884,Z1924,Z1924⟩,⟨(R u126 Z3207 126),Z7698,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4784 u12 12),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u121 Z2112 121),(R Z7012 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3491⟩,⟨⟨Z540,Z5014,Z540,Z540⟩,⟨(R u84 Z1425 84),(R Z6014 u108 108),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z7198 u80 80) u108 108),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3675⟩,⟨⟨(R u1 Z817 1),(R Z5353 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),Z6714,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2766 u125 125),(R Z7454 u80 80),(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4531 u114 114),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1110,(R (R (R Z5586 u93 93) u124 124) u127 127),Z1110,Z1110⟩,⟨Z1965,Z6903,Z1965,Z1965⟩,⟨Z3319,(R Z7750 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4832 u12 12) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5748 u124 124),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2171,Z7057,Z2171,Z2171⟩,Z3534⟩,⟨⟨(R Z625 u45 45),(R Z5208 u93 93),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u126 Z1545 126),Z6194,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2426,(R Z7261 u108 108),Z2426,Z2426⟩,Z3725⟩,⟨⟨(R Z885 u20 20),(R (R Z5406 u114 114) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6754,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u120 Z2854 120),Z7515,(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R (R Z4028 u12 12) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4044 u12 12) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z902 84),(R Z5414 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1770,Z6761,Z1770,Z1770⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7535 u108 108),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R Z189 u100 100),Z4563,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1123,(R (R Z5592 u100 100) u114 114),Z1123,Z1123⟩,⟨Z1974,Z6918,Z1974,Z1974⟩,⟨Z3326,(R Z7772 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4840 u12 12) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1331,(R Z5759 u124 124),Z1331,Z1331⟩,⟨Z2187,(R Z7068 u80 80),Z2187,Z2187⟩,Z3550⟩,⟨⟨Z652,Z5237,Z652,Z652⟩,⟨Z1557,(R Z6294 u80 80),Z1557,Z1557⟩,⟨Z2434,(R Z7274 u108 108),Z2434,Z2434⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4239,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z999 84),(R Z5442 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1820,Z6818,Z1820,Z1820⟩,⟨(R u121 Z2952 121),Z7594,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z288,(R Z4665 u124 124),Z288,Z288⟩,⟨(R u7 Z1149 7),(R Z5636 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),Z6947,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3385⟩,⟨⟨Z476,(R (R Z4875 u12 12) u127 127),Z476,Z476⟩,⟨Z1373,(R Z5812 u124 124),Z1373,Z1373⟩,⟨(R Z2237 u108 108),Z7106,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3596⟩,⟨⟨(R Z704 u80 80),(R Z5284 u127 127),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1611,Z6494,Z1611,Z1611⟩,⟨Z2507,Z7325,Z2507,Z2507⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4399 u93 93) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1017 84),(R (R Z5497 u114 114) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1895 u45 45),(R Z6859 u108 108),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u57 Z3030 57),Z7652,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R (R Z4729 u124 124) u127 127),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1210,(R (R Z5670 u100 100) u124 124),Z1210,Z1210⟩,⟨(R u120 Z2059 120),Z6981,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3446⟩,⟨⟨Z512,(R (R Z4977 u93 93) u124 124),Z512,Z512⟩,⟨Z1394,Z5954,Z1394,Z1394⟩,⟨(R Z2267 u12 12),(R Z7154 u108 108),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3651⟩,⟨⟨(R u71 Z749 71),(R Z5327 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),(R Z6614 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2637 u52 52),(R Z7404 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4469 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R (R Z5549 u93 93) u124 124),Z1077,Z1077⟩,⟨(R (R Z1945 u46 46) u54 54),Z6889,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u64 Z3220 64),(R Z7714 u108 108),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4797 u12 12) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1265 121),(R Z5715 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2123 121),(R Z7018 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3505⟩,⟨⟨Z574,(R Z5028 u127 127),Z574,Z574⟩,⟨(R u84 Z1434 84),Z6070,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7217,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3691⟩,⟨⟨(R u65 Z847 65),Z5363,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1723,Z6723,Z1723,Z1723⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7468 u80 80),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,(R Z3976 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4098 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z928,(R Z5422 u93 93),Z928,Z928⟩,⟨Z1787,(R Z6785 u80 80),Z1787,Z1787⟩,⟨(R u120 Z2920 120),(R Z7557 u108 108),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4583 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1127,(R Z5602 u114 114),Z1127,Z1127⟩,⟨(R u7 Z1981 7),Z6923,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3353,(R Z7787 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z436,(R (R (R Z4848 u12 12) u100 100) u127 127),Z436,Z436⟩,⟨Z1339,(R Z5773 u127 127),Z1339,Z1339⟩,⟨Z2196,(R Z7073 u80 80),Z2196,Z2196⟩,Z3568⟩,⟨⟨Z663,(R Z5248 u100 100),Z663,Z663⟩,⟨Z1566,Z6358,Z1566,Z1566⟩,⟨Z2459,(R Z7294 u80 80),Z2459,Z2459⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4252 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5453 u100 100) u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1827,(R Z6835 u108 108),Z1827,Z1827⟩,⟨(R u121 Z2957 121),Z7605,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z293,(R Z4670 u127 127),Z293,Z293⟩,⟨(R u71 Z1165 71),(R (R Z5645 u115 115) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),Z6954,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3412⟩,⟨⟨Z481,(R (R (R Z4893 u12 12) u114 114) u127 127),Z481,Z481⟩,⟨Z1378,(R (R Z5845 u115 115) u124 124),Z1378,Z1378⟩,⟨Z2241,Z7122,Z2241,Z2241⟩,Z3613⟩,⟨⟨(R u7 Z713 7),(R (R Z5302 u114 114) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u64 Z1624 64),Z6522,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u57 Z2516 57),Z7338,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4420 u93 93) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,(R Z5504 u124 124),Z1046,Z1046⟩,⟨(R u109 Z1902 109),(R Z6865 u108 108),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R (R (R Z3069 u115 115) u124 124) u127 127),Z7668,(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z3069 u115 115) u124 124) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4745 u12 12) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1219 84),(R Z5676 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u120 Z2072 120),Z6994,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3469⟩,⟨⟨Z519,(R Z4985 u114 114),Z519,Z519⟩,⟨Z1407,Z5974,Z1407,Z1407⟩,⟨(R u109 Z2332 109),Z7162,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3661⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z5342,(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨(R u65 Z1692 65),(R Z6638 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7428 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4486 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5570 u93 93) u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1951,Z6893,Z1951,Z1951⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7733,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4807 u12 12) u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1277 121),(R Z5733 u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,Z7040,Z2136,Z2136⟩,Z3521⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z5046 u114 114) u127 127),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6114,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),Z7231,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3707⟩,⟨⟨(R u65 Z854 65),Z5375,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1734,Z6740,Z1734,Z1734⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7494,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R (R Z3996 u12 12) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4120 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z941 u20 20),(R (R Z5429 u93 93) u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1791,Z6794,Z1791,Z1791⟩,⟨(R u57 Z2940 57),Z7581,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4602 u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),Z5610,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z6931,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3372,(R Z7808 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z460,(R (R Z4858 u12 12) u127 127),Z460,Z460⟩,⟨Z1347,(R Z5784 u124 124),Z1347,Z1347⟩,⟨Z2226,(R Z7081 u80 80),Z2226,Z2226⟩,Z3581⟩,⟨⟨Z683,Z5258,Z683,Z683⟩,⟨Z1585,Z6382,Z1585,Z1585⟩,⟨Z2472,(R Z7298 u80 80),Z2472,Z2472⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4299,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1008 84),(R Z5463 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1836,(R Z6844 u108 108),Z1836,Z1836⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7614 u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z297,(R (R Z4688 u114 114) u124 124),Z297,Z297⟩,⟨(R u71 Z1172 71),(R (R Z5652 u124 124) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,Z6964,Z2030,Z2030⟩,Z3424⟩,⟨⟨Z486,(R (R (R Z4903 u12 12) u124 124) u127 127),Z486,Z486⟩,⟨Z1386,(R (R Z5852 u124 124) u127 127),Z1386,Z1386⟩,⟨Z2247,(R Z7133 u108 108),Z2247,Z2247⟩,Z3633⟩,⟨⟨(R u7 Z720 7),(R Z5309 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1634,Z6550,Z1634,Z1634⟩,⟨(R (R Z2556 u114 114) u115 115),(R Z7358 u108 108),(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4443,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1056,(R Z5514 u93 93),Z1056,Z1056⟩,⟨(R u109 Z1911 109),Z6875,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u126 Z3204 126),Z7690,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4774 u12 12),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1224 120),(R (R Z5691 u100 100) u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2086 57),Z7003,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3473⟩,⟨⟨Z529,(R (R Z5000 u100 100) u124 124),Z529,Z529⟩,⟨Z1421,Z5998,Z1421,Z1421⟩,⟨(R (R u109 Z2342 109) u125 125),Z7181,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3670⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R Z5347 u115 115),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨(R u65 Z1700 65),(R Z6690 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2758,(R Z7448 u80 80),Z2758,Z2758⟩,(R Z3895 u12 12)⟩⟩,⟨⟨⟨Z141,(R (R Z4508 u100 100) u124 124),Z141,Z141⟩,⟨Z1105,(R (R (R Z5579 u93 93) u115 115) u124 124),Z1105,Z1105⟩,⟨Z1961,(R Z6897 u108 108),Z1961,Z1961⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7744 u108 108),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4824 u12 12) u93 93) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5742 u114 114) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7052,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3530⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z5056 u124 124) u127 127),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u126 Z1541 126),Z6138,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2407,Z7252,Z2407,Z2407⟩,Z3713⟩,⟨⟨Z873,(R Z5389 u127 127),Z873,Z873⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6749 u80 80),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R Z2848 u56 56),Z7507,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4021 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4215,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z948 84),Z5436,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1815 u100 100) u115 115),Z6808,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u57 Z2947 57),Z7590,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4649 u114 114),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u7 Z1143 7),(R Z5619 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R Z6937 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3378,(R Z7827 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z467,(R (R Z4866 u12 12) u124 124),Z467,Z467⟩,⟨Z1364,(R (R Z5805 u114 114) u124 124),Z1364,Z1364⟩,⟨Z2233,Z7097,Z2233,Z2233⟩,Z3591⟩,⟨⟨(R Z699 u80 80),(R Z5271 u114 114),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6410,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z7308,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4356,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1013 84),(R Z5479 u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1871,Z6851,Z1871,Z1871⟩,⟨(R u57 Z3020 57),(R Z7629 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4707 u115 115) u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1203 u8 8) u20 20),(R Z5663 u100 100),(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R (R Z2053 u8 8) u56 56),Z6976,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,Z3430⟩,⟨⟨Z490,(R Z4951 u127 127),Z490,Z490⟩,⟨Z1390,(R (R (R Z5862 u114 114) u124 124) u127 127),Z1390,Z1390⟩,⟨Z2254,Z7146,Z2254,Z2254⟩,Z3644⟩,⟨⟨(R u71 Z742 71),Z5320,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6586 u108 108),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7373 u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4464 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1073 u93 93),(R (R Z5520 u93 93) u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1925,Z6885,Z1925,Z1925⟩,⟨(R u126 Z3208 126),(R Z7701 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4786 u12 12),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1228 120),(R (R (R Z5700 u100 100) u115 115) u124 124),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7013,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3498⟩,⟨⟨Z541,(R Z5019 u124 124),Z541,Z541⟩,⟨Z1426,Z6018,Z1426,Z1426⟩,⟨(R (R u109 Z2347 109) u125 125),Z7203,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3677⟩,⟨⟨(R u1 Z823 1),(R Z5354 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,Z6717,Z1706,Z1706⟩,⟨(R Z2767 u125 125),(R (R Z7457 u80 80) u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3931⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z4539,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1114,(R Z5587 u100 100),Z1114,Z1114⟩,⟨Z1966,Z6905,Z1966,Z1966⟩,⟨Z3320,(R Z7755 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4833 u12 12) u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1319,(R (R Z5752 u124 124) u127 127),Z1319,Z1319⟩,⟨Z2180,Z7058,Z2180,Z2180⟩,Z3545⟩,⟨⟨(R u109 Z629 109),(R Z5220 u124 124),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u126 Z1546 126),Z6202,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u109 Z2428 109),Z7265,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3726⟩,⟨⟨(R Z888 u20 20),(R (R Z5407 u114 114) u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1763 u114 114),Z6756,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u120 Z2855 120),Z7517,(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R (R Z4030 u12 12) u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30689 ok30689)
